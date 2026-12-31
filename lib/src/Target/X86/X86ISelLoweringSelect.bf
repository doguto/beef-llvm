// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (selects and branches)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	/// Lower the "add/sub/mul with overflow" instruction into a regular ins plus
	/// a "setcc" instruction that checks the overflow flag. The "brcond" lowering
	/// looks for this combo and may remove the "setcc" instruction if the "setcc"
	/// has only one use.
	/// Return true if opcode is a X86 logical comparison.
	static bool IsX86LogicalCmp(SDValue op)
	{
		int32 opc = op.Opcode;
		if ((opc == X86ISD.CMP) || (opc == X86ISD.COMI) || (opc == X86ISD.UCOMI) || (opc == X86ISD.FCMP))
			return true;
		if ((op.mResNo == 1) && ((opc == X86ISD.ADD) || (opc == X86ISD.SUB) || (opc == X86ISD.ADC) || (opc == X86ISD.SBB) || (opc == X86ISD.SMUL) ||
			(opc == X86ISD.UMUL) || (opc == X86ISD.OR) || (opc == X86ISD.XOR) || (opc == X86ISD.AND)))
			return true;
		return false;
	}

	static bool IsTruncWithZeroHighBitsInput(SDValue v, SelectionDAG dag)
	{
		if (v.Opcode != ISD.TRUNCATE)
			return false;
		let vOp0 = v[0];
		int inBits = vOp0.Bits;
		int bits = v.Bits;
		return dag.MaskedValueIsZero(vOp0, APInt.HighBitsSet(inBits, inBits - bits));
	}

	/// Lower various (select (icmp CmpVal, 0), LHS, RHS) custom patterns.
	static SDValue LowerSELECTWithCmpZero(SDValue cmpVal, SDValue lhs, SDValue rhs, int x86cc, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let cmpVT = cmpVal.Type;
		let type = lhs.Type;
		if (!cmpVT.IsScalarInteger || !type.IsScalarInteger)
			return default;
		if ((x86cc == X86.COND_E) && (cmpVal.Opcode == ISD.AND) && SDPattern.IsOneConstant(cmpVal[1]))
		{
			SDValue SplatLSB(EVT splatVT)
			{
				// we need mask of all zeros or ones with same size of the other
				// operands.
				var neg = cmpVal;
				if (cmpVT.BitsGT(splatVT))
					neg = dag.GetNode(ISD.TRUNCATE, loc, splatVT, cmpVal);
				else if (cmpVT.BitsLT(splatVT))
					neg = dag.GetNode(ISD.AND, loc, splatVT, dag.GetNode(ISD.ANY_EXTEND, loc, splatVT, cmpVal[0]), dag.GetConstant(1, loc, splatVT));
				return dag.GetNegative(neg, loc, splatVT);
				// -(and (x, 0x1))
			}
			// SELECT (AND(X,1) == 0), 0, -1 -> NEG(AND(X,1))
			if (SDPattern.IsNullConstant(lhs) && SDPattern.IsAllOnesConstant(rhs))
				return SplatLSB(type);
			// SELECT (AND(X,1) == 0), C1, C2 -> XOR(C1,AND(NEG(AND(X,1)),XOR(C1,C2))
			if (!subtarget.CanUseCMOV && (lhs.mNode is ConstantSDNode) && (rhs.mNode is ConstantSDNode))
			{
				let mask = SplatLSB(type);
				let diff = dag.GetNode(ISD.XOR, loc, type, lhs, rhs);
				let flip = dag.GetNode(ISD.AND, loc, type, mask, diff);
				return dag.GetNode(ISD.XOR, loc, type, lhs, flip);
			}
			SDValue src1 = default;
			SDValue src2 = default;
			bool IsIdentityPatternZero()
			{
				switch (rhs.Opcode)
				{
				case ISD.OR, ISD.XOR, ISD.ADD:
					if ((rhs[0] == lhs) || (rhs[1] == lhs))
					{
						src1 = rhs[(rhs[0] == lhs) ? 1 : 0];
						src2 = lhs;
						return true;
					}
				case ISD.SHL, ISD.SRA, ISD.SRL, ISD.SUB:
					if (rhs[0] == lhs)
					{
						src1 = rhs[1];
						src2 = lhs;
						return true;
					}
				default:
					break;
				}
				return false;
			}
			bool IsIdentityPatternOnes()
			{
				switch (lhs.Opcode)
				{
				case ISD.AND:
					if ((lhs[0] == rhs) || (lhs[1] == rhs))
					{
						src1 = lhs[(lhs[0] == rhs) ? 1 : 0];
						src2 = rhs;
						return true;
					}
				default:
					break;
				}
				return false;
			}
			// Convert 'identity' patterns (iff X is 0 or 1):
			// SELECT (AND(X,1) == 0), Y, (OR Y, Z) -> (OR Y, (AND NEG(AND(X,1)), Z))
			// SELECT (AND(X,1) == 0), Y, (XOR Y, Z) -> (XOR Y, (AND NEG(AND(X,1)), Z))
			// SELECT (AND(X,1) == 0), Y, (ADD Y, Z) -> (ADD Y, (AND NEG(AND(X,1)), Z))
			// SELECT (AND(X,1) == 0), Y, (SUB Y, Z) -> (SUB Y, (AND NEG(AND(X,1)), Z))
			// SELECT (AND(X,1) == 0), Y, (SHL Y, Z) -> (SHL Y, (AND NEG(AND(X,1)), Z))
			// SELECT (AND(X,1) == 0), Y, (SRA Y, Z) -> (SRA Y, (AND NEG(AND(X,1)), Z))
			// SELECT (AND(X,1) == 0), Y, (SRL Y, Z) -> (SRL Y, (AND NEG(AND(X,1)), Z))
			if (!subtarget.CanUseCMOV && IsIdentityPatternZero())
			{
				let mask = SplatLSB(src1.Type);
				let and = dag.GetNode(ISD.AND, loc, src1.Type, mask, src1);
				// Mask & z
				return dag.GetNode(rhs.Opcode, loc, type, src2, and);
				// y Op And
			}
			// SELECT (AND(X,1) == 0), (AND Y, Z), Y -> (AND Y, (OR NEG(AND(X, 1)), Z))
			if (!subtarget.CanUseCMOV && IsIdentityPatternOnes())
			{
				let mask = SplatLSB(type);
				let or = dag.GetNode(ISD.OR, loc, type, mask, src1);
				// Mask | z
				return dag.GetNode(lhs.Opcode, loc, type, src2, or);
				// y Op Or
			}
		}
		if (((x86cc == X86.COND_E) || (x86cc == X86.COND_NE)) && (SDPattern.IsAllOnesConstant(lhs) || SDPattern.IsAllOnesConstant(rhs)))
		{
			let y = SDPattern.IsAllOnesConstant(rhs) ? lhs : rhs;
			let cmpVTs = dag.GetVTList(cmpVT, MVT.i32);
			// 'X - 1' sets the carry flag if X == 0.
			// '0 - X' sets the carry flag if X != 0.
			// Convert the carry flag to a -1/0 mask with sbb:
			// select (X != 0), -1, Y --> 0 - X; or (sbb), Y
			// select (X == 0), Y, -1 --> 0 - X; or (sbb), Y
			// select (X != 0), Y, -1 --> X - 1; or (sbb), Y
			// select (X == 0), -1, Y --> X - 1; or (sbb), Y
			SDValue sub = default;
			if (SDPattern.IsAllOnesConstant(lhs) == (x86cc == X86.COND_NE))
			{
				let zero = dag.GetConstant(0, loc, cmpVT);
				sub = dag.GetNode(X86ISD.SUB, loc, cmpVTs, zero, cmpVal);
			}
			else
			{
				let one = dag.GetConstant(1, loc, cmpVT);
				sub = dag.GetNode(X86ISD.SUB, loc, cmpVTs, cmpVal, one);
			}
			let sbb = dag.GetNode(X86ISD.SETCC_CARRY, loc, type, dag.GetTargetConstant((uint64)X86.COND_B, loc, MVT.i8), sub.GetValue(1));
			return dag.GetNode(ISD.OR, loc, type, sbb, y);
		}
		return default;
	}

	SDValue LowerSELECT(SDValue op, SelectionDAG dag)
	{
		var addTest = true;
		var cond = op[0];
		var op1 = op[1];
		var op2 = op[2];
		SDLoc loc = op;
		let type = op1.SimpleType;
		SDValue cc = default;
		if (IsSoftF16(type, mSubtarget))
		{
			let nvt = type.ChangeTypeToInteger();
			return dag.GetBitcast(type, dag.GetNode(ISD.SELECT, loc, nvt, cond, dag.GetBitcast(nvt, op1), dag.GetBitcast(nvt, op2)));
		}
		// Lower FP selects into a CMP/AND/ANDN/OR sequence when the necessary SSE ops
		// are available or VBLENDV if AVX is available.
		// Otherwise FP cmovs get lowered into a less efficient branch sequence later.
		if ((cond.Opcode == ISD.SETCC) && IsScalarFPTypeInSSEReg(type) && (type == cond[0].SimpleType) && cond.mNode.HasOneUse)
		{
			var condOp0 = cond[0];
			var condOp1 = cond[1];
			bool isAlwaysSignaling = false;
			let ssecc = TranslateX86FSETCC(((CondCodeSDNode)cond[2].mNode).mCondition, ref condOp0, ref condOp1, ref isAlwaysSignaling);
			if (mSubtarget.HasAVX512)
			{
				let cmp = dag.GetNode(X86ISD.FSETCCM, loc, MVT.v1i1, condOp0, condOp1, dag.GetTargetConstant((uint64)ssecc, loc, MVT.i8));
				return dag.GetNode(X86ISD.SELECTS, loc, type, cmp, op1, op2);
			}
			if ((ssecc < 8) || mSubtarget.HasAVX)
			{
				let cmp = dag.GetNode(X86ISD.FSETCC, loc, type, condOp0, condOp1, dag.GetTargetConstant((uint64)ssecc, loc, MVT.i8));
				// If we have SSE41/AVX, we can use a variable vector select (VBLENDV)
				// instead of 3 logic instructions for size savings and potentially speed.
				// Unfortunately, there is no scalar form of VBLENDV.
				// If either operand is a +0.0 constant, don't try this. We can expect to
				// optimize away at least one of the logic instructions later in that
				// case, so that sequence would be faster than a variable blend.
				if (mSubtarget.HasSSE41 && !SDPattern.IsNullFPConstant(op1) && !SDPattern.IsNullFPConstant(op2))
				{
					// Convert to vectors, do a VSELECT, and convert back to scalar.
					// All of the conversions should be optimized away.
					let vecVT = (type == MVT.f32) ? MVT.v4f32 : MVT.v2f64;
					let vOp1 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, vecVT, op1);
					let vOp2 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, vecVT, op2);
					var vCmp = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, vecVT, cmp);
					let vCmpVT = (type == MVT.f32) ? MVT.v4i32 : MVT.v2i64;
					vCmp = dag.GetBitcast(vCmpVT, vCmp);
					let vSel = dag.GetSelect(loc, vecVT, vCmp, vOp1, vOp2);
					return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, vSel, dag.GetVectorIdxConstant(0, loc));
				}
				let andN = dag.GetNode(X86ISD.FANDN, loc, type, cmp, op2);
				let and = dag.GetNode(X86ISD.FAND, loc, type, cmp, op1);
				return dag.GetNode(X86ISD.FOR, loc, type, andN, and);
			}
		}
		// AVX512 fallback is to lower selects of scalar floats to masked moves.
		if (IsScalarFPTypeInSSEReg(type) && mSubtarget.HasAVX512)
		{
			let cmp = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v1i1, cond);
			return dag.GetNode(X86ISD.SELECTS, loc, type, cmp, op1, op2);
		}
		if ((cond.Opcode == ISD.SETCC) && !IsSoftF16(cond[0].SimpleType, mSubtarget))
		{
			let newCond = LowerSETCC(cond, dag);
			if (newCond.IsValid)
			{
				cond = newCond;
				// If the condition was updated, it's possible that the operands of the
				// select were also updated (for example, EmitTest has a RAUW). Refresh
				// the local references to the select operands in case they got stale.
				op1 = op[1];
				op2 = op[2];
			}
		}
		// (select (x == 0), -1, y) -> (sign_bit (x - 1)) | y
		// (select (x == 0), y, -1) -> ~(sign_bit (x - 1)) | y
		// (select (x != 0), y, -1) -> (sign_bit (x - 1)) | y
		// (select (x != 0), -1, y) -> ~(sign_bit (x - 1)) | y
		// (select (and (x , 0x1) == 0), y, (z ^ y) ) -> (-(and (x , 0x1)) & z ) ^ y
		// (select (and (x , 0x1) == 0), y, (z | y) ) -> (-(and (x , 0x1)) & z ) | y
		// (select (x > 0), x, 0) -> (~(x >> (size_in_bits(x)-1))) & x
		// (select (x < 0), x, 0) -> ((x >> (size_in_bits(x)-1))) & x
		if ((cond.Opcode == X86ISD.SETCC) && (cond[1].Opcode == X86ISD.CMP) && SDPattern.IsNullConstant(cond[1][1]))
		{
			let cmp = cond[1];
			let cmpOp0 = cmp[0];
			int condCode = (int)cond.GetConstantOperand(0);
			// Special handling for __builtin_ffs(X) - 1 pattern which looks like
			// (select (seteq X, 0), -1, (cttz_zero_undef X)). Disable the special
			// handle to keep the CMP with 0. This should be removed by
			// optimizeCompareInst by using the flags from the BSR/TZCNT used for the
			// cttz_zero_undef.
			bool MatchFFSMinus1(SDValue op1, SDValue op2) => (op1.Opcode == ISD.CTTZ_ZERO_UNDEF) && op1.HasOneUse && (op1[0] == cmpOp0) &&
				SDPattern.IsAllOnesConstant(op2);
			if (mSubtarget.CanUseCMOV && ((type == MVT.i32) || (type == MVT.i64)) && (((condCode == X86.COND_NE) &&
				MatchFFSMinus1(op1, op2)) || ((condCode == X86.COND_E) && MatchFFSMinus1(op2, op1))))
			{
				// Keep Cmp.
			}
			else
			{
				let r = LowerSELECTWithCmpZero(cmpOp0, op1, op2, condCode, loc, dag, mSubtarget);
				if (r.IsValid)
					return r;
				else if (type.IsScalarInteger && SDPattern.IsNullConstant(op2) && cmp.mNode.HasOneUse && (cmpOp0 == op1) &&
					((condCode == X86.COND_S) || ((condCode == X86.COND_G) && HasAndNot(op1))))
				{
					// smax(x, 0)
					// (select (x < 0), x, 0) -> ((x >> (size_in_bits(x)-1))) & x
					// If the comparison is testing for a positive value, we have to invert
					// the sign bit mask, so only do that transform if the target has a
					// bitwise 'and not' instruction (the invert is free).
					// (select (x > 0), x, 0) -> (~(x >> (size_in_bits(x)-1))) & x
					int shCt = type.Bits - 1;
					let shiftAmt = dag.GetConstant((uint64)shCt, loc, type);
					var shift = dag.GetNode(ISD.SRA, loc, type, op1, shiftAmt);
					if (condCode == X86.COND_G)
						shift = dag.GetNot(loc, shift, type);
					return dag.GetNode(ISD.AND, loc, type, shift, op1);
				}
			}
		}
		// Look past (and (setcc_carry (cmp ...)), 1).
		if ((cond.Opcode == ISD.AND) && (cond[0].Opcode == X86ISD.SETCC_CARRY) && SDPattern.IsOneConstant(cond[1]))
			cond = cond[0];
		// Attempt to fold "raw cond" cases by treating them as:
		// (select (and X, 1), Op1, Op2  --> (select (icmpeq (and X, 1), 0), Op2, Op1)
		if ((cond.Opcode == ISD.AND) && SDPattern.IsOneConstant(cond[1]))
		{
			let r = LowerSELECTWithCmpZero(cond, op2, op1, X86.COND_E, loc, dag, mSubtarget);
			if (r.IsValid)
				return r;
		}
		// If condition flag is set by a X86ISD::CMP, then use it as the condition
		// setting operand in place of the X86ISD::SETCC.
		int32 condOpcode = cond.Opcode;
		if ((condOpcode == X86ISD.SETCC) || (condOpcode == X86ISD.SETCC_CARRY))
		{
			cc = cond[0];
			let cmp = cond[1];
			var illegalFPCMov = false;
			if (type.IsFloatingPoint && !type.IsVector && !IsScalarFPTypeInSSEReg(type) && mSubtarget.CanUseCMOV)
				illegalFPCMov = !HasFPCMov(((ConstantSDNode)cc.mNode).SExtValue);
			if ((IsX86LogicalCmp(cmp) && !illegalFPCMov) || (cmp.Opcode == X86ISD.BT))
			{
				// FIXME
				cond = cmp;
				addTest = false;
			}
		}
		else if ((condOpcode == ISD.USUBO) || (condOpcode == ISD.SSUBO) || (condOpcode == ISD.UADDO) || (condOpcode == ISD.SADDO) || (condOpcode == ISD.UMULO) ||
			(condOpcode == ISD.SMULO))
		{
			SDValue value = default;
			int x86Cond = 0;
			(value, cond) = GetX86XALUOOp(ref x86Cond, cond.GetValue(0), dag);
			cc = dag.GetTargetConstant((uint64)x86Cond, loc, MVT.i8);
			addTest = false;
		}
		if (addTest)
		{
			// Look past the truncate if the high bits are known zero.
			if (IsTruncWithZeroHighBitsInput(cond, dag))
				cond = cond[0];
			// We know the result of AND is compared against zero. Try to match
			// it to BT.
			if ((cond.Opcode == ISD.AND) && cond.HasOneUse)
			{
				int x86CondCode = 0;
				let bt = LowerAndToBT(cond, CondCode.SETNE, loc, dag, ref x86CondCode);
				if (bt.IsValid)
				{
					cc = dag.GetTargetConstant((uint64)x86CondCode, loc, MVT.i8);
					cond = bt;
					addTest = false;
				}
			}
		}
		if (addTest)
		{
			cc = dag.GetTargetConstant((uint64)X86.COND_NE, loc, MVT.i8);
			cond = EmitTest(cond, X86.COND_NE, loc, dag, mSubtarget);
		}
		// a <  b ? -1 :  0 -> RES = ~setcc_carry
		// a <  b ?  0 : -1 -> RES = setcc_carry
		// a >= b ? -1 :  0 -> RES = setcc_carry
		// a >= b ?  0 : -1 -> RES = ~setcc_carry
		if (cond.Opcode == X86ISD.SUB)
		{
			int condCode = (int)cc.mNode.AsZExtValue;
			if (((condCode == X86.COND_AE) || (condCode == X86.COND_B)) && (SDPattern.IsAllOnesConstant(op1) || SDPattern.IsAllOnesConstant(op2)) &&
				(SDPattern.IsNullConstant(op1) || SDPattern.IsNullConstant(op2)))
			{
				let res = dag.GetNode(X86ISD.SETCC_CARRY, loc, op.Type, dag.GetTargetConstant((uint64)X86.COND_B, loc, MVT.i8), cond);
				if (SDPattern.IsAllOnesConstant(op1) != (condCode == X86.COND_B))
					return dag.GetNot(loc, res, res.Type);
				return res;
			}
		}
		// X86 doesn't have an i8 cmov. If both operands are the result of a truncate
		// widen the cmov and push the truncate through. This avoids introducing a new
		// branch during isel and doesn't add any extensions.
		if ((op.Type == MVT.i8) && (op1.Opcode == ISD.TRUNCATE) && (op2.Opcode == ISD.TRUNCATE))
		{
			let t1 = op1[0];
			let t2 = op2[0];
			if ((t1.Type == t2.Type) && (t1.Opcode != ISD.CopyFromReg) && (t2.Opcode != ISD.CopyFromReg))
			{
				let cmov = dag.GetNode(X86ISD.CMOV, loc, t1.Type, t2, t1, cc, cond);
				return dag.GetNode(ISD.TRUNCATE, loc, op.Type, cmov);
			}
		}
		// Or finally, promote i8 cmovs if we have CMOV,
		//                 or i16 cmovs if it won't prevent folding a load.
		// FIXME: we should not limit promotion of i8 case to only when the CMOV is
		//        legal, but EmitLoweredSelect() can not deal with these extensions
		//        being inserted between two CMOV's. (in i16 case too TBN)
		//        https://bugs.llvm.org/show_bug.cgi?id=40974
		if (((op.Type == MVT.i8) && mSubtarget.CanUseCMOV) || ((op.Type == MVT.i16) && !X86ISelHelpers.MayFoldLoad(op1, mSubtarget) &&
			!X86ISelHelpers.MayFoldLoad(op2, mSubtarget)))
		{
			op1 = dag.GetNode(ISD.ANY_EXTEND, loc, MVT.i32, op1);
			op2 = dag.GetNode(ISD.ANY_EXTEND, loc, MVT.i32, op2);
			SDValue[?] ops = .(op2, op1, cc, cond);
			let cmov = dag.GetNode(X86ISD.CMOV, loc, MVT.i32, ops);
			return dag.GetNode(ISD.TRUNCATE, loc, op.Type, cmov);
		}
		// X86ISD::CMOV means set the result (which is operand 1) to the RHS if
		// condition is true.
		SDValue[?] ops = .(op2, op1, cc, cond);
		return dag.GetNode(X86ISD.CMOV, loc, op.Type, ops, op.mNode.mFlags);
	}

	SDValue LowerBRCOND(SDValue op, SelectionDAG dag)
	{
		var chain = op[0];
		var cond = op[1];
		var dest = op[2];
		SDLoc loc = op;
		// Bail out when we don't have native compare instructions.
		if ((cond.Opcode == ISD.SETCC) && (cond[0].Type != MVT.f128) && !IsSoftF16(cond[0].Type, mSubtarget))
		{
			var lhs = cond[0];
			var rhs = cond[1];
			let cc = ((CondCodeSDNode)cond[2].mNode).mCondition;
			// Special case for
			// setcc([su]{add,sub,mul}o == 0)
			// setcc([su]{add,sub,mul}o != 1)
			if (IsOverflowIntrOpRes(lhs) && ((cc == CondCode.SETEQ) || (cc == CondCode.SETNE)) && (SDPattern.IsNullConstant(rhs) || SDPattern.IsOneConstant(rhs)))
			{
				SDValue value = default;
				SDValue overflow = default;
				int x86Cond = 0;
				(value, overflow) = GetX86XALUOOp(ref x86Cond, lhs.GetValue(0), dag);
				if ((cc == CondCode.SETEQ) == SDPattern.IsNullConstant(rhs))
					x86Cond = X86InstrInfo.GetOppositeCondition(x86Cond);
				let ccVal = dag.GetTargetConstant((uint64)x86Cond, loc, MVT.i8);
				return dag.GetNode(X86ISD.BRCOND, loc, MVT.Other, chain, dest, ccVal, overflow, op.mNode.mFlags);
			}
			if (lhs.SimpleType.IsInteger)
			{
				SDValue ccVal = default;
				let eflags = EmitFlagsForSetcc(lhs, rhs, cc, cond, dag, ref ccVal);
				return dag.GetNode(X86ISD.BRCOND, loc, MVT.Other, chain, dest, ccVal, eflags, op.mNode.mFlags);
			}
			if (cc == CondCode.SETOEQ)
			{
				// For FCMP_OEQ, we can emit
				// two branches instead of an explicit AND instruction with a
				// separate test. However, we only do this if this block doesn't
				// have a fall-through edge, because this requires an explicit
				// jmp when the condition is false.
				if (op.mNode.HasOneUse)
				{
					let user = op.mNode.FirstUser;
					// Look for an unconditional branch following this conditional branch.
					// We need this because we need to reverse the successors in order
					// to implement FCMP_OEQ.
					if (user.mOpcode == ISD.BR)
					{
						let falseBB = user[1];
						let newBR = dag.UpdateNodeOperands(user, user[0], dest);
						dest = falseBB;
						let cmp = dag.GetNode(X86ISD.FCMP, cond, MVT.i32, lhs, rhs);
						var ccVal = dag.GetTargetConstant((uint64)X86.COND_NE, loc, MVT.i8);
						chain = dag.GetNode(X86ISD.BRCOND, loc, MVT.Other, chain, dest, ccVal, cmp, op.mNode.mFlags);
						ccVal = dag.GetTargetConstant((uint64)X86.COND_P, loc, MVT.i8);
						return dag.GetNode(X86ISD.BRCOND, loc, MVT.Other, chain, dest, ccVal, cmp, op.mNode.mFlags);
					}
				}
			}
			else if (cc == CondCode.SETUNE)
			{
				// For FCMP_UNE, we can emit
				// two branches instead of an explicit OR instruction with a
				// separate test.
				let cmp = dag.GetNode(X86ISD.FCMP, cond, MVT.i32, lhs, rhs);
				var ccVal = dag.GetTargetConstant((uint64)X86.COND_NE, loc, MVT.i8);
				chain = dag.GetNode(X86ISD.BRCOND, loc, MVT.Other, chain, dest, ccVal, cmp, op.mNode.mFlags);
				ccVal = dag.GetTargetConstant((uint64)X86.COND_P, loc, MVT.i8);
				return dag.GetNode(X86ISD.BRCOND, loc, MVT.Other, chain, dest, ccVal, cmp, op.mNode.mFlags);
			}
			else
			{
				let x86Cond = TranslateX86CC(cc, loc, true, ref lhs, ref rhs, dag);
				let cmp = dag.GetNode(X86ISD.FCMP, cond, MVT.i32, lhs, rhs);
				let ccVal = dag.GetTargetConstant((uint64)x86Cond, loc, MVT.i8);
				return dag.GetNode(X86ISD.BRCOND, loc, MVT.Other, chain, dest, ccVal, cmp, op.mNode.mFlags);
			}
		}
		if (IsOverflowIntrOpRes(cond))
		{
			SDValue value = default;
			SDValue overflow = default;
			int x86Cond = 0;
			(value, overflow) = GetX86XALUOOp(ref x86Cond, cond.GetValue(0), dag);
			let ccVal = dag.GetTargetConstant((uint64)x86Cond, loc, MVT.i8);
			return dag.GetNode(X86ISD.BRCOND, loc, MVT.Other, chain, dest, ccVal, overflow, op.mNode.mFlags);
		}
		// Look past the truncate if the high bits are known zero.
		if (IsTruncWithZeroHighBitsInput(cond, dag))
			cond = cond[0];
		let condVT = cond.Type;
		// Add an AND with 1 if we don't already have one.
		if (!((cond.Opcode == ISD.AND) && SDPattern.IsOneConstant(cond[1])))
			cond = dag.GetNode(ISD.AND, loc, condVT, cond, dag.GetConstant(1, loc, condVT));
		let lhs = cond;
		let rhs = dag.GetConstant(0, loc, condVT);
		SDValue ccVal = default;
		let eflags = EmitFlagsForSetcc(lhs, rhs, CondCode.SETNE, loc, dag, ref ccVal);
		return dag.GetNode(X86ISD.BRCOND, loc, MVT.Other, chain, dest, ccVal, eflags, op.mNode.mFlags);
	}
}
