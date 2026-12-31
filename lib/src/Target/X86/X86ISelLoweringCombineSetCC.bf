// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (combines of comparisons and conversions)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	static bool NeedCarryOrOverflowFlag(SDValue flags)
	{
		for (let user in flags.mNode.Users)
		{
			int cc = 0;
			switch (user.mOpcode)
			{
			case X86ISD.SETCC, X86ISD.SETCC_CARRY:
				cc = (int)user.GetConstantOperand(0);
			case X86ISD.BRCOND, X86ISD.CMOV:
				cc = (int)user.GetConstantOperand(2);
			default:
				return true;
			}
			switch (cc)
			{
			case X86.COND_A, X86.COND_AE, X86.COND_B, X86.COND_BE, X86.COND_O, X86.COND_NO, X86.COND_G, X86.COND_GE, X86.COND_L, X86.COND_LE:
				return true;
			// clang-format off
			default:
				break;
			// clang-format on
			}
		}
		return false;
	}

	static bool OnlyZeroFlagUsed(SDValue flags)
	{
		for (let user in flags.mNode.Users)
		{
			int ccOpNo = 0;
			switch (user.mOpcode)
			{
			case X86ISD.SETCC, X86ISD.SETCC_CARRY:
				ccOpNo = 0;
			case X86ISD.BRCOND, X86ISD.CMOV:
				ccOpNo = 2;
			default:
				return false;
			}
			let cc = (int)user.GetConstantOperand(ccOpNo);
			if ((cc != X86.COND_E) && (cc != X86.COND_NE))
				return false;
		}
		return true;
	}

	static SDValue CombineCMP(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		// Only handle test patterns.
		if (!SDPattern.IsNullConstant(n[1]))
			return default;
		// If we have a CMP of a truncated binop, see if we can make a smaller binop
		// and use its flags directly.
		// TODO: Maybe we should try promoting compares that only use the zero flag
		// first if we can prove the upper bits with computeKnownBits?
		SDLoc loc = n;
		var op = n[0];
		let type = op.Type;
		let tli = dag.mTLI;
		let cmp = CombineX86SubCmpForFlags(n, SDValue(n, 0), dag, dci, subtarget);
		if (cmp.IsValid)
			return cmp;
		// If we have a constant logical shift that's only used in a comparison
		// against zero turn it into an equivalent AND. This allows turning it into
		// a TEST instruction later.
		if (((op.Opcode == ISD.SRL) || (op.Opcode == ISD.SHL)) && op.HasOneUse && (op[1].mNode is ConstantSDNode) && OnlyZeroFlagUsed(SDValue(n, 0)))
		{
			int bitWidth = type.Bits;
			let shAmt = op.GetConstantOperandAPInt(1);
			if (shAmt.ULt((uint64)bitWidth))
			{
				// Avoid undefined shifts.
				int maskBits = (int)((uint64)bitWidth - shAmt.ZExtValue);
				let mask = (op.Opcode == ISD.SRL) ? APInt.HighBitsSet(bitWidth, maskBits) : APInt.LowBitsSet(bitWidth, maskBits);
				if (mask.IsSignedIntN(32))
				{
					op = dag.GetNode(ISD.AND, loc, type, op[0], dag.GetConstant(mask, loc, type));
					return dag.GetNode(X86ISD.CMP, loc, MVT.i32, op, dag.GetConstant(0, loc, type));
				}
			}
		}
		// If we're extracting from a avx512 bool vector and comparing against zero,
		// then try to just bitcast the vector to an integer to use TEST/BT directly.
		// (and (extract_elt (kshiftr vXi1, C), 0), 1) -> (and (bc vXi1), 1<<C)
		if ((op.Opcode == ISD.AND) && SDPattern.IsOneConstant(op[1]) && op.HasOneUse && OnlyZeroFlagUsed(SDValue(n, 0)))
		{
			let src = op[0];
			if ((src.Opcode == ISD.EXTRACT_VECTOR_ELT) && SDPattern.IsNullConstant(src[1]) && (src[0].Type.Scalar == MVT.i1))
			{
				var boolVec = src[0];
				int shAmt = 0;
				if (boolVec.Opcode == X86ISD.KSHIFTR)
				{
					shAmt = (int)boolVec.GetConstantOperand(1);
					boolVec = boolVec[0];
				}
				boolVec = WidenMaskVector(boolVec, false, subtarget, dag, loc);
				let vecVT = boolVec.Type;
				let bitWidth = vecVT.Count;
				let bcvt = EVT.Integer(bitWidth);
				if (tli.IsTypeLegal(vecVT) && tli.IsTypeLegal(bcvt))
				{
					let mask = APInt.OneBit(bitWidth, shAmt);
					op = dag.GetBitcast(bcvt, boolVec);
					op = dag.GetNode(ISD.AND, loc, bcvt, op, dag.GetConstant(mask, loc, bcvt));
					return dag.GetNode(X86ISD.CMP, loc, MVT.i32, op, dag.GetConstant(0, loc, bcvt));
				}
			}
		}
		// Peek through any zero-extend if we're only testing for a zero result.
		if ((op.Opcode == ISD.ZERO_EXTEND) && OnlyZeroFlagUsed(SDValue(n, 0)))
		{
			let src = op[0];
			let srcVT = src.Type;
			if ((srcVT.ScalarBits >= 8) && tli.IsTypeLegal(srcVT))
				return dag.GetNode(X86ISD.CMP, loc, MVT.i32, src, dag.GetConstant(0, loc, srcVT));
		}
		// Look for a truncate.
		if (op.Opcode != ISD.TRUNCATE)
			return default;
		let trunc = op;
		op = op[0];
		// See if we can compare with zero against the truncation source,
		// which should help using the Z flag from many ops. Only do this for
		// i32 truncated op to prevent partial-reg compares of promoted ops.
		let opVT = op.Type;
		let upperBits = APInt.BitsSetFrom(opVT.Bits, type.Bits);
		if ((opVT == MVT.i32) && dag.MaskedValueIsZero(op, upperBits) && OnlyZeroFlagUsed(SDValue(n, 0)))
			return dag.GetNode(X86ISD.CMP, loc, MVT.i32, op, dag.GetConstant(0, loc, opVT));
		// After this the truncate and arithmetic op must have a single use.
		if (!trunc.HasOneUse || !op.HasOneUse)
			return default;
		int32 newOpc = 0;
		switch (op.Opcode)
		{
		case ISD.AND:
			if (op[1].mNode is ConstantSDNode)
				return default;
			newOpc = X86ISD.AND;
		case ISD.OR:
			newOpc = X86ISD.OR;
		case ISD.XOR:
			newOpc = X86ISD.XOR;
		case ISD.ADD:
			if (NeedCarryOrOverflowFlag(SDValue(n, 0)))
				return default;
			newOpc = X86ISD.ADD;
		case ISD.SUB:
			if (NeedCarryOrOverflowFlag(SDValue(n, 0)))
				return default;
			newOpc = X86ISD.SUB;
		default:
			return default;
		}
		// We found an op we can narrow. Truncate its inputs.
		let op0 = dag.GetNode(ISD.TRUNCATE, loc, type, op[0]);
		let op1 = dag.GetNode(ISD.TRUNCATE, loc, type, op[1]);
		// Use a X86 specific opcode to avoid DAG combine messing with it.
		let vts = dag.GetVTList(type, MVT.i32);
		op = dag.GetNode(newOpc, loc, vts, op0, op1);
		// For AND, keep a CMP so that we can match the test pattern.
		if (newOpc == X86ISD.AND)
			return dag.GetNode(X86ISD.CMP, loc, MVT.i32, op, dag.GetConstant(0, loc, type));
		// Return the flags.
		return op.GetValue(1);
	}

	static SDValue CombineX86AddSub(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget st)
	{
		SDLoc loc = n;
		var lhs = n[0];
		var rhs = n[1];
		let type = lhs.SimpleType;
		let isSub = X86ISD.SUB == n.mOpcode;
		int32 genericOpc = isSub ? ISD.SUB : ISD.ADD;
		if (isSub && SDPattern.IsOneConstant(rhs) && !n.HasAnyUseOfValue(0))
		{
			let cmp = CombineX86SubCmpForFlags(n, SDValue(n, 1), dag, dci, st);
			if (cmp.IsValid)
				return cmp;
		}
		// If we don't use the flag result, simplify back to a generic ADD/SUB.
		if (!n.HasAnyUseOfValue(1))
		{
			let res = dag.GetNode(genericOpc, loc, type, lhs, rhs);
			return dag.GetMergeValues(SDValue[?](res, dag.GetConstant(0, loc, MVT.i32)), loc);
		}
		// Fold any similar generic ADD/SUB opcodes to reuse this node.
		void MatchGeneric(int32 opc, SDValue n0, SDValue n1, bool negate)
		{
			SDValue[?] ops = .(n0, n1);
			let vts = dag.GetVTList(n.GetType(0));
			let genericAddSub = dag.GetNodeIfExists(opc, vts, ops);
			if (genericAddSub != null)
			{
				var op = SDValue(n, 0);
				if (negate)
				{
					// Bail if this is only used by a user of the x86 add/sub.
					if (genericAddSub.HasOneUse && genericAddSub.FirstUser.IsOnlyUserOf(n))
						return;
					op = dag.GetNegative(op, loc, type);
				}
				dci.CombineTo(genericAddSub, op);
			}
		}
		MatchGeneric(genericOpc, lhs, rhs, false);
		MatchGeneric(genericOpc, rhs, lhs, X86ISD.SUB == n.mOpcode);
		if (let constValue = rhs.mNode as ConstantSDNode)
		{
			let negC = dag.GetConstant(-constValue.APIntValue, loc, type);
			if (X86ISD.SUB == n.mOpcode)
			{
				// Fold generic add(LHS, -C) to X86ISD::SUB(LHS, C).
				MatchGeneric(ISD.ADD, lhs, negC, false);
			}
			else
			{
				// Negate X86ISD::ADD(LHS, C) and replace generic sub(-C, LHS).
				MatchGeneric(ISD.SUB, negC, lhs, true);
			}
		}
		else if (let constValue = lhs.mNode as ConstantSDNode)
		{
			if (X86ISD.SUB == n.mOpcode)
			{
				let negC = dag.GetConstant(-constValue.APIntValue, loc, type);
				// Negate X86ISD::SUB(C, RHS) and replace generic add(RHS, -C).
				MatchGeneric(ISD.ADD, rhs, negC, true);
			}
		}
		// TODO: Can we drop the ZeroSecondOpOnly limit? This is to guarantee that the
		// EFLAGS result doesn't change.
		return CombineAddOrSubToADCOrSBB(isSub, loc, type, lhs, rhs, dag, true);
	}

	static SDValue CombineSBB(SDNode n, SelectionDAG dag)
	{
		let lhs = n[0];
		let rhs = n[1];
		let borrowIn = n[2];
		let flags = CombineCarryThroughADD(borrowIn, dag);
		if (flags.IsValid)
		{
			let type = n.GetSimpleType(0);
			let vts = dag.GetVTList(type, MVT.i32);
			return dag.GetNode(X86ISD.SBB, n, vts, lhs, rhs, flags);
		}
		// Fold SBB(SUB(X,Y),0,Carry) -> SBB(X,Y,Carry)
		// iff the flag result is dead.
		if ((lhs.Opcode == ISD.SUB) && SDPattern.IsNullConstant(rhs) && !n.HasAnyUseOfValue(1))
			return dag.GetNode(X86ISD.SBB, n, n.mTypes, lhs[0], lhs[1], borrowIn);
		return default;
	}

	/// Optimize RES, EFLAGS = X86ISD::ADC LHS, RHS, EFLAGS
	static SDValue CombineADC(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		var lhs = n[0];
		var rhs = n[1];
		let carryIn = n[2];
		let lhsc = lhs.mNode as ConstantSDNode;
		let rhsc = rhs.mNode as ConstantSDNode;
		// Canonicalize constant to RHS.
		if ((lhsc != null) && (rhsc == null))
			return dag.GetNode(X86ISD.ADC, n, n.mTypes, rhs, lhs, carryIn);
		// If the LHS and RHS of the ADC node are zero, then it can't overflow and
		// the result is either zero or one (depending on the input carry bit).
		// Strength reduce this down to a "set on carry" aka SETCC_CARRY&1.
		if ((lhsc != null) && (rhsc != null) && lhsc.IsZero && rhsc.IsZero && SDValue(n, 1).UseEmpty)
		{
			SDLoc loc = n;
			let type = n.GetType(0);
			let carryOut = dag.GetConstant(0, loc, n.GetType(1));
			let res1 = dag.GetNode(ISD.AND, loc, type, dag.GetNode(X86ISD.SETCC_CARRY, loc, type, dag.GetTargetConstant((uint64)X86.COND_B, loc, MVT.i8), carryIn),
				dag.GetConstant(1, loc, type));
			return dci.CombineTo(n, res1, carryOut);
		}
		// Fold ADC(C1,C2,Carry) -> ADC(0,C1+C2,Carry)
		// iff the flag result is dead.
		// TODO: Allow flag result if C1+C2 doesn't signed/unsigned overflow.
		if ((lhsc != null) && (rhsc != null) && !lhsc.IsZero && !n.HasAnyUseOfValue(1))
		{
			SDLoc loc = n;
			let sum = lhsc.APIntValue + rhsc.APIntValue;
			return dag.GetNode(X86ISD.ADC, loc, n.mTypes, dag.GetConstant(0, loc, lhs.Type), dag.GetConstant(sum, loc, lhs.Type), carryIn);
		}
		let flags = CombineCarryThroughADD(carryIn, dag);
		if (flags.IsValid)
		{
			let type = n.GetSimpleType(0);
			let vts = dag.GetVTList(type, MVT.i32);
			return dag.GetNode(X86ISD.ADC, n, vts, lhs, rhs, flags);
		}
		// Fold ADC(ADD(X,Y),0,Carry) -> ADC(X,Y,Carry)
		// iff the flag result is dead.
		if ((lhs.Opcode == ISD.ADD) && (rhsc != null) && rhsc.IsZero && !n.HasAnyUseOfValue(1))
			return dag.GetNode(X86ISD.ADC, n, n.mTypes, lhs[0], lhs[1], carryIn);
		return default;
	}

	static SDValue MatchPMADDWD(SelectionDAG dag, SDNode n, SDLoc loc, EVT type, X86Subtarget subtarget)
	{
		// Example of pattern we try to detect:
		// t := (v8i32 mul (sext (v8i16 x0), (sext (v8i16 x1))))
		//(add (build_vector (extract_elt t, 0),
		//                   (extract_elt t, 2),
		//                   (extract_elt t, 4),
		//                   (extract_elt t, 6)),
		//     (build_vector (extract_elt t, 1),
		//                   (extract_elt t, 3),
		//                   (extract_elt t, 5),
		//                   (extract_elt t, 7)))
		if (!subtarget.HasSSE2)
			return default;
		if (!type.IsVector || (type.Scalar != MVT.i32) || (type.Count < 4) || !MathExtras.IsPowerOf2((uint32)type.Count))
			return default;
		SDValue op0 = default;
		SDValue op1 = default;
		SDValue accum = default;
		if (!SDMatch(n, m_Add(m_AllOf(m_Opc(ISD.BUILD_VECTOR), m_Value(ref op0)), m_AllOf(m_Opc(ISD.BUILD_VECTOR), m_Value(ref op1)))) &&
			!SDMatch(n, m_Add(m_AllOf(m_Opc(ISD.BUILD_VECTOR), m_Value(ref op0)), m_Add(m_Value(ref accum), m_AllOf(m_Opc(ISD.BUILD_VECTOR), m_Value(ref op1))))))
			return default;
		// Check if one of Op0,Op1 is of the form:
		// (build_vector (extract_elt Mul, 0),
		//               (extract_elt Mul, 2),
		//               (extract_elt Mul, 4),
		//                   ...
		// the other is of the form:
		// (build_vector (extract_elt Mul, 1),
		//               (extract_elt Mul, 3),
		//               (extract_elt Mul, 5),
		//                   ...
		// and identify Mul. Mul must be either ISD::MUL, or can be ISD::SIGN_EXTEND
		// in which case we add a trivial multiplication by 1.
		SDValue mul = default;
		let e = type.Count;
		for (int i = 0; i != e; i += 2)
		{
			let op0L = op0.mNode[i];
			let op1L = op1.mNode[i];
			let op0H = op0.mNode[i + 1];
			let op1H = op1.mNode[i + 1];
			// TODO: Be more tolerant to undefs.
			APInt idx0L = default;
			APInt idx0H = default;
			APInt idx1L = default;
			APInt idx1H = default;
			SDValue vec0L = default;
			SDValue vec0H = default;
			SDValue vec1L = default;
			SDValue vec1H = default;
			if (!SDMatch(op0L, m_ExtractElt(m_Value(ref vec0L), m_ConstInt(ref idx0L))) ||
				!SDMatch(op0H, m_ExtractElt(m_Value(ref vec0H), m_ConstInt(ref idx0H))) || !SDMatch(op1L, m_ExtractElt(m_Value(ref vec1L), m_ConstInt(ref idx1L))) ||
				!SDMatch(op1H, m_ExtractElt(m_Value(ref vec1H), m_ConstInt(ref idx1H))))
				return default;
			// Commutativity of mul allows factors of a product to reorder.
			if (idx0L.ZExtValue > idx1L.ZExtValue)
				Swap!(ref idx0L, ref idx1L);
			if (idx0H.ZExtValue > idx1H.ZExtValue)
				Swap!(ref idx0H, ref idx1H);
			// Commutativity of add allows pairs of factors to reorder.
			if (idx0L.ZExtValue > idx0H.ZExtValue)
			{
				Swap!(ref idx0L, ref idx0H);
				Swap!(ref idx1L, ref idx1H);
			}
			if ((idx0L != (uint64)(i * 2)) || (idx1L != (uint64)((i * 2) + 1)) || (idx0H != (uint64)((i * 2) + 2)) || (idx1H != (uint64)((i * 2) + 3)))
				return default;
			if (!mul.IsValid)
			{
				// First time an extract_elt's source vector is visited. Must be a MUL
				// with 2X number of vector elements than the BUILD_VECTOR.
				// Both extracts must be from same MUL.
				mul = vec0L;
				if (((mul.Opcode != ISD.MUL) && (mul.Opcode != ISD.SIGN_EXTEND)) || (mul.Type.Count != (2 * e)))
					return default;
			}
			// Check that the extract is from the same MUL previously seen.
			if ((mul != vec0L) || (mul != vec1L) || (mul != vec0H) || (mul != vec1H))
				return default;
		}
		let truncVT = EVT.Vector(MVT.i16, type.Count * 2);
		SDValue n0 = default;
		SDValue n1 = default;
		if (mul.Opcode == ISD.MUL)
		{
			// Check if the Mul source can be safely shrunk.
						if (!CanReduceVMulWidth(mul.mNode, dag, let mode) || (mode == ShrinkMode.MULU16))
				return default;
			n0 = dag.GetNode(ISD.TRUNCATE, loc, truncVT, mul[0]);
			n1 = dag.GetNode(ISD.TRUNCATE, loc, truncVT, mul[1]);
		}
		else
		{
			// Add a trivial multiplication with 1 so that we can make use of VPMADDWD.
			n0 = mul[0];
			if (n0.Type != truncVT)
				return default;
			n1 = dag.GetConstant(1, loc, truncVT);
		}
		SDValue PMADDBuilder(SelectionDAG dag, SDLoc loc, Span<SDValue> ops)
		{
			let inVT = ops[0].Type;
			let resVT = EVT.Vector(MVT.i32, inVT.Count / 2);
			return dag.GetNode(X86ISD.VPMADDWD, loc, resVT, ops[0], ops[1]);
		}
		var r = SplitOpsAndApply(dag, subtarget, loc, type, SDValue[?](n0, n1), scope => PMADDBuilder);
		if (accum.IsValid)
			r = dag.GetNode(ISD.ADD, loc, type, r, accum);
		return r;
	}

	/// Attempt to turn this pattern into PMADDWD.
	/// (add (mul (sext (build_vector)), (sext (build_vector))),
	///      (mul (sext (build_vector)), (sext (build_vector)))
	static SDValue MatchPMADDWD2(SelectionDAG dag, SDNode n, SDLoc loc, EVT type, X86Subtarget subtarget)
	{
		if (!subtarget.HasSSE2)
			return default;
		if (!type.IsVector || (type.Scalar != MVT.i32) || (type.Count < 4) || !MathExtras.IsPowerOf2((uint32)type.Count))
			return default;
		// All inputs need to be sign extends.
		// TODO: Support ZERO_EXTEND from known positive?
		SDValue n00 = default;
		SDValue n01 = default;
		SDValue n10 = default;
		SDValue n11 = default;
		if (!SDMatch(n, m_Add(m_Mul(m_SExt(m_Value(ref n00)), m_SExt(m_Value(ref n01))), m_Mul(m_SExt(m_Value(ref n10)), m_SExt(m_Value(ref n11))))))
			return default;
		// Must be extending from vXi16.
		let inVT = n00.Type;
		if ((inVT.Scalar != MVT.i16) || (n01.Type != inVT) || (n10.Type != inVT) || (n11.Type != inVT))
			return default;
		// All inputs should be build_vectors.
		if ((n00.Opcode != ISD.BUILD_VECTOR) || (n01.Opcode != ISD.BUILD_VECTOR) || (n10.Opcode != ISD.BUILD_VECTOR) || (n11.Opcode != ISD.BUILD_VECTOR))
			return default;
		// For each element, we need to ensure we have an odd element from one vector
		// multiplied by the odd element of another vector and the even element from
		// one of the same vectors being multiplied by the even element from the
		// other vector. So we need to make sure for each element i, this operator
		// is being performed:
		//  A[2 * i] * B[2 * i] + A[2 * i + 1] * B[2 * i + 1]
		SDValue in0 = default;
		SDValue in1 = default;
		for (int i = 0; i != n00.NumOperands; ++i)
		{
			let n00Elt = n00[i];
			let n01Elt = n01[i];
			let n10Elt = n10[i];
			let n11Elt = n11[i];
			// TODO: Be more tolerant to undefs.
			SDValue n00In = default;
			SDValue n01In = default;
			SDValue n10In = default;
			SDValue n11In = default;
			APInt idxN00 = default;
			APInt idxN01 = default;
			APInt idxN10 = default;
			APInt idxN11 = default;
			if (!SDMatch(n00Elt, m_ExtractElt(m_Value(ref n00In), m_ConstInt(ref idxN00))) ||
				!SDMatch(n01Elt, m_ExtractElt(m_Value(ref n01In), m_ConstInt(ref idxN01))) ||
				!SDMatch(n10Elt, m_ExtractElt(m_Value(ref n10In), m_ConstInt(ref idxN10))) ||
				!SDMatch(n11Elt, m_ExtractElt(m_Value(ref n11In), m_ConstInt(ref idxN11))))
				return default;
			// Add is commutative so indices can be reordered.
			if (idxN00.ZExtValue > idxN10.ZExtValue)
			{
				Swap!(ref idxN00, ref idxN10);
				Swap!(ref idxN01, ref idxN11);
			}
			// N0 indices be the even element. N1 indices must be the next odd element.
			if ((idxN00 != (uint64)(i * 2)) || (idxN10 != (uint64)((i * 2) + 1)) || (idxN01 != (uint64)(i * 2)) || (idxN11 != (uint64)((i * 2) + 1)))
				return default;
			// First time we find an input capture it.
			if (!in0.IsValid)
			{
				in0 = n00In;
				in1 = n01In;
				// The input vectors must be at least as wide as the output.
				// If they are larger than the output, we extract subvector below.
				if ((in0.Bits < type.Bits) || (in1.Bits < type.Bits))
					return default;
			}
			// Mul is commutative so the input vectors can be in any order.
			// Canonicalize to make the compares easier.
			if (in0 != n00In)
				Swap!(ref n00In, ref n01In);
			if (in0 != n10In)
				Swap!(ref n10In, ref n11In);
			if ((in0 != n00In) || (in1 != n01In) || (in0 != n10In) || (in1 != n11In))
				return default;
		}
		SDValue PMADDBuilder(SelectionDAG dag, SDLoc loc, Span<SDValue> ops)
		{
			let opVT = ops[0].Type;
			let resVT = EVT.Vector(MVT.i32, opVT.Count / 2);
			return dag.GetNode(X86ISD.VPMADDWD, loc, resVT, ops[0], ops[1]);
		}
		// If the output is narrower than an input, extract the low part of the input
		// vector.
		let outVT16 = EVT.Vector(MVT.i16, type.Count * 2);
		if (outVT16.BitsLT(in0.Type))
			in0 = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, outVT16, in0, dag.GetVectorIdxConstant(0, loc));
		if (outVT16.BitsLT(in1.Type))
			in1 = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, outVT16, in1, dag.GetVectorIdxConstant(0, loc));
		return SplitOpsAndApply(dag, subtarget, loc, type, SDValue[?](in0, in1), scope => PMADDBuilder);
	}

	/// ADD(VPMADDWD(X,Y),VPMADDWD(Z,W)) -> VPMADDWD(SHUFFLE(X,Z), SHUFFLE(Y,W))
	/// If upper element in each pair of both VPMADDWD are zero then we can merge
	/// the operand elements and use the implicit add of VPMADDWD.
	/// TODO: Add support for VPMADDUBSW (which isn't commutable).
	static SDValue CombineAddOfPMADDWD(SelectionDAG dag, SDValue n0, SDValue n1, SDLoc loc, EVT type)
	{
		if ((n0.Opcode != n1.Opcode) || (n0.Opcode != X86ISD.VPMADDWD))
			return default;
		// TODO: Add 256/512-bit support once VPMADDWD combines with shuffles.
		if (type.Bits > 128)
			return default;
		let numElts = type.Count;
		let opVT = n0[0].SimpleType;
		let demandedBits = APInt.AllOnes(opVT.ScalarBits);
		let demandedHiElts = APInt.Splat(2 * numElts, APInt(2, 2));
		let op0HiZero = dag.MaskedValueIsZero(n0[0], demandedBits, demandedHiElts) || dag.MaskedValueIsZero(n0[1], demandedBits, demandedHiElts);
		let op1HiZero = dag.MaskedValueIsZero(n1[0], demandedBits, demandedHiElts) || dag.MaskedValueIsZero(n1[1], demandedBits, demandedHiElts);
		// TODO: Check for zero lower elements once we have actual codegen that
		// creates them.
		if (!op0HiZero || !op1HiZero)
			return default;
		// Create a shuffle mask packing the lower elements from each VPMADDWD.
		let mask = scope List<int32>();
		for (int i = 0; i != numElts; ++i)
		{
			mask.Add((int32)(2 * i));
			mask.Add((int32)(2 * (i + numElts)));
		}
		let lhs = dag.GetVectorShuffle(opVT, loc, n0[0], n1[0], mask);
		let rhs = dag.GetVectorShuffle(opVT, loc, n0[1], n1[1], mask);
		return dag.GetNode(X86ISD.VPMADDWD, loc, type, lhs, rhs);
	}

	/// CMOV of constants requires materializing constant operands in registers.
	/// Try to fold those constants into an 'add' instruction to reduce instruction
	/// count. We do this with CMOV rather the generic 'select' because there are
	/// earlier folds that may be used to turn select-of-constants into logic hacks.
	static SDValue PushAddIntoCmovOfConsts(SDNode n, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		// If an operand is zero, add-of-0 gets simplified away, so that's clearly
		// better because we eliminate 1-2 instructions. This transform is still
		// an improvement without zero operands because we trade 2 move constants and
		// 1 add for 2 adds (LEA) as long as the constants can be represented as
		// immediate asm operands (fit in 32-bits).
		bool IsSuitableCmov(SDValue v)
		{
			if ((v.Opcode != X86ISD.CMOV) || !v.HasOneUse)
				return false;
			if (!(v[0].mNode is ConstantSDNode) || !(v[1].mNode is ConstantSDNode))
				return false;
			return SDPattern.IsNullConstant(v[0]) || SDPattern.IsNullConstant(v[1]) || (v.GetConstantOperandAPInt(0).IsSignedIntN(32) &&
				v.GetConstantOperandAPInt(1).IsSignedIntN(32));
		}
		// Match an appropriate CMOV as the first operand of the add.
		var cmov = n[0];
		var otherOp = n[1];
		if (!IsSuitableCmov(cmov))
			Swap!(ref cmov, ref otherOp);
		if (!IsSuitableCmov(cmov))
			return default;
		// Don't remove a load folding opportunity for the add. That would neutralize
		// any improvements from removing constant materializations.
		if (X86ISelHelpers.MayFoldLoad(otherOp, subtarget))
			return default;
		let type = n.GetType(0);
		var falseOp = cmov[0];
		var trueOp = cmov[1];
		// We will push the add through the select, but we can potentially do better
		// if we know there is another add in the sequence and this is pointer math.
		// In that case, we can absorb an add into the trailing memory op and avoid
		// a 3-operand LEA which is likely slower than a 2-operand LEA.
		// TODO: If target has "slow3OpsLEA", do this even without the trailing memop?
		if ((otherOp.Opcode == ISD.ADD) && otherOp.HasOneUse && !(otherOp[0].mNode is ConstantSDNode) && AllOf(n.Users, scope (use) =>
		{
			let memNode = use as MemSDNode;
			return (memNode != null) && (memNode.BasePtr.mNode == n);
		}))
		{
			// add (cmov C1, C2), add (X, Y) --> add (cmov (add X, C1), (add X, C2)), Y
			// TODO: We are arbitrarily choosing op0 as the 1st piece of the sum, but
			//       it is possible that choosing op1 might be better.
			let x = otherOp[0];
			let y = otherOp[1];
			falseOp = dag.GetNode(ISD.ADD, loc, type, x, falseOp);
			trueOp = dag.GetNode(ISD.ADD, loc, type, x, trueOp);
			cmov = dag.GetNode(X86ISD.CMOV, loc, type, falseOp, trueOp, cmov[2], cmov[3]);
			return dag.GetNode(ISD.ADD, loc, type, cmov, y);
		}
		// add (cmov C1, C2), OtherOp --> cmov (add OtherOp, C1), (add OtherOp, C2)
		falseOp = dag.GetNode(ISD.ADD, loc, type, otherOp, falseOp);
		trueOp = dag.GetNode(ISD.ADD, loc, type, otherOp, trueOp);
		return dag.GetNode(X86ISD.CMOV, loc, type, falseOp, trueOp, cmov[2], cmov[3]);
	}

	/// Attempt to turn ADD(MUL(x, y), acc)) -> VPMADD52L
	/// When upper 12 bits of x, y and MUL(x, y) are known to be 0
	static SDValue MatchVPMADD52(SDNode n, SelectionDAG dag, SDLoc loc, EVT type, X86Subtarget subtarget)
	{
		if (!type.IsVector || (type.ScalarBits != 64) || (!subtarget.HasAVXIFMA && !subtarget.HasIFMA))
			return default;
		// Need AVX-512VL vector length extensions if operating on XMM/YMM registers
		if (!subtarget.HasAVXIFMA && !subtarget.HasVLX && (type.Bits < 512))
			return default;
		let totalSize = type.Bits;
		if ((totalSize < 128) || !MathExtras.IsPowerOf2((uint64)totalSize))
			return default;
		SDValue x = default;
		SDValue y = default;
		SDValue acc = default;
		if (!SDMatch(n, m_Add(m_Mul(m_Value(ref x), m_Value(ref y)), m_Value(ref acc))))
			return default;
		let knownX = dag.ComputeKnownBits(x);
		if (knownX.CountMinLeadingZeros < 12)
			return default;
		let knownY = dag.ComputeKnownBits(y);
		if (knownY.CountMinLeadingZeros < 12)
			return default;
		let knownMul = KnownBits.Mul(knownX, knownY);
		if (knownMul.CountMinLeadingZeros < 12)
			return default;
		SDValue VPMADD52Builder(SelectionDAG g, SDLoc loc, Span<SDValue> subOps)
		{
			let subVT = subOps[0].Type;
			return g.GetNode(X86ISD.VPMADD52L, loc, subVT, subOps[1], subOps[2], subOps[0]);
		}
		return SplitOpsAndApply(dag, subtarget, loc, type, SDValue[?](acc, x, y), scope => VPMADD52Builder, false, subtarget.HasIFMA);
	}

	static SDValue CombineAdd(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		let op0 = n[0];
		let op1 = n[1];
		SDLoc loc = n;
		let select = PushAddIntoCmovOfConsts(n, loc, dag, subtarget);
		if (select.IsValid)
			return select;
		let mAdd = MatchPMADDWD(dag, n, loc, type, subtarget);
		if (mAdd.IsValid)
			return mAdd;
		let mAdd = MatchPMADDWD2(dag, n, loc, type, subtarget);
		if (mAdd.IsValid)
			return mAdd;
		let mAdd = CombineAddOfPMADDWD(dag, op0, op1, loc, type);
		if (mAdd.IsValid)
			return mAdd;
		// Try to synthesize horizontal adds from adds of shuffles.
		let v = CombineToHorizontalAddSub(n, dag, subtarget);
		if (v.IsValid)
			return v;
		// Prefer VSHLI to reduce uses, X86FixupInstTunings may revert this depending
		// on the scheduler model. Limit multiple users to AVX+ targets to prevent
		// introducing extra register moves.
		if ((op0 == op1) && SupportedVectorShiftWithImm(type, subtarget, ISD.SHL))
		{
			if (subtarget.HasAVX || n.IsOnlyUserOf(op0.mNode))
				return GetTargetVShiftByConstNode(X86ISD.VSHLI, loc, type.Simple, op0, 1, dag);
		}
		// Canonicalize hidden LEA pattern:
		// Fold (add (sub (shl x, c), y), z) -> (sub (add (shl x, c), z), y)
		// iff c < 4
		if ((type == MVT.i32) || (type == MVT.i64))
		{
			SDValue y = default;
			SDValue z = default;
			SDValue shift = default;
			APInt amt = default;
			if (SDMatch(n, m_Add(m_OneUse(m_Sub(m_AllOf(m_Value(ref shift), m_Shl(m_Value(), m_ConstInt(ref amt))), m_Value(ref y))), m_Value(ref z))) &&
				amt.ULt(4) && !(z.mNode is ConstantSDNode))
				return dag.GetNode(ISD.SUB, loc, type, dag.GetNode(ISD.ADD, loc, type, shift, z), y);
		}
		SDValue x = default;
		SDValue y = default;
		// add(psadbw(X,0),psadbw(Y,0)) -> psadbw(add(X,Y),0)
		// iff X and Y won't overflow.
		if (SDMatch(op0, m_c_BinOp(X86ISD.PSADBW, m_Value(ref x), m_Zero())) && SDMatch(op1, m_c_BinOp(X86ISD.PSADBW, m_Value(ref y), m_Zero())) &&
			dag.WillNotOverflowAdd(false, x, y))
		{
			let opVT = x.SimpleType;
			let sum = dag.GetNode(ISD.ADD, loc, opVT, x, y);
			return dag.GetNode(X86ISD.PSADBW, loc, type, sum, GetZeroVector(opVT, subtarget, dag, loc));
		}
		if (type.IsVector)
		{
			let boolVT = EVT.Vector(MVT.i1, type.Count);
			// If vectors of i1 are legal, turn (add (zext (vXi1 X)), Y) into
			// (sub Y, (sext (vXi1 X))).
			// FIXME: We have the (sub Y, (zext (vXi1 X))) -> (add (sext (vXi1 X)), Y)
			// in generic DAG combine without a legal type check, but adding this there
			// caused regressions.
			if (dag.mTLI.IsTypeLegal(boolVT) && SDMatch(n, m_Add(m_ZExt(m_AllOf(m_SpecificVT(boolVT), m_Value(ref x))), m_Value(ref y))))
			{
				let sExt = dag.GetNode(ISD.SIGN_EXTEND, loc, type, x);
				return dag.GetNode(ISD.SUB, loc, type, y, sExt);
			}
			// Fold (add X, (srl Y, 7)) -> (sub X, (icmp_sgt 0, Y)) to undo instcombine
			// canonicalisation as we don't have good vXi8 shifts.
			if ((type.Scalar == MVT.i8) && SDMatch(n, m_Add(m_Value(ref x), m_Srl(m_Value(ref y), m_SpecificInt(7)))))
			{
				let cmp = dag.GetSetCC(loc, boolVT, dag.GetConstant(0, loc, type), y, CondCode.SETGT);
				return dag.GetNode(ISD.SUB, loc, type, x, dag.GetSExtOrTrunc(cmp, loc, type));
			}
		}
		// Peephole for 512-bit VPDPBSSD on non-VLX targets.
		// TODO: Should this be part of matchPMADDWD/matchPMADDWD_2?
		if (subtarget.HasVNNI && subtarget.UseAVX512Regs && (type == MVT.v16i32))
		{
			SDValue accum = default;
			SDValue lo0 = default;
			SDValue lo1 = default;
			SDValue hi0 = default;
			SDValue hi1 = default;
			if (SDMatch(n, m_Add(m_Value(ref accum), m_Node(ISD.CONCAT_VECTORS, m_BinOp(X86ISD.VPMADDWD, m_Value(ref lo0), m_Value(ref lo1)),
				m_BinOp(X86ISD.VPMADDWD, m_Value(ref hi0), m_Value(ref hi1))))))
				return dag.GetNode(X86ISD.VPDPWSSD, loc, type, accum, ConcatSubVectors(lo0, hi0, dag, loc), ConcatSubVectors(lo1, hi1, dag, loc));
		}
		// Fold ADD(ADC(Y,0,W),X) -> ADC(X,Y,W)
		if ((op0.Opcode == X86ISD.ADC) && op0.mNode.HasOneUse && IsZeroNode(op0[1]))
			return dag.GetNode(X86ISD.ADC, op0, op0.mNode.mTypes, op1, op0[0], op0[2]);
		let ifma52 = MatchVPMADD52(n, dag, loc, type, subtarget);
		if (ifma52.IsValid)
			return ifma52;
		return CombineAddOrSubToADCOrSBB(n, loc, dag);
	}

	/// Try to fold (sub Y, cmovns X, -X) -> (add Y, cmovns -X, X) if the cmov
	/// condition comes from the subtract node that produced -X. This matches the
	/// cmov expansion for absolute value. By swapping the operands we convert abs
	/// to nabs.
	static SDValue CombineSubABS(EVT type, SDLoc loc, SDValue n0, SDValue n1, SelectionDAG dag)
	{
		if ((n1.Opcode != X86ISD.CMOV) || !n1.HasOneUse)
			return default;
		let cond = n1[3];
		if (cond.Opcode != X86ISD.SUB)
			return default;
		let falseOp = n1[0];
		let trueOp = n1[1];
		let cc = (int)n1.GetConstantOperand(2);
		// ABS condition should come from a negate operation.
		if (((cc == X86.COND_S) || (cc == X86.COND_NS)) && SDPattern.IsNullConstant(cond[0]))
		{
			// Get the X and -X from the negate.
			let negX = cond.GetValue(0);
			let x = cond[1];
			// Cmov operands should be X and NegX. Order doesn't matter.
			if (!((trueOp == x) && (falseOp == negX)) && !((trueOp == negX) && (falseOp == x)))
				return default;
			// Build a new CMOV with the operands swapped.
			let cmov = dag.GetNode(X86ISD.CMOV, loc, type, trueOp, falseOp, n1[2], cond);
			// Convert sub to add.
			return dag.GetNode(ISD.ADD, loc, type, n0, cmov);
		}
		// Handle ABD special case:
		// NEG(ABD(X,Y)) -> NEG(CMOV(SUB(X,Y),SUB(Y,X))) -> CMOV(SUB(Y,X),SUB(X,Y)).
		// ABD condition should come from a pair of matching subtracts.
		if (((cc == X86.COND_L) || (cc == X86.COND_B)) && SDPattern.IsNullConstant(n0) && ((falseOp == cond.GetValue(0)) || (trueOp == cond.GetValue(0))) &&
			((trueOp.Opcode == ISD.SUB) || (trueOp.Opcode == X86ISD.SUB)) && ((falseOp.Opcode == ISD.SUB) || (falseOp.Opcode == X86ISD.SUB)) &&
			(trueOp[0] == falseOp[1]) && (trueOp[1] == falseOp[0]))
		{
			// Build a new CMOV with the operands swapped.
			return dag.GetNode(X86ISD.CMOV, loc, type, trueOp, falseOp, n1[2], cond);
		}
		return default;
	}

	static SDValue CombineSubSetcc(SDNode n, SelectionDAG dag)
	{
		var op0 = n[0];
		let op1 = n[1];
		// (sub C (zero_extend (setcc)))
		// =>
		// (add (zero_extend (setcc inverted) C-1))   if C is a nonzero immediate
		// Don't disturb (sub 0 setcc), which is easily done with neg.
		let type = n.GetType(0);
		let op0C = op0.mNode as ConstantSDNode;
		if ((op1.Opcode == ISD.ZERO_EXTEND) && op1.HasOneUse && (op0C != null) && !op0C.IsZero && (op1[0].Opcode == X86ISD.SETCC) && op1[0].HasOneUse)
		{
			let setCC = op1[0];
			let cc = (int)setCC.GetConstantOperand(0);
			let newCC = X86InstrInfo.GetOppositeCondition(cc);
			let newImm = op0C.APIntValue - 1;
			SDLoc loc = op1;
			var newSetCC = GetSetCC(newCC, setCC[1], loc, dag);
			newSetCC = dag.GetNode(ISD.ZERO_EXTEND, loc, type, newSetCC);
			return dag.GetNode(X86ISD.ADD, loc, dag.GetVTList(type, type), newSetCC, dag.GetConstant(newImm, loc, type));
		}
		return default;
	}

	static SDValue CombineX86CloadCstore(SDNode n, SelectionDAG dag)
	{
		if (n.GetConstantOperand(3) != (uint64)X86.COND_NE)
			return default;
		let sub = n[4];
		if (sub.Opcode != X86ISD.SUB)
			return default;
		let op1 = sub[1];
		if (!IsZeroNode(sub[0]))
			return default;
		SDLoc loc = n;
		let ops = scope List<SDValue>(n.Operands);
		if (op1.Opcode == X86ISD.SETCC)
		{
			// res, flags2 = sub 0, (setcc cc, flag)
			// cload/cstore ..., cond_ne, flag2
			// ->
			// cload/cstore cc, flag
			ops[3] = op1[0];
			ops[4] = op1[1];
		}
		else if ((op1.Opcode == ISD.AND) && sub.GetValue(0).UseEmpty)
		{
			var src = op1;
			let op10 = op1[0];
			if ((op10.Opcode == ISD.XOR) && SDPattern.IsAllOnesConstant(op10[1]) && SDPattern.IsOneConstant(op1[1]))
			{
				// res, flags2 = sub 0, (and (xor X, -1), 1)
				// cload/cstore ..., cond_ne, flag2
				// ->
				// res, flags2 = sub 0, (and X, 1)
				// cload/cstore ..., cond_e, flag2
				src = dag.GetNode(ISD.AND, loc, op1.Type, op10[0], op1[1]);
				ops[3] = dag.GetTargetConstant((uint64)X86.COND_E, loc, MVT.i8);
			}
			// res, flags2 = sub 0, (and X, Y)
			// cload/cstore ..., cc, flag2
			// ->
			// res, flags2 = cmp (and X, Y), 0
			// cload/cstore ..., cc, flag2
			ops[4] = dag.GetNode(X86ISD.CMP, loc, MVT.i32, src, sub[0]);
		}
		else
			return default;
		return dag.GetMemIntrinsicNode(n.mOpcode, loc, n.mTypes, ops, ((MemSDNode)n).mMemoryVT, ((MemSDNode)n).mMMO);
	}

	static SDValue CombineSub(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		let op0 = n[0];
		let op1 = n[1];
		SDLoc loc = n;
		bool IsNonOpaqueConstant(SDValue op) => dag.IsConstantIntBuildVectorOrConstantInt(op, false);
		// X86 can't encode an immediate LHS of a sub. See if we can push the
		// negation into a preceding instruction. If the RHS of the sub is a XOR with
		// one use and a constant, invert the immediate, saving one register.
		// However, ignore cases where C1 is 0, as those will become a NEG.
		// sub(C1, xor(X, C2)) -> add(xor(X, ~C2), C1+1)
		if ((op1.Opcode == ISD.XOR) && IsNonOpaqueConstant(op0) && !SDPattern.IsNullConstant(op0) && IsNonOpaqueConstant(op1[1]) && op1.mNode.HasOneUse)
		{
			let newXor = dag.GetNode(ISD.XOR, op1, type, op1[0], dag.GetNot(op1, op1[1], type));
			let newAdd = dag.GetNode(ISD.ADD, loc, type, op0, dag.GetConstant(1, loc, type));
			return dag.GetNode(ISD.ADD, loc, type, newXor, newAdd);
		}
		let v = CombineSubABS(type, loc, op0, op1, dag);
		if (v.IsValid)
			return v;
		// Try to synthesize horizontal subs from subs of shuffles.
		let v = CombineToHorizontalAddSub(n, dag, subtarget);
		if (v.IsValid)
			return v;
		// Fold SUB(X,ADC(Y,0,W)) -> SBB(X,Y,W)
		if ((op1.Opcode == X86ISD.ADC) && op1.mNode.HasOneUse && IsZeroNode(op1[1]))
			return dag.GetNode(X86ISD.SBB, op1, op1.mNode.mTypes, op0, op1[0], op1[2]);
		// Fold SUB(X,SBB(Y,Z,W)) -> SUB(ADC(X,Z,W),Y)
		// Don't fold to ADC(0,0,W)/SETCC_CARRY pattern which will prevent more folds.
		if ((op1.Opcode == X86ISD.SBB) && op1.mNode.HasOneUse && !(IsZeroNode(op0) && IsZeroNode(op1[1])))
		{
			let adc = dag.GetNode(X86ISD.ADC, op1, op1.mNode.mTypes, op0, op1[1], op1[2]);
			return dag.GetNode(ISD.SUB, loc, type, adc.GetValue(0), op1[0]);
		}
		let v = CombineXorSubCTLZ(n, loc, dag, subtarget);
		if (v.IsValid)
			return v;
		let v = CombineAddOrSubToADCOrSBB(n, loc, dag);
		if (v.IsValid)
			return v;
		return CombineSubSetcc(n, dag);
	}

	static SDValue CombineVectorCompare(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		int32 opcode = n.mOpcode;
		let lhs = n[0];
		let rhs = n[1];
		let type = n.GetSimpleType(0);
		int eltBits = type.ScalarBits;
		let numElts = type.Count;
		SDLoc loc = n;
		if (lhs == rhs)
			return (opcode == X86ISD.PCMPEQ) ? dag.GetAllOnesConstant(loc, type) : dag.GetConstant(0, loc, type);
		// Constant Folding.
		// PCMPEQ(X,UNDEF) -> UNDEF
		// PCMPGT(X,UNDEF) -> 0
		// PCMPGT(UNDEF,X) -> 0
		APInt lhsUndefs = default;
		APInt rhsUndefs = default;
		let lhsBits = scope List<APInt>();
		let rhsBits = scope List<APInt>();
		if (GetTargetConstantBitsFromNode(lhs, eltBits, ref lhsUndefs, lhsBits) && GetTargetConstantBitsFromNode(rhs, eltBits, ref rhsUndefs, rhsBits))
		{
			let ones = APInt.AllOnes(eltBits);
			let zero = APInt.Zero(eltBits);
			let results = scope List<APInt>()..Resize(numElts);
			for (int i = 0; i != numElts; ++i)
			{
				if (opcode == X86ISD.PCMPEQ)
					results[i] = (lhsBits[i] == rhsBits[i]) ? ones : zero;
				else
				{
					let anyUndef = lhsUndefs[i] || rhsUndefs[i];
					results[i] = (!anyUndef && lhsBits[i].SGt(rhsBits[i])) ? ones : zero;
				}
			}
			if (opcode == X86ISD.PCMPEQ)
				return GetConstVector(results, lhsUndefs | rhsUndefs, type, dag, loc);
			return GetConstVector(results, type, dag, loc);
		}
		return default;
	}
}
