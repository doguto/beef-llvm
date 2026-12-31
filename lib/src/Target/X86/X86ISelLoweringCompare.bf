// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (tests and comparisons)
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
	/// Offset should fit into 32 bit immediate field.
	/// If we don't have a symbolic displacement - we don't have any extra
	/// restrictions.
	/// We can fold large offsets in the large code model because we always use
	/// 64-bit offsets.
	/// For kernel code model we know that all object resist in the negative half
	/// of 32bits address space. We may not accept negative offsets, since they may
	/// be just off and we may accept pretty large positive ones.
	/// For other non-large code models we assume that latest small object is 16MB
	/// before end of 31 bits boundary. We may also accept pretty large negative
	/// constants knowing that all objects are in the positive half of address
	/// space.
	/// Return true if the condition is an signed comparison operation.
	static bool IsX86CCSigned(int x86cc)
	{
		switch (x86cc)
		{
		case X86.COND_E, X86.COND_NE, X86.COND_B, X86.COND_A, X86.COND_BE, X86.COND_AE:
			return false;
		case X86.COND_G, X86.COND_GE, X86.COND_L, X86.COND_LE:
			return true;
		default:
			Runtime.FatalError("Invalid integer condition!");
		}
	}

	static int TranslateIntegerX86CC(CondCode setCCOpcode)
	{
		switch (setCCOpcode)
		{
		case CondCode.SETEQ:
			return X86.COND_E;
		case CondCode.SETGT:
			return X86.COND_G;
		case CondCode.SETGE:
			return X86.COND_GE;
		case CondCode.SETLT:
			return X86.COND_L;
		case CondCode.SETLE:
			return X86.COND_LE;
		case CondCode.SETNE:
			return X86.COND_NE;
		case CondCode.SETULT:
			return X86.COND_B;
		case CondCode.SETUGT:
			return X86.COND_A;
		case CondCode.SETULE:
			return X86.COND_BE;
		case CondCode.SETUGE:
			return X86.COND_AE;
		// clang-format off
		default:
			Runtime.FatalError("Invalid integer condition!");
		// clang-format on
		}
	}

	/// Do a one-to-one translation of a ISD::CondCode to the X86-specific
	/// condition code, returning the condition code and the LHS/RHS of the
	/// comparison to make.
	static int TranslateX86CC(CondCode setCCOpcode, SDLoc loc, bool isFP, ref SDValue lhs, ref SDValue rhs, SelectionDAG dag)
	{
		var setCCOpcode;
		if (!isFP)
		{
			if (let rhsc = rhs.mNode as ConstantSDNode)
			{
				if ((setCCOpcode == CondCode.SETGT) && rhsc.IsAllOnes)
				{
					// X > -1   -> X == 0, jump !sign.
					rhs = dag.GetConstant(0, loc, rhs.Type);
					return X86.COND_NS;
				}
				if ((setCCOpcode == CondCode.SETLT) && rhsc.IsZero)
				{
					// X < 0   -> X == 0, jump on sign.
					return X86.COND_S;
				}
				if ((setCCOpcode == CondCode.SETGE) && rhsc.IsZero)
				{
					// X >= 0   -> X == 0, jump on !sign.
					return X86.COND_NS;
				}
				if ((setCCOpcode == CondCode.SETLT) && rhsc.IsOne)
				{
					// X < 1   -> X <= 0
					rhs = dag.GetConstant(0, loc, rhs.Type);
					return X86.COND_LE;
				}
			}
			return TranslateIntegerX86CC(setCCOpcode);
		}
		// First determine if it is required or is profitable to flip the operands.
		// If LHS is a foldable load, but RHS is not, flip the condition.
		if (SDPattern.IsNonExtLoad(lhs.mNode) && !SDPattern.IsNonExtLoad(rhs.mNode))
		{
			setCCOpcode = setCCOpcode.Swapped;
			Swap!(ref lhs, ref rhs);
		}
		switch (setCCOpcode)
		{
		case CondCode.SETOLT, CondCode.SETOLE, CondCode.SETUGT, CondCode.SETUGE:
			Swap!(ref lhs, ref rhs);
		default:
			break;
		}
		// On a floating point condition, the flags are set as follows:
		// ZF  PF  CF   op
		//  0 | 0 | 0 | X > Y
		//  0 | 0 | 1 | X < Y
		//  1 | 0 | 0 | X == Y
		//  1 | 1 | 1 | unordered
		switch (setCCOpcode)
		{
		case CondCode.SETUEQ, CondCode.SETEQ:
			return X86.COND_E;
		case CondCode.SETOLT, CondCode.SETOGT, CondCode.SETGT:
			return X86.COND_A;
		case CondCode.SETOLE, CondCode.SETOGE, CondCode.SETGE:
			return X86.COND_AE;
		case CondCode.SETUGT, CondCode.SETULT, CondCode.SETLT:
			return X86.COND_B;
		case CondCode.SETUGE, CondCode.SETULE, CondCode.SETLE:
			return X86.COND_BE;
		case CondCode.SETONE, CondCode.SETNE:
			return X86.COND_NE;
		case CondCode.SETUO:
			return X86.COND_P;
		case CondCode.SETO:
			return X86.COND_NP;
		case CondCode.SETOEQ, CondCode.SETUNE:
			return X86.COND_INVALID;
		// clang-format off
		default:
			Runtime.FatalError("Condcode should be pre-legalized away");
		// clang-format on
		}
	}

	/// Is there a floating point cmov for the specific X86 condition code?
	/// Current x86 isa includes the following FP cmov instructions:
	/// fcmovb, fcomvbe, fcomve, fcmovu, fcmovae, fcmova, fcmovne, fcmovnu.
	static bool HasFPCMov(int x86cc)
	{
		switch (x86cc)
		{
		case X86.COND_B, X86.COND_BE, X86.COND_E, X86.COND_P, X86.COND_A, X86.COND_AE, X86.COND_NE, X86.COND_NP:
			return true;
		default:
			return false;
		}
	}

	static bool UseVPTERNLOG(X86Subtarget subtarget, MVT type) => subtarget.HasVLX || subtarget.CanExtendTo512DQ || type.Is512BitVector;

	/// Lower ISD::FGETSIGN to (AND (X86ISD::MOVMSK ...) 1).
	/// Helper for attempting to create a X86ISD::BT node.
	static SDValue GetBT(SDValue src, SDValue bitNo, SDLoc loc, SelectionDAG dag)
	{
		var src;
		var bitNo;
		// If Src is i8, promote it to i32 with any_extend.  There is no i8 BT
		// instruction.  Since the shift amount is in-range-or-undefined, we know
		// that doing a bittest on the i32 value is ok.  We extend to i32 because
		// the encoding for the i16 version is larger than the i32 version.
		// Also promote i16 to i32 for performance / code size reason.
		if (src.Type.ScalarBits < 32)
			src = dag.GetNode(ISD.ANY_EXTEND, loc, MVT.i32, src);
		// No legal type found, give up.
		if (!dag.mTLI.IsTypeLegal(src.Type))
			return default;
		// See if we can use the 32-bit instruction instead of the 64-bit one for a
		// shorter encoding. Since the former takes the modulo 32 of BitNo and the
		// latter takes the modulo 64, this is only valid if the 5th bit of BitNo is
		// known to be zero.
		if ((src.Type == MVT.i64) && dag.MaskedValueIsZero(bitNo, APInt(bitNo.Bits, 32)))
			src = dag.GetNode(ISD.TRUNCATE, loc, MVT.i32, src);
		// If the operand types disagree, extend the shift amount to match.  Since
		// BT ignores high bits (like shifts) we can use anyextend.
		if (src.Type != bitNo.Type)
		{
			// Peek through a mask/modulo operation.
			// TODO: DAGCombine fails to do this as it just checks isTruncateFree, but
			// we probably need a better IsDesirableToPromoteOp to handle this as well.
			if ((bitNo.Opcode == ISD.AND) && bitNo.mNode.HasOneUse)
				bitNo = dag.GetNode(ISD.AND, loc, src.Type, dag.GetNode(ISD.ANY_EXTEND, loc, src.Type, bitNo[0]), dag.GetNode(ISD.ANY_EXTEND, loc, src.Type, bitNo[1]));
			else
				bitNo = dag.GetNode(ISD.ANY_EXTEND, loc, src.Type, bitNo);
		}
		return dag.GetNode(X86ISD.BT, loc, MVT.i32, src, bitNo);
	}

	/// Recursive helper for combineVectorSizedSetCCEquality() to see if we have a
	/// recognizable memcmp expansion.
	static bool IsOrXorXorTree(SDValue x, bool root = true)
	{
		if (x.Opcode == ISD.OR)
			return IsOrXorXorTree(x[0], false) && IsOrXorXorTree(x[1], false);
		if (root)
			return false;
		return x.Opcode == ISD.XOR;
	}

	/// Recursive helper for combineVectorSizedSetCCEquality() to emit the memcmp
	/// expansion.
	static SDValue EmitOrXorXorTree(SDValue x, SDLoc loc, SelectionDAG dag, EVT vecVT, EVT cmpVT, bool hasPT, delegate SDValue(SDValue) sToV)
	{
		let op0 = x[0];
		let op1 = x[1];
		if (x.Opcode == ISD.OR)
		{
			let a = EmitOrXorXorTree(op0, loc, dag, vecVT, cmpVT, hasPT, sToV);
			let b = EmitOrXorXorTree(op1, loc, dag, vecVT, cmpVT, hasPT, sToV);
			if (vecVT != cmpVT)
				return dag.GetNode(ISD.OR, loc, cmpVT, a, b);
			if (hasPT)
				return dag.GetNode(ISD.OR, loc, vecVT, a, b);
			return dag.GetNode(ISD.AND, loc, cmpVT, a, b);
		}
		if (x.Opcode == ISD.XOR)
		{
			let a = sToV(op0);
			let b = sToV(op1);
			if (vecVT != cmpVT)
				return dag.GetSetCC(loc, cmpVT, a, b, CondCode.SETNE);
			if (hasPT)
				return dag.GetNode(ISD.XOR, loc, vecVT, a, b);
			return dag.GetSetCC(loc, cmpVT, a, b, CondCode.SETEQ);
		}
		Runtime.FatalError("Impossible");
	}

	/// Try to map a 128-bit or larger integer comparison to vector instructions
	/// before type legalization splits it up into chunks.
	static SDValue CombineVectorSizedSetCCEquality(EVT type, SDValue x, SDValue y, CondCode cc, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		// We're looking for an oversized integer equality comparison.
		let opVT = x.Type;
		int opSize = opVT.Bits;
		if (!opVT.IsScalarInteger || (opSize < 128))
			return default;
		// Don't do this if we're not supposed to use the FPU.
		let noImplicitFloatOps = dag.mMF.mSource.HasFnAttribute(.NoImplicitFloat);
		if (subtarget.UseSoftFloat || noImplicitFloatOps)
			return default;
		// Ignore a comparison with zero because that gets special treatment in
		// EmitTest(). But make an exception for the special case of a pair of
		// logically-combined vector-sized operands compared to zero. This pattern may
		// be generated by the memcmp expansion pass with oversized integer compares
		// (see PR33325).
		let isOrXorXorTreeCCZero = SDPattern.IsNullConstant(y) && IsOrXorXorTree(x);
		if (SDPattern.IsNullConstant(y) && (opSize == 128) && !isOrXorXorTreeCCZero)
			return default;
		// Don't perform this combine if constructing the vector will be expensive.
		// TODO: Drop AssumeSingleUse = true override.
		if ((!MayFoldIntoVector(x, subtarget, true) || !MayFoldIntoVector(y, subtarget, true)) && !isOrXorXorTreeCCZero)
			return default;
		// Use XOR (plus OR) and PTEST after SSE4.1 for 128/256-bit operands.
		// Use PCMPNEQ (plus OR) and KORTEST for 512-bit operands.
		// Otherwise use PCMPEQ (plus AND) and mask testing.
		if (((opSize == 128) && subtarget.HasSSE2) || ((opSize == 256) && subtarget.HasAVX) || ((opSize == 512) && subtarget.UseAVX512Regs))
		{
			let hasPT = subtarget.HasSSE41;
			// PTEST and MOVMSK are slow on Knights Landing and Knights Mill and widened
			// vector registers are essentially free. (Technically, widening registers
			// prevents load folding, but the tradeoff is worth it.)
			let preferKOT = subtarget.PreferMaskRegisters;
			let needZExt = preferKOT && !subtarget.HasVLX && (opSize != 512);
			var vecVT = MVT.v16i8;
			var cmpVT = preferKOT ? MVT.v16i1 : vecVT;
			if (opSize == 256)
			{
				vecVT = MVT.v32i8;
				cmpVT = preferKOT ? MVT.v32i1 : vecVT;
			}
			var castVT = vecVT;
			var needsAVX512FCast = false;
			if ((opSize == 512) || needZExt)
			{
				if (subtarget.HasBWI)
				{
					vecVT = MVT.v64i8;
					cmpVT = MVT.v64i1;
					if (opSize == 512)
						castVT = vecVT;
				}
				else
				{
					vecVT = MVT.v16i32;
					cmpVT = MVT.v16i1;
					castVT = (opSize == 512) ? vecVT : ((opSize == 256) ? MVT.v8i32 : MVT.v4i32);
					needsAVX512FCast = true;
				}
			}
			SDValue ScalarToVector(SDValue x)
			{
				var x;
				var tmpZext = false;
				var tmpCastVT = castVT;
				if (x.Opcode == ISD.ZERO_EXTEND)
				{
					let origX = x[0];
					int origSize = origX.ScalarBits;
					if (origSize < opSize)
					{
						if (origSize == 128)
						{
							tmpCastVT = needsAVX512FCast ? MVT.v4i32 : MVT.v16i8;
							x = origX;
							tmpZext = true;
						}
						else if (origSize == 256)
						{
							tmpCastVT = needsAVX512FCast ? MVT.v8i32 : MVT.v32i8;
							x = origX;
							tmpZext = true;
						}
					}
				}
				x = dag.GetBitcast(tmpCastVT, x);
				if (!needZExt && !tmpZext)
					return x;
				return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, vecVT, dag.GetConstant(0, loc, vecVT), x, dag.GetVectorIdxConstant(0, loc));
			}
			SDValue cmp = default;
			if (isOrXorXorTreeCCZero)
			{
				// This is a bitwise-combined equality comparison of 2 pairs of vectors:
				// setcc i128 (or (xor A, B), (xor C, D)), 0, eq|ne
				// Use 2 vector equality compares and 'and' the results before doing a
				// MOVMSK.
				cmp = EmitOrXorXorTree(x, loc, dag, vecVT, cmpVT, hasPT, scope => ScalarToVector);
			}
			else
			{
				let vecX = ScalarToVector(x);
				let vecY = ScalarToVector(y);
				if (vecVT != cmpVT)
					cmp = dag.GetSetCC(loc, cmpVT, vecX, vecY, CondCode.SETNE);
				else if (hasPT)
					cmp = dag.GetNode(ISD.XOR, loc, vecVT, vecX, vecY);
				else
					cmp = dag.GetSetCC(loc, cmpVT, vecX, vecY, CondCode.SETEQ);
			}
			// AVX512 should emit a setcc that will lower to kortest.
			if (vecVT != cmpVT)
			{
				let kRegVT = (cmpVT == MVT.v64i1) ? MVT.i64 : ((cmpVT == MVT.v32i1) ? MVT.i32 : MVT.i16);
				return dag.GetSetCC(loc, type, dag.GetBitcast(kRegVT, cmp), dag.GetConstant(0, loc, kRegVT), cc);
			}
			if (hasPT)
			{
				let bcCmp = dag.GetBitcast((opSize == 256) ? MVT.v4i64 : MVT.v2i64, cmp);
				let pt = dag.GetNode(X86ISD.PTEST, loc, MVT.i32, bcCmp, bcCmp);
				int x86cc = (cc == CondCode.SETEQ) ? X86.COND_E : X86.COND_NE;
				let x86SetCC = GetSetCC(x86cc, pt, loc, dag);
				return dag.GetNode(ISD.TRUNCATE, loc, type, x86SetCC.GetValue(0));
			}
			// If all bytes match (bitmask is 0x(FFFF)FFFF), that's equality.
			// setcc i128 X, Y, eq --> setcc (pmovmskb (pcmpeqb X, Y)), 0xFFFF, eq
			// setcc i128 X, Y, ne --> setcc (pmovmskb (pcmpeqb X, Y)), 0xFFFF, ne
			let movMsk = dag.GetNode(X86ISD.MOVMSK, loc, MVT.i32, cmp);
			let ffffs = dag.GetConstant(0xFFFF, loc, MVT.i32);
			return dag.GetSetCC(loc, type, movMsk, ffffs, cc);
		}
		return default;
	}

	/// Helper for matching BINOP(EXTRACTELT(X,0),BINOP(EXTRACTELT(X,1),...))
	/// style scalarized (associative) reduction patterns. Partial reductions
	/// are supported when the pointer SrcMask is non-null.
	/// TODO - move this to SelectionDAG?
	static bool MatchScalarReduction(SDValue op, int32 binOp, List<SDValue> srcOps, List<APInt> srcMask = null)
	{
		let opnds = scope List<SDValue>();
		let srcOpMap = scope Dictionary<SDValue, APInt>();
		var type = MVT.Other;
		// Recognize a special case where a vector is casted into wide integer to
		// test all 0s.
		opnds.Add(op[0]);
		opnds.Add(op[1]);
		var e = opnds.Count;
		for (int slot = 0; slot < e; ++slot)
		{
			let i = opnds[slot];
			// BFS traverse all BinOp operands.
			if (i.Opcode == binOp)
			{
				opnds.Add(i[0]);
				opnds.Add(i[1]);
				// Re-evaluate the number of nodes to be traversed.
				e += 2;
				// 2 more nodes (LHS and RHS) are pushed.
				continue;
			}
			// Quit if a non-EXTRACT_VECTOR_ELT
			if (i.Opcode != ISD.EXTRACT_VECTOR_ELT)
				return false;
			// Quit if without a constant index.
			let idx = i[1].mNode as ConstantSDNode;
			if (idx == null)
				return false;
			var src = i[0];
			if (!srcOpMap.ContainsKey(src))
			{
				type = src.SimpleType;
				// Quit if not the same type.
				if (!srcOps.IsEmpty && (type != srcOps[0].Type))
					return false;
				let numElts = type.Count;
				srcOpMap[src] = APInt.Zero(numElts);
				srcOps.Add(src);
			}
			// Quit if element already used.
			int cIdx = (int)idx.ZExtValue;
			var seen = ref srcOpMap[src];
			if (seen[cIdx])
				return false;
			seen.SetBit(cIdx);
		}
		if (srcMask != null)
		{
			// Collect the source partial masks.
			for (let srcOp in srcOps)
				srcMask.Add(srcOpMap[srcOp]);
		}
		else
		{
			// Quit if not all elements are used.
			for (let i in srcOpMap)
			{
				if (!i.value.IsAllOnes)
					return false;
			}
		}
		return true;
	}

	/// Helper function for comparing all bits of two vectors.
	static SDValue LowerVectorAllEqual(SDLoc loc, SDValue lhs, SDValue rhs, CondCode cc, APInt originalMask, X86Subtarget subtarget, SelectionDAG dag,
		ref int x86cc)
	{
		var lhs;
		var rhs;
		var type = lhs.Type;
		int scalarSize = type.ScalarBits;
		if (originalMask.Width != scalarSize)
			return default;
		// Quit if not convertable to legal scalar or 128/256-bit vector.
		if (!MathExtras.IsPowerOf2((uint64)type.Bits))
			return default;
		// FCMP may use ISD::SETNE when nnan - early out if we manage to get here.
		if (type.IsFloatingPoint)
			return default;
		x86cc = (cc == CondCode.SETEQ) ? X86.COND_E : X86.COND_NE;
		var mask = originalMask;
		SDValue MaskBits(SDValue src)
		{
			if (mask.IsAllOnes)
				return src;
			let srcVT = src.Type;
			let maskValue = dag.GetConstant(mask, loc, srcVT);
			return dag.GetNode(ISD.AND, loc, srcVT, src, maskValue);
		}
		// For sub-128-bit vector, cast to (legal) integer and compare with zero.
		if (type.Bits < 128)
		{
			let intVT = EVT.Integer(type.Bits);
			if (!dag.mTLI.IsTypeLegal(intVT))
			{
				if (intVT != MVT.i64)
					return default;
				let splitLHS = dag.SplitScalar(dag.GetBitcast(intVT, MaskBits(lhs)), loc, MVT.i32, MVT.i32);
				let splitRHS = dag.SplitScalar(dag.GetBitcast(intVT, MaskBits(rhs)), loc, MVT.i32, MVT.i32);
				let lo = dag.GetNode(ISD.XOR, loc, MVT.i32, splitLHS.low, splitRHS.low);
				let hi = dag.GetNode(ISD.XOR, loc, MVT.i32, splitLHS.high, splitRHS.high);
				return dag.GetNode(X86ISD.CMP, loc, MVT.i32, dag.GetNode(ISD.OR, loc, MVT.i32, lo, hi), dag.GetConstant(0, loc, MVT.i32));
			}
			return dag.GetNode(X86ISD.CMP, loc, MVT.i32, dag.GetBitcast(intVT, MaskBits(lhs)), dag.GetBitcast(intVT, MaskBits(rhs)));
		}
		// Without PTEST, a masked v2i64 or-reduction is not faster than
		// scalarization.
		let useKORTEST = subtarget.UseAVX512Regs;
		let usePTEST = subtarget.HasSSE41;
		if (!usePTEST && !mask.IsAllOnes && (scalarSize > 32))
			return default;
		// Split down to 128/256/512-bit vector.
		int testSize = useKORTEST ? 512 : (subtarget.HasAVX ? 256 : 128);
		// If the input vector has vector elements wider than the target test size,
		// then cast to <X x i64> so it will safely split.
		if (scalarSize > testSize)
		{
			if (!mask.IsAllOnes)
				return default;
			type = EVT.Vector(MVT.i64, type.Bits / 64);
			lhs = dag.GetBitcast(type, lhs);
			rhs = dag.GetBitcast(type, rhs);
			mask = APInt.AllOnes(64);
		}
		if (type.Bits > testSize)
		{
			let knownRHS = dag.ComputeKnownBits(rhs);
			if (knownRHS.IsConstant && (knownRHS.Constant == mask))
			{
				// If ICMP(AND(LHS,MASK),MASK) - reduce using AND splits.
				while (type.Bits > testSize)
				{
					let split = dag.SplitVector(lhs, loc);
					type = split.low.Type;
					lhs = dag.GetNode(ISD.AND, loc, type, split.low, split.high);
				}
				rhs = dag.GetAllOnesConstant(loc, type);
			}
			else if (!usePTEST && !knownRHS.IsZero)
			{
				// MOVMSK Special Case:
				// ALLOF(CMPEQ(X,Y)) -> AND(CMPEQ(X[0],Y[0]),CMPEQ(X[1],Y[1]),....)
				let svt = (scalarSize >= 32) ? MVT.i32 : MVT.i8;
				type = MVT.Vector(svt, type.Bits / svt.Bits);
				lhs = dag.GetBitcast(type, MaskBits(lhs));
				rhs = dag.GetBitcast(type, MaskBits(rhs));
				let boolVT = type.ChangeVectorElementType(MVT.i1);
				var v = dag.GetSetCC(loc, boolVT, lhs, rhs, CondCode.SETEQ);
				v = dag.GetSExtOrTrunc(v, loc, type);
				while (type.Bits > testSize)
				{
					let split = dag.SplitVector(v, loc);
					type = split.low.Type;
					v = dag.GetNode(ISD.AND, loc, type, split.low, split.high);
				}
				v = dag.GetNot(loc, v, type);
				v = dag.GetNode(X86ISD.MOVMSK, loc, MVT.i32, v);
				return dag.GetNode(X86ISD.CMP, loc, MVT.i32, v, dag.GetConstant(0, loc, MVT.i32));
			}
			else
			{
				// Convert to a ICMP_EQ(XOR(LHS,RHS),0) pattern.
				var v = dag.GetNode(ISD.XOR, loc, type, lhs, rhs);
				while (type.Bits > testSize)
				{
					let split = dag.SplitVector(v, loc);
					type = split.low.Type;
					v = dag.GetNode(ISD.OR, loc, type, split.low, split.high);
				}
				lhs = v;
				rhs = dag.GetConstant(0, loc, type);
			}
		}
		if (useKORTEST && type.Is512BitVector)
		{
			let testVT = MVT.Vector(MVT.i32, type.Bits / 32);
			let boolVT = MVT.Vector(MVT.i1, testVT.Count);
			lhs = dag.GetBitcast(testVT, MaskBits(lhs));
			rhs = dag.GetBitcast(testVT, MaskBits(rhs));
			let v = dag.GetSetCC(loc, boolVT, lhs, rhs, CondCode.SETNE);
			return dag.GetNode(X86ISD.KORTEST, loc, MVT.i32, v, v);
		}
		if (usePTEST)
		{
			let testVT = MVT.Vector(MVT.i64, type.Bits / 64);
			lhs = dag.GetBitcast(testVT, MaskBits(lhs));
			rhs = dag.GetBitcast(testVT, MaskBits(rhs));
			let v = dag.GetNode(ISD.XOR, loc, testVT, lhs, rhs);
			return dag.GetNode(X86ISD.PTEST, loc, MVT.i32, v, v);
		}
		let maskVT = (scalarSize >= 32) ? MVT.v4i32 : MVT.v16i8;
		lhs = dag.GetBitcast(maskVT, MaskBits(lhs));
		rhs = dag.GetBitcast(maskVT, MaskBits(rhs));
		var v = dag.GetNode(X86ISD.PCMPEQ, loc, maskVT, lhs, rhs);
		v = dag.GetNot(loc, v, maskVT);
		v = dag.GetNode(X86ISD.MOVMSK, loc, MVT.i32, v);
		return dag.GetNode(X86ISD.CMP, loc, MVT.i32, v, dag.GetConstant(0, loc, MVT.i32));
	}

	/// Check whether an AND/OR'd reduction tree is PTEST-able, or if we can fallback
	/// to CMP(MOVMSK(PCMPEQB(X,Y))).
	static SDValue MatchVectorAllEqualTest(SDValue origLHS, SDValue origRHS, CondCode cc, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag, ref int x86cc)
	{
		var cc;
		var op = origLHS;
		bool cmpNull = false;
		APInt mask = default;
		if ((cc == CondCode.SETEQ) || (cc == CondCode.SETNE))
		{
			cmpNull = SDPattern.IsNullConstant(origRHS);
			if (!cmpNull && !SDPattern.IsAllOnesConstant(origRHS))
				return default;
			if (!subtarget.HasSSE2 || !op.mNode.HasOneUse)
				return default;
			// Check whether we're masking/truncating an OR-reduction result, in which
			// case track the masked bits.
			// TODO: Add CmpAllOnes support.
			mask = APInt.AllOnes(op.ScalarBits);
			if (cmpNull)
			{
				switch (op.Opcode)
				{
				case ISD.TRUNCATE:
					let src = op[0];
					mask = APInt.LowBitsSet(src.ScalarBits, op.ScalarBits);
					op = src;
				case ISD.AND:
					if (let cst = op[1].mNode as ConstantSDNode)
					{
						mask = cst.APIntValue;
						op = op[0];
					}
				}
			}
		}
		else if ((cc == CondCode.SETGT) && SDPattern.IsAllOnesConstant(origRHS))
		{
			cc = CondCode.SETEQ;
			cmpNull = true;
			mask = APInt.SignedMin(op.ScalarBits);
		}
		else
			return default;
		int32 logicOp = cmpNull ? ISD.OR : ISD.AND;
		// Match icmp(or(extract(X,0),extract(X,1)),0) anyof reduction patterns.
		// Match icmp(and(extract(X,0),extract(X,1)),-1) allof reduction patterns.
		let vecIns = scope List<SDValue>();
		if ((op.Opcode == logicOp) && MatchScalarReduction(op, logicOp, vecIns))
		{
			let type = vecIns[0].Type;
			// Quit if not splittable to scalar/128/256/512-bit vector.
			if (!MathExtras.IsPowerOf2((uint64)type.Bits))
				return default;
			// If more than one full vector is evaluated, AND/OR them first before
			// PTEST.
			var e = vecIns.Count;
			for (int slot = 0; (e - slot) > 1; slot += 2, e += 1)
			{
				// Each iteration will AND/OR 2 nodes and append the result until there is
				// only 1 node left, i.e. the final value of all vectors.
				let lhs = vecIns[slot];
				let rhs = vecIns[slot + 1];
				vecIns.Add(dag.GetNode(logicOp, loc, type, lhs, rhs));
			}
			return LowerVectorAllEqual(loc, vecIns.Back, cmpNull ? dag.GetConstant(0, loc, type) : dag.GetAllOnesConstant(loc, type), cc, mask, subtarget, dag,
				ref x86cc);
		}
		// Match icmp(reduce_or(X),0) anyof reduction patterns.
		// Match icmp(reduce_and(X),-1) allof reduction patterns.
		if (op.Opcode == ISD.EXTRACT_VECTOR_ELT)
		{
			int32 binOp = 0;
			let match = dag.MatchBinOpReduction(op.mNode, out binOp, int32[?](logicOp));
			if (match.IsValid)
			{
				let matchVT = match.Type;
				return LowerVectorAllEqual(loc, match, cmpNull ? dag.GetConstant(0, loc, matchVT) : dag.GetAllOnesConstant(loc, matchVT), cc, mask, subtarget, dag,
					ref x86cc);
			}
		}
		if (mask.IsAllOnes)
		{
			let src = SDPattern.PeekThroughBitcasts(op);
			if (src.Type.IsFixedLengthVector && (src.Type.Scalar == MVT.i1))
			{
				// Match icmp(bitcast(icmp_ne(X,Y)),0) reduction patterns.
				// Match icmp(bitcast(icmp_eq(X,Y)),-1) reduction patterns.
				if (src.Opcode == ISD.SETCC)
				{
					let lhs = src[0];
					let rhs = src[1];
					let lhsvt = lhs.Type;
					let srcCC = ((CondCodeSDNode)src[2].mNode).mCondition;
					if ((srcCC == (cmpNull ? CondCode.SETNE : CondCode.SETEQ)) && MathExtras.IsPowerOf2((uint64)lhsvt.Bits))
					{
						let srcMask = APInt.AllOnes(lhsvt.ScalarBits);
						return LowerVectorAllEqual(loc, lhs, rhs, cc, srcMask, subtarget, dag, ref x86cc);
					}
				}
				// Match icmp(bitcast(vXi1 trunc(Y)),0) reduction patterns.
				// Match icmp(bitcast(vXi1 trunc(Y)),-1) reduction patterns.
				// Peek through truncation, mask the LSB and compare against zero/LSB.
				if (src.Opcode == ISD.TRUNCATE)
				{
					let inner = src[0];
					let innerVT = inner.Type;
					if (MathExtras.IsPowerOf2((uint64)innerVT.Bits))
					{
						int bw = innerVT.ScalarBits;
						let srcMask = APInt(bw, 1);
						let cmp = cmpNull ? APInt.Zero(bw) : srcMask;
						return LowerVectorAllEqual(loc, inner, dag.GetConstant(cmp, loc, innerVT), cc, srcMask, subtarget, dag, ref x86cc);
					}
				}
			}
		}
		return default;
	}

	/// return true if \c Op has a use that doesn't just read flags.
	static bool HasNonFlagsUse(SDValue op)
	{
		for (let use in op.mNode.Uses)
		{
			var user = use.mUser;
			var uOpNo = use.OperandNo;
			if ((user.mOpcode == ISD.TRUNCATE) && user.HasOneUse)
			{
				// Look past truncate.
				let next = user.mUses;
				uOpNo = next.OperandNo;
				user = next.mUser;
			}
			if ((user.mOpcode != ISD.BRCOND) && (user.mOpcode != ISD.SETCC) && !((user.mOpcode == ISD.SELECT) && (uOpNo == 0)))
				return true;
		}
		return false;
	}

	/// Transform to an x86-specific ALU node with flags if there is a chance of
	/// using an RMW op or only the flags are used. Otherwise, leave
	/// the node alone and emit a 'cmp' or 'test' instruction.
	static bool IsProfitableToUseFlagOp(SDValue op)
	{
		for (let u in op.mNode.Users)
		{
			if ((u.mOpcode != ISD.CopyToReg) && (u.mOpcode != ISD.SETCC) && (u.mOpcode != ISD.STORE))
				return false;
		}
		return true;
	}

	/// Emit nodes that will be selected as "test Op0,Op0", or something
	/// equivalent.
	static SDValue EmitTest(SDValue op, int x86cc, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		// CF and OF aren't always set the way we want. Determine which
		// of these we need.
		var needCF = false;
		var needOF = false;
		switch (x86cc)
		{
		case X86.COND_A, X86.COND_AE, X86.COND_B, X86.COND_BE:
			needCF = true;
		case X86.COND_G, X86.COND_GE, X86.COND_L, X86.COND_LE, X86.COND_O, X86.COND_NO:
			// Check if we really need to set the
			// Overflow flag. If NoSignedWrap is present
			// that is not actually needed.
			switch (op.mNode.mOpcode)
			{
			case ISD.ADD, ISD.SUB, ISD.MUL, ISD.SHL:
				if (op.mNode.mFlags.Has(.NoSignedWrap))
					break;
				fallthrough;
			default:
				needOF = true;
			}
		default:
			break;
		}
		// See if we can use the EFLAGS value from the operand instead of
		// doing a separate TEST. TEST always sets OF and CF to 0, so unless
		// we prove that the arithmetic won't overflow, we can't use OF or CF.
		if ((op.mResNo != 0) || needOF || needCF)
		{
			// Emit a CMP with 0, which is the TEST pattern.
			return dag.GetNode(X86ISD.CMP, loc, MVT.i32, op, dag.GetConstant(0, loc, op.Type));
		}
		int32 opcode = 0;
		int numOperands = 0;
		let arithOp = op;
		// NOTICE: In the code below we use ArithOp to hold the arithmetic operation
		// which may be the result of a CAST.  We use the variable 'Op', which is the
		// non-casted variable when we check for possible users.
		switch (arithOp.Opcode)
		{
		case ISD.AND:
			if (!HasNonFlagsUse(op))
				break;
			fallthrough;
		case ISD.ADD, ISD.SUB, ISD.OR, ISD.XOR:
			if (!IsProfitableToUseFlagOp(op))
				break;
			// Otherwise use a regular EFLAGS-setting instruction.
			switch (arithOp.Opcode)
			{
			case ISD.ADD:
				opcode = X86ISD.ADD;
			case ISD.SUB:
				opcode = X86ISD.SUB;
			case ISD.XOR:
				opcode = X86ISD.XOR;
			case ISD.AND:
				opcode = X86ISD.AND;
			case ISD.OR:
				opcode = X86ISD.OR;
			// clang-format off
			default:
				Runtime.FatalError("unexpected operator!");
			// clang-format on
			}
			numOperands = 2;
		case X86ISD.ADD, X86ISD.SUB, X86ISD.OR, X86ISD.XOR, X86ISD.AND:
			return SDValue(op.mNode, 1);
		case ISD.SSUBO, ISD.USUBO:
			// /USUBO/SSUBO will become a X86ISD::SUB and we can use its Z flag.
			let vts = dag.GetVTList(op.Type, MVT.i32);
			return dag.GetNode(X86ISD.SUB, loc, vts, op.mNode[0], op.mNode[1]).GetValue(1);
		default:
			break;
		}
		if (opcode == 0)
		{
			// Emit a CMP with 0, which is the TEST pattern.
			return dag.GetNode(X86ISD.CMP, loc, MVT.i32, op, dag.GetConstant(0, loc, op.Type));
		}
		let vts = dag.GetVTList(op.Type, MVT.i32);
		let ops = scope List<SDValue>();
		for (int i < numOperands)
			ops.Add(op[i]);
		let newValue = dag.GetNode(opcode, loc, vts, ops);
		dag.ReplaceAllUsesOfValueWith(SDValue(op.mNode, 0), newValue);
		return SDValue(newValue.mNode, 1);
	}

	/// Emit nodes that will be selected as "cmp Op0,Op1", or something
	/// equivalent.
	static SDValue EmitCmp(SDValue op0, SDValue op1, int x86cc, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		var op0;
		var op1;
		if (SDPattern.IsNullConstant(op1))
			return EmitTest(op0, x86cc, loc, dag, subtarget);
		var cmpVT = op0.Type;
		// Only promote the compare up to I32 if it is a 16 bit operation
		// with an immediate. 16 bit immediates are to be avoided unless the target
		// isn't slowed down by length changing prefixes, we're optimizing for
		// codesize or the comparison is with a folded load.
		if ((cmpVT == MVT.i16) && !subtarget.HasFastImm16 && !X86ISelHelpers.MayFoldLoad(op0, subtarget) && !X86ISelHelpers.MayFoldLoad(op1, subtarget) &&
			!dag.mMF.mSource.HasMinSize)
		{
			let cOp0 = op0.mNode as ConstantSDNode;
			let cOp1 = op1.mNode as ConstantSDNode;
			// Don't do this if the immediate can fit in 8-bits.
			if (((cOp0 != null) && !cOp0.APIntValue.IsSignedIntN(8)) || ((cOp1 != null) && !cOp1.APIntValue.IsSignedIntN(8)))
			{
				int32 extendOp = IsX86CCSigned(x86cc) ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
				if ((x86cc == X86.COND_E) || (x86cc == X86.COND_NE))
				{
					// For equality comparisons try to use SIGN_EXTEND if the input was
					// truncate from something with enough sign bits.
					if (op0.Opcode == ISD.TRUNCATE)
					{
						if (dag.ComputeMaxSignificantBits(op0[0]) <= 16)
							extendOp = ISD.SIGN_EXTEND;
					}
					else if (op1.Opcode == ISD.TRUNCATE)
					{
						if (dag.ComputeMaxSignificantBits(op1[0]) <= 16)
							extendOp = ISD.SIGN_EXTEND;
					}
				}
				cmpVT = MVT.i32;
				op0 = dag.GetNode(extendOp, loc, cmpVT, op0);
				op1 = dag.GetNode(extendOp, loc, cmpVT, op1);
			}
		}
		// Try to shrink i64 compares if the input has enough zero bits.
		if ((cmpVT == MVT.i64) && !IsX86CCSigned(x86cc) && op0.HasOneUse && dag.MaskedValueIsZero(op1, APInt.HighBitsSet(64, 32)) &&
			dag.MaskedValueIsZero(op0, APInt.HighBitsSet(64, 32)))
		{
			cmpVT = MVT.i32;
			op0 = dag.GetNode(ISD.TRUNCATE, loc, cmpVT, op0);
			op1 = dag.GetNode(ISD.TRUNCATE, loc, cmpVT, op1);
		}
		// Try to shrink all i64 compares if the inputs are representable as signed
		// i32.
		if ((cmpVT == MVT.i64) && op0.HasOneUse && (dag.ComputeNumSignBits(op1) > 32) && (dag.ComputeNumSignBits(op0) > 32))
		{
			cmpVT = MVT.i32;
			op0 = dag.GetNode(ISD.TRUNCATE, loc, cmpVT, op0);
			op1 = dag.GetNode(ISD.TRUNCATE, loc, cmpVT, op1);
		}
		// 0-x == y --> x+y == 0
		// 0-x != y --> x+y != 0
		if ((op0.Opcode == ISD.SUB) && SDPattern.IsNullConstant(op0[0]) && op0.HasOneUse && ((x86cc == X86.COND_E) || (x86cc == X86.COND_NE)))
		{
			let vts = dag.GetVTList(cmpVT, MVT.i32);
			let add = dag.GetNode(X86ISD.ADD, loc, vts, op0[1], op1);
			return add.GetValue(1);
		}
		// x == 0-y --> x+y == 0
		// x != 0-y --> x+y != 0
		if ((op1.Opcode == ISD.SUB) && SDPattern.IsNullConstant(op1[0]) && op1.HasOneUse && ((x86cc == X86.COND_E) || (x86cc == X86.COND_NE)))
		{
			let vts = dag.GetVTList(cmpVT, MVT.i32);
			let add = dag.GetNode(X86ISD.ADD, loc, vts, op0, op1[1]);
			return add.GetValue(1);
		}
		// If we already have an XOR of the ops, use that to check for equality.
		// Else use SUB instead of CMP to enable CSE between SUB and CMP.
		int32 x86Opc = X86ISD.SUB;
		if (((x86cc == X86.COND_E) || (x86cc == X86.COND_NE)) && (dag.DoesNodeExist(ISD.XOR, dag.GetVTList(cmpVT), SDValue[?](op0, op1)) ||
			dag.DoesNodeExist(ISD.XOR, dag.GetVTList(cmpVT), SDValue[?](op1, op0))))
			x86Opc = X86ISD.XOR;
		let vts = dag.GetVTList(cmpVT, MVT.i32);
		let cmpOp = dag.GetNode(x86Opc, loc, vts, op0, op1);
		return cmpOp.GetValue(1);
	}

	/// Lower SDIV as SDIV
	/// Only perform this transform if CMOV is supported otherwise the select
	/// below will become a branch.
	/// fold (sdiv X, pow2)
	/// FIXME: Support i8.
	/// If the divisor is 2 or -2, the default expansion is better.
	/// isSigned
	/// Result of 'and' is compared against zero. Change to a BT node if possible.
	/// Returns the BT node and the condition code needed to use it.
	static SDValue LowerAndToBT(SDValue and, CondCode cc, SDLoc loc, SelectionDAG dag, ref int x86cc)
	{
		var cc;
		var op0 = and[0];
		var op1 = and[1];
		if (op0.Opcode == ISD.TRUNCATE)
			op0 = op0[0];
		if (op1.Opcode == ISD.TRUNCATE)
			op1 = op1[0];
		SDValue src = default;
		SDValue bitNo = default;
		if (op1.Opcode == ISD.SHL)
			Swap!(ref op0, ref op1);
		if (op0.Opcode == ISD.SHL)
		{
			if (SDPattern.IsOneConstant(op0[0]))
			{
				// If we looked past a truncate, check that it's only truncating away
				// known zeros.
				int bitWidth = op0.Bits;
				int andBitWidth = and.Bits;
				if (bitWidth > andBitWidth)
				{
					let known = dag.ComputeKnownBits(op0);
					if (known.CountMinLeadingZeros < (bitWidth - andBitWidth))
						return default;
				}
				src = op1;
				bitNo = op0[1];
			}
		}
		else if (op1.Opcode == ISD.Constant)
		{
			let andRHS = (ConstantSDNode)op1.mNode;
			let andRHSVal = andRHS.ZExtValue;
			let andLHS = op0;
			if ((andRHSVal == 1) && (andLHS.Opcode == ISD.SRL))
			{
				src = andLHS[0];
				bitNo = andLHS[1];
			}
			else
			{
				// Use BT if the immediate can't be encoded in a TEST instruction or we
				// are optimizing for size and the immedaite won't fit in a byte.
				let optForSize = dag.ShouldOptForSize;
				if ((!MathExtras.IsUIntN(32, andRHSVal) || (optForSize && !MathExtras.IsUIntN(8, andRHSVal))) && MathExtras.IsPowerOf2(andRHSVal))
				{
					src = andLHS;
					bitNo = dag.GetConstant((uint64)MathExtras.Log2Ceil(andRHSVal), loc, src.Type);
				}
			}
		}
		// No patterns found, give up.
		if (src.mNode == null)
			return default;
		// Remove any bit flip.
		if (SDPattern.IsBitwiseNot(src))
		{
			src = src[0];
			cc = (cc == CondCode.SETEQ) ? CondCode.SETNE : CondCode.SETEQ;
		}
		// Attempt to create the X86ISD::BT node.
		let bt = GetBT(src, bitNo, loc, dag);
		if (bt.IsValid)
		{
			x86cc = (cc == CondCode.SETEQ) ? X86.COND_AE : X86.COND_B;
			return bt;
		}
		return default;
	}

	/// Check if pre-AVX condcode can be performed by a single FCMP op.
	static bool CheapX86FSETCCSSE(CondCode setCCOpcode) => (setCCOpcode != CondCode.SETONE) && (setCCOpcode != CondCode.SETUEQ);
}
