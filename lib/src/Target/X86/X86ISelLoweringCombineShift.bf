// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (combines of multiplications and shifts)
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
	static SDValue CombineShiftToPMULH(SDNode n, SelectionDAG dag, SDLoc loc, X86Subtarget subtarget)
	{
		if (!subtarget.HasSSE2)
			return default;
		// Input type should be at least vXi32.
		let type = n.GetType(0);
		if (!type.IsVector || (type.Scalar.Bits < 32))
			return default;
		// The operation must be a multiply shifted right by 16.
		SDValue lhs = default;
		SDValue rhs = default;
		if (!SDMatch(n[1], m_SpecificInt(16)) || !SDMatch(n[0], m_OneUse(m_Mul(m_Value(ref lhs), m_Value(ref rhs)))))
			return default;
		int32 extOpc = lhs.Opcode;
		if (((extOpc != ISD.SIGN_EXTEND) && (extOpc != ISD.ZERO_EXTEND)) || (rhs.Opcode != extOpc))
			return default;
		// Peek through the extends.
		lhs = lhs[0];
		rhs = rhs[0];
		// Ensure the input types match.
		let mulVT = lhs.Type;
		if ((mulVT.Scalar != MVT.i16) || (rhs.Type != mulVT))
			return default;
		int32 opc = (extOpc == ISD.SIGN_EXTEND) ? ISD.MULHS : ISD.MULHU;
		let mulh = dag.GetNode(opc, loc, mulVT, lhs, rhs);
		extOpc = (n.mOpcode == ISD.SRA) ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
		return dag.GetNode(extOpc, loc, type, mulh);
	}

	static SDValue CombineShiftLeft(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let n0 = n[0];
		var n1 = n[1];
		let n1c = n1.mNode as ConstantSDNode;
		let type = n0.Type;
		int eltSizeInBits = type.ScalarBits;
		SDLoc loc = n;
		// Exploits AVX2 VSHLV/VSRLV instructions for efficient unsigned vector shifts
		// with out-of-bounds clamping.
		if ((n0.Opcode == ISD.VSELECT) && SupportedVectorVarShift(type, subtarget, ISD.SHL))
		{
			let cond = n0[0];
			let n00 = n0[1];
			let n01 = n0[2];
			// fold shl(select(icmp_ult(amt,BW),x,0),amt) -> avx2 psllv(x,amt)
			if (SDPattern.IsConstantSplatVectorAllZeros(n01.mNode) && SDMatch(cond, m_SetCC(m_Specific(n1), m_SpecificInt((uint64)eltSizeInBits),
				m_SpecificCondCode(CondCode.SETULT))))
				return dag.GetNode(X86ISD.VSHLV, loc, type, n00, n1);
			// fold shl(select(icmp_uge(amt,BW),0,x),amt) -> avx2 psllv(x,amt)
			if (SDPattern.IsConstantSplatVectorAllZeros(n00.mNode) && SDMatch(cond, m_SetCC(m_Specific(n1), m_SpecificInt((uint64)eltSizeInBits),
				m_SpecificCondCode(CondCode.SETUGE))))
				return dag.GetNode(X86ISD.VSHLV, loc, type, n01, n1);
		}
		// fold (shl (and (setcc_c), c1), c2) -> (and setcc_c, (c1 << c2))
		// since the result of setcc_c is all zero's or all ones.
		if (type.IsInteger && !type.IsVector && (n1c != null) && (n0.Opcode == ISD.AND) && (n0[1].Opcode == ISD.Constant))
		{
			let n00 = n0[0];
			var mask = n0.GetConstantOperandAPInt(1);
			mask = mask << (int)n1c.ZExtValue;
			var maskOK = false;
			// We can handle cases concerning bit-widening nodes containing setcc_c if
			// we carefully interrogate the mask to make sure we are semantics
			// preserving.
			// The transform is not safe if the result of C1 << C2 exceeds the bitwidth
			// of the underlying setcc_c operation if the setcc_c was zero extended.
			// Consider the following example:
			//   zext(setcc_c)                 -> i32 0x0000FFFF
			//   c1                            -> i32 0x0000FFFF
			//   c2                            -> i32 0x00000001
			//   (shl (and (setcc_c), c1), c2) -> i32 0x0001FFFE
			//   (and setcc_c, (c1 << c2))     -> i32 0x0000FFFE
			if (n00.Opcode == X86ISD.SETCC_CARRY)
				maskOK = true;
			else if ((n00.Opcode == ISD.SIGN_EXTEND) && (n00[0].Opcode == X86ISD.SETCC_CARRY))
				maskOK = true;
			else if (((n00.Opcode == ISD.ZERO_EXTEND) || (n00.Opcode == ISD.ANY_EXTEND)) && (n00[0].Opcode == X86ISD.SETCC_CARRY))
				maskOK = mask.IsIntN(n00[0].Bits);
			if (maskOK && (mask != 0))
				return dag.GetNode(ISD.AND, loc, type, n00, dag.GetConstant(mask, loc, type));
		}
		return default;
	}

	static SDValue CombineShiftRightArithmetic(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n0.Type;
		int size = type.Bits;
		SDLoc loc = n;
		let v = CombineShiftToPMULH(n, dag, loc, subtarget);
		if (v.IsValid)
			return v;
		// fold sra(x,umin(amt,bw-1)) -> avx2 psrav(x,amt)
		if (SupportedVectorVarShift(type, subtarget, ISD.SRA))
		{
			SDValue shrAmtVal = default;
			if (SDMatch(n1, m_UMin(m_Value(ref shrAmtVal), m_SpecificInt((uint64)(type.ScalarBits - 1)))))
				return dag.GetNode(X86ISD.VSRAV, loc, type, n0, shrAmtVal);
		}
		// fold (SRA (SHL X, ShlConst), SraConst)
		// into (SHL (sext_in_reg X), ShlConst - SraConst)
		//   or (sext_in_reg X)
		//   or (SRA (sext_in_reg X), SraConst - ShlConst)
		// depending on relation between SraConst and ShlConst.
		// We only do this if (Size - ShlConst) is equal to 8, 16 or 32. That allows
		// us to do the sext_in_reg from corresponding bit.
		// sexts in X86 are MOVs. The MOVs have the same code size
		// as above SHIFTs (only SHIFT on 1 has lower code size).
		// However the MOVs have 2 advantages to a SHIFT:
		// 1. MOVs can write to a register that differs from source
		// 2. MOVs accept memory operands
		if (type.IsVector || (n1.Opcode != ISD.Constant) || (n0.Opcode != ISD.SHL) || !n0.HasOneUse || (n0[1].Opcode != ISD.Constant))
			return default;
		let n00 = n0[0];
		let n01 = n0[1];
		let shlConst = n01.mNode.AsAPIntValue;
		let sraConst = n1.mNode.AsAPIntValue;
		let cvt = n1.Type;
		if (cvt != n01.Type)
			return default;
		if (sraConst.IsNegative)
			return default;
		for (let svt in MVT[?](MVT.i8, MVT.i16, MVT.i32))
		{
			int shiftSize = svt.Bits;
			// Only deal with (Size - ShlConst) being equal to 8, 16 or 32.
			if ((shiftSize >= size) || (shlConst != ((uint64)(size - shiftSize))))
				continue;
			let nn = dag.GetNode(ISD.SIGN_EXTEND_INREG, loc, type, n00, dag.GetValueType(svt));
			if ((sraConst == shlConst))
				return nn;
			if (sraConst.ULt(shlConst))
				return dag.GetNode(ISD.SHL, loc, type, nn, dag.GetConstant(shlConst - sraConst, loc, cvt));
			return dag.GetNode(ISD.SRA, loc, type, nn, dag.GetConstant(sraConst - shlConst, loc, cvt));
		}
		return default;
	}

	static SDValue CombineShiftRightLogical(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let n0 = n[0];
		var n1 = n[1];
		let type = n0.Type;
		int eltSizeInBits = type.ScalarBits;
		SDLoc loc = n;
		let v = CombineShiftToPMULH(n, dag, loc, subtarget);
		if (v.IsValid)
			return v;
		// Exploits AVX2 VSHLV/VSRLV instructions for efficient unsigned vector shifts
		// with out-of-bounds clamping.
		if ((n0.Opcode == ISD.VSELECT) && SupportedVectorVarShift(type, subtarget, ISD.SRL))
		{
			let cond = n0[0];
			let n00 = n0[1];
			let n01 = n0[2];
			// fold srl(select(icmp_ult(amt,BW),x,0),amt) -> avx2 psrlv(x,amt)
			if (SDPattern.IsConstantSplatVectorAllZeros(n01.mNode) && SDMatch(cond, m_SetCC(m_Specific(n1), m_SpecificInt((uint64)eltSizeInBits),
				m_SpecificCondCode(CondCode.SETULT))))
				return dag.GetNode(X86ISD.VSRLV, loc, type, n00, n1);
			// fold srl(select(icmp_uge(amt,BW),0,x),amt) -> avx2 psrlv(x,amt)
			if (SDPattern.IsConstantSplatVectorAllZeros(n00.mNode) && SDMatch(cond, m_SetCC(m_Specific(n1), m_SpecificInt((uint64)eltSizeInBits),
				m_SpecificCondCode(CondCode.SETUGE))))
				return dag.GetNode(X86ISD.VSRLV, loc, type, n01, n1);
		}
		// Only do this on the last DAG combine as it can interfere with other
		// combines.
		if (!dci.IsAfterLegalizeDAG)
			return default;
		// Try to improve a sequence of srl (and X, C1), C2 by inverting the order.
		// TODO: This is a generic DAG combine that became an x86-only combine to
		// avoid shortcomings in other folds such as bswap, bit-test ('bt'), and
		// and-not ('andn').
		if ((n0.Opcode != ISD.AND) || !n0.HasOneUse)
			return default;
		let shiftC = n1.mNode as ConstantSDNode;
		let andC = n0[1].mNode as ConstantSDNode;
		if ((shiftC == null) || (andC == null))
			return default;
		// If we can shrink the constant mask below 8-bits or 32-bits, then this
		// transform should reduce code size. It may also enable secondary transforms
		// from improved known-bits analysis or instruction selection.
		let maskVal = andC.APIntValue;
		// If this can be matched by a zero extend, don't optimize.
		if (maskVal.IsMask)
		{
			let to = maskVal.CountTrailingOnes();
			if ((to >= 8) && MathExtras.IsPowerOf2((uint32)to))
				return default;
		}
		let newMaskVal = maskVal.LShr(shiftC.APIntValue);
		let oldMaskSize = maskVal.SignificantBits;
		let newMaskSize = newMaskVal.SignificantBits;
		if (((oldMaskSize > 8) && (newMaskSize <= 8)) || ((oldMaskSize > 32) && (newMaskSize <= 32)))
		{
			// srl (and X, AndC), ShiftC --> and (srl X, ShiftC), (AndC >> ShiftC)
			let newMask = dag.GetConstant(newMaskVal, loc, type);
			let newShift = dag.GetNode(ISD.SRL, loc, type, n0[0], n1);
			return dag.GetNode(ISD.AND, loc, type, newShift, newMask);
		}
		return default;
	}

	static SDValue CombineHorizOpWithShuffle(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		int32 opcode = n.mOpcode;
		SDLoc loc = n;
		let type = n.GetType(0);
		let n0 = n[0];
		let n1 = n[1];
		let srcVT = n0.Type;
		let bc0 = n.IsOnlyUserOf(n0.mNode) ? SDPattern.PeekThroughOneUseBitcasts(n0) : n0;
		let bc1 = n.IsOnlyUserOf(n1.mNode) ? SDPattern.PeekThroughOneUseBitcasts(n1) : n1;
		// Attempt to fold HOP(LOSUBVECTOR(SHUFFLE(X)),HISUBVECTOR(SHUFFLE(X)))
		// to SHUFFLE(HOP(LOSUBVECTOR(X),HISUBVECTOR(X))), this is mainly for
		// truncation trees that help us avoid lane crossing shuffles.
		// TODO: There's a lot more we can do for PACK/HADD style shuffle combines.
		// TODO: We don't handle vXf64 shuffles yet.
		if (type.Is128BitVector && (srcVT.ScalarBits <= 32))
		{
			let bcSrc = GetSplitVectorSrc(bc0, bc1, false);
			if (bcSrc.IsValid)
			{
				let shuffleOps = scope List<SDValue>();
				let shuffleMask = scope List<int32>();
				let scaledMask = scope List<int32>();
				let vec = SDPattern.PeekThroughBitcasts(bcSrc);
				if (GetTargetShuffleInputs(vec, shuffleOps, shuffleMask, dag))
				{
					ResolveTargetShuffleInputsAndMask(shuffleOps, shuffleMask);
					// To keep the HOP LHS/RHS coherency, we must be able to scale the unary
					// shuffle to a v4X64 width - we can probably relax this in the future.
					if (!IsAnyZero(shuffleMask) && (shuffleOps.Count == 1) && shuffleOps[0].Type.Is256BitVector && ScaleShuffleElements(shuffleMask, 4, scaledMask))
					{
						SDValue lo = default;
						SDValue hi = default;
						let shufVT = type.IsFloatingPoint ? MVT.v4f32 : MVT.v4i32;
						(lo, hi) = dag.SplitVector(shuffleOps[0], loc);
						lo = dag.GetBitcast(srcVT, lo);
						hi = dag.GetBitcast(srcVT, hi);
						var res = dag.GetNode(opcode, loc, type, lo, hi);
						res = dag.GetBitcast(shufVT, res);
						res = dag.GetVectorShuffle(shufVT, loc, res, res, scaledMask);
						return dag.GetBitcast(type, res);
					}
				}
			}
		}
		// Attempt to fold HOP(SHUFFLE(X,Y),SHUFFLE(Z,W)) -> SHUFFLE(HOP()).
		if (type.Is128BitVector && (srcVT.ScalarBits <= 32))
		{
			// If either/both ops are a shuffle that can scale to v2x64,
			// then see if we can perform this as a v4x32 post shuffle.
			let ops0 = scope List<SDValue>();
			let ops1 = scope List<SDValue>();
			let mask0 = scope List<int32>();
			let mask1 = scope List<int32>();
			let scaledMask0 = scope List<int32>();
			let scaledMask1 = scope List<int32>();
			let isShuf0 = GetTargetShuffleInputs(bc0, ops0, mask0, dag) && !IsAnyZero(mask0) && ScaleShuffleElements(mask0, 2, scaledMask0) &&
				AllOf(ops0, scope (op) => op.Bits == 128);
			let isShuf1 = GetTargetShuffleInputs(bc1, ops1, mask1, dag) && !IsAnyZero(mask1) && ScaleShuffleElements(mask1, 2, scaledMask1) &&
				AllOf(ops1, scope (op) => op.Bits == 128);
			if (isShuf0 || isShuf1)
			{
				if (!isShuf0)
				{
					ops0..Clear().Add((bc0));
					scaledMask0..Clear().AddRange(int32[?](0, 1));
				}
				if (!isShuf1)
				{
					ops1..Clear().Add((bc1));
					scaledMask1..Clear().AddRange(int32[?](0, 1));
				}
				SDValue lhs = default;
				SDValue rhs = default;
				int32[?] postShuffle = .(-1, -1, -1, -1);
				bool FindShuffleOpAndIdx(int m, ref int32 idx, Span<SDValue> ops)
				{
					if (m < 0)
						return true;
					idx = (int32)(m % 2);
					let src = ops[m / 2];
					if (!lhs.IsValid || (lhs == src))
					{
						lhs = src;
						return true;
					}
					if (!rhs.IsValid || (rhs == src))
					{
						idx += 2;
						rhs = src;
						return true;
					}
					return false;
				}
				if (FindShuffleOpAndIdx(scaledMask0[0], ref postShuffle[0], ops0) && FindShuffleOpAndIdx(scaledMask0[1], ref postShuffle[1], ops0) &&
					FindShuffleOpAndIdx(scaledMask1[0], ref postShuffle[2], ops1) && FindShuffleOpAndIdx(scaledMask1[1], ref postShuffle[3], ops1))
				{
					lhs = dag.GetBitcast(srcVT, lhs);
					rhs = dag.GetBitcast(srcVT, rhs.IsValid ? rhs : lhs);
					let shufVT = type.IsFloatingPoint ? MVT.v4f32 : MVT.v4i32;
					var res = dag.GetNode(opcode, loc, type, lhs, rhs);
					res = dag.GetBitcast(shufVT, res);
					res = dag.GetVectorShuffle(shufVT, loc, res, res, postShuffle);
					return dag.GetBitcast(type, res);
				}
			}
		}
		// Attempt to fold HOP(SHUFFLE(X,Y),SHUFFLE(X,Y)) -> SHUFFLE(HOP(X,Y)).
		if (type.Is256BitVector && subtarget.HasInt256)
		{
			let mask0 = scope List<int32>();
			let mask1 = scope List<int32>();
			let ops0 = scope List<SDValue>();
			let ops1 = scope List<SDValue>();
			let scaledMask0 = scope List<int32>();
			let scaledMask1 = scope List<int32>();
			if (GetTargetShuffleInputs(bc0, ops0, mask0, dag) && !IsAnyZero(mask0) && GetTargetShuffleInputs(bc1, ops1, mask1, dag) && !IsAnyZero(mask1) &&
				!ops0.IsEmpty && !ops1.IsEmpty && AllOf(ops0, scope (op) => op.Type.Is256BitVector) && AllOf(ops1, scope (op) => op.Type.Is256BitVector) &&
				ScaleShuffleElements(mask0, 2, scaledMask0) && ScaleShuffleElements(mask1, 2, scaledMask1))
			{
				let op00 = SDPattern.PeekThroughBitcasts(ops0.Front);
				var op10 = SDPattern.PeekThroughBitcasts(ops1.Front);
				let op01 = SDPattern.PeekThroughBitcasts(ops0.Back);
				var op11 = SDPattern.PeekThroughBitcasts(ops1.Back);
				if ((op00 == op11) && (op01 == op10))
				{
					Swap!(ref op10, ref op11);
					ShuffleVectorSDNode.CommuteMask(scaledMask1);
				}
				if ((op00 == op10) && (op01 == op11))
				{
					int32[?] map = .(0, 2, 1, 3);
					int32[?] shuffleMask = .(scaledMask0[0], scaledMask1[0], scaledMask0[1], scaledMask1[1]);
					for (var m in ref shuffleMask)
					{
						if (0 <= m)
							m = map[m];
					}
					let shufVT = type.IsFloatingPoint ? MVT.v4f64 : MVT.v4i64;
					var res = dag.GetNode(opcode, loc, type, dag.GetBitcast(srcVT, op00), dag.GetBitcast(srcVT, op01));
					res = dag.GetBitcast(shufVT, res);
					res = dag.GetVectorShuffle(shufVT, loc, res, res, shuffleMask);
					return dag.GetBitcast(type, res);
				}
			}
		}
		return default;
	}

	static SDValue CombineVectorPack(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		int32 opcode = n.mOpcode;
		let type = n.GetType(0);
		let n0 = n[0];
		let n1 = n[1];
		let numDstElts = type.Count;
		int dstBitsPerElt = type.ScalarBits;
		int srcBitsPerElt = 2 * dstBitsPerElt;
		let isSigned = X86ISD.PACKSS == opcode;
		// Constant Folding.
		APInt undefElts0 = default;
		APInt undefElts1 = default;
		let eltBits0 = scope List<APInt>();
		let eltBits1 = scope List<APInt>();
		if ((n0.IsUndef || n.IsOnlyUserOf(n0.mNode)) && (n1.IsUndef || n.IsOnlyUserOf(n1.mNode)) &&
			GetTargetConstantBitsFromNode(n0, srcBitsPerElt, ref undefElts0, eltBits0, true, true) &&
			GetTargetConstantBitsFromNode(n1, srcBitsPerElt, ref undefElts1, eltBits1, true, true))
		{
			int numLanes = type.Bits / 128;
			int numSrcElts = numDstElts / 2;
			int numDstEltsPerLane = numDstElts / numLanes;
			int numSrcEltsPerLane = numSrcElts / numLanes;
			var undefs = APInt(numDstElts, 0);
			let bits = scope List<APInt>()..Resize(numDstElts, APInt.Zero(dstBitsPerElt));
			for (int lane = 0; lane != numLanes; ++lane)
			{
				for (int elt = 0; elt != numDstEltsPerLane; ++elt)
				{
					int srcIdx = (lane * numSrcEltsPerLane) + (elt % numSrcEltsPerLane);
					let undefElts = (elt >= numSrcEltsPerLane) ? undefElts1 : undefElts0;
					let eltBits = (elt >= numSrcEltsPerLane) ? eltBits1 : eltBits0;
					if (undefElts[srcIdx])
					{
						undefs.SetBit((lane * numDstEltsPerLane) + elt);
						continue;
					}
					var val = ref eltBits[srcIdx];
					if (isSigned)
					{
						// PACKSS: Truncate signed value with signed saturation.
						// Source values less than dst minint are saturated to minint.
						// Source values greater than dst maxint are saturated to maxint.
						val = val.TruncSSat(dstBitsPerElt);
					}
					else
					{
						// PACKUS: Truncate signed value with unsigned saturation.
						// Source values less than zero are saturated to zero.
						// Source values greater than dst maxuint are saturated to maxuint.
						// NOTE: This is different from APInt::truncUSat.
						if (val.IsIntN(dstBitsPerElt))
							val = val.Trunc(dstBitsPerElt);
						else if (val.IsNegative)
							val = APInt.Zero(dstBitsPerElt);
						else
							val = APInt.AllOnes(dstBitsPerElt);
					}
					bits[(lane * numDstEltsPerLane) + elt] = val;
				}
			}
			return GetConstVector(bits, undefs, type.Simple, dag, n);
		}
		// Try to fold PACK(SHUFFLE(),SHUFFLE()) -> SHUFFLE(PACK()).
		let v = CombineHorizOpWithShuffle(n, dag, subtarget);
		if (v.IsValid)
			return v;
		// Try to fold PACKSS(NOT(X),NOT(Y)) -> NOT(PACKSS(X,Y)).
		// Currently limit this to allsignbits cases only.
		if (isSigned && (n0.IsUndef || (dag.ComputeNumSignBits(n0) == srcBitsPerElt)) && (n1.IsUndef || (dag.ComputeNumSignBits(n1) == srcBitsPerElt)))
		{
			let not0 = n0.IsUndef ? n0 : IsNOT(n0, dag);
			let not1 = n1.IsUndef ? n1 : IsNOT(n1, dag);
			if (not0.IsValid && not1.IsValid)
			{
				SDLoc loc = n;
				let srcVT = n0.SimpleType;
				let pack = dag.GetNode(X86ISD.PACKSS, loc, type, dag.GetBitcast(srcVT, not0), dag.GetBitcast(srcVT, not1));
				return dag.GetNot(loc, pack, type);
			}
		}
		// Try to combine a PACKUSWB/PACKSSWB implemented truncate with a regular
		// truncate to create a larger truncate.
		if (subtarget.HasAVX512 && (n0.Opcode == ISD.TRUNCATE) && n1.IsUndef && (type == MVT.v16i8) && (n0[0].Type == MVT.v8i32))
		{
			if ((isSigned && (dag.ComputeNumSignBits(n0) > 8)) || (!isSigned && dag.MaskedValueIsZero(n0, APInt.HighBitsSet(16, 8))))
			{
				if (subtarget.HasVLX)
					return dag.GetNode(X86ISD.VTRUNC, n, type, n0[0]);
				// Widen input to v16i32 so we can truncate that.
				SDLoc loc = n;
				let concat = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v16i32, n0[0], dag.GetUndef(MVT.v8i32));
				return dag.GetNode(ISD.TRUNCATE, n, type, concat);
			}
		}
		// Try to fold PACK(EXTEND(X),EXTEND(Y)) -> CONCAT(X,Y) subvectors.
		if (type.Is128BitVector)
		{
			int32 extOpc = isSigned ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
			SDValue src0 = default;
			SDValue src1 = default;
			if ((n0.Opcode == extOpc) && n0[0].Type.Is64BitVector && (n0[0].ScalarBits == dstBitsPerElt))
				src0 = n0[0];
			if ((n1.Opcode == extOpc) && n1[0].Type.Is64BitVector && (n1[0].ScalarBits == dstBitsPerElt))
				src1 = n1[0];
			if ((src0.IsValid || n0.IsUndef) && (src1.IsValid || n1.IsUndef))
			{
				src0 = src0.IsValid ? src0 : dag.GetUndef(src1.Type);
				src1 = src1.IsValid ? src1 : dag.GetUndef(src0.Type);
				return dag.GetNode(ISD.CONCAT_VECTORS, n, type, src0, src1);
			}
			// Try again with pack(*_extend_vector_inreg, undef).
			int32 vecInRegOpc = isSigned ? ISD.SIGN_EXTEND_VECTOR_INREG : ISD.ZERO_EXTEND_VECTOR_INREG;
			if ((n0.Opcode == vecInRegOpc) && n1.IsUndef && (n0[0].ScalarBits < dstBitsPerElt))
				return GetEXTENDVECTORINREG(extOpc, n, type, n0[0], dag);
		}
		// Attempt to combine as shuffle.
		let op = SDValue(n, 0);
		let res = CombineX86ShufflesRecursively(op, dag, subtarget);
		if (res.IsValid)
			return res;
		return default;
	}

	static SDValue CombineVectorHADDSUB(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		if (!ShouldUseHorizontalOp(true, dag, subtarget))
		{
			let type = n.GetSimpleType(0);
			let lhs = n[0];
			let rhs = n[1];
			// HOP(HOP'(X,X),HOP'(Y,Y)) -> HOP(PERMUTE(HOP'(X,Y)),PERMUTE(HOP'(X,Y)).
			if ((lhs != rhs) && (lhs.Opcode == n.mOpcode) && (lhs.Opcode == rhs.Opcode) && (lhs.Type == rhs.Type) && n.IsOnlyUserOf(lhs.mNode) &&
				n.IsOnlyUserOf(rhs.mNode))
			{
				let lhs0 = lhs[0];
				let lhs1 = lhs[1];
				let rhs0 = rhs[0];
				let rhs1 = rhs[1];
				if (((lhs0 == lhs1) || lhs0.IsUndef || lhs1.IsUndef) && ((rhs0 == rhs1) || rhs0.IsUndef || rhs1.IsUndef))
				{
					SDLoc loc = n;
					var res = dag.GetNode(lhs.Opcode, loc, lhs.Type, lhs0.IsUndef ? lhs1 : lhs0, rhs0.IsUndef ? rhs1 : rhs0);
					let shufVT = MVT.Vector(MVT.i32, type.Bits / 32);
					res = dag.GetBitcast(shufVT, res);
					let newLHS = dag.GetNode(X86ISD.PSHUFD, loc, shufVT, res, GetV4X86ShuffleImm8ForMask(int32[?](0, 1, 0, 1), loc, dag));
					let newRHS = dag.GetNode(X86ISD.PSHUFD, loc, shufVT, res, GetV4X86ShuffleImm8ForMask(int32[?](2, 3, 2, 3), loc, dag));
					return dag.GetNode(n.mOpcode, loc, type, dag.GetBitcast(type, newLHS), dag.GetBitcast(type, newRHS));
				}
			}
		}
		// Try to fold HOP(SHUFFLE(),SHUFFLE()) -> SHUFFLE(HOP()).
		let v = CombineHorizOpWithShuffle(n, dag, subtarget);
		if (v.IsValid)
			return v;
		return default;
	}

	static SDValue CombineVectorShiftVar(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		let n0 = n[0];
		let n1 = n[1];
		// Shift zero -> zero.
		if (SDPattern.IsBuildVectorAllZeros(n0.mNode))
			return dag.GetConstant(0, n, type);
		// Detect constant shift amounts.
		APInt undefElts = default;
		let eltBits = scope List<APInt>();
		if (GetTargetConstantBitsFromNode(n1, 64, ref undefElts, eltBits, true, false))
		{
			int32 x86Opc = GetTargetVShiftUniformOpcode(n.mOpcode, false);
			return GetTargetVShiftByConstNode(x86Opc, n, type.Simple, n0, eltBits[0].ZExtValue, dag);
		}
		let tli = dag.mTLI;
		let demandedElts = APInt.AllOnes(type.Count);
		if (tli.SimplifyDemandedVectorElts(SDValue(n, 0), demandedElts, dci))
			return SDValue(n, 0);
		return default;
	}

	static SDValue CombineVectorShiftImm(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		int32 opcode = n.mOpcode;
		let logicalShift = (X86ISD.VSHLI == opcode) || (X86ISD.VSRLI == opcode);
		let type = n.GetType(0);
		let n0 = n[0];
		let n1 = n[1];
		int numBitsPerElt = type.ScalarBits;
		// (shift undef, X) -> 0
		if (n0.IsUndef)
			return dag.GetConstant(0, n, type);
		// Out of range logical bit shifts are guaranteed to be zero.
		// Out of range arithmetic bit shifts splat the sign bit.
		int shiftVal = (int)n.GetConstantOperand(1);
		if (shiftVal >= numBitsPerElt)
		{
			if (logicalShift)
				return dag.GetConstant(0, n, type);
			shiftVal = numBitsPerElt - 1;
		}
		// (shift X, 0) -> X
		if (shiftVal == 0)
			return n0;
		// (shift 0, C) -> 0
		if (SDPattern.IsBuildVectorAllZeros(n0.mNode))
			return dag.GetConstant(0, n, type);
		// (VSRAI -1, C) -> -1
		if (!logicalShift && SDPattern.IsBuildVectorAllOnes(n0.mNode))
			return dag.GetAllOnesConstant(n, type);
		SDValue MergeShifts(SDValue x, uint64 amt0, uint64 amt1)
		{
			int newShiftVal = (int)(amt0 + amt1);
			if (newShiftVal >= numBitsPerElt)
			{
				// Out of range logical bit shifts are guaranteed to be zero.
				// Out of range arithmetic bit shifts splat the sign bit.
				if (logicalShift)
					return dag.GetConstant(0, n, type);
				newShiftVal = numBitsPerElt - 1;
			}
			return dag.GetNode(opcode, n, type, n0[0], dag.GetTargetConstant((uint64)newShiftVal, n, MVT.i8));
		}
		// (shift (shift X, C2), C1) -> (shift X, (C1 + C2))
		if (opcode == n0.Opcode)
			return MergeShifts(n0[0], (uint64)shiftVal, n0.GetConstantOperand(1));
		// (shl (add X, X), C) -> (shl X, (C + 1))
		if ((opcode == X86ISD.VSHLI) && (n0.Opcode == ISD.ADD) && (n0[0] == n0[1]))
			return MergeShifts(n0[0], (uint64)shiftVal, 1);
		// We can decode 'whole byte' logical bit shifts as shuffles.
		if (logicalShift && ((shiftVal % 8) == 0))
		{
			let op = SDValue(n, 0);
			let res = CombineX86ShufflesRecursively(op, dag, subtarget);
			if (res.IsValid)
				return res;
		}
		// Attempt to detect an expanded vXi64 SIGN_EXTEND_INREG vXi1 pattern, and
		// convert to a splatted v2Xi32 SIGN_EXTEND_INREG pattern:
		// psrad(pshufd(psllq(X,63),1,1,3,3),31) ->
		// pshufd(psrad(pslld(X,31),31),0,0,2,2).
		if ((opcode == X86ISD.VSRAI) && (numBitsPerElt == 32) && (shiftVal == 31) && (n0.Opcode == X86ISD.PSHUFD) &&
			(n0.GetConstantOperand(1) == (uint64)GetV4X86ShuffleImm(int32[?](1, 1, 3, 3))) && n0.mNode.HasOneUse)
		{
			let bc = SDPattern.PeekThroughOneUseBitcasts(n0[0]);
			if ((bc.Opcode == X86ISD.VSHLI) && (bc.ScalarBits == 64) && (bc.GetConstantOperand(1) == 63))
			{
				SDLoc loc = n;
				var src = bc[0];
				src = dag.GetBitcast(type, src);
				src = dag.GetNode(X86ISD.PSHUFD, loc, type, src, GetV4X86ShuffleImm8ForMask(int32[?](0, 0, 2, 2), loc, dag));
				src = dag.GetNode(X86ISD.VSHLI, loc, type, src, n1);
				src = dag.GetNode(X86ISD.VSRAI, loc, type, src, n1);
				return src;
			}
		}
		SDValue TryConstantFold(SDValue v)
		{
			APInt undefElts = default;
			let eltBits = scope List<APInt>();
			if (!GetTargetConstantBitsFromNode(v, numBitsPerElt, ref undefElts, eltBits, true, true))
				return default;
			// Undef elements need to fold to 0. It's possible SimplifyDemandedBits
			// created an undef input due to no input bits being demanded, but user
			// still expects 0 in other bits.
			let e = eltBits.Count;
			for (int i = 0; i != e; ++i)
			{
				var elt = ref eltBits[i];
				if (undefElts[i])
					elt = APInt.Zero(elt.Width);
				else if (X86ISD.VSHLI == opcode)
					elt <<= shiftVal;
				else if (X86ISD.VSRAI == opcode)
					elt.AshrInPlace(shiftVal);
				else
					elt.LshrInPlace(shiftVal);
			}
			// Reset undef elements since they were zeroed above.
			undefElts = APInt.Zero(undefElts.Width);
			return GetConstVector(eltBits, undefElts, type.Simple, dag, n);
		}
		// Constant Folding.
		if (n.IsOnlyUserOf(n0.mNode))
		{
			let c = TryConstantFold(n0);
			if (c.IsValid)
				return c;
			// Fold (shift (logic X, C2), C1) -> (logic (shift X, C1), (shift C2, C1))
			// Don't break NOT patterns.
			let bc = SDPattern.PeekThroughOneUseBitcasts(n0);
			if (ISD.IsBitwiseLogicOp(bc.Opcode) && bc.mNode.IsOnlyUserOf(bc[1].mNode) && !SDPattern.IsBuildVectorAllOnes(bc[1].mNode))
			{
				let rhs = TryConstantFold(bc[1]);
				if (rhs.IsValid)
				{
					SDLoc loc = n;
					let lhs = dag.GetNode(opcode, loc, type, dag.GetBitcast(type, bc[0]), n1);
					return dag.GetNode(bc.Opcode, loc, type, lhs, rhs);
				}
			}
		}
		let tli = dag.mTLI;
		if (tli.SimplifyDemandedBits(SDValue(n, 0), APInt.AllOnes(numBitsPerElt), dci))
			return SDValue(n, 0);
		return default;
	}

	static SDValue CombineVectorInsert(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		int32 opcode = n.mOpcode;
		let vec = n[0];
		let scl = n[1];
		let idx = n[2];
		// Fold insert_vector_elt(undef, elt, 0) --> scalar_to_vector(elt).
		if ((opcode == ISD.INSERT_VECTOR_ELT) && vec.IsUndef && SDPattern.IsNullConstant(idx))
			return dag.GetNode(ISD.SCALAR_TO_VECTOR, n, type, scl);
		if ((opcode == X86ISD.PINSRB) || (opcode == X86ISD.PINSRW))
		{
			int numBitsPerElt = type.ScalarBits;
			let tli = dag.mTLI;
			if (tli.SimplifyDemandedBits(SDValue(n, 0), APInt.AllOnes(numBitsPerElt), dci))
				return SDValue(n, 0);
		}
		// Attempt to combine insertion patterns to a shuffle.
		if (type.IsSimple && dci.IsAfterLegalizeDAG)
		{
			let op = SDValue(n, 0);
			let res = CombineX86ShufflesRecursively(op, dag, subtarget);
			if (res.IsValid)
				return res;
		}
		return default;
	}

	/// Recognize the distinctive (AND (setcc ...) (setcc ..)) where both setccs
	/// reference the same FP CMP, and rewrite for CMPEQSS and friends. Likewise for
	/// OR -> CMPNEQSS.
	static SDValue CombineCompareEqual(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		int32 opcode = 0;
		// SSE1 supports CMP{eq|ne}SS, and SSE2 added CMP{eq|ne}SD, but
		// we're requiring SSE2 for both.
		if (subtarget.HasSSE2 && IsAndOrOfSetCCs(SDValue(n, 0), ref opcode))
		{
			let n0 = n[0];
			let n1 = n[1];
			let cmp0 = n0[1];
			let cmp1 = n1[1];
			SDLoc loc = n;
			// The SETCCs should both refer to the same CMP.
			if ((cmp0.Opcode != X86ISD.FCMP) || (cmp0 != cmp1))
				return default;
			let cmp00 = cmp0.mNode[0];
			let cmp01 = cmp0.mNode[1];
			let type = cmp00.Type;
			if ((type == MVT.f32) || (type == MVT.f64) || ((type == MVT.f16) && subtarget.HasFP16))
			{
				var expectingFlags = false;
				// Check for any users that want flags:
				for (let u in n.Users)
				{
					if (expectingFlags)
						break;
					switch (u.mOpcode)
					{
					case ISD.CopyToReg, ISD.SIGN_EXTEND, ISD.ZERO_EXTEND, ISD.ANY_EXTEND:
						break;
					default:
						expectingFlags = true;
					}
				}
				if (!expectingFlags)
				{
					var cc0 = (int)n0.GetConstantOperand(0);
					var cc1 = (int)n1.GetConstantOperand(0);
					if ((cc1 == X86.COND_E) || (cc1 == X86.COND_NE))
					{
						let tmp = cc0;
						cc0 = cc1;
						cc1 = tmp;
					}
					if (((cc0 == X86.COND_E) && (cc1 == X86.COND_NP)) || ((cc0 == X86.COND_NE) && (cc1 == X86.COND_P)))
					{
						// FIXME: need symbolic constants for these magic numbers.
						// See X86ATTInstPrinter.cpp:printSSECC().
						int x86cc = (cc0 == X86.COND_E) ? 0 : 4;
						if (subtarget.HasAVX512)
						{
							let fSetCC = dag.GetNode(X86ISD.FSETCCM, loc, MVT.v1i1, cmp00, cmp01, dag.GetTargetConstant((uint64)x86cc, loc, MVT.i8));
							// Need to fill with zeros to ensure the bitcast will produce zeroes
							// for the upper bits. An EXTRACT_ELEMENT here wouldn't guarantee that.
							let ins = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, MVT.v16i1, dag.GetConstant(0, loc, MVT.v16i1), fSetCC, dag.GetVectorIdxConstant(0, loc));
							return dag.GetZExtOrTrunc(dag.GetBitcast(MVT.i16, ins), loc, n.GetSimpleType(0));
						}
						var onesOrZeroesF = dag.GetNode(X86ISD.FSETCC, loc, cmp00.Type, cmp00, cmp01, dag.GetTargetConstant((uint64)x86cc, loc, MVT.i8));
						let is64BitFP = cmp00.Type == MVT.f64;
						var intVT = is64BitFP ? MVT.i64 : MVT.i32;
						if (is64BitFP && !subtarget.Is64Bit)
						{
							// On a 32-bit target, we cannot bitcast the 64-bit float to a
							// 64-bit integer, since that's not a legal type. Since
							// OnesOrZeroesF is all ones or all zeroes, we don't need all the
							// bits, but can do this little dance to extract the lowest 32 bits
							// and work with those going forward.
							let vector64 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v2f64, onesOrZeroesF);
							let vector32 = dag.GetBitcast(MVT.v4f32, vector64);
							onesOrZeroesF = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.f32, vector32, dag.GetVectorIdxConstant(0, loc));
							intVT = MVT.i32;
						}
						let onesOrZeroesI = dag.GetBitcast(intVT, onesOrZeroesF);
						let anDed = dag.GetNode(ISD.AND, loc, intVT, onesOrZeroesI, dag.GetConstant(1, loc, intVT));
						let oneBitOfTruth = dag.GetNode(ISD.TRUNCATE, loc, MVT.i8, anDed);
						return oneBitOfTruth;
					}
				}
			}
		}
		return default;
	}

	/// Try to fold: (and (xor X, -1), Y) -> (andnp X, Y).
	static SDValue CombineAndNotIntoANDNP(SDNode n, SDLoc loc, SelectionDAG dag)
	{
		let type = n.GetSimpleType(0);
		if (!type.Is128BitVector && !type.Is256BitVector && !type.Is512BitVector)
			return default;
		SDValue x = default;
		SDValue y = default;
		let n0 = n[0];
		let n1 = n[1];
		let not = IsNOT(n0, dag);
		if (not.IsValid)
		{
			x = not;
			y = n1;
		}
		else
		{
			let not = IsNOT(n1, dag);
			if (not.IsValid)
			{
				x = not;
				y = n0;
			}
			else
				return default;
		}
		x = dag.GetBitcast(type, x);
		y = dag.GetBitcast(type, y);
		return dag.GetNode(X86ISD.ANDNP, loc, type, x, y);
	}

	/// Try to fold:
	///   and (vector_shuffle<Z,...,Z>
	///            (insert_vector_elt undef, (xor X, -1), Z), undef), Y
	///   ->
	///   andnp (vector_shuffle<Z,...,Z>
	///              (insert_vector_elt undef, X, Z), undef), Y
	static SDValue CombineAndShuffleNot(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		// Do not split 256 and 512 bit vectors with SSE2 as they overwrite original
		// value and require extra moves.
		if (!((type.Is128BitVector && subtarget.HasSSE2) || ((type.Is256BitVector || type.Is512BitVector) && subtarget.HasAVX)))
			return default;
		SDValue GetNot(SDValue v)
		{
			let svn = SDPattern.PeekThroughOneUseBitcasts(v).mNode as ShuffleVectorSDNode;
			// TODO: SVN->hasOneUse() is a strong condition. It can be relaxed if all
			// end-users are ISD::AND including cases
			// (and(extract_vector_element(SVN), Y)).
			if ((svn == null) || !svn.HasOneUse || !svn.IsSplat || !svn[1].IsUndef)
				return default;
			let iven = svn[0];
			if ((iven.Opcode != ISD.INSERT_VECTOR_ELT) || !iven[0].IsUndef || !iven.HasOneUse)
				return default;
			if (!(iven[2].mNode is ConstantSDNode) || (iven.GetConstantOperandAPInt(2) != ((uint64)svn.SplatIndex)))
				return default;
			let src = iven[1];
			let not = IsNOT(src, dag);
			if (not.IsValid)
			{
				let notSrc = dag.GetBitcast(src.Type, not);
				let notIVEN = dag.GetNode(ISD.INSERT_VECTOR_ELT, iven, iven.Type, iven[0], notSrc, iven[2]);
				return dag.GetVectorShuffle(svn.GetType(0), svn, notIVEN, svn[1], svn.Mask);
			}
			return default;
		}
		SDValue x = default;
		SDValue y = default;
		let n0 = n[0];
		let n1 = n[1];
		let tli = dag.mTLI;
		let not = GetNot(n0);
		if (not.IsValid)
		{
			x = not;
			y = n1;
		}
		else
		{
			let not = GetNot(n1);
			if (not.IsValid)
			{
				x = not;
				y = n0;
			}
			else
				return default;
		}
		x = dag.GetBitcast(type, x);
		y = dag.GetBitcast(type, y);
		SDLoc loc = n;
		// We do not split for SSE at all, but we need to split vectors for AVX1 and
		// AVX2.
		if (!subtarget.UseAVX512Regs && type.Is512BitVector && tli.IsTypeLegal(type.HalfCount))
		{
			SDValue loX = default;
			SDValue hiX = default;
			(loX, hiX) = SplitVector(x, dag, loc);
			SDValue loY = default;
			SDValue hiY = default;
			(loY, hiY) = SplitVector(y, dag, loc);
			let splitVT = loX.Type;
			let loV = dag.GetNode(X86ISD.ANDNP, loc, splitVT, SDValue[?](loX, loY));
			let hiV = dag.GetNode(X86ISD.ANDNP, loc, splitVT, SDValue[?](hiX, hiY));
			return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, SDValue[?](loV, hiV));
		}
		if (tli.IsTypeLegal(type))
			return dag.GetNode(X86ISD.ANDNP, loc, type, SDValue[?](x, y));
		return default;
	}

	/// Try to widen AND, OR and XOR nodes to VT in order to remove casts around
	/// logical operations, like in the example below.
	///   or (and (truncate x, truncate y)),
	///      (xor (truncate z, build_vector (constants)))
	/// Given a target type \p VT, we generate
	///   or (and x, y), (xor z, zext(build_vector (constants)))
	/// given x, y and z are of type \p VT. We can do so, if operands are either
	/// truncates from VT types, the second operand is a vector of constants, can
	/// be recursively promoted or is an existing extension we can extend further.
	static SDValue PromoteMaskArithmetic(SDValue n, SDLoc loc, EVT type, SelectionDAG dag, X86Subtarget subtarget, int depth)
	{
		// Limit recursion to avoid excessive compile times.
		if (depth >= SelectionDAG.cMaxRecursionDepth)
			return default;
		if (!ISD.IsBitwiseLogicOp(n.Opcode))
			return default;
		var n0 = n[0];
		var n1 = n[1];
		let tli = dag.mTLI;
		if (!tli.IsOperationLegalOrPromote(n.Opcode, type))
			return default;
		let nn0 = PromoteMaskArithmetic(n0, loc, type, dag, subtarget, depth + 1);
		if (nn0.IsValid)
			n0 = nn0;
		else
		{
			// The left side has to be a 'trunc'.
			let lhsTrunc = (n0.Opcode == ISD.TRUNCATE) && (n0[0].Type == type);
			if (lhsTrunc)
				n0 = n0[0];
			else
				return default;
		}
		let nn1 = PromoteMaskArithmetic(n1, loc, type, dag, subtarget, depth + 1);
		if (nn1.IsValid)
			n1 = nn1;
		else
		{
			// The right side has to be a 'trunc', a (foldable) constant or an
			// existing extension we can extend further.
			let rhsTrunc = (n1.Opcode == ISD.TRUNCATE) && (n1[0].Type == type);
			if (rhsTrunc)
				n1 = n1[0];
			else if (SDPattern.IsExtVecInRegOpcode(n1.Opcode) && type.Is256BitVector && subtarget.HasInt256 && n1.HasOneUse)
				n1 = dag.GetNode(n1.Opcode, loc, type, n1[0]);
			else
			{
				let cst = dag.FoldConstantArithmetic(ISD.ZERO_EXTEND, loc, type, SDValue[?](n1));
				if (cst.IsValid)
					n1 = cst;
				else
					return default;
			}
		}
		return dag.GetNode(n.Opcode, loc, type, n0, n1);
	}

	/// On AVX/AVX2 the type v8i1 is legalized to v8i16, which is an XMM sized
	/// register. In most cases we actually compare or select YMM-sized registers
	/// and mixing the two types creates horrible code. This method optimizes
	/// some of the transition sequences.
	/// Even with AVX-512 this is still useful for removing casts around logical
	/// operations on vXi1 mask types.
	static SDValue PromoteMaskArithmetic(SDValue n, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = n.Type;
		let narrow = n[0];
		let narrowVT = narrow.Type;
		// Generate the wide operation.
		let op = PromoteMaskArithmetic(narrow, loc, type, dag, subtarget, 0);
		if (!op.IsValid)
			return default;
		switch (n.Opcode)
		{
		case ISD.ANY_EXTEND:
			return op;
		case ISD.ZERO_EXTEND:
			return dag.GetZeroExtendInReg(op, loc, narrowVT);
		case ISD.SIGN_EXTEND:
			return dag.GetNode(ISD.SIGN_EXTEND_INREG, loc, type, op, dag.GetValueType(narrowVT));
		default:
			Runtime.FatalError("Unexpected opcode");
		}
	}

	static int32 ConvertIntLogicToFPLogicOpcode(int32 opcode)
	{
		int32 fpOpcode = 0;
		switch (opcode)
		{
		case ISD.AND:
			fpOpcode = X86ISD.FAND;
		case ISD.OR:
			fpOpcode = X86ISD.FOR;
		case ISD.XOR:
			fpOpcode = X86ISD.FXOR;
		// clang-format off
		default:
			Runtime.FatalError("Unexpected input node for FP logic conversion");
		// clang-format on
		}
		return fpOpcode;
	}

	/// If both input operands of a logic op are being cast from floating-point
	/// types or FP compares, try to convert this into a floating-point logic node
	/// to avoid unnecessary moves from SSE to integer registers.
	static SDValue ConvertIntLogicToFPLogic(int32 opc, SDLoc loc, EVT type, SDValue n0, SDValue n1, SelectionDAG dag, DAGCombinerInfo dci,
		X86Subtarget subtarget)
	{
		if (!(((n0.Opcode == ISD.BITCAST) && (n1.Opcode == ISD.BITCAST)) || ((n0.Opcode == ISD.SETCC) && (n1.Opcode == ISD.SETCC))))
			return default;
		let n00 = n0[0];
		let n10 = n1[0];
		let n00Type = n00.Type;
		let n10Type = n10.Type;
		// Ensure that both types are the same and are legal scalar fp types.
		if ((n00Type != n10Type) || !((subtarget.HasSSE1 && (n00Type == MVT.f32)) || (subtarget.HasSSE2 && (n00Type == MVT.f64)) || (subtarget.HasFP16 &&
			(n00Type == MVT.f16))))
			return default;
		if ((n0.Opcode == ISD.BITCAST) && !dci.IsBeforeLegalizeOps)
		{
			int32 fpOpcode = ConvertIntLogicToFPLogicOpcode(opc);
			let fpLogic = dag.GetNode(fpOpcode, loc, n00Type, n00, n10);
			return dag.GetBitcast(type, fpLogic);
		}
		if ((type != MVT.i1) || (n0.Opcode != ISD.SETCC) || !n0.HasOneUse || !n1.HasOneUse)
			return default;
		let cc0 = ((CondCodeSDNode)n0[2].mNode).mCondition;
		let cc1 = ((CondCodeSDNode)n1[2].mNode).mCondition;
		// The vector ISA for FP predicates is incomplete before AVX, so converting
		// COMIS* to CMPS* may not be a win before AVX.
		if (!subtarget.HasAVX && !(CheapX86FSETCCSSE(cc0) && CheapX86FSETCCSSE(cc1)))
			return default;
		// Convert scalar FP compares and logic to vector compares (COMIS* to CMPS*)
		// and vector logic:
		// logic (setcc N00, N01), (setcc N10, N11) -->
		// extelt (logic (setcc (s2v N00), (s2v N01)), setcc (s2v N10), (s2v N11))), 0
		int numElts = 128 / n00Type.Bits;
		let vecVT = EVT.Vector(n00Type, numElts);
		let boolVecVT = EVT.Vector(MVT.i1, numElts);
		let zeroIndex = dag.GetVectorIdxConstant(0, loc);
		let n01 = n0[1];
		let n11 = n1[1];
		let vec00 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, vecVT, n00);
		let vec01 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, vecVT, n01);
		let vec10 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, vecVT, n10);
		let vec11 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, vecVT, n11);
		let setcc0 = dag.GetSetCC(loc, boolVecVT, vec00, vec01, cc0);
		let setcc1 = dag.GetSetCC(loc, boolVecVT, vec10, vec11, cc1);
		let logic = dag.GetNode(opc, loc, boolVecVT, setcc0, setcc1);
		return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, logic, zeroIndex);
	}

	/// Attempt to fold BITOP(MOVMSK(X),MOVMSK(Y)) -> MOVMSK(BITOP(X,Y))
	/// to reduce XMM->GPR traffic.
	static SDValue CombineBitOpWithMOVMSK(int32 opc, SDLoc loc, SDValue n0, SDValue n1, SelectionDAG dag)
	{
		// Both operands must be single use MOVMSK.
		if ((n0.Opcode != X86ISD.MOVMSK) || !n0.HasOneUse || (n1.Opcode != X86ISD.MOVMSK) || !n1.HasOneUse)
			return default;
		let vec0 = n0[0];
		let vec1 = n1[0];
		let vecVT0 = vec0.Type;
		let vecVT1 = vec1.Type;
		// Both MOVMSK operands must be from vectors of the same size and same element
		// size, but its OK for a fp/int diff.
		if ((vecVT0.Bits != vecVT1.Bits) || (vecVT0.ScalarBits != vecVT1.ScalarBits))
			return default;
		int32 vecOpc = vecVT0.IsFloatingPoint ? ConvertIntLogicToFPLogicOpcode(opc) : opc;
		let result = dag.GetNode(vecOpc, loc, vecVT0, vec0, dag.GetBitcast(vecVT0, vec1));
		return dag.GetNode(X86ISD.MOVMSK, loc, MVT.i32, result);
	}

	/// Attempt to fold BITOP(SHIFT(X,Z),SHIFT(Y,Z)) -> SHIFT(BITOP(X,Y),Z).
	/// NOTE: This is a very limited case of what SimplifyUsingDistributiveLaws
	/// handles in InstCombine.
	static SDValue CombineBitOpWithShift(int32 opc, SDLoc loc, EVT type, SDValue n0, SDValue n1, SelectionDAG dag)
	{
		// Both operands must be single use.
		if (!n0.HasOneUse || !n1.HasOneUse)
			return default;
		// Search for matching shifts.
		let bc0 = SDPattern.PeekThroughOneUseBitcasts(n0);
		let bc1 = SDPattern.PeekThroughOneUseBitcasts(n1);
		int32 bcOpc = bc0.Opcode;
		let bcvt = bc0.Type;
		if ((bcOpc != bc1.mNode.mOpcode) || (bcvt != bc1.Type))
			return default;
		switch (bcOpc)
		{
		case X86ISD.VSHLI, X86ISD.VSRLI, X86ISD.VSRAI:
			if (bc0[1] != bc1[1])
				return default;
			let bitOp = dag.GetNode(opc, loc, bcvt, bc0[0], bc1[0]);
			let shift = dag.GetNode(bcOpc, loc, bcvt, bitOp, bc0[1]);
			return dag.GetBitcast(type, shift);
		}
		return default;
	}

	/// Attempt to fold:
	/// BITOP(PACKSS(X,Z),PACKSS(Y,W)) --> PACKSS(BITOP(X,Y),BITOP(Z,W)).
	/// TODO: Handle PACKUS handling.
	static SDValue CombineBitOpWithPACK(int32 opc, SDLoc loc, EVT type, SDValue n0, SDValue n1, SelectionDAG dag)
	{
		var n0;
		var n1;
		// Both operands must be single use.
		if (!n0.HasOneUse || !n1.HasOneUse)
			return default;
		// Search for matching packs.
		n0 = SDPattern.PeekThroughOneUseBitcasts(n0);
		n1 = SDPattern.PeekThroughOneUseBitcasts(n1);
		if ((n0.Opcode != X86ISD.PACKSS) || (n1.Opcode != X86ISD.PACKSS))
			return default;
		let dstVT = n0.SimpleType;
		if (dstVT != n1.SimpleType)
			return default;
		let srcVT = n0[0].SimpleType;
		int numSrcBits = srcVT.ScalarBits;
		// Limit to allsignbits packing.
		if ((dag.ComputeNumSignBits(n0[0]) != numSrcBits) || (dag.ComputeNumSignBits(n0[1]) != numSrcBits) || (dag.ComputeNumSignBits(n1[0]) != numSrcBits) ||
			(dag.ComputeNumSignBits(n1[1]) != numSrcBits))
			return default;
		let lhs = dag.GetNode(opc, loc, srcVT, n0[0], n1[0]);
		let rhs = dag.GetNode(opc, loc, srcVT, n0[1], n1[1]);
		return dag.GetBitcast(type, dag.GetNode(X86ISD.PACKSS, loc, dstVT, lhs, rhs));
	}

	/// If this is a zero/all-bits result that is bitwise-anded with a low bits
	/// mask. (Mask == 1 for the x86 lowering of a SETCC + ZEXT), replace the 'and'
	/// with a shift-right to eliminate loading the vector constant mask value.
	static SDValue CombineAndMaskToShift(SDNode n, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let op0 = SDPattern.PeekThroughBitcasts(n[0]);
		let op1 = SDPattern.PeekThroughBitcasts(n[1]);
		let type = op0.Type;
		if ((type != op1.Type) || !type.IsSimple || !type.IsInteger)
			return default;
		// Try to convert an "is positive" signbit masking operation into arithmetic
		// shift and "andn". This saves a materialization of a -1 vector constant.
		// The "is negative" variant should be handled more generally because it only
		// requires "and" rather than "andn":
		// and (pcmpgt X, -1), Y --> pandn (vsrai X, BitWidth - 1), Y
		// This is limited to the original type to avoid producing even more bitcasts.
		// If the bitcasts can't be eliminated, then it is unlikely that this fold
		// will be profitable.
		if ((n.GetType(0) == type) && SupportedVectorShiftWithImm(type, subtarget, ISD.SRA))
		{
			SDValue x = default;
			SDValue y = default;
			if ((op1.Opcode == X86ISD.PCMPGT) && SDPattern.IsAllOnesOrAllOnesSplat(op1[1]) && op1.HasOneUse)
			{
				x = op1[0];
				y = op0;
			}
			else if ((op0.Opcode == X86ISD.PCMPGT) && SDPattern.IsAllOnesOrAllOnesSplat(op0[1]) && op0.HasOneUse)
			{
				x = op0[0];
				y = op1;
			}
			if (x.IsValid && y.IsValid)
			{
				let sra = GetTargetVShiftByConstNode(X86ISD.VSRAI, loc, type.Simple, x, (uint64)(type.ScalarBits - 1), dag);
				return dag.GetNode(X86ISD.ANDNP, loc, type, sra, y);
			}
		}
		APInt splatVal = default;
		if (!IsConstantSplat(op1, ref splatVal, false) || !splatVal.IsMask)
			return default;
		// Don't prevent creation of ANDN.
		if (SDPattern.IsBitwiseNot(op0))
			return default;
		if (!SupportedVectorShiftWithImm(type, subtarget, ISD.SRL))
			return default;
		int eltBitWidth = type.ScalarBits;
		if (eltBitWidth != dag.ComputeNumSignBits(op0))
			return default;
		let shiftVal = splatVal.CountTrailingOnes();
		let shAmt = dag.GetTargetConstant((uint64)(eltBitWidth - shiftVal), loc, MVT.i8);
		let shift = dag.GetNode(X86ISD.VSRLI, loc, type, op0, shAmt);
		return dag.GetBitcast(n.GetType(0), shift);
	}

	/// Get the index node from the lowered DAG of a GEP IR instruction with one
	/// indexing dimension.
	static SDValue GetIndexFromUnindexedLoad(LoadSDNode ld)
	{
		if (ld.IsIndexed)
			return default;
		let baseValue = ld.BasePtr;
		if (baseValue.Opcode != ISD.ADD)
			return default;
		let shiftedIndex = baseValue[0];
		if (shiftedIndex.Opcode != ISD.SHL)
			return default;
		return shiftedIndex[0];
	}

	static bool HasBZHI(X86Subtarget subtarget, MVT type) => subtarget.HasBMI2 && ((type == MVT.i32) || ((type == MVT.i64) && subtarget.Is64Bit));

	/// Folds (and X, (or Y, ~Z)) --> (and X, ~(and ~Y, Z))
	/// This undoes the inverse fold performed in InstCombine
	static SDValue CombineAndNotOrIntoAndNotAnd(SDNode n, SDLoc loc, SelectionDAG dag)
	{
		let type = n.GetSimpleType(0);
		if (!dag.mTLI.HasAndNot(SDValue(n, 0)))
			return default;
		SDValue x = default;
		SDValue y = default;
		SDValue z = default;
		if (SDMatch(n, m_And(m_Value(ref x), m_OneUse(m_Or(m_Value(ref y), m_Not(m_Value(ref z)))))))
		{
			// Don't fold if Y or Z are constants to prevent infinite loops.
			if (!dag.IsConstantIntBuildVectorOrConstantInt(y) && !dag.IsConstantIntBuildVectorOrConstantInt(z))
				return dag.GetNode(ISD.AND, loc, type, x, dag.GetNot(loc, dag.GetNode(ISD.AND, loc, type, dag.GetNot(loc, y, type), z), type));
		}
		return default;
	}

	/// This function recognizes cases where X86 bzhi instruction can replace and
	/// 'and-load' sequence.
	/// In case of loading integer value from an array of constants which is defined
	/// as follows:
	///   int array[SIZE] = {0x0, 0x1, 0x3, 0x7, 0xF ..., 2^(SIZE-1) - 1}
	/// then applying a bitwise and on the result with another input.
	/// It's equivalent to performing bzhi (zero high bits) on the input, with the
	/// same index of the load.
	static SDValue CombineAndLoadToBZHI(SDNode node, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = node.GetSimpleType(0);
		SDLoc loc = node;
		// Check if subtarget has BZHI instruction for the node's type
		if (!HasBZHI(subtarget, type))
			return default;
		// Try matching the pattern for both operands.
		for (int i < 2)
		{
			// continue if the operand is not a load instruction
			let ld = node[i].mNode as LoadSDNode;
			if (ld == null)
				continue;
			let memOp = ld.mMMO.Value;
			if (memOp == null)
				continue;
			// Get the Node which indexes into the array.
			var index = GetIndexFromUnindexedLoad(ld);
			if (!index.IsValid)
				continue;
			if (let gep = memOp as GetElementPtrInst)
			{
				if (let gv = gep.GetOperand(0) as GlobalVariable)
				{
					if (gv.IsConstant && gv.HasDefinitiveInitializer)
					{
						let init = gv.Initializer;
						let ty = init.mType;
						if (!(init is ConstantAggregate) || !ty.IsArray || !ty.ElementType.IsInteger || (ty.ElementType.ScalarSizeInBits != type.Bits) ||
							(ty.mNumber > (uint64)ty.ElementType.ScalarSizeInBits))
							continue;
						// Check if the array's constant elements are suitable to our case.
						let arrayElementCount = init.mType.mNumber;
						var constantsMatch = true;
						for (uint64 j < arrayElementCount)
						{
							let elem = (ConstantInt)init.GetAggregateElement((int)j);
							if (elem.ZExtValue != ((((uint64)1) << j) - 1))
							{
								constantsMatch = false;
								break;
							}
						}
						if (!constantsMatch)
							continue;
						// Do the transformation (For 32-bit type):
						// -> (and (load arr[idx]), inp)
						// <- (and (srl 0xFFFFFFFF, (sub 32, idx)))
						//    that will be replaced with one bzhi instruction.
						let inp = node[(i == 0) ? 1 : 0];
						let sizeC = dag.GetConstant((uint64)type.Bits, loc, MVT.i32);
						index = dag.GetZExtOrTrunc(index, loc, MVT.i32);
						var sub = dag.GetNode(ISD.SUB, loc, MVT.i32, sizeC, index);
						sub = dag.GetNode(ISD.TRUNCATE, loc, MVT.i8, sub);
						let allOnes = dag.GetAllOnesConstant(loc, type);
						let lShr = dag.GetNode(ISD.SRL, loc, type, allOnes, sub);
						return dag.GetNode(ISD.AND, loc, type, inp, lShr);
					}
				}
			}
		}
		return default;
	}
}
