// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (known bits of nodes of X86)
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
	public override bool TargetShrinkDemandedConstant(SDValue op, APInt demandedBits, APInt demandedElts, ref TargetLoweringOpt tlo)
	{
		let type = op.Type;
		int32 opcode = op.Opcode;
		int eltSize = type.ScalarBits;
		if (type.IsVector)
		{
			// If the constant is only all signbits in the active bits, then we should
			// extend it to the entire constant to allow it act as a boolean constant
			// vector.
			bool NeedsSignExtension(SDValue v, int activeBits)
			{
				if (!SDPattern.IsBuildVectorOfConstants(v.mNode))
					return false;
				let e = v.NumOperands;
				for (int i = 0; i != e; ++i)
				{
					if (!demandedElts[i] || v[i].IsUndef)
						continue;
					let val = v.GetConstantOperandAPInt(i);
					if ((val.Width > val.NumSignBits) && (val.Trunc(activeBits).NumSignBits == activeBits))
						return true;
				}
				return false;
			}
			// For vectors - if we have a constant, then try to sign extend.
			// TODO: Handle AND cases.
			let activeBits = demandedBits.ActiveBits;
			if ((eltSize > activeBits) && (eltSize > 1) && IsTypeLegal(type) && ((opcode == ISD.OR) || (opcode == ISD.XOR) || (opcode == X86ISD.ANDNP)) &&
				NeedsSignExtension(op[1], activeBits))
			{
				let extSVT = EVT.Integer(activeBits);
				let extVT = EVT.Vector(extSVT, type.Count);
				let newC = tlo.mDAG.GetNode(ISD.SIGN_EXTEND_INREG, op, type, op[1], tlo.mDAG.GetValueType(extVT));
				let newOp = tlo.mDAG.GetNode(opcode, op, type, op[0], newC);
				return tlo.CombineTo(op, newOp);
			}
			return false;
		}
		// Only optimize Ands to prevent shrinking a constant that could be
		// matched by movzx.
		if (opcode != ISD.AND)
			return false;
		// Make sure the RHS really is a constant.
		let c = op[1].mNode as ConstantSDNode;
		if (c == null)
			return false;
		let mask = c.APIntValue;
		// Clear all non-demanded bits initially.
		let shrunkMask = mask & demandedBits;
		// Find the width of the shrunk mask.
		var width = shrunkMask.ActiveBits;
		// If the mask is all 0s there's nothing to do here.
		if (width == 0)
			return false;
		// Find the next power of 2 width, rounding up to a byte.
		width = MathExtras.PowerOf2Ceil(Math.Max(width, 8));
		// Truncate the width to size to handle illegal types.
		width = Math.Min(width, eltSize);
		// Calculate a possible zero extend mask for this constant.
		let zeroExtendMask = APInt.LowBitsSet(eltSize, width);
		// If we aren't changing the mask, just return true to keep it and prevent
		// the caller from optimizing.
		if (zeroExtendMask == mask)
			return true;
		// Make sure the new mask can be represented by a combination of mask bits
		// and non-demanded bits.
		if (!zeroExtendMask.IsSubsetOf(mask | ~demandedBits))
			return false;
		// Replace the constant with the zero extend mask.
		SDLoc loc = op;
		let newC = tlo.mDAG.GetConstant(zeroExtendMask, loc, type);
		let newOp = tlo.mDAG.GetNode(ISD.AND, loc, type, op[0], newC);
		return tlo.CombineTo(op, newOp);
	}

	static void ComputeKnownBitsForPSADBW(SDValue lhs, SDValue rhs, ref KnownBits known, APInt demandedElts, SelectionDAG dag, int depth)
	{
		KnownBits known2 = default;
		let numSrcElts = lhs.Type.Count;
		let demandedSrcElts = APInt.ScaleBitMask(demandedElts, numSrcElts);
		known = dag.ComputeKnownBits(rhs, demandedSrcElts, depth + 1);
		known2 = dag.ComputeKnownBits(lhs, demandedSrcElts, depth + 1);
		known = KnownBits.Abdu(known, known2).ZExt(16);
		// Known = (((D0 + D1) + (D2 + D3)) + ((D4 + D5) + (D6 + D7)))
		known = KnownBits.Add(known, known, true, true);
		known = KnownBits.Add(known, known, true, true);
		known = KnownBits.Add(known, known, true, true);
		known = known.ZExt(64);
	}

	static void ComputeKnownBitsForPMADDWD(SDValue lhs, SDValue rhs, ref KnownBits known, APInt demandedElts, SelectionDAG dag, int depth)
	{
		let numSrcElts = lhs.Type.Count;
		// Multiply signed i16 elements to create i32 values and add Lo/Hi pairs.
		let demandedSrcElts = APInt.ScaleBitMask(demandedElts, numSrcElts);
		let demandedLoElts = demandedSrcElts & APInt.Splat(numSrcElts, APInt(2, 0b01));
		let demandedHiElts = demandedSrcElts & APInt.Splat(numSrcElts, APInt(2, 0b10));
		let lhsLo = dag.ComputeKnownBits(lhs, demandedLoElts, depth + 1);
		let lhsHi = dag.ComputeKnownBits(lhs, demandedHiElts, depth + 1);
		let rhsLo = dag.ComputeKnownBits(rhs, demandedLoElts, depth + 1);
		let rhsHi = dag.ComputeKnownBits(rhs, demandedHiElts, depth + 1);
		let lo = KnownBits.Mul(lhsLo.SExt(32), rhsLo.SExt(32));
		let hi = KnownBits.Mul(lhsHi.SExt(32), rhsHi.SExt(32));
		known = KnownBits.Add(lo, hi, false, false);
	}

	static void ComputeKnownBitsForPMADDUBSW(SDValue lhs, SDValue rhs, ref KnownBits known, APInt demandedElts, SelectionDAG dag, int depth)
	{
		let numSrcElts = lhs.Type.Count;
		// Multiply unsigned/signed i8 elements to create i16 values and add_sat Lo/Hi
		// pairs.
		let demandedSrcElts = APInt.ScaleBitMask(demandedElts, numSrcElts);
		let demandedLoElts = demandedSrcElts & APInt.Splat(numSrcElts, APInt(2, 0b01));
		let demandedHiElts = demandedSrcElts & APInt.Splat(numSrcElts, APInt(2, 0b10));
		let lhsLo = dag.ComputeKnownBits(lhs, demandedLoElts, depth + 1);
		let lhsHi = dag.ComputeKnownBits(lhs, demandedHiElts, depth + 1);
		let rhsLo = dag.ComputeKnownBits(rhs, demandedLoElts, depth + 1);
		let rhsHi = dag.ComputeKnownBits(rhs, demandedHiElts, depth + 1);
		let lo = KnownBits.Mul(lhsLo.ZExt(16), rhsLo.SExt(16));
		let hi = KnownBits.Mul(lhsHi.ZExt(16), rhsHi.SExt(16));
		known = KnownBits.SaddSat(lo, hi);
	}

	static KnownBits ComputeKnownBitsForHorizontalOperation(SDValue op, APInt demandedElts, int depth, SelectionDAG dag, delegate KnownBits(KnownBits,
		KnownBits) knownBitsFunc)
	{
		APInt demandedEltsLHS = default;
		APInt demandedEltsRHS = default;
		VectorUtils.GetHorizDemandedEltsForFirstOperand(op.Type.Bits, demandedElts, ref demandedEltsLHS, ref demandedEltsRHS);
		KnownBits ComputeForSingleOpFunc(SDValue op, ref APInt demandedEltsOp) => knownBitsFunc(dag.ComputeKnownBits(op, demandedEltsOp, depth + 1),
			dag.ComputeKnownBits(op, demandedEltsOp << 1, depth + 1));
		if (demandedEltsRHS.IsZero)
			return ComputeForSingleOpFunc(op[0], ref demandedEltsLHS);
		if (demandedEltsLHS.IsZero)
			return ComputeForSingleOpFunc(op[1], ref demandedEltsRHS);
		return ComputeForSingleOpFunc(op[0], ref demandedEltsLHS).IntersectWith(ComputeForSingleOpFunc(op[1], ref demandedEltsRHS));
	}

	public override void ComputeKnownBitsForTargetNode(SDValue op, ref KnownBits known, APInt demandedElts, SelectionDAG dag, int depth = 0)
	{
		let bitWidth = known.BitWidth;
		let numElts = demandedElts.Width;
		int32 opc = op.Opcode;
		let type = op.Type;
		known.ResetAll();
		switch (opc)
		{
		case X86ISD.MUL_IMM:
			KnownBits known2 = default;
			known = dag.ComputeKnownBits(op[1], demandedElts, depth + 1);
			known2 = dag.ComputeKnownBits(op[0], demandedElts, depth + 1);
			known = KnownBits.Mul(known, known2);
		case X86ISD.BSF:
			known.mZero.SetBitsFrom(MathExtras.Log2((uint32)bitWidth));
			KnownBits known2 = default;
			known2 = dag.ComputeKnownBits(op[1], demandedElts, depth + 1);
			if (known2.IsNonZero)
			{
				// If we have a known 1, its position is our upper bound.
				let possibleTZ = known2.CountMaxTrailingZeros;
				let lowBits = MathExtras.BitWidth(possibleTZ);
				known.mZero.SetBitsFrom(lowBits);
			}
			else if (!op[0].IsUndef)
			{
				known2 = dag.ComputeKnownBits(op[0], demandedElts, depth + 1);
				known = known.IntersectWith(known2);
			}
		case X86ISD.BSR:
			// TODO: Bound with input known bits?
			known.mZero.SetBitsFrom(MathExtras.Log2((uint32)bitWidth));
			if (!op[0].IsUndef && !dag.IsKnownNeverZero(op[1], depth + 1))
			{
				KnownBits known2 = default;
				known2 = dag.ComputeKnownBits(op[0], demandedElts, depth + 1);
				known = known.IntersectWith(known2);
			}
		case X86ISD.SETCC:
			known.mZero.SetBitsFrom(1);
		case X86ISD.MOVMSK:
			let numLoBits = op[0].Type.Count;
			known.mZero.SetBitsFrom(numLoBits);
		case X86ISD.PEXTRB, X86ISD.PEXTRW:
			let src = op[0];
			let srcVT = src.Type;
			let demandedElt = APInt.OneBit(srcVT.Count, (int)op.GetConstantOperand(1));
			known = dag.ComputeKnownBits(src, demandedElt, depth + 1);
			known = known.AnyExtOrTrunc(bitWidth);
			known.mZero.SetBitsFrom(srcVT.ScalarBits);
		case X86ISD.VSRAI, X86ISD.VSHLI, X86ISD.VSRLI:
			int shAmt = (int)op.GetConstantOperand(1);
			if (shAmt >= type.ScalarBits)
			{
				// Out of range logical bit shifts are guaranteed to be zero.
				// Out of range arithmetic bit shifts splat the sign bit.
				if (opc != X86ISD.VSRAI)
				{
					known.SetAllZero();
					break;
				}
				shAmt = type.ScalarBits - 1;
			}
			known = dag.ComputeKnownBits(op[0], demandedElts, depth + 1);
			if (opc == X86ISD.VSHLI)
			{
				known <<= shAmt;
				// Low bits are known zero.
				known.mZero.SetLowBits(shAmt);
			}
			else if (opc == X86ISD.VSRLI)
			{
				known >>= shAmt;
				// High bits are known zero.
				known.mZero.SetHighBits(shAmt);
			}
			else
			{
				known.mZero.AshrInPlace(shAmt);
				known.mOne.AshrInPlace(shAmt);
			}
		case X86ISD.PACKUS:
			// PACKUS is just a truncation if the upper half is zero.
			APInt demandedLHS = default;
			APInt demandedRHS = default;
			GetPackDemandedElts(type, demandedElts, ref demandedLHS, ref demandedRHS);
			known.mOne = APInt.AllOnes(bitWidth * 2);
			known.mZero = APInt.AllOnes(bitWidth * 2);
			KnownBits known2 = default;
			if (!demandedLHS.IsZero)
			{
				known2 = dag.ComputeKnownBits(op[0], demandedLHS, depth + 1);
				known = known.IntersectWith(known2);
			}
			if (!demandedRHS.IsZero)
			{
				known2 = dag.ComputeKnownBits(op[1], demandedRHS, depth + 1);
				known = known.IntersectWith(known2);
			}
			if (known.CountMinLeadingZeros < bitWidth)
				known.ResetAll();
			known = known.Trunc(bitWidth);
		case X86ISD.PSHUFB:
			let src = op[0];
			let idx = op[1];
			// If the index vector is never negative (MSB is zero), then all elements
			// come from the source vector. This is useful for cases where
			// PSHUFB is being used as a LUT (ctpop etc.) - the target shuffle handling
			// below will handle the more common constant shuffle mask case.
			let knownIdx = dag.ComputeKnownBits(idx, demandedElts, depth + 1);
			if (knownIdx.IsNonNegative)
				known = dag.ComputeKnownBits(src, depth + 1);
		case X86ISD.VBROADCAST:
			let src = op[0];
			if (!src.SimpleType.IsVector)
			{
				known = dag.ComputeKnownBits(src, depth + 1);
				return;
			}
		case X86ISD.AND:
			if (op.mResNo == 0)
			{
				KnownBits known2 = default;
				known = dag.ComputeKnownBits(op[1], demandedElts, depth + 1);
				known2 = dag.ComputeKnownBits(op[0], demandedElts, depth + 1);
				known &= known2;
			}
		case X86ISD.ANDNP:
			KnownBits known2 = default;
			known = dag.ComputeKnownBits(op[1], demandedElts, depth + 1);
			known2 = dag.ComputeKnownBits(op[0], demandedElts, depth + 1);
			// ANDNP = (~X & Y);
			known.mOne &= known2.mZero;
			known.mZero |= known2.mOne;
		case X86ISD.FOR:
			KnownBits known2 = default;
			known = dag.ComputeKnownBits(op[1], demandedElts, depth + 1);
			known2 = dag.ComputeKnownBits(op[0], demandedElts, depth + 1);
			known |= known2;
		case X86ISD.PSADBW:
			let lhs = op[0];
			let rhs = op[1];
			ComputeKnownBitsForPSADBW(lhs, rhs, ref known, demandedElts, dag, depth);
		case X86ISD.PCMPGT, X86ISD.PCMPEQ:
			let knownLhs = dag.ComputeKnownBits(op[0], demandedElts, depth + 1);
			let knownRhs = dag.ComputeKnownBits(op[1], demandedElts, depth + 1);
			let res = (opc == X86ISD.PCMPEQ) ? KnownBits.Eq(knownLhs, knownRhs) : KnownBits.Sgt(knownLhs, knownRhs);
			if (res.HasValue)
			{
				if (res.Value)
					known.SetAllOnes();
				else
					known.SetAllZero();
			}
		case X86ISD.VPMADDWD:
			let lhs = op[0];
			let rhs = op[1];
			ComputeKnownBitsForPMADDWD(lhs, rhs, ref known, demandedElts, dag, depth);
		case X86ISD.VPMADDUBSW:
			let lhs = op[0];
			let rhs = op[1];
			ComputeKnownBitsForPMADDUBSW(lhs, rhs, ref known, demandedElts, dag, depth);
		case X86ISD.PMULUDQ:
			KnownBits known2 = default;
			known = dag.ComputeKnownBits(op[1], demandedElts, depth + 1);
			known2 = dag.ComputeKnownBits(op[0], demandedElts, depth + 1);
			known = known.Trunc(bitWidth / 2).ZExt(bitWidth);
			known2 = known2.Trunc(bitWidth / 2).ZExt(bitWidth);
			known = KnownBits.Mul(known, known2);
		case X86ISD.CMOV:
			known = dag.ComputeKnownBits(op[1], depth + 1);
			// If we don't know any bits, early out.
			if (known.IsUnknown)
				break;
			let known2 = dag.ComputeKnownBits(op[0], depth + 1);
			// Only known if known in both the LHS and RHS.
			known = known.IntersectWith(known2);
		case X86ISD.BEXTR, X86ISD.BEXTRI:
			let op0 = op[0];
			var op1 = op[1];
			if (let cst1 = op1.mNode as ConstantSDNode)
			{
				int shift = (int)cst1.APIntValue.Extract(8, 0).ZExtValue;
				int length = (int)cst1.APIntValue.Extract(8, 8).ZExtValue;
				// If the length is 0, the result is 0.
				if (length == 0)
				{
					known.SetAllZero();
					break;
				}
				if ((shift + length) <= bitWidth)
				{
					known = dag.ComputeKnownBits(op0, depth + 1);
					known = known.ExtractBits(length, shift);
					known = known.ZExtOrTrunc(bitWidth);
				}
			}
		case X86ISD.PDEP:
			KnownBits known2 = default;
			known = dag.ComputeKnownBits(op[1], demandedElts, depth + 1);
			known2 = dag.ComputeKnownBits(op[0], demandedElts, depth + 1);
			// Zeros are retained from the mask operand. But not ones.
			known.mOne.ClearAllBits();
			// The result will have at least as many trailing zeros as the non-mask
			// operand since bits can only map to the same or higher bit position.
			known.mZero.SetLowBits(known2.CountMinTrailingZeros);
		case X86ISD.PEXT:
			known = dag.ComputeKnownBits(op[1], demandedElts, depth + 1);
			// The result has as many leading zeros as the number of zeroes in the mask.
			let count = known.mZero.PopCount();
			known.mZero = APInt.HighBitsSet(bitWidth, count);
			known.mOne.ClearAllBits();
		case X86ISD.VTRUNC, X86ISD.VTRUNCS, X86ISD.VTRUNCUS, X86ISD.CVTSI2P, X86ISD.CVTUI2P, X86ISD.CVTP2SI, X86ISD.CVTP2UI, X86ISD.MCVTP2SI, X86ISD.MCVTP2UI,
			X86ISD.CVTTP2SI, X86ISD.CVTTP2UI, X86ISD.MCVTTP2SI, X86ISD.MCVTTP2UI, X86ISD.MCVTSI2P, X86ISD.MCVTUI2P, X86ISD.VFPROUND, X86ISD.VMFPROUND,
			X86ISD.CVTPS2PH, X86ISD.MCVTPS2PH, X86ISD.MCVTTP2SIS, X86ISD.MCVTTP2UIS:
			// Truncations/Conversions - upper elements are known zero.
			let srcVT = op[0].Type;
			if (srcVT.IsVector)
			{
				let numSrcElts = srcVT.Count;
				if ((numElts > numSrcElts) && (demandedElts.CountTrailingZeros() >= numSrcElts))
					known.SetAllZero();
			}
		case X86ISD.STRICT_CVTTP2SI, X86ISD.STRICT_CVTTP2UI, X86ISD.STRICT_CVTSI2P, X86ISD.STRICT_CVTUI2P, X86ISD.STRICT_VFPROUND, X86ISD.STRICT_CVTPS2PH:
			// Strict Conversions - upper elements are known zero.
			let srcVT = op[1].Type;
			if (srcVT.IsVector)
			{
				let numSrcElts = srcVT.Count;
				if ((numElts > numSrcElts) && (demandedElts.CountTrailingZeros() >= numSrcElts))
					known.SetAllZero();
			}
		case X86ISD.MOVQ2DQ:
			// Move from MMX to XMM. Upper half of XMM should be 0.
			if (demandedElts.CountTrailingZeros() >= (numElts / 2))
				known.SetAllZero();
		case X86ISD.VBROADCAST_LOAD:
			APInt undefElts = default;
			let eltBits = scope List<APInt>();
			if (GetTargetConstantBitsFromNode(op, bitWidth, ref undefElts, eltBits, false, false))
			{
				known.mZero.SetAllBits();
				known.mOne.SetAllBits();
				for (int i = 0; i != numElts; ++i)
				{
					if (!demandedElts[i])
						continue;
					if (undefElts[i])
					{
						known.ResetAll();
						break;
					}
					let known2 = KnownBits.MakeConstant(eltBits[i]);
					known = known.IntersectWith(known2);
				}
				return;
			}
		case X86ISD.HADD, X86ISD.HSUB:
			known = ComputeKnownBitsForHorizontalOperation(op, demandedElts, depth, dag, scope (knownLHS,
				knownRHS) => KnownBits.ComputeForAddSub(opc == X86ISD.HADD, false, false, knownLHS, knownRHS));
		case ISD.INTRINSIC_WO_CHAIN:
			switch (IntrinsicName(op.mNode, 0))
			{
			case "llvm.x86.sse2.pmadd.wd", "llvm.x86.avx2.pmadd.wd", "llvm.x86.avx512.pmaddw.d.512":
				let lhs = op[1];
				let rhs = op[2];
				ComputeKnownBitsForPMADDWD(lhs, rhs, ref known, demandedElts, dag, depth);
			case "llvm.x86.ssse3.pmadd.ub.sw.128", "llvm.x86.avx2.pmadd.ub.sw", "llvm.x86.avx512.pmaddubs.w.512":
				let lhs = op[1];
				let rhs = op[2];
				ComputeKnownBitsForPMADDUBSW(lhs, rhs, ref known, demandedElts, dag, depth);
			case "llvm.x86.sse2.psad.bw", "llvm.x86.avx2.psad.bw", "llvm.x86.avx512.psad.bw.512":
				let lhs = op[1];
				let rhs = op[2];
				ComputeKnownBitsForPSADBW(lhs, rhs, ref known, demandedElts, dag, depth);
			}
		case X86ISD.VPMADD52L, X86ISD.VPMADD52H:
			var k0 = dag.ComputeKnownBits(op[0], demandedElts, depth + 1);
			var k1 = dag.ComputeKnownBits(op[1], demandedElts, depth + 1);
			let kAcc = dag.ComputeKnownBits(op[2], demandedElts, depth + 1);
			k0 = k0.Trunc(52);
			k1 = k1.Trunc(52);
			var knownMul = (op.Opcode == X86ISD.VPMADD52L) ? KnownBits.Mul(k0, k1) : KnownBits.Mulhu(k0, k1);
			knownMul = knownMul.ZExt(64);
			known = KnownBits.Add(kAcc, knownMul);
			return;
		default:
			break;
		}
		// Handle target shuffles.
		// TODO - use resolveTargetShuffleInputs once we can limit recursive depth.
		if (IsTargetShuffle(opc))
		{
			let mask = scope List<int32>();
			let ops = scope List<SDValue>();
			if (GetTargetShuffleMask(op, true, ops, mask))
			{
				let numOps = ops.Count;
				let numElts = type.Count;
				if (mask.Count == numElts)
				{
					let demandedOps = scope List<APInt>()..Resize(numOps, APInt(numElts, 0));
					known.mZero.SetAllBits();
					known.mOne.SetAllBits();
					for (int i = 0; i != numElts; ++i)
					{
						if (!demandedElts[i])
							continue;
						let m = mask[i];
						if (m == cSentinelUndef)
						{
							// For UNDEF elements, we don't know anything about the common state
							// of the shuffle result.
							known.ResetAll();
							break;
						}
						if (m == cSentinelZero)
						{
							known.mOne.ClearAllBits();
							continue;
						}
						int opIdx = m / numElts;
						int eltIdx = m % numElts;
						if (ops[opIdx].Type != type)
						{
							// TODO - handle target shuffle ops with different value types.
							known.ResetAll();
							break;
						}
						demandedOps[opIdx].SetBit(eltIdx);
					}
					// Known bits are the values that are shared by every demanded element.
					for (int i = 0; (i != numOps) && !known.IsUnknown; ++i)
					{
						if (demandedOps[i].IsZero)
							continue;
						let known2 = dag.ComputeKnownBits(ops[i], demandedOps[i], depth + 1);
						known = known.IntersectWith(known2);
					}
				}
			}
		}
	}

	public override int ComputeNumSignBitsForTargetNode(SDValue op, APInt demandedElts, SelectionDAG dag, int depth)
	{
		let type = op.Type;
		int vtBits = type.ScalarBits;
		int32 opcode = op.Opcode;
		switch (opcode)
		{
		case X86ISD.SETCC_CARRY:
			return vtBits;
		case X86ISD.VTRUNC:
			let src = op[0];
			let srcVT = src.SimpleType;
			int numSrcBits = srcVT.ScalarBits;
			let demandedSrc = demandedElts.ZExtOrTrunc(srcVT.Count);
			let tmp = dag.ComputeNumSignBits(src, demandedSrc, depth + 1);
			if (tmp > (numSrcBits - vtBits))
				return tmp - (numSrcBits - vtBits);
			return 1;
		case X86ISD.PACKSS:
			// PACKSS is just a truncation if the sign bits extend to the packed size.
			APInt demandedLHS = default;
			APInt demandedRHS = default;
			GetPackDemandedElts(op.Type, demandedElts, ref demandedLHS, ref demandedRHS);
			// Helper to detect PACKSSDW(BITCAST(PACKSSDW(X)),BITCAST(PACKSSDW(Y)))
			// patterns often used to compact vXi64 allsignbit patterns.
			int NumSignBitsPACKSS(SDValue v, APInt elts)
			{
				let bc = SDPattern.PeekThroughBitcasts(v);
				if ((bc.Opcode == X86ISD.PACKSS) && (bc.ScalarBits == 16) && (v.ScalarBits == 32))
				{
					let bc0 = SDPattern.PeekThroughBitcasts(bc[0]);
					let bc1 = SDPattern.PeekThroughBitcasts(bc[1]);
					if ((bc0.ScalarBits == 64) && (bc1.ScalarBits == 64) && (dag.ComputeNumSignBits(bc0, depth + 1) == 64) &&
						(dag.ComputeNumSignBits(bc1, depth + 1) == 64))
						return 32;
				}
				return dag.ComputeNumSignBits(v, elts, depth + 1);
			}
			int srcBits = op[0].ScalarBits;
			var tmp0 = srcBits;
			var tmp1 = srcBits;
			if (!demandedLHS.IsZero)
				tmp0 = NumSignBitsPACKSS(op[0], demandedLHS);
			if (!demandedRHS.IsZero)
				tmp1 = NumSignBitsPACKSS(op[1], demandedRHS);
			let tmp = Math.Min(tmp0, tmp1);
			if (tmp > (srcBits - vtBits))
				return tmp - (srcBits - vtBits);
			return 1;
		case X86ISD.VBROADCAST:
			let src = op[0];
			if (!src.SimpleType.IsVector)
				return dag.ComputeNumSignBits(src, depth + 1);
		case X86ISD.VSHLI:
			let src = op[0];
			let shiftVal = op.GetConstantOperandAPInt(1);
			if (shiftVal.UGe((uint64)vtBits))
				return vtBits;
			// Shifted all bits out --> zero.
			let tmp = dag.ComputeNumSignBits(src, demandedElts, depth + 1);
			if (shiftVal.UGe((uint64)tmp))
				return 1;
			// Shifted all sign bits out --> unknown.
			return (int)((uint64)tmp - shiftVal.ZExtValue);
		case X86ISD.VSRAI:
			let src = op[0];
			var shiftVal = op.GetConstantOperandAPInt(1);
			if (shiftVal.UGe((uint64)(vtBits - 1)))
				return vtBits;
			// Sign splat.
			let tmp = dag.ComputeNumSignBits(src, demandedElts, depth + 1);
			shiftVal += ((uint64)tmp);
			return shiftVal.UGe((uint64)vtBits) ? vtBits : (int)shiftVal.ZExtValue;
		case X86ISD.FSETCC:
			if ((type == MVT.f32) || (type == MVT.f64) || (((type == MVT.v4f32) || (type == MVT.v2f64)) && (demandedElts == 1)))
				return vtBits;
		case X86ISD.PCMPGT, X86ISD.PCMPEQ, X86ISD.CMPP, X86ISD.VPCOM, X86ISD.VPCOMU:
			return vtBits;
		case X86ISD.ANDNP:
			let tmp0 = dag.ComputeNumSignBits(op[0], demandedElts, depth + 1);
			if (tmp0 == 1)
				return 1;
			// Early out.
			let tmp1 = dag.ComputeNumSignBits(op[1], demandedElts, depth + 1);
			return Math.Min(tmp0, tmp1);
		case X86ISD.CMOV:
			let tmp0 = dag.ComputeNumSignBits(op[0], depth + 1);
			if (tmp0 == 1)
				return 1;
			// Early out.
			let tmp1 = dag.ComputeNumSignBits(op[1], depth + 1);
			return Math.Min(tmp0, tmp1);
		}
		// Handle target shuffles.
		// TODO - use resolveTargetShuffleInputs once we can limit recursive depth.
		if (IsTargetShuffle(opcode))
		{
			let mask = scope List<int32>();
			let ops = scope List<SDValue>();
			if (GetTargetShuffleMask(op, true, ops, mask))
			{
				let numOps = ops.Count;
				let numElts = type.Count;
				if (mask.Count == numElts)
				{
					let demandedOps = scope List<APInt>()..Resize(numOps, APInt(numElts, 0));
					for (int i = 0; i != numElts; ++i)
					{
						if (!demandedElts[i])
							continue;
						let m = mask[i];
						if (m == cSentinelUndef)
						{
							// For UNDEF elements, we don't know anything about the common state
							// of the shuffle result.
							return 1;
						}
						else if (m == cSentinelZero)
						{
							// Zero = all sign bits.
							continue;
						}
						int opIdx = m / numElts;
						int eltIdx = m % numElts;
						if (ops[opIdx].Type != type)
						{
							// TODO - handle target shuffle ops with different value types.
							return 1;
						}
						demandedOps[opIdx].SetBit(eltIdx);
					}
					var tmp0 = vtBits;
					for (int i = 0; (i != numOps) && (tmp0 > 1); ++i)
					{
						if (demandedOps[i].IsZero)
							continue;
						let tmp1 = dag.ComputeNumSignBits(ops[i], demandedOps[i], depth + 1);
						tmp0 = Math.Min(tmp0, tmp1);
					}
					return tmp0;
				}
			}
		}
		// Fallback case.
		return 1;
	}

	public override SDValue UnwrapAddress(SDValue n)
	{
		if ((n.mNode.mOpcode == X86ISD.Wrapper) || (n.mNode.mOpcode == X86ISD.WrapperRIP))
			return n.mNode[0];
		return n;
	}
}
