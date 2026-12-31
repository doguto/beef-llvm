// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (multiplications)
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
	/// Decompose 256-bit ops into 128-bit ops.
	/// Lower v16i8/v32i8/v64i8 mul as sign-extension to v8i16/v16i16/v32i16
	/// vector pairs, multiply and truncate.
	/// For vXi8 mul, try PMADDUBSW to avoid the need for extension.
	/// Don't do this if we only need to unpack one half.
	/// Extract the lo/hi parts to any extend to i16.
	/// We're going to mask off the low byte of each result element of the
	/// pmullw, so it doesn't matter what's in the high byte of each 16-bit
	/// element.
	/// Multiply, mask the lower 8bits of the lo/hi results and pack.
	/// Lower v4i32 mul as 2x shuffle, 2x pmuludq, 2x shuffle.
	/// Extract the odd parts.
	/// Multiply the even parts.
	/// Now multiply odd parts.
	/// Merge the two vectors back together with a shuffle. This expands into 2
	/// shuffles.
	///  Ahi = psrlqi(a, 32);
	///  Bhi = psrlqi(b, 32);
	///  AloBlo = pmuludq(a, b);
	///  AloBhi = pmuludq(a, Bhi);
	///  AhiBlo = pmuludq(Ahi, b);
	///  Hi = psllqi(AloBhi + AhiBlo, 32);
	///  return AloBlo + Hi;
	/// Only multiply lo/hi halves that aren't known to be zero.
	static SDValue LowervXi8MulWithUNPCK(SDValue a, SDValue b, SDLoc loc, MVT type, bool isSigned, X86Subtarget subtarget, SelectionDAG dag,
		SDValue* low = null)
	{
		// For vXi8 we will unpack the low and high half of each 128 bit lane to widen
		// to a vXi16 type. Do the multiplies, shift the results and pack the half
		// lane results back together.
		// We'll take different approaches for signed and unsigned.
		// For unsigned we'll use punpcklbw/punpckhbw to zero extend the bytes to
		// words and use pmullw to calculate the full 16-bit product.
		// For signed we'll use punpcklbw/punpckbw to extend the bytes to words and
		// shift them left into the upper byte of each word. This allows us to use
		// pmulhw to calculate the full 16-bit product. This trick means we don't
		// need to sign extend the bytes to use pmullw.
		let exVT = MVT.Vector(MVT.i16, type.Count / 2);
		let zero = dag.GetConstant(0, loc, type);
		SDValue aLo = default;
		SDValue aHi = default;
		SDValue bLo = default;
		SDValue bHi = default;
		if (isSigned)
		{
			aLo = dag.GetBitcast(exVT, GetUnpackl(dag, loc, type, zero, a));
			bLo = dag.GetBitcast(exVT, GetUnpackl(dag, loc, type, zero, b));
			aHi = dag.GetBitcast(exVT, GetUnpackh(dag, loc, type, zero, a));
			bHi = dag.GetBitcast(exVT, GetUnpackh(dag, loc, type, zero, b));
		}
		else
		{
			aLo = dag.GetBitcast(exVT, GetUnpackl(dag, loc, type, a, zero));
			bLo = dag.GetBitcast(exVT, GetUnpackl(dag, loc, type, b, zero));
			aHi = dag.GetBitcast(exVT, GetUnpackh(dag, loc, type, a, zero));
			bHi = dag.GetBitcast(exVT, GetUnpackh(dag, loc, type, b, zero));
		}
		// Multiply, lshr the upper 8bits to the lower 8bits of the lo/hi results and
		// pack back to vXi8.
		int32 mulOpc = isSigned ? ISD.MULHS : ISD.MUL;
		let rLo = dag.GetNode(mulOpc, loc, exVT, aLo, bLo);
		let rHi = dag.GetNode(mulOpc, loc, exVT, aHi, bHi);
		if (low != null)
			*low = GetPack(dag, subtarget, loc, type, rLo, rHi);
		return GetPack(dag, subtarget, loc, type, rLo, rHi, true);
	}

	static SDValue LowerMULH(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		SDLoc loc = op;
		let type = op.SimpleType;
		let isSigned = op.mNode.mOpcode == ISD.MULHS;
		let numElts = type.Count;
		let a = op[0];
		let b = op[1];
		// Decompose 256-bit ops into 128-bit ops.
		if (type.Is256BitVector && !subtarget.HasInt256)
			return SplitVectorIntBinary(op, dag, loc);
		if (((type == MVT.v32i16) || (type == MVT.v64i8)) && !subtarget.HasBWI)
			return SplitVectorIntBinary(op, dag, loc);
		if ((type == MVT.v4i32) || (type == MVT.v8i32) || (type == MVT.v16i32))
		{
			// PMULxD operations multiply each even value (starting at 0) of LHS with
			// the related value of RHS and produce a widen result.
			// E.g., PMULUDQ <4 x i32> <a|b|c|d>, <4 x i32> <e|f|g|h>
			// => <2 x i64> <ae|cg>
			// In other word, to have all the results, we need to perform two PMULxD:
			// 1. one with the even values.
			// 2. one with the odd values.
			// To achieve #2, with need to place the odd values at an even position.
			// Place the odd value at an even position (basically, shift all values 1
			// step to the left):
			int32[?] mask = .(1, -1, 3, -1, 5, -1, 7, -1, 9, -1, 11, -1, 13, -1, 15, -1);
			// <a|b|c|d> => <b|undef|d|undef>
			let odd0 = dag.GetVectorShuffle(type, loc, a, a, Span<int32>(&mask, numElts));
			// <e|f|g|h> => <f|undef|h|undef>
			let odd1 = dag.GetVectorShuffle(type, loc, b, b, Span<int32>(&mask, numElts));
			// Emit two multiplies, one for the lower 2 ints and one for the higher 2
			// ints.
			let mulVT = MVT.Vector(MVT.i64, numElts / 2);
			int32 opcode = (isSigned && subtarget.HasSSE41) ? X86ISD.PMULDQ : X86ISD.PMULUDQ;
			// PMULUDQ <4 x i32> <a|b|c|d>, <4 x i32> <e|f|g|h>
			// => <2 x i64> <ae|cg>
			let mul1 = dag.GetBitcast(type, dag.GetNode(opcode, loc, mulVT, dag.GetBitcast(mulVT, a), dag.GetBitcast(mulVT, b)));
			// PMULUDQ <4 x i32> <b|undef|d|undef>, <4 x i32> <f|undef|h|undef>
			// => <2 x i64> <bf|dh>
			let mul2 = dag.GetBitcast(type, dag.GetNode(opcode, loc, mulVT, dag.GetBitcast(mulVT, odd0), dag.GetBitcast(mulVT, odd1)));
			// Shuffle it back into the right order.
			let shufMask = scope List<int32>()..Resize(numElts);
			for (int i = 0; i != numElts; ++i)
				shufMask[i] = (.)((((i / 2) * 2) + ((i % 2) * numElts)) + 1);
			var res = dag.GetVectorShuffle(type, loc, mul1, mul2, shufMask);
			// If we have a signed multiply but no PMULDQ fix up the result of an
			// unsigned multiply.
			if (isSigned && !subtarget.HasSSE41)
			{
				let zero = dag.GetConstant(0, loc, type);
				let t1 = dag.GetNode(ISD.AND, loc, type, dag.GetSetCC(loc, type, zero, a, CondCode.SETGT), b);
				let t2 = dag.GetNode(ISD.AND, loc, type, dag.GetSetCC(loc, type, zero, b, CondCode.SETGT), a);
				let fixup = dag.GetNode(ISD.ADD, loc, type, t1, t2);
				res = dag.GetNode(ISD.SUB, loc, type, res, fixup);
			}
			return res;
		}
		// Only i8 vectors should need custom lowering after this.
		// Lower v16i8/v32i8 as extension to v8i16/v16i16 vector pairs, multiply,
		// logical shift down the upper half and pack back to i8.
		// With SSE41 we can use sign/zero extend, but for pre-SSE41 we unpack
		// and then ashr/lshr the upper bits down to the lower bits before multiply.
		if (((type == MVT.v16i8) && subtarget.HasInt256) || ((type == MVT.v32i8) && subtarget.CanExtendTo512BW))
		{
			let exVT = MVT.Vector(MVT.i16, numElts);
			int32 exAVX = isSigned ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
			let exA = dag.GetNode(exAVX, loc, exVT, a);
			let exB = dag.GetNode(exAVX, loc, exVT, b);
			var mul = dag.GetNode(ISD.MUL, loc, exVT, exA, exB);
			mul = GetTargetVShiftByConstNode(X86ISD.VSRLI, loc, exVT, mul, 8, dag);
			return dag.GetNode(ISD.TRUNCATE, loc, type, mul);
		}
		return LowervXi8MulWithUNPCK(a, b, loc, type, isSigned, subtarget, dag);
	}

	/// Custom lowering for SMULO/UMULO.
	static SDValue LowerMULO(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = op.SimpleType;
		// Scalars defer to LowerXALUO.
		if (!type.IsVector)
			return LowerXALUO(op, dag);
		SDLoc loc = op;
		let isSigned = op.mNode.mOpcode == ISD.SMULO;
		let a = op[0];
		let b = op[1];
		let ovfVT = op.mNode.GetType(1);
		if (((type == MVT.v32i8) && !subtarget.HasInt256) || ((type == MVT.v64i8) && !subtarget.HasBWI))
		{
			// Extract the LHS Lo/Hi vectors
			SDValue lhsLo = default;
			SDValue lhsHi = default;
			(lhsLo, lhsHi) = SplitVector(a, dag, loc);
			// Extract the RHS Lo/Hi vectors
			SDValue rhsLo = default;
			SDValue rhsHi = default;
			(rhsLo, rhsHi) = SplitVector(b, dag, loc);
			EVT loOvfVT = default;
			EVT hiOvfVT = default;
			(loOvfVT, hiOvfVT) = dag.GetSplitDestVTs(ovfVT);
			let loVTs = dag.GetVTList(lhsLo.Type, loOvfVT);
			let hiVTs = dag.GetVTList(lhsHi.Type, hiOvfVT);
			// Issue the split operations.
			let lo = dag.GetNode(op.Opcode, loc, loVTs, lhsLo, rhsLo);
			let hi = dag.GetNode(op.Opcode, loc, hiVTs, lhsHi, rhsHi);
			// Join the separate data results and the overflow results.
			let res = dag.GetNode(ISD.CONCAT_VECTORS, loc, type, lo, hi);
			let ovf = dag.GetNode(ISD.CONCAT_VECTORS, loc, ovfVT, lo.GetValue(1), hi.GetValue(1));
			return dag.GetMergeValues(SDValue[?](res, ovf), loc);
		}
		let tli = dag.mTLI;
		var setccVT = tli.GetSetCCResultType(dag.mDataLayout, type);
		if (((type == MVT.v16i8) && subtarget.HasInt256) || ((type == MVT.v32i8) && subtarget.CanExtendTo512BW))
		{
			let numElts = type.Count;
			let exVT = MVT.Vector(MVT.i16, numElts);
			int32 exAVX = isSigned ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
			let exA = dag.GetNode(exAVX, loc, exVT, a);
			let exB = dag.GetNode(exAVX, loc, exVT, b);
			let mul = dag.GetNode(ISD.MUL, loc, exVT, exA, exB);
			let low = dag.GetNode(ISD.TRUNCATE, loc, type, mul);
			SDValue ovf = default;
			if (isSigned)
			{
				SDValue high = default;
				SDValue lowSign = default;
				if ((ovfVT.Scalar == MVT.i1) && (subtarget.HasBWI || subtarget.CanExtendTo512DQ))
				{
					// Rather the truncating try to do the compare on vXi16 or vXi32.
					// Shift the high down filling with sign bits.
					high = GetTargetVShiftByConstNode(X86ISD.VSRAI, loc, exVT, mul, 8, dag);
					// Fill all 16 bits with the sign bit from the low.
					lowSign = GetTargetVShiftByConstNode(X86ISD.VSHLI, loc, exVT, mul, 8, dag);
					lowSign = GetTargetVShiftByConstNode(X86ISD.VSRAI, loc, exVT, lowSign, 15, dag);
					setccVT = ovfVT;
					if (!subtarget.HasBWI)
					{
						// We can't do a vXi16 compare so sign extend to v16i32.
						high = dag.GetNode(ISD.SIGN_EXTEND, loc, MVT.v16i32, high);
						lowSign = dag.GetNode(ISD.SIGN_EXTEND, loc, MVT.v16i32, lowSign);
					}
				}
				else
				{
					// Otherwise do the compare at vXi8.
					high = GetTargetVShiftByConstNode(X86ISD.VSRLI, loc, exVT, mul, 8, dag);
					high = dag.GetNode(ISD.TRUNCATE, loc, type, high);
					lowSign = dag.GetNode(ISD.SRA, loc, type, low, dag.GetConstant(7, loc, type));
				}
				ovf = dag.GetSetCC(loc, setccVT, lowSign, high, CondCode.SETNE);
			}
			else
			{
				var high = GetTargetVShiftByConstNode(X86ISD.VSRLI, loc, exVT, mul, 8, dag);
				if ((ovfVT.Scalar == MVT.i1) && (subtarget.HasBWI || subtarget.CanExtendTo512DQ))
				{
					// Rather the truncating try to do the compare on vXi16 or vXi32.
					setccVT = ovfVT;
					if (!subtarget.HasBWI)
					{
						// We can't do a vXi16 compare so sign extend to v16i32.
						high = dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.v16i32, high);
					}
				}
				else
				{
					// Otherwise do the compare at vXi8.
					high = dag.GetNode(ISD.TRUNCATE, loc, type, high);
				}
				ovf = dag.GetSetCC(loc, setccVT, high, dag.GetConstant(0, loc, high.Type), CondCode.SETNE);
			}
			ovf = dag.GetSExtOrTrunc(ovf, loc, ovfVT);
			return dag.GetMergeValues(SDValue[?](low, ovf), loc);
		}
		SDValue low = default;
		let high = LowervXi8MulWithUNPCK(a, b, loc, type, isSigned, subtarget, dag, &low);
		SDValue ovf = default;
		if (isSigned)
		{
			// SMULO overflows if the high bits don't match the sign of the low.
			let lowSign = dag.GetNode(ISD.SRA, loc, type, low, dag.GetConstant(7, loc, type));
			ovf = dag.GetSetCC(loc, setccVT, lowSign, high, CondCode.SETNE);
		}
		else
		{
			// UMULO overflows if the high bits are non-zero.
			ovf = dag.GetSetCC(loc, setccVT, high, dag.GetConstant(0, loc, type), CondCode.SETNE);
		}
		ovf = dag.GetSExtOrTrunc(ovf, loc, ovfVT);
		return dag.GetMergeValues(SDValue[?](low, ovf), loc);
	}
}
