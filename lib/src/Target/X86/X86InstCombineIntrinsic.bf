// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86InstCombineIntrinsic.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.InstCombine;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.Analysis.ValueTracking;
using static BeefLLVM.Analysis.VectorUtils;
using static BeefLLVM.IR.Algorithms;
using static BeefLLVM.IR.GepTypes;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Target;

/// The folds of X86 intrinsics that instcombine asks the target for.
class X86InstCombine : TargetInstCombine
{
	static uint64 Mask(int bits) => (bits >= 64) ? uint64.MaxValue : (((uint64)1 << bits) - 1);

	/// Return a constant boolean vector that has true elements in all positions
	/// where the input constant data vector has an element with the sign bit set.
	static Constant GetNegativeIsTrueBoolVec(Constant v, DataLayout dl)
	{
		var v;
		let intTy = IRType.IntegerVector(v.mType);
		v = ConstantExpr.BitCast(v, intTy);
		v = ConstantFolding.ConstantFoldCompareInstOperands(CmpPredicate.ISGT, Constant.NullValue(intTy), v, dl);
		return v;
	}

	/// Convert the x86 XMM integer vector mask to a vector of bools based on
	/// each element's most significant bit (the sign bit).
	static Value GetBoolVecFromMask(Value mask, DataLayout dl)
	{
		// Fold Constant Mask.
		if (let constantMask = AsConstantDataVector(mask))
			return GetNegativeIsTrueBoolVec(constantMask, dl);

		// Mask was extended from a boolean vector.
		Value extMask = null;
		if (Match(mask, m_SExt(m_Value(ref extMask))) && extMask.mType.IsIntOrIntVectorOf(1))
			return extMask;

		return null;
	}

	// TODO: If the x86 backend knew how to convert a bool vector mask back to an
	// XMM register mask efficiently, we could transform all x86 masked intrinsics
	// to LLVM masked intrinsics and remove the x86 masked intrinsic defs.
	static Instruction SimplifyX86MaskedLoad(CallBase ii, InstCombiner ic)
	{
		let ptr = ii.GetOperand(0);
		let mask = ii.GetOperand(1);
		let zeroVec = Constant.NullValue(ii.mType);

		// Zero Mask - masked load instruction creates a zero vector.
		if (mask is ConstantAggregateZero)
			return ic.ReplaceInstUsesWith(ii, zeroVec);

		// The mask is constant or extended from a bool vector. Convert this x86
		// intrinsic to the LLVM intrinsic to allow target-independent optimizations.
		if (let boolMask = GetBoolVecFromMask(mask, ic.DataLayout))
		{
			// The pass-through vector for an x86 masked load is a zero vector.
			let newMaskedLoad = ic.Builder.CreateMaskedLoad(ii.mType, ptr, 1, boolMask, zeroVec);
			return ic.ReplaceInstUsesWith(ii, newMaskedLoad);
		}

		return null;
	}

	// TODO: If the x86 backend knew how to convert a bool vector mask back to an
	// XMM register mask efficiently, we could transform all x86 masked intrinsics
	// to LLVM masked intrinsics and remove the x86 masked intrinsic defs.
	static bool SimplifyX86MaskedStore(CallBase ii, InstCombiner ic)
	{
		let ptr = ii.GetOperand(0);
		let mask = ii.GetOperand(1);
		let vec = ii.GetOperand(2);

		// Zero Mask - this masked store instruction does nothing.
		if (mask is ConstantAggregateZero)
		{
			ic.EraseInstFromFunction(ii);
			return true;
		}

		// The SSE2 version is too weird (eg, unaligned but non-temporal) to do
		// anything else at this level.
		if (ii.IntrinsicID == .X86Sse2MaskmovDqu)
			return false;

		// The mask is constant or extended from a bool vector. Convert this x86
		// intrinsic to the LLVM intrinsic to allow target-independent optimizations.
		if (let boolMask = GetBoolVecFromMask(mask, ic.DataLayout))
		{
			int addrSpace = ptr.mType.AddressSpace;
			let vecPtrTy = vec.Context.GetPointer(addrSpace);
			let ptrCast = ic.Builder.CreateBitCast(ptr, vecPtrTy, "castvec");

			ic.Builder.CreateMaskedStore(vec, ptrCast, 1, boolMask);

			// 'Replace uses' doesn't work for stores. Erase the original masked store.
			ic.EraseInstFromFunction(ii);
			return true;
		}

		return false;
	}

	static Value SimplifyX86immShift(CallBase ii, FoldingBuilder builder)
	{
		bool logicalShift = false;
		bool shiftLeft = false;
		bool isImm = false;

		switch (ii.IntrinsicID)
		{
		case .X86Sse2PsraiD, .X86Sse2PsraiW, .X86Avx2PsraiD, .X86Avx2PsraiW, .X86Avx512PsraiQ128, .X86Avx512PsraiQ256, .X86Avx512PsraiD512,
			.X86Avx512PsraiQ512, .X86Avx512PsraiW512:
			isImm = true;
			fallthrough;
		case .X86Sse2PsraD, .X86Sse2PsraW, .X86Avx2PsraD, .X86Avx2PsraW, .X86Avx512PsraQ128, .X86Avx512PsraQ256, .X86Avx512PsraD512,
			.X86Avx512PsraQ512, .X86Avx512PsraW512:
			logicalShift = false;
			shiftLeft = false;
		case .X86Sse2PsrliD, .X86Sse2PsrliQ, .X86Sse2PsrliW, .X86Avx2PsrliD, .X86Avx2PsrliQ, .X86Avx2PsrliW, .X86Avx512PsrliD512,
			.X86Avx512PsrliQ512, .X86Avx512PsrliW512:
			isImm = true;
			fallthrough;
		case .X86Sse2PsrlD, .X86Sse2PsrlQ, .X86Sse2PsrlW, .X86Avx2PsrlD, .X86Avx2PsrlQ, .X86Avx2PsrlW, .X86Avx512PsrlD512, .X86Avx512PsrlQ512,
			.X86Avx512PsrlW512:
			logicalShift = true;
			shiftLeft = false;
		case .X86Sse2PslliD, .X86Sse2PslliQ, .X86Sse2PslliW, .X86Avx2PslliD, .X86Avx2PslliQ, .X86Avx2PslliW, .X86Avx512PslliD512,
			.X86Avx512PslliQ512, .X86Avx512PslliW512:
			isImm = true;
			fallthrough;
		case .X86Sse2PsllD, .X86Sse2PsllQ, .X86Sse2PsllW, .X86Avx2PsllD, .X86Avx2PsllQ, .X86Avx2PsllW, .X86Avx512PsllD512, .X86Avx512PsllQ512,
			.X86Avx512PsllW512:
			logicalShift = true;
			shiftLeft = true;
		default:
			Runtime.FatalError("Unexpected intrinsic!");
		}

		let vec = ii.GetOperand(0);
		var amt = ii.GetOperand(1);
		let vt = vec.mType;
		let svt = vt.ElementType;
		let amtVT = amt.mType;
		int vWidth = (int)vt.NumElements;
		int bitWidth = (int)((uint64)svt.PrimitiveSizeInBits);

		// If the shift amount is guaranteed to be in-range we can replace it with a
		// generic shift. If its guaranteed to be out of range, logical shifts combine
		// to zero and arithmetic shifts are clamped to (BitWidth - 1).
		if (isImm)
		{
			let knownAmtBits = ValueTracking.ComputeKnownBits(amt, ii.DataLayout);
			if (knownAmtBits.MaxValue.ULt((uint64)bitWidth))
			{
				amt = builder.CreateZExtOrTrunc(amt, svt);
				amt = builder.CreateVectorSplat(vWidth, amt);
				return logicalShift ? (shiftLeft ? builder.CreateShl(vec, amt) : builder.CreateLShr(vec, amt)) : builder.CreateAShr(vec, amt);
			}
			if (knownAmtBits.MinValue.UGe((uint64)bitWidth))
			{
				if (logicalShift)
					return Constant.NullValue(vt);
				amt = ConstantInt.Get(svt, (uint64)(bitWidth - 1));
				return builder.CreateAShr(vec, builder.CreateVectorSplat(vWidth, amt));
			}
		}
		else
		{
			// Ensure the first element has an in-range value and the rest of the
			// elements in the bottom 64 bits are zero.
			int numAmtElts = (int)amtVT.NumElements;
			let demandedLower = APInt.OneBit(numAmtElts, 0);
			let demandedUpper = APInt.BitsSet(numAmtElts, 1, numAmtElts / 2);
			let knownLowerBits = ValueTracking.ComputeKnownBits(amt, demandedLower, ii.DataLayout);
			let knownUpperBits = ValueTracking.ComputeKnownBits(amt, demandedUpper, ii.DataLayout);
			if (knownLowerBits.MaxValue.ULt((uint64)bitWidth) && (demandedUpper.IsZero || knownUpperBits.IsZero))
			{
				let zeroSplat = scope List<int32>()..Resize(vWidth);
				amt = builder.CreateShuffleVector(amt, zeroSplat);
				return logicalShift ? (shiftLeft ? builder.CreateShl(vec, amt) : builder.CreateLShr(vec, amt)) : builder.CreateAShr(vec, amt);
			}
		}

		// Simplify if count is constant vector.
		let cdv = AsConstantDataVector(amt);
		if (cdv == null)
			return null;

		// SSE2/AVX2 uses all the first 64-bits of the 128-bit vector
		// operand to compute the shift amount.

		// Concatenate the sub-elements to create the 64-bit value.
		var count = APInt(64, 0);
		for (int i = 0, int numSubElts = 64 / bitWidth; i != numSubElts; i++)
		{
			int subEltIdx = (numSubElts - 1) - i;
			let subElt = (ConstantInt)cdv.GetElement(subEltIdx);
			count = count.Shl(bitWidth);
			count |= subElt.mValue.ZExtOrTrunc(64);
		}

		// If shift-by-zero then just return the original value.
		if (count.IsZero)
			return vec;

		// Handle cases when Shift >= BitWidth.
		if (count.UGe((uint64)bitWidth))
		{
			// If LogicalShift - just return zero.
			if (logicalShift)
				return Constant.NullValue(vt);

			// If ArithmeticShift - clamp Shift to (BitWidth - 1).
			count = APInt(64, (uint64)(bitWidth - 1));
		}

		// Get a constant vector of the same type as the first operand.
		let shiftAmt = ConstantInt.Get(svt, count.ZExtOrTrunc(bitWidth));
		let shiftVec = builder.CreateVectorSplat(vWidth, shiftAmt);

		if (shiftLeft)
			return builder.CreateShl(vec, shiftVec);

		if (logicalShift)
			return builder.CreateLShr(vec, shiftVec);

		return builder.CreateAShr(vec, shiftVec);
	}

	// Attempt to simplify AVX2 per-element shift intrinsics to a generic IR shift.
	// Unlike the generic IR shifts, the intrinsics have defined behaviour for out
	// of range shift amounts (logical - set to zero, arithmetic - splat sign bit).
	static Value SimplifyX86varShift(CallBase ii, FoldingBuilder builder)
	{
		bool logicalShift = false;
		bool shiftLeft = false;

		switch (ii.IntrinsicID)
		{
		case .X86Avx2PsravD, .X86Avx2PsravD256, .X86Avx512PsravQ128, .X86Avx512PsravQ256, .X86Avx512PsravD512, .X86Avx512PsravQ512,
			.X86Avx512PsravW128, .X86Avx512PsravW256, .X86Avx512PsravW512:
			logicalShift = false;
			shiftLeft = false;
		case .X86Avx2PsrlvD, .X86Avx2PsrlvD256, .X86Avx2PsrlvQ, .X86Avx2PsrlvQ256, .X86Avx512PsrlvD512, .X86Avx512PsrlvQ512, .X86Avx512PsrlvW128,
			.X86Avx512PsrlvW256, .X86Avx512PsrlvW512:
			logicalShift = true;
			shiftLeft = false;
		case .X86Avx2PsllvD, .X86Avx2PsllvD256, .X86Avx2PsllvQ, .X86Avx2PsllvQ256, .X86Avx512PsllvD512, .X86Avx512PsllvQ512, .X86Avx512PsllvW128,
			.X86Avx512PsllvW256, .X86Avx512PsllvW512:
			logicalShift = true;
			shiftLeft = true;
		default:
			Runtime.FatalError("Unexpected intrinsic!");
		}

		let vec = ii.GetOperand(0);
		let amt = ii.GetOperand(1);
		let vt = ii.mType;
		let svt = vt.ElementType;
		int numElts = (int)vt.NumElements;
		int bitWidth = svt.BitWidth;

		// If the shift amount is guaranteed to be in-range we can replace it with a
		// generic shift.
		let knownAmt = ValueTracking.ComputeKnownBits(amt, ii.DataLayout);
		if (knownAmt.MaxValue.ULt((uint64)bitWidth))
			return logicalShift ? (shiftLeft ? builder.CreateShl(vec, amt) : builder.CreateLShr(vec, amt)) : builder.CreateAShr(vec, amt);

		// Simplify if all shift amounts are constant/undef.
		let cShift = amt as Constant;
		if (cShift == null)
			return null;

		// Collect each element's shift amount.
		// We also collect special cases: UNDEF = -1, OUT-OF-RANGE = BitWidth.
		bool anyOutOfRange = false;
		let shiftAmts = scope List<int>();
		for (int i = 0; i < numElts; i++)
		{
			let cElt = cShift.GetAggregateElement(i);
			if (cElt is UndefValue)
			{
				shiftAmts.Add(-1);
				continue;
			}

			let cOp = cElt as ConstantInt;
			if (cOp == null)
				return null;

			// Handle out of range shifts.
			// If LogicalShift - set to BitWidth (special case).
			// If ArithmeticShift - set to (BitWidth - 1) (sign splat).
			let shiftVal = cOp.mValue;
			if (shiftVal.UGe((uint64)bitWidth))
			{
				anyOutOfRange = logicalShift;
				shiftAmts.Add(logicalShift ? bitWidth : bitWidth - 1);
				continue;
			}

			shiftAmts.Add((int)shiftVal.ZExtValue);
		}

		// If all elements out of range or UNDEF, return vector of zeros/undefs.
		// ArithmeticShift should only hit this if they are all UNDEF.
		bool OutOfRange(int idx)
		{
			return (idx < 0) || (bitWidth <= idx);
		}
		if (AllOf(shiftAmts, scope => OutOfRange))
		{
			let constantVec = scope List<Constant>();
			for (let idx in shiftAmts)
			{
				if (idx < 0)
					constantVec.Add(UndefValue.Get(svt));
				else
					constantVec.Add(Constant.NullValue(svt));
			}
			return ConstantAggregate.Get(constantVec);
		}

		// We can't handle only some out of range values with generic logical shifts.
		if (anyOutOfRange)
			return null;

		// Build the shift amount constant vector.
		let shiftVecAmts = scope List<Constant>();
		for (let idx in shiftAmts)
		{
			if (idx < 0)
				shiftVecAmts.Add(UndefValue.Get(svt));
			else
				shiftVecAmts.Add(ConstantInt.Get(svt, (uint64)idx));
		}
		let shiftVec = ConstantAggregate.Get(shiftVecAmts);

		if (shiftLeft)
			return builder.CreateShl(vec, shiftVec);

		if (logicalShift)
			return builder.CreateLShr(vec, shiftVec);

		return builder.CreateAShr(vec, shiftVec);
	}

	static Value SimplifyX86pack(CallBase ii, FoldingBuilder builder, bool isSigned)
	{
		var arg0 = ii.GetOperand(0);
		var arg1 = ii.GetOperand(1);
		let resTy = ii.mType;

		// Fast all undef handling.
		if ((arg0 is UndefValue) && (arg1 is UndefValue))
			return UndefValue.Get(resTy);

		let argTy = arg0.mType;
		int numLanes = (int)(((uint64)resTy.PrimitiveSizeInBits) / 128);
		int numSrcElts = (int)argTy.NumElements;

		int numSrcEltsPerLane = numSrcElts / numLanes;
		int dstScalarSizeInBits = resTy.ScalarSizeInBits;
		int srcScalarSizeInBits = argTy.ScalarSizeInBits;

		// Constant folding.
		if ((!(arg0 is Constant)) || (!(arg1 is Constant)))
			return null;

		// Clamp Values - signed/unsigned both use signed clamp values, but they
		// differ on the min/max values.
		APInt minValue = default;
		APInt maxValue = default;
		if (isSigned)
		{
			// PACKSS: Truncate signed value with signed saturation.
			// Source values less than dst minint are saturated to minint.
			// Source values greater than dst maxint are saturated to maxint.
			minValue = APInt.SignedMin(dstScalarSizeInBits).SExt(srcScalarSizeInBits);
			maxValue = APInt.SignedMax(dstScalarSizeInBits).SExt(srcScalarSizeInBits);
		}
		else
		{
			// PACKUS: Truncate signed value with unsigned saturation.
			// Source values less than zero are saturated to zero.
			// Source values greater than dst maxuint are saturated to maxuint.
			minValue = APInt.Zero(srcScalarSizeInBits);
			maxValue = APInt.LowBitsSet(srcScalarSizeInBits, dstScalarSizeInBits);
		}

		let minC = Constant.IntegerValue(argTy, minValue);
		let maxC = Constant.IntegerValue(argTy, maxValue);
		arg0 = builder.CreateSelect(builder.CreateICmpSLT(arg0, minC), minC, arg0);
		arg1 = builder.CreateSelect(builder.CreateICmpSLT(arg1, minC), minC, arg1);
		arg0 = builder.CreateSelect(builder.CreateICmpSGT(arg0, maxC), maxC, arg0);
		arg1 = builder.CreateSelect(builder.CreateICmpSGT(arg1, maxC), maxC, arg1);

		// Shuffle clamped args together at the lane level.
		let packMask = scope List<int32>();
		for (int lane = 0; lane != numLanes; lane++)
		{
			for (int elt = 0; elt != numSrcEltsPerLane; elt++)
				packMask.Add((int32)(elt + (lane * numSrcEltsPerLane)));
			for (int elt = 0; elt != numSrcEltsPerLane; elt++)
				packMask.Add((int32)((elt + (lane * numSrcEltsPerLane)) + numSrcElts));
		}
		let shuffle = builder.CreateShuffleVector(arg0, arg1, packMask);

		// Truncate to dst size.
		return builder.CreateTrunc(shuffle, resTy);
	}

	static Value SimplifyX86pmulh(CallBase ii, FoldingBuilder builder, bool isSigned, bool isRounding)
	{
		let arg0 = ii.GetOperand(0);
		let arg1 = ii.GetOperand(1);
		let resTy = ii.mType;
		let argTy = arg0.mType;

		// Multiply by undef -> zero (NOT undef!) as other arg could still be zero.
		if ((arg0 is UndefValue) || (arg1 is UndefValue))
			return Constant.NullValue(resTy);

		// Multiply by zero.
		if ((arg0 is ConstantAggregateZero) || (arg1 is ConstantAggregateZero))
			return Constant.NullValue(resTy);

		// Multiply by one.
		if (!isRounding)
		{
			if (Match(arg0, m_One()))
				return isSigned ? builder.CreateAShr(arg1, 15) : Constant.NullValue(resTy);
			if (Match(arg1, m_One()))
				return isSigned ? builder.CreateAShr(arg0, 15) : Constant.NullValue(resTy);
		}

		// Constant folding.
		if ((!(arg0 is Constant)) || (!(arg1 is Constant)))
			return null;

		// Extend to twice the width and multiply.
		Opcode cast = isSigned ? Opcode.SExt : Opcode.ZExt;
		let extTy = argTy.WithScalarType(argTy.mContext.GetInt(argTy.ScalarSizeInBits * 2));
		let lhs = builder.CreateCast(cast, arg0, extTy);
		let rhs = builder.CreateCast(cast, arg1, extTy);
		var mul = builder.CreateMul(lhs, rhs);

		if (isRounding)
		{
			// PMULHRSW: truncate to vXi18 of the most significant bits, add one and
			// extract bits[16:1].
			let rndEltTy = extTy.mContext.GetInt(18);
			let rndTy = IRType.Vector(rndEltTy, extTy);
			mul = builder.CreateLShr(mul, 14);
			mul = builder.CreateTrunc(mul, rndTy);
			mul = builder.CreateAdd(mul, ConstantInt.Get(rndTy, 1));
			mul = builder.CreateLShr(mul, 1);
		}
		else
		{
			// PMULH/PMULHU: extract the vXi16 most significant bits.
			mul = builder.CreateLShr(mul, 16);
		}

		return builder.CreateTrunc(mul, resTy);
	}

	static Value SimplifyX86pmadd(CallBase ii, FoldingBuilder builder, bool isPMADDWD)
	{
		let arg0 = ii.GetOperand(0);
		let arg1 = ii.GetOperand(1);
		let resTy = ii.mType;
		let argTy = arg0.mType;

		int numDstElts = (int)resTy.NumElements;

		// Multiply by undef -> zero (NOT undef!) as other arg could still be zero.
		if ((arg0 is UndefValue) || (arg1 is UndefValue))
			return Constant.NullValue(resTy);

		// Multiply by zero.
		if ((arg0 is ConstantAggregateZero) || (arg1 is ConstantAggregateZero))
			return Constant.NullValue(resTy);

		// Constant folding.
		if ((!(arg0 is Constant)) || (!(arg1 is Constant)))
			return null;

		// Split Lo/Hi elements pairs, extend and add together.
		// PMADDWD(X,Y) =
		// add(mul(sext(lhs[0]),sext(rhs[0])),mul(sext(lhs[1]),sext(rhs[1])))
		// PMADDUBSW(X,Y) =
		// sadd_sat(mul(zext(lhs[0]),sext(rhs[0])),mul(zext(lhs[1]),sext(rhs[1])))
		let loMask = scope List<int32>();
		let hiMask = scope List<int32>();
		for (int i = 0; i != numDstElts; i++)
		{
			loMask.Add((int32)((2 * i) + 0));
			hiMask.Add((int32)((2 * i) + 1));
		}

		var lhsLo = builder.CreateShuffleVector(arg0, loMask);
		var lhsHi = builder.CreateShuffleVector(arg0, hiMask);
		var rhsLo = builder.CreateShuffleVector(arg1, loMask);
		var rhsHi = builder.CreateShuffleVector(arg1, hiMask);

		Opcode lhsCast = isPMADDWD ? Opcode.SExt : Opcode.ZExt;
		lhsLo = builder.CreateCast(lhsCast, lhsLo, resTy);
		lhsHi = builder.CreateCast(lhsCast, lhsHi, resTy);
		rhsLo = builder.CreateCast(.SExt, rhsLo, resTy);
		rhsHi = builder.CreateCast(.SExt, rhsHi, resTy);
		let lo = builder.CreateMul(lhsLo, rhsLo);
		let hi = builder.CreateMul(lhsHi, rhsHi);
		return isPMADDWD ? builder.CreateAdd(lo, hi) : builder.CreateIntrinsic(resTy, .SaddSat, scope Value[](lo, hi));
	}

	static Value SimplifyX86movmsk(CallBase ii, FoldingBuilder builder)
	{
		let arg = ii.GetOperand(0);
		let resTy = ii.mType;

		// movmsk(undef) -> zero as we must ensure the upper bits are zero.
		if (arg is UndefValue)
			return Constant.NullValue(resTy);

		// Preserve previous behavior and give up.
		// TODO: treat as <8 x i8>.
		if (ii.IntrinsicID == .X86MmxPmovmskb)
			return null;

		let argTy = arg.mType;

		// Expand MOVMSK to compare/bitcast/zext:
		// e.g. PMOVMSKB(v16i8 x):
		// %cmp = icmp slt <16 x i8> %x, zeroinitializer
		// %int = bitcast <16 x i1> %cmp to i16
		// %res = zext i16 %int to i32
		int numElts = (int)argTy.NumElements;
		let integerTy = builder.mContext.GetInt(numElts);

		var res = builder.CreateBitCast(arg, IRType.IntegerVector(argTy));
		res = builder.CreateIsNeg(res);
		res = builder.CreateBitCast(res, integerTy);
		res = builder.CreateZExtOrTrunc(res, resTy);
		return res;
	}

	static Value SimplifyX86addcarry(CallBase ii, FoldingBuilder builder)
	{
		let carryIn = ii.GetOperand(0);
		let op1 = ii.GetOperand(1);
		let op2 = ii.GetOperand(2);
		let retTy = ii.mType;
		let opTy = op1.mType;

		// If carry-in is zero, this is just an unsigned add with overflow.
		if (Match(carryIn, m_ZeroInt()))
		{
			let uAdd = builder.CreateIntrinsic(.UaddWithOverflow, scope IRType[](opTy), scope Value[](op1, op2));
			// The types have to be adjusted to match the x86 call types.
			let uAddResult = builder.CreateExtractValue(uAdd, 0);
			let uAddOV = builder.CreateZExt(builder.CreateExtractValue(uAdd, 1), builder.mContext.Int8Type);
			Value res = PoisonValue.Get(retTy);
			res = builder.CreateInsertValue(res, uAddOV, 0);
			return builder.CreateInsertValue(res, uAddResult, 1);
		}

		return null;
	}

	/// A value and its truth table over the three operands of a ternary logic
	/// instruction.
	typealias LogicTerm = (Value value, uint8 table);

	static LogicTerm Or(FoldingBuilder builder, LogicTerm lhs, LogicTerm rhs) => (builder.CreateOr(lhs.value, rhs.value), lhs.table | rhs.table);

	static LogicTerm Xor(FoldingBuilder builder, LogicTerm lhs, LogicTerm rhs) => (builder.CreateXor(lhs.value, rhs.value), lhs.table ^ rhs.table);

	static LogicTerm And(FoldingBuilder builder, LogicTerm lhs, LogicTerm rhs) => (builder.CreateAnd(lhs.value, rhs.value), lhs.table & rhs.table);

	static LogicTerm Nor(FoldingBuilder builder, LogicTerm lhs, LogicTerm rhs) => Not(builder, Or(builder, lhs, rhs));

	static LogicTerm Xnor(FoldingBuilder builder, LogicTerm lhs, LogicTerm rhs) => Not(builder, Xor(builder, lhs, rhs));

	static LogicTerm Nand(FoldingBuilder builder, LogicTerm lhs, LogicTerm rhs) => Not(builder, And(builder, lhs, rhs));

	static LogicTerm Not(FoldingBuilder builder, LogicTerm term) => (builder.CreateNot(term.value), ~term.table);

	static Value SimplifyTernarylogic(CallBase ii, FoldingBuilder builder)
	{
		let argImm = ii.GetOperand(3) as ConstantInt;
		if ((argImm == null) || argImm.mValue.UGe(256))
			return null;

		let argA = ii.GetOperand(0);
		let argB = ii.GetOperand(1);
		let argC = ii.GetOperand(2);
		let type = ii.mType;

		bool aIsConst = Match(argA, m_ImmConstant());
		bool bIsConst = Match(argB, m_ImmConstant());
		bool cIsConst = Match(argC, m_ImmConstant());

		bool aBIsConst = aIsConst && bIsConst;
		bool aCIsConst = aIsConst && cIsConst;
		bool bCIsConst = bIsConst && cIsConst;
		bool aBCIsConst = aBIsConst && cIsConst;

		// Its a big table. Its difficult to go from Imm -> logic ops, but easy to
		// verify that a set of logic ops is correct. We track the logic ops through
		// the second value in the pair. At the end it should equal Imm.
		LogicTerm a = (argA, 0xf0);
		LogicTerm b = (argB, 0xcc);
		LogicTerm c = (argC, 0xaa);
		LogicTerm res = (null, 0);

		// Currently we only handle cases that convert directly to another instruction
		// or cases where all the ops are constant.  This is because we don't properly
		// handle creating ternary ops in the backend, so splitting them here may
		// cause regressions. As the backend improves, uncomment more cases.
		uint8 imm = (uint8)argImm.mValue.ZExtValue;
		switch (imm)
		{
		case 0x0:
			res = (Constant.NullValue(type), 0);
		case 0x1:
			if (aBCIsConst)
				res = Nor(builder, Or(builder, a, b), c);
		case 0x2:
			if (aBCIsConst)
				res = And(builder, Nor(builder, a, b), c);
		case 0x3:
			if (aBIsConst)
				res = Nor(builder, a, b);
		case 0x4:
			if (aBCIsConst)
				res = And(builder, Nor(builder, a, c), b);
		case 0x5:
			if (aCIsConst)
				res = Nor(builder, a, c);
		case 0x6:
			if (aBCIsConst)
				res = Nor(builder, a, Xnor(builder, b, c));
		case 0x7:
			if (aBCIsConst)
				res = Nor(builder, a, And(builder, b, c));
		case 0x8:
			if (aBCIsConst)
				res = Nor(builder, a, Nand(builder, b, c));
		case 0x9:
			if (aBCIsConst)
				res = Nor(builder, a, Xor(builder, b, c));
		case 0xa:
			if (aCIsConst)
				res = Nor(builder, a, Not(builder, c));
		case 0xb:
			if (aBCIsConst)
				res = Nor(builder, a, Nor(builder, c, Not(builder, b)));
		case 0xc:
			if (aBIsConst)
				res = Nor(builder, a, Not(builder, b));
		case 0xd:
			if (aBCIsConst)
				res = Nor(builder, a, Nor(builder, b, Not(builder, c)));
		case 0xe:
			if (aBCIsConst)
				res = Nor(builder, a, Nor(builder, b, c));
		case 0xf:
			res = Not(builder, a);
		case 0x10:
			if (aBCIsConst)
				res = And(builder, a, Nor(builder, b, c));
		case 0x11:
			if (bCIsConst)
				res = Nor(builder, b, c);
		case 0x12:
			if (aBCIsConst)
				res = Nor(builder, Xnor(builder, a, c), b);
		case 0x13:
			if (aBCIsConst)
				res = Nor(builder, And(builder, a, c), b);
		case 0x14:
			if (aBCIsConst)
				res = Nor(builder, Xnor(builder, a, b), c);
		case 0x15:
			if (aBCIsConst)
				res = Nor(builder, And(builder, a, b), c);
		case 0x16:
			if (aBCIsConst)
				res = Xor(builder, Xor(builder, a, b), And(builder, Nand(builder, a, b), c));
		case 0x17:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, a, b), Or(builder, Xnor(builder, a, b), c));
		case 0x18:
			if (aBCIsConst)
				res = Nor(builder, Xnor(builder, a, b), Xnor(builder, a, c));
		case 0x19:
			if (aBCIsConst)
				res = And(builder, Nand(builder, a, b), Xnor(builder, b, c));
		case 0x1a:
			if (aBCIsConst)
				res = Xor(builder, a, Or(builder, And(builder, a, b), c));
		case 0x1b:
			if (aBCIsConst)
				res = Xor(builder, a, Or(builder, Xnor(builder, a, b), c));
		case 0x1c:
			if (aBCIsConst)
				res = Xor(builder, a, Or(builder, And(builder, a, c), b));
		case 0x1d:
			if (aBCIsConst)
				res = Xor(builder, a, Or(builder, Xnor(builder, a, c), b));
		case 0x1e:
			if (aBCIsConst)
				res = Xor(builder, a, Or(builder, b, c));
		case 0x1f:
			if (aBCIsConst)
				res = Nand(builder, a, Or(builder, b, c));
		case 0x20:
			if (aBCIsConst)
				res = Nor(builder, Nand(builder, a, c), b);
		case 0x21:
			if (aBCIsConst)
				res = Nor(builder, Xor(builder, a, c), b);
		case 0x22:
			if (bCIsConst)
				res = Nor(builder, b, Not(builder, c));
		case 0x23:
			if (aBCIsConst)
				res = Nor(builder, b, Nor(builder, c, Not(builder, a)));
		case 0x24:
			if (aBCIsConst)
				res = Nor(builder, Xnor(builder, a, b), Xor(builder, a, c));
		case 0x25:
			if (aBCIsConst)
				res = Xor(builder, a, Nand(builder, Nand(builder, a, b), c));
		case 0x26:
			if (aBCIsConst)
				res = And(builder, Nand(builder, a, b), Xor(builder, b, c));
		case 0x27:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, Xnor(builder, a, b), c), b);
		case 0x28:
			if (aBCIsConst)
				res = And(builder, Xor(builder, a, b), c);
		case 0x29:
			if (aBCIsConst)
				res = Xor(builder, Xor(builder, a, b), Nor(builder, And(builder, a, b), c));
		case 0x2a:
			if (aBCIsConst)
				res = And(builder, Nand(builder, a, b), c);
		case 0x2b:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, Xnor(builder, a, b), Xor(builder, a, c)), a);
		case 0x2c:
			if (aBCIsConst)
				res = Nor(builder, Xnor(builder, a, b), Nor(builder, b, c));
		case 0x2d:
			if (aBCIsConst)
				res = Xor(builder, a, Or(builder, b, Not(builder, c)));
		case 0x2e:
			if (aBCIsConst)
				res = Xor(builder, a, Or(builder, Xor(builder, a, c), b));
		case 0x2f:
			if (aBCIsConst)
				res = Nand(builder, a, Or(builder, b, Not(builder, c)));
		case 0x30:
			if (aBIsConst)
				res = Nor(builder, b, Not(builder, a));
		case 0x31:
			if (aBCIsConst)
				res = Nor(builder, Nor(builder, a, Not(builder, c)), b);
		case 0x32:
			if (aBCIsConst)
				res = Nor(builder, Nor(builder, a, c), b);
		case 0x33:
			res = Not(builder, b);
		case 0x34:
			if (aBCIsConst)
				res = And(builder, Xor(builder, a, b), Nand(builder, b, c));
		case 0x35:
			if (aBCIsConst)
				res = Xor(builder, b, Or(builder, a, Xnor(builder, b, c)));
		case 0x36:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, a, c), b);
		case 0x37:
			if (aBCIsConst)
				res = Nand(builder, Or(builder, a, c), b);
		case 0x38:
			if (aBCIsConst)
				res = Nor(builder, Xnor(builder, a, b), Nor(builder, a, c));
		case 0x39:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, a, Not(builder, c)), b);
		case 0x3a:
			if (aBCIsConst)
				res = Xor(builder, b, Or(builder, a, Xor(builder, b, c)));
		case 0x3b:
			if (aBCIsConst)
				res = Nand(builder, Or(builder, a, Not(builder, c)), b);
		case 0x3c:
			res = Xor(builder, a, b);
		case 0x3d:
			if (aBCIsConst)
				res = Xor(builder, a, Or(builder, Nor(builder, a, c), b));
		case 0x3e:
			if (aBCIsConst)
				res = Xor(builder, a, Or(builder, Nor(builder, a, Not(builder, c)), b));
		case 0x3f:
			if (aBIsConst)
				res = Nand(builder, a, b);
		case 0x40:
			if (aBCIsConst)
				res = Nor(builder, Nand(builder, a, b), c);
		case 0x41:
			if (aBCIsConst)
				res = Nor(builder, Xor(builder, a, b), c);
		case 0x42:
			if (aBCIsConst)
				res = Nor(builder, Xor(builder, a, b), Xnor(builder, a, c));
		case 0x43:
			if (aBCIsConst)
				res = Xor(builder, a, Nand(builder, Nand(builder, a, c), b));
		case 0x44:
			if (bCIsConst)
				res = Nor(builder, c, Not(builder, b));
		case 0x45:
			if (aBCIsConst)
				res = Nor(builder, Nor(builder, b, Not(builder, a)), c);
		case 0x46:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, And(builder, a, c), b), c);
		case 0x47:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, Xnor(builder, a, c), b), c);
		case 0x48:
			if (aBCIsConst)
				res = And(builder, Xor(builder, a, c), b);
		case 0x49:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, Xnor(builder, a, b), And(builder, a, c)), c);
		case 0x4a:
			if (aBCIsConst)
				res = Nor(builder, Xnor(builder, a, c), Nor(builder, b, c));
		case 0x4b:
			if (aBCIsConst)
				res = Xor(builder, a, Or(builder, c, Not(builder, b)));
		case 0x4c:
			if (aBCIsConst)
				res = And(builder, Nand(builder, a, c), b);
		case 0x4d:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, Xor(builder, a, b), Xnor(builder, a, c)), a);
		case 0x4e:
			if (aBCIsConst)
				res = Xor(builder, a, Or(builder, Xor(builder, a, b), c));
		case 0x4f:
			if (aBCIsConst)
				res = Nand(builder, a, Nand(builder, b, Not(builder, c)));
		case 0x50:
			if (aCIsConst)
				res = Nor(builder, c, Not(builder, a));
		case 0x51:
			if (aBCIsConst)
				res = Nor(builder, Nor(builder, a, Not(builder, b)), c);
		case 0x52:
			if (aBCIsConst)
				res = And(builder, Xor(builder, a, c), Nand(builder, b, c));
		case 0x53:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, Xnor(builder, b, c), a), c);
		case 0x54:
			if (aBCIsConst)
				res = Nor(builder, Nor(builder, a, b), c);
		case 0x55:
			res = Not(builder, c);
		case 0x56:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, a, b), c);
		case 0x57:
			if (aBCIsConst)
				res = Nand(builder, Or(builder, a, b), c);
		case 0x58:
			if (aBCIsConst)
				res = Nor(builder, Nor(builder, a, b), Xnor(builder, a, c));
		case 0x59:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, a, Not(builder, b)), c);
		case 0x5a:
			res = Xor(builder, a, c);
		case 0x5b:
			if (aBCIsConst)
				res = Xor(builder, a, Or(builder, Nor(builder, a, b), c));
		case 0x5c:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, Xor(builder, b, c), a), c);
		case 0x5d:
			if (aBCIsConst)
				res = Nand(builder, Or(builder, a, Not(builder, b)), c);
		case 0x5e:
			if (aBCIsConst)
				res = Xor(builder, a, Or(builder, Nor(builder, a, Not(builder, b)), c));
		case 0x5f:
			if (aCIsConst)
				res = Nand(builder, a, c);
		case 0x60:
			if (aBCIsConst)
				res = And(builder, a, Xor(builder, b, c));
		case 0x61:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, Xnor(builder, a, b), And(builder, b, c)), c);
		case 0x62:
			if (aBCIsConst)
				res = Nor(builder, Nor(builder, a, c), Xnor(builder, b, c));
		case 0x63:
			if (aBCIsConst)
				res = Xor(builder, b, Or(builder, c, Not(builder, a)));
		case 0x64:
			if (aBCIsConst)
				res = Nor(builder, Nor(builder, a, b), Xnor(builder, b, c));
		case 0x65:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, b, Not(builder, a)), c);
		case 0x66:
			res = Xor(builder, b, c);
		case 0x67:
			if (aBCIsConst)
				res = Or(builder, Nor(builder, a, b), Xor(builder, b, c));
		case 0x68:
			if (aBCIsConst)
				res = Xor(builder, Xor(builder, a, b), Nor(builder, Nor(builder, a, b), c));
		case 0x69:
			if (aBCIsConst)
				res = Xor(builder, Xnor(builder, a, b), c);
		case 0x6a:
			if (aBCIsConst)
				res = Xor(builder, And(builder, a, b), c);
		case 0x6b:
			if (aBCIsConst)
				res = Or(builder, Nor(builder, a, b), Xor(builder, Xnor(builder, a, b), c));
		case 0x6c:
			if (aBCIsConst)
				res = Xor(builder, And(builder, a, c), b);
		case 0x6d:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, Xnor(builder, a, b), Nor(builder, a, c)), c);
		case 0x6e:
			if (aBCIsConst)
				res = Or(builder, Nor(builder, a, Not(builder, b)), Xor(builder, b, c));
		case 0x6f:
			if (aBCIsConst)
				res = Nand(builder, a, Xnor(builder, b, c));
		case 0x70:
			if (aBCIsConst)
				res = And(builder, a, Nand(builder, b, c));
		case 0x71:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, Xor(builder, a, b), Xor(builder, a, c)), a);
		case 0x72:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, Xor(builder, a, b), c), b);
		case 0x73:
			if (aBCIsConst)
				res = Nand(builder, Nand(builder, a, Not(builder, c)), b);
		case 0x74:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, Xor(builder, a, c), b), c);
		case 0x75:
			if (aBCIsConst)
				res = Nand(builder, Nand(builder, a, Not(builder, b)), c);
		case 0x76:
			if (aBCIsConst)
				res = Xor(builder, b, Or(builder, Nor(builder, b, Not(builder, a)), c));
		case 0x77:
			if (bCIsConst)
				res = Nand(builder, b, c);
		case 0x78:
			if (aBCIsConst)
				res = Xor(builder, a, And(builder, b, c));
		case 0x79:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, Xnor(builder, a, b), Nor(builder, b, c)), c);
		case 0x7a:
			if (aBCIsConst)
				res = Or(builder, Xor(builder, a, c), Nor(builder, b, Not(builder, a)));
		case 0x7b:
			if (aBCIsConst)
				res = Nand(builder, Xnor(builder, a, c), b);
		case 0x7c:
			if (aBCIsConst)
				res = Or(builder, Xor(builder, a, b), Nor(builder, c, Not(builder, a)));
		case 0x7d:
			if (aBCIsConst)
				res = Nand(builder, Xnor(builder, a, b), c);
		case 0x7e:
			if (aBCIsConst)
				res = Or(builder, Xor(builder, a, b), Xor(builder, a, c));
		case 0x7f:
			if (aBCIsConst)
				res = Nand(builder, And(builder, a, b), c);
		case 0x80:
			if (aBCIsConst)
				res = And(builder, And(builder, a, b), c);
		case 0x81:
			if (aBCIsConst)
				res = Nor(builder, Xor(builder, a, b), Xor(builder, a, c));
		case 0x82:
			if (aBCIsConst)
				res = And(builder, Xnor(builder, a, b), c);
		case 0x83:
			if (aBCIsConst)
				res = Nor(builder, Xor(builder, a, b), Nor(builder, c, Not(builder, a)));
		case 0x84:
			if (aBCIsConst)
				res = And(builder, Xnor(builder, a, c), b);
		case 0x85:
			if (aBCIsConst)
				res = Nor(builder, Xor(builder, a, c), Nor(builder, b, Not(builder, a)));
		case 0x86:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, Xnor(builder, a, b), Nor(builder, b, c)), c);
		case 0x87:
			if (aBCIsConst)
				res = Xor(builder, a, Nand(builder, b, c));
		case 0x88:
			res = And(builder, b, c);
		case 0x89:
			if (aBCIsConst)
				res = Xor(builder, b, Nor(builder, Nor(builder, b, Not(builder, a)), c));
		case 0x8a:
			if (aBCIsConst)
				res = And(builder, Nand(builder, a, Not(builder, b)), c);
		case 0x8b:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, Xor(builder, a, c), b), c);
		case 0x8c:
			if (aBCIsConst)
				res = And(builder, Nand(builder, a, Not(builder, c)), b);
		case 0x8d:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, Xor(builder, a, b), c), b);
		case 0x8e:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, Xor(builder, a, b), Xor(builder, a, c)), a);
		case 0x8f:
			if (aBCIsConst)
				res = Nand(builder, a, Nand(builder, b, c));
		case 0x90:
			if (aBCIsConst)
				res = And(builder, a, Xnor(builder, b, c));
		case 0x91:
			if (aBCIsConst)
				res = Nor(builder, Nor(builder, a, Not(builder, b)), Xor(builder, b, c));
		case 0x92:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, Xnor(builder, a, b), Nor(builder, a, c)), c);
		case 0x93:
			if (aBCIsConst)
				res = Xor(builder, Nand(builder, a, c), b);
		case 0x94:
			if (aBCIsConst)
				res = Nor(builder, Nor(builder, a, b), Xor(builder, Xnor(builder, a, b), c));
		case 0x95:
			if (aBCIsConst)
				res = Xor(builder, Nand(builder, a, b), c);
		case 0x96:
			if (aBCIsConst)
				res = Xor(builder, Xor(builder, a, b), c);
		case 0x97:
			if (aBCIsConst)
				res = Xor(builder, Xor(builder, a, b), Or(builder, Nor(builder, a, b), c));
		case 0x98:
			if (aBCIsConst)
				res = Nor(builder, Nor(builder, a, b), Xor(builder, b, c));
		case 0x99:
			if (bCIsConst)
				res = Xnor(builder, b, c);
		case 0x9a:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, b, Not(builder, a)), c);
		case 0x9b:
			if (aBCIsConst)
				res = Or(builder, Nor(builder, a, b), Xnor(builder, b, c));
		case 0x9c:
			if (aBCIsConst)
				res = Xor(builder, b, Nor(builder, c, Not(builder, a)));
		case 0x9d:
			if (aBCIsConst)
				res = Or(builder, Nor(builder, a, c), Xnor(builder, b, c));
		case 0x9e:
			if (aBCIsConst)
				res = Xor(builder, And(builder, Xor(builder, a, b), Nand(builder, b, c)), c);
		case 0x9f:
			if (aBCIsConst)
				res = Nand(builder, a, Xor(builder, b, c));
		case 0xa0:
			res = And(builder, a, c);
		case 0xa1:
			if (aBCIsConst)
				res = Xor(builder, a, Nor(builder, Nor(builder, a, Not(builder, b)), c));
		case 0xa2:
			if (aBCIsConst)
				res = And(builder, Or(builder, a, Not(builder, b)), c);
		case 0xa3:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, Xor(builder, b, c), a), c);
		case 0xa4:
			if (aBCIsConst)
				res = Xor(builder, a, Nor(builder, Nor(builder, a, b), c));
		case 0xa5:
			if (aCIsConst)
				res = Xnor(builder, a, c);
		case 0xa6:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, a, Not(builder, b)), c);
		case 0xa7:
			if (aBCIsConst)
				res = Or(builder, Nor(builder, a, b), Xnor(builder, a, c));
		case 0xa8:
			if (aBCIsConst)
				res = And(builder, Or(builder, a, b), c);
		case 0xa9:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, a, b), c);
		case 0xaa:
			res = c;
		case 0xab:
			if (aBCIsConst)
				res = Or(builder, Nor(builder, a, b), c);
		case 0xac:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, Xnor(builder, b, c), a), c);
		case 0xad:
			if (aBCIsConst)
				res = Or(builder, Xnor(builder, a, c), And(builder, b, c));
		case 0xae:
			if (aBCIsConst)
				res = Or(builder, Nor(builder, a, Not(builder, b)), c);
		case 0xaf:
			if (aCIsConst)
				res = Or(builder, c, Not(builder, a));
		case 0xb0:
			if (aBCIsConst)
				res = And(builder, a, Nand(builder, b, Not(builder, c)));
		case 0xb1:
			if (aBCIsConst)
				res = Xor(builder, a, Nor(builder, Xor(builder, a, b), c));
		case 0xb2:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, Xor(builder, a, b), Xnor(builder, a, c)), a);
		case 0xb3:
			if (aBCIsConst)
				res = Nand(builder, Nand(builder, a, c), b);
		case 0xb4:
			if (aBCIsConst)
				res = Xor(builder, a, Nor(builder, c, Not(builder, b)));
		case 0xb5:
			if (aBCIsConst)
				res = Or(builder, Xnor(builder, a, c), Nor(builder, b, c));
		case 0xb6:
			if (aBCIsConst)
				res = Xor(builder, And(builder, Xor(builder, a, b), Nand(builder, a, c)), c);
		case 0xb7:
			if (aBCIsConst)
				res = Nand(builder, Xor(builder, a, c), b);
		case 0xb8:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, Xnor(builder, a, c), b), c);
		case 0xb9:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, And(builder, a, c), b), c);
		case 0xba:
			if (aBCIsConst)
				res = Or(builder, Nor(builder, b, Not(builder, a)), c);
		case 0xbb:
			if (bCIsConst)
				res = Or(builder, c, Not(builder, b));
		case 0xbc:
			if (aBCIsConst)
				res = Xor(builder, a, And(builder, Nand(builder, a, c), b));
		case 0xbd:
			if (aBCIsConst)
				res = Or(builder, Xor(builder, a, b), Xnor(builder, a, c));
		case 0xbe:
			if (aBCIsConst)
				res = Or(builder, Xor(builder, a, b), c);
		case 0xbf:
			if (aBCIsConst)
				res = Or(builder, Nand(builder, a, b), c);
		case 0xc0:
			res = And(builder, a, b);
		case 0xc1:
			if (aBCIsConst)
				res = Xor(builder, a, Nor(builder, Nor(builder, a, Not(builder, c)), b));
		case 0xc2:
			if (aBCIsConst)
				res = Xor(builder, a, Nor(builder, Nor(builder, a, c), b));
		case 0xc3:
			if (aBIsConst)
				res = Xnor(builder, a, b);
		case 0xc4:
			if (aBCIsConst)
				res = And(builder, Or(builder, a, Not(builder, c)), b);
		case 0xc5:
			if (aBCIsConst)
				res = Xor(builder, b, Nor(builder, a, Xor(builder, b, c)));
		case 0xc6:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, a, Not(builder, c)), b);
		case 0xc7:
			if (aBCIsConst)
				res = Or(builder, Xnor(builder, a, b), Nor(builder, a, c));
		case 0xc8:
			if (aBCIsConst)
				res = And(builder, Or(builder, a, c), b);
		case 0xc9:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, a, c), b);
		case 0xca:
			if (aBCIsConst)
				res = Xor(builder, b, Nor(builder, a, Xnor(builder, b, c)));
		case 0xcb:
			if (aBCIsConst)
				res = Or(builder, Xnor(builder, a, b), And(builder, b, c));
		case 0xcc:
			res = b;
		case 0xcd:
			if (aBCIsConst)
				res = Or(builder, Nor(builder, a, c), b);
		case 0xce:
			if (aBCIsConst)
				res = Or(builder, Nor(builder, a, Not(builder, c)), b);
		case 0xcf:
			if (aBIsConst)
				res = Or(builder, b, Not(builder, a));
		case 0xd0:
			if (aBCIsConst)
				res = And(builder, a, Or(builder, b, Not(builder, c)));
		case 0xd1:
			if (aBCIsConst)
				res = Xor(builder, a, Nor(builder, Xor(builder, a, c), b));
		case 0xd2:
			if (aBCIsConst)
				res = Xor(builder, a, Nor(builder, b, Not(builder, c)));
		case 0xd3:
			if (aBCIsConst)
				res = Or(builder, Xnor(builder, a, b), Nor(builder, b, c));
		case 0xd4:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, Xnor(builder, a, b), Xor(builder, a, c)), a);
		case 0xd5:
			if (aBCIsConst)
				res = Nand(builder, Nand(builder, a, b), c);
		case 0xd6:
			if (aBCIsConst)
				res = Xor(builder, Xor(builder, a, b), Or(builder, And(builder, a, b), c));
		case 0xd7:
			if (aBCIsConst)
				res = Nand(builder, Xor(builder, a, b), c);
		case 0xd8:
			if (aBCIsConst)
				res = Xor(builder, Nor(builder, Xnor(builder, a, b), c), b);
		case 0xd9:
			if (aBCIsConst)
				res = Or(builder, And(builder, a, b), Xnor(builder, b, c));
		case 0xda:
			if (aBCIsConst)
				res = Xor(builder, a, And(builder, Nand(builder, a, b), c));
		case 0xdb:
			if (aBCIsConst)
				res = Or(builder, Xnor(builder, a, b), Xor(builder, a, c));
		case 0xdc:
			if (aBCIsConst)
				res = Or(builder, b, Nor(builder, c, Not(builder, a)));
		case 0xdd:
			if (bCIsConst)
				res = Or(builder, b, Not(builder, c));
		case 0xde:
			if (aBCIsConst)
				res = Or(builder, Xor(builder, a, c), b);
		case 0xdf:
			if (aBCIsConst)
				res = Or(builder, Nand(builder, a, c), b);
		case 0xe0:
			if (aBCIsConst)
				res = And(builder, a, Or(builder, b, c));
		case 0xe1:
			if (aBCIsConst)
				res = Xor(builder, a, Nor(builder, b, c));
		case 0xe2:
			if (aBCIsConst)
				res = Xor(builder, a, Nor(builder, Xnor(builder, a, c), b));
		case 0xe3:
			if (aBCIsConst)
				res = Xor(builder, a, Nor(builder, And(builder, a, c), b));
		case 0xe4:
			if (aBCIsConst)
				res = Xor(builder, a, Nor(builder, Xnor(builder, a, b), c));
		case 0xe5:
			if (aBCIsConst)
				res = Xor(builder, a, Nor(builder, And(builder, a, b), c));
		case 0xe6:
			if (aBCIsConst)
				res = Or(builder, And(builder, a, b), Xor(builder, b, c));
		case 0xe7:
			if (aBCIsConst)
				res = Or(builder, Xnor(builder, a, b), Xnor(builder, a, c));
		case 0xe8:
			if (aBCIsConst)
				res = Xor(builder, Or(builder, a, b), Nor(builder, Xnor(builder, a, b), c));
		case 0xe9:
			if (aBCIsConst)
				res = Xor(builder, Xor(builder, a, b), Nand(builder, Nand(builder, a, b), c));
		case 0xea:
			if (aBCIsConst)
				res = Or(builder, And(builder, a, b), c);
		case 0xeb:
			if (aBCIsConst)
				res = Or(builder, Xnor(builder, a, b), c);
		case 0xec:
			if (aBCIsConst)
				res = Or(builder, And(builder, a, c), b);
		case 0xed:
			if (aBCIsConst)
				res = Or(builder, Xnor(builder, a, c), b);
		case 0xee:
			res = Or(builder, b, c);
		case 0xef:
			if (aBCIsConst)
				res = Nand(builder, a, Nor(builder, b, c));
		case 0xf0:
			res = a;
		case 0xf1:
			if (aBCIsConst)
				res = Or(builder, a, Nor(builder, b, c));
		case 0xf2:
			if (aBCIsConst)
				res = Or(builder, a, Nor(builder, b, Not(builder, c)));
		case 0xf3:
			if (aBIsConst)
				res = Or(builder, a, Not(builder, b));
		case 0xf4:
			if (aBCIsConst)
				res = Or(builder, a, Nor(builder, c, Not(builder, b)));
		case 0xf5:
			if (aCIsConst)
				res = Or(builder, a, Not(builder, c));
		case 0xf6:
			if (aBCIsConst)
				res = Or(builder, a, Xor(builder, b, c));
		case 0xf7:
			if (aBCIsConst)
				res = Or(builder, a, Nand(builder, b, c));
		case 0xf8:
			if (aBCIsConst)
				res = Or(builder, a, And(builder, b, c));
		case 0xf9:
			if (aBCIsConst)
				res = Or(builder, a, Xnor(builder, b, c));
		case 0xfa:
			res = Or(builder, a, c);
		case 0xfb:
			if (aBCIsConst)
				res = Nand(builder, Nor(builder, a, c), b);
		case 0xfc:
			res = Or(builder, a, b);
		case 0xfd:
			if (aBCIsConst)
				res = Nand(builder, Nor(builder, a, b), c);
		case 0xfe:
			if (aBCIsConst)
				res = Or(builder, Or(builder, a, b), c);
		case 0xff:
			res = (Constant.AllOnesValue(type), 0xff);
		default:
		}

		Runtime.Assert((res.value == null) || (res.table == imm), "Simplification of ternary logic does not verify!");
		return res.value;
	}

	static Value SimplifyX86FPMaxMin(CallBase ii, InstCombiner ic, IntrinsicID newIID, bool isScalar = false)
	{
		var ii;

		let arg0 = ii.GetOperand(0);
		let arg1 = ii.GetOperand(1);
		int vWidth = (int)arg0.mType.NumElements;

		let sq = ic.SimplifyQuery.GetWithInstruction(ii);
		let demandedElts = isScalar ? APInt.OneBit(vWidth, 0) : APInt.AllOnes(vWidth);

		// Verify that the inputs are not one of (NaN, Inf, Subnormal, NegZero),
		// otherwise we cannot safely generalize to MAXNUM/MINNUM.
		FPClassTest forbidden = ((FPClassTest.NaN | FPClassTest.Inf) | FPClassTest.Subnormal) | FPClassTest.NegZero;
		let knownArg0 = ValueTracking.ComputeKnownFPClass(arg0, demandedElts, forbidden, sq);
		let knownArg1 = ValueTracking.ComputeKnownFPClass(arg1, demandedElts, forbidden, sq);

		if (knownArg0.IsKnownNever(forbidden) && knownArg1.IsKnownNever(forbidden))
		{
			if (isScalar)
			{
				// It performs the operation on the first element and puts it back into
				// the vector.
				let scalar0 = ic.Builder.CreateExtractElement(arg0, (uint64)0);
				let scalar1 = ic.Builder.CreateExtractElement(arg1, (uint64)0);

				let newScalar = (newIID == .Maxnum) ? ic.Builder.CreateMaxNum(scalar0, scalar1) : ic.Builder.CreateMinNum(scalar0, scalar1);
				return ic.Builder.CreateInsertElement(arg0, newScalar, (uint64)0);
			}
			else
				return (newIID == .Maxnum) ? ic.Builder.CreateMaxNum(arg0, arg1) : ic.Builder.CreateMinNum(arg0, arg1);
		}

		return null;
	}

	static Value SimplifyX86insertps(CallBase ii, FoldingBuilder builder)
	{
		let cInt = ii.GetOperand(2) as ConstantInt;
		if (cInt == null)
			return null;

		let vecTy = ii.mType;

		// The immediate permute control byte looks like this:
		//    [3:0] - zero mask for each 32-bit lane
		//    [5:4] - select one 32-bit destination lane
		//    [7:6] - select one 32-bit source lane
		int imm = (int)cInt.ZExtValue;
		int zMask = imm & 0xf;
		int destLane = (imm >> 4) & 0x3;
		int sourceLane = (imm >> 6) & 0x3;

		let zeroVector = Constant.NullValue(vecTy);

		// If all zero mask bits are set, this was just a weird way to
		// generate a zero vector.
		if (zMask == 0xf)
			return zeroVector;

		// Initialize by passing all of the first source bits through.
		int32[4] shuffleMask = .(0, 1, 2, 3);

		// We may replace the second operand with the zero vector.
		var v1 = ii.GetOperand(1);

		if (zMask != 0)
		{
			// If the zero mask is being used with a single input or the zero mask
			// overrides the destination lane, this is a shuffle with the zero vector.
			if ((ii.GetOperand(0) == ii.GetOperand(1)) || ((zMask & (1 << destLane)) != 0))
			{
				v1 = zeroVector;
				// We may still move 32-bits of the first source vector from one lane
				// to another.
				shuffleMask[destLane] = (int32)sourceLane;
				// The zero mask may override the previous insert operation.
				for (int i = 0; i < 4; i++)
				{
					if (((zMask >> i) & 0x1) != 0)
						shuffleMask[i] = (int32)i + 4;
				}
			}
			else
			{
				// TODO: Model this case as 2 shuffles or a 'logical and' plus shuffle?
				return null;
			}
		}
		else
		{
			// Replace the selected destination lane with the selected source lane.
			shuffleMask[destLane] = (int32)sourceLane + 4;
		}

		return builder.CreateShuffleVector(ii.GetOperand(0), v1, shuffleMask);
	}

	/// Attempt to simplify SSE4A EXTRQ/EXTRQI instructions using constant folding
	/// or conversion to a shuffle vector.
	static Value SimplifyX86extrq(CallBase ii, Value op0, ConstantInt ciLength, ConstantInt ciIndex, FoldingBuilder builder)
	{
		Constant LowConstantHighUndef(uint64 val)
		{
			let intTy64 = ii.Context.Int64Type;
			return ConstantAggregate.Get(scope Constant[](ConstantInt.Get(intTy64, val), UndefValue.Get(intTy64)));
		}

		// See if we're dealing with constant values.
		let c0 = op0 as Constant;
		let ci0 = (c0 != null) ? c0.GetAggregateElement((int)0) as ConstantInt : null;

		// Attempt to constant fold.
		if ((ciLength != null) && (ciIndex != null))
		{
			// From AMD documentation: "The bit index and field length are each six
			// bits in length other bits of the field are ignored."
			let apIndex = ciIndex.mValue.ZExtOrTrunc(6);
			let apLength = ciLength.mValue.ZExtOrTrunc(6);

			int index = (int)apIndex.ZExtValue;

			// From AMD documentation: "a value of zero in the field length is
			// defined as length of 64".
			int length = (int)(apLength.IsValue(0) ? 64 : apLength.ZExtValue);

			// From AMD documentation: "If the sum of the bit index + length field
			// is greater than 64, the results are undefined".
			int end = index + length;

			// Note that both field index and field length are 8-bit quantities.
			// Since variables 'Index' and 'Length' are unsigned values
			// obtained from zero-extending field index and field length
			// respectively, their sum should never wrap around.
			if (end > 64)
				return UndefValue.Get(ii.mType);

			// If we are inserting whole bytes, we can convert this to a shuffle.
			// Lowering can recognize EXTRQI shuffle masks.
			if (((length % 8) == 0) && ((index % 8) == 0))
			{
				// Convert bit indices to byte indices.
				length /= 8;
				index /= 8;

				let intTy8 = ii.Context.Int8Type;
				let shufTy = IRType.Vector(intTy8, (uint64)(16));

				let shuffleMask = scope List<int32>();
				for (int i = 0; i != ((int)length); i++)
					shuffleMask.Add((int32)(i + index));
				for (int i = length; i != 8; i++)
					shuffleMask.Add((int32)(i + 16));
				for (int i = 8; i != 16; i++)
					shuffleMask.Add(-1);

				let sv = builder.CreateShuffleVector(builder.CreateBitCast(op0, shufTy), Constant.NullValue(shufTy), shuffleMask);
				return builder.CreateBitCast(sv, ii.mType);
			}

			// Constant Fold - shift Index'th bit to lowest position and mask off
			// Length bits.
			if (ci0 != null)
			{
				var elt = ci0.mValue;
				elt.LshrInPlace(index);
				elt = elt.ZExtOrTrunc(length);
				return LowConstantHighUndef(elt.ZExtValue);
			}

			// If we were an EXTRQ call, we'll save registers if we convert to EXTRQI.
			if (ii.IntrinsicID == .X86Sse4aExtrq)
			{
				return builder.CreateIntrinsic(.X86Sse4aExtrqi, default, scope Value[](op0, ciLength, ciIndex));
			}
		}

		// Constant Fold - extraction from zero is always {zero, undef}.
		if ((ci0 != null) && ci0.mValue.IsZero)
			return LowConstantHighUndef(0);

		return null;
	}

	/// Attempt to simplify SSE4A INSERTQ/INSERTQI instructions using constant
	/// folding or conversion to a shuffle vector.
	static Value SimplifyX86insertq(CallBase ii, Value op0, Value op1, APInt apLength, APInt apIndex, FoldingBuilder builder)
	{
		var apLength;
		var apIndex;
		// From AMD documentation: "The bit index and field length are each six bits
		// in length other bits of the field are ignored."
		apIndex = apIndex.ZExtOrTrunc(6);
		apLength = apLength.ZExtOrTrunc(6);

		// Attempt to constant fold.
		int index = (int)apIndex.ZExtValue;

		// From AMD documentation: "a value of zero in the field length is
		// defined as length of 64".
		int length = (int)(apLength.IsValue(0) ? 64 : apLength.ZExtValue);

		// From AMD documentation: "If the sum of the bit index + length field
		// is greater than 64, the results are undefined".
		int end = index + length;

		// Note that both field index and field length are 8-bit quantities.
		// Since variables 'Index' and 'Length' are unsigned values
		// obtained from zero-extending field index and field length
		// respectively, their sum should never wrap around.
		if (end > 64)
			return UndefValue.Get(ii.mType);

		// If we are inserting whole bytes, we can convert this to a shuffle.
		// Lowering can recognize INSERTQI shuffle masks.
		if (((length % 8) == 0) && ((index % 8) == 0))
		{
			// Convert bit indices to byte indices.
			length /= 8;
			index /= 8;

			let intTy8 = ii.Context.Int8Type;
			let shufTy = IRType.Vector(intTy8, (uint64)(16));

			let shuffleMask = scope List<int32>();
			for (int i = 0; i != ((int)index); i++)
				shuffleMask.Add((int32)(i));
			for (int i = 0; i != ((int)length); i++)
				shuffleMask.Add((int32)(i + 16));
			for (int i = index + length; i != 8; i++)
				shuffleMask.Add((int32)(i));
			for (int i = 8; i != 16; i++)
				shuffleMask.Add(-1);

			let second = builder.CreateBitCast(op1, shufTy);
			let sv = builder.CreateShuffleVector(builder.CreateBitCast(op0, shufTy), second, shuffleMask);
			return builder.CreateBitCast(sv, ii.mType);
		}

		// See if we're dealing with constant values.
		let c0 = op0 as Constant;
		let c1 = op1 as Constant;
		let ci00 = (c0 != null) ? c0.GetAggregateElement((int)0) as ConstantInt : null;
		let ci10 = (c1 != null) ? c1.GetAggregateElement((int)0) as ConstantInt : null;

		// Constant Fold - insert bottom Length bits starting at the Index'th bit.
		if ((ci00 != null) && (ci10 != null))
		{
			var v00 = ci00.mValue;
			var v10 = ci10.mValue;
			let mask = APInt.LowBitsSet(64, length).Shl(index);
			v00 = v00 & (~mask);
			v10 = v10.ZExtOrTrunc(length).ZExtOrTrunc(64).Shl(index);
			let val = v00 | v10;
			let intTy64 = ii.Context.Int64Type;
			return ConstantAggregate.Get(scope Constant[](ConstantInt.Get(intTy64, val.ZExtValue), UndefValue.Get(intTy64)));
		}

		// If we were an INSERTQ call, we'll save demanded elements if we convert to
		// INSERTQI.
		if (ii.IntrinsicID == .X86Sse4aInsertq)
		{
			let intTy8 = ii.Context.Int8Type;
			let ciLength = ConstantInt.Get(intTy8, (uint64)length, false);
			let ciIndex = ConstantInt.Get(intTy8, (uint64)index, false);

			return builder.CreateIntrinsic(.X86Sse4aInsertqi, default, scope Value[](op0, op1, ciLength, ciIndex));
		}

		return null;
	}

	/// Attempt to convert pshufb* to shufflevector if the mask is constant.
	static Value SimplifyX86pshufb(CallBase ii, FoldingBuilder builder)
	{
		let v = ii.GetOperand(1) as Constant;
		if (v == null)
			return null;

		let vecTy = ii.mType;
		int numElts = (int)vecTy.NumElements;

		// Construct a shuffle mask from constant integers or UNDEFs.
		int32[64] indexes = default;

		// Each byte in the shuffle control mask forms an index to permute the
		// corresponding byte in the destination operand.
		for (int i = 0; i < numElts; i++)
		{
			let cOp = v.GetAggregateElement(i);
			if ((cOp == null) || ((!(cOp is UndefValue)) && (!(cOp is ConstantInt))))
				return null;

			if (cOp is UndefValue)
			{
				indexes[i] = -1;
				continue;
			}

			int index = (int)((ConstantInt)cOp).mValue.ZExtValue;

			// If the most significant bit (bit[7]) of each byte of the shuffle
			// control mask is set, then zero is written in the result byte.
			// The zero vector is in the right-hand side of the resulting
			// shufflevector.
			// The value of each index for the high 128-bit lane is the least
			// significant 4 bits of the respective shuffle control byte.
			index = (((index & 0x80) != 0) ? numElts : index & 0x0F) + (i & 0xF0);
			indexes[i] = (int32)index;
		}

		let v1 = ii.GetOperand(0);
		let v2 = Constant.NullValue(vecTy);
		return builder.CreateShuffleVector(v1, v2, Span<int32>(&indexes, numElts));
	}

	/// Attempt to convert vpermilvar* to shufflevector if the mask is constant.
	static Value SimplifyX86vpermilvar(CallBase ii, FoldingBuilder builder)
	{
		let v = ii.GetOperand(1) as Constant;
		if (v == null)
			return null;

		let vecTy = ii.mType;
		int numElts = (int)vecTy.NumElements;
		bool isPD = (vecTy.ScalarType.mKind == .Double);
		int numLaneElts = isPD ? 2 : 4;

		// Construct a shuffle mask from constant integers or UNDEFs.
		int32[16] indexes = default;

		// The intrinsics only read one or two bits, clear the rest.
		for (int i = 0; i < numElts; i++)
		{
			let cOp = v.GetAggregateElement(i);
			if ((cOp == null) || ((!(cOp is UndefValue)) && (!(cOp is ConstantInt))))
				return null;

			if (cOp is UndefValue)
			{
				indexes[i] = -1;
				continue;
			}

			var index = ((ConstantInt)cOp).mValue;
			index = index.ZExtOrTrunc(32).GetLoBits(2);

			// The PD variants uses bit 1 to select per-lane element index, so
			// shift down to convert to generic shuffle mask index.
			if (isPD)
				index.LshrInPlace(1);

			// The _256 variants are a bit trickier since the mask bits always index
			// into the corresponding 128 half. In order to convert to a generic
			// shuffle, we have to make that explicit.
			index += APInt(32, (uint64)((i / numLaneElts) * numLaneElts));

			indexes[i] = (int32)(int)index.ZExtValue;
		}

		let v1 = ii.GetOperand(0);
		return builder.CreateShuffleVector(v1, Span<int32>(&indexes, numElts));
	}

	/// Attempt to convert vpermd/vpermps to shufflevector if the mask is constant.
	static Value SimplifyX86vpermv(CallBase ii, FoldingBuilder builder)
	{
		let v = ii.GetOperand(1) as Constant;
		if (v == null)
			return null;

		let vecTy = ii.mType;
		int size = (int)vecTy.NumElements;

		// Construct a shuffle mask from constant integers or UNDEFs.
		int32[64] indexes = default;

		for (int i = 0; i < size; i++)
		{
			let cOp = v.GetAggregateElement(i);
			if ((cOp == null) || ((!(cOp is UndefValue)) && (!(cOp is ConstantInt))))
				return null;

			if (cOp is UndefValue)
			{
				indexes[i] = -1;
				continue;
			}

			int index = (int)((ConstantInt)cOp).ZExtValue;
			index &= size - 1;
			indexes[i] = (int32)index;
		}

		let v1 = ii.GetOperand(0);
		return builder.CreateShuffleVector(v1, Span<int32>(&indexes, size));
	}

	/// Attempt to convert vpermi2/vpermt2 to shufflevector if the mask is constant.
	static Value SimplifyX86vpermv3(CallBase ii, FoldingBuilder builder)
	{
		let v = ii.GetOperand(1) as Constant;
		if (v == null)
			return null;

		let vecTy = ii.mType;
		int size = (int)vecTy.NumElements;

		// Construct a shuffle mask from constant integers or UNDEFs.
		int32[64] indexes = default;

		for (int i = 0; i < size; i++)
		{
			let cOp = v.GetAggregateElement(i);
			if ((cOp == null) || ((!(cOp is UndefValue)) && (!(cOp is ConstantInt))))
				return null;

			if (cOp is UndefValue)
			{
				indexes[i] = -1;
				continue;
			}

			int index = (int)((ConstantInt)cOp).ZExtValue;
			index &= (2 * size) - 1;
			indexes[i] = (int32)index;
		}

		let v1 = ii.GetOperand(0);
		let v2 = ii.GetOperand(2);
		return builder.CreateShuffleVector(v1, v2, Span<int32>(&indexes, size));
	}

	// Simplify VPERMV/VPERMV3 mask - only demand the active index bits.
	static bool SimplifyX86VPERMMask(Instruction ii, bool isBinary, InstCombiner ic)
	{
		let vecTy = ii.mType;
		int eltSizeInBits = vecTy.ScalarSizeInBits;
		int numElts = (int)vecTy.NumElements;

		int numIndices = isBinary ? (2 * numElts) : numElts;
		int idxSizeInBits = MathExtras.Log2((uint64)numIndices);
		let demandedMask = APInt.LowBitsSet(eltSizeInBits, idxSizeInBits);

		var knownMask = KnownBits(eltSizeInBits);
		return ic.SimplifyDemandedBits(ii, 1, demandedMask, ref knownMask);
	}

	public override bool InstCombineIntrinsic(InstCombiner ic, CallBase call, out Instruction result)
	{
		result = null;
		var ii = call;
		Value SimplifyDemandedVectorEltsLow(Value op, int width, int demandedWidth)
		{
			var undefElts = APInt(width, 0);
			let demandedElts = APInt.LowBitsSet(width, demandedWidth);
			return ic.SimplifyDemandedVectorElts(op, demandedElts, ref undefElts);
		}

		IntrinsicID iid = ii.IntrinsicID;
		switch (iid)
		{
		case .X86BmiBextr32, .X86BmiBextr64, .X86TbmBextriU32, .X86TbmBextriU64:
			// If the RHS is a constant we can try some simplifications.
			if (let c = ii.GetOperand(1) as ConstantInt)
			{
				uint64 shift = c.ZExtValue;
				uint64 length = (shift >> 8) & 0xff;
				shift &= 0xff;
				int bitWidth = ii.mType.BitWidth;
				// If the length is 0 or the shift is out of range, replace with zero.
				if ((length == 0) || (shift >= ((uint64)bitWidth)))
				{
					result = ic.ReplaceInstUsesWith(ii, ConstantInt.Get(ii.mType, 0));
					return true;
				}
				// If the LHS is also a constant, we can completely constant fold this.
				if (let inC = ii.GetOperand(0) as ConstantInt)
				{
					uint64 folded = inC.ZExtValue >> ((int)shift);
					if (length > ((uint64)bitWidth))
						length = (uint64)bitWidth;
					folded &= Mask((int)length);
					result = ic.ReplaceInstUsesWith(ii, ConstantInt.Get(ii.mType, folded));
					return true;
				}
				// TODO should we turn this into 'and' if shift is 0? Or 'shl' if we
				// are only masking bits that a shift already cleared?
			}
		case .X86BmiBzhi32, .X86BmiBzhi64:
			// If the RHS is a constant we can try some simplifications.
			if (let c = ii.GetOperand(1) as ConstantInt)
			{
				uint64 index = c.ZExtValue & 0xff;
				int bitWidth = ii.mType.BitWidth;
				if (index >= ((uint64)bitWidth))
				{
					result = ic.ReplaceInstUsesWith(ii, ii.GetOperand(0));
					return true;
				}
				if (index == 0)
				{
					result = ic.ReplaceInstUsesWith(ii, ConstantInt.Get(ii.mType, 0));
					return true;
				}
				// If the LHS is also a constant, we can completely constant fold this.
				if (let inC = ii.GetOperand(0) as ConstantInt)
				{
					uint64 folded = inC.ZExtValue;
					folded &= Mask((int)index);
					result = ic.ReplaceInstUsesWith(ii, ConstantInt.Get(ii.mType, folded));
					return true;
				}
				// TODO should we convert this to an AND if the RHS is constant?
			}
		case .X86BmiPext32, .X86BmiPext64:
			if (let maskC = ii.GetOperand(1) as ConstantInt)
			{
				if (maskC.IsNullValue)
				{
					result = ic.ReplaceInstUsesWith(ii, ConstantInt.Get(ii.mType, 0));
					return true;
				}
				if (maskC.IsAllOnesValue)
				{
					result = ic.ReplaceInstUsesWith(ii, ii.GetOperand(0));
					return true;
				}

				if (maskC.mValue.IsShiftedMask)
				{
					let maskIdx = maskC.mValue.CountTrailingZeros();
					// any single contingous sequence of 1s anywhere in the mask simply
					// describes a subset of the input bits shifted to the appropriate
					// position.  Replace with the straight forward IR.
					let input = ii.GetOperand(0);
					let masked = ic.Builder.CreateAnd(input, ii.GetOperand(1));
					let shiftAmt = ConstantInt.Get(ii.mType, (uint64)maskIdx);
					let shifted = ic.Builder.CreateLShr(masked, shiftAmt);
					result = ic.ReplaceInstUsesWith(ii, shifted);
					return true;
				}

				if (let srcC = ii.GetOperand(0) as ConstantInt)
				{
					uint64 src = srcC.ZExtValue;
					uint64 mask = maskC.ZExtValue;
					uint64 folded = 0;
					uint64 bitToSet = 1;

					while (mask != 0)
					{
						// Isolate lowest set bit.
						uint64 bitToTest = mask & (~mask + 1);
						if ((bitToTest & src) != 0)
							folded |= bitToSet;

						bitToSet <<= 1;
						// Clear lowest set bit.
						mask &= mask - 1;
					}

					result = ic.ReplaceInstUsesWith(ii, ConstantInt.Get(ii.mType, folded));
					return true;
				}
			}
		case .X86BmiPdep32, .X86BmiPdep64:
			if (let maskC = ii.GetOperand(1) as ConstantInt)
			{
				if (maskC.IsNullValue)
				{
					result = ic.ReplaceInstUsesWith(ii, ConstantInt.Get(ii.mType, 0));
					return true;
				}
				if (maskC.IsAllOnesValue)
				{
					result = ic.ReplaceInstUsesWith(ii, ii.GetOperand(0));
					return true;
				}

				if (maskC.mValue.IsShiftedMask)
				{
					let maskIdx = maskC.mValue.CountTrailingZeros();
					// any single contingous sequence of 1s anywhere in the mask simply
					// describes a subset of the input bits shifted to the appropriate
					// position.  Replace with the straight forward IR.
					let input = ii.GetOperand(0);
					let shiftAmt = ConstantInt.Get(ii.mType, (uint64)maskIdx);
					let shifted = ic.Builder.CreateShl(input, shiftAmt);
					let masked = ic.Builder.CreateAnd(shifted, ii.GetOperand(1));
					result = ic.ReplaceInstUsesWith(ii, masked);
					return true;
				}

				if (let srcC = ii.GetOperand(0) as ConstantInt)
				{
					uint64 src = srcC.ZExtValue;
					uint64 mask = maskC.ZExtValue;
					uint64 folded = 0;
					uint64 bitToTest = 1;

					while (mask != 0)
					{
						// Isolate lowest set bit.
						uint64 bitToSet = mask & (~mask + 1);
						if ((bitToTest & src) != 0)
							folded |= bitToSet;

						bitToTest <<= 1;
						// Clear lowest set bit;
						mask &= mask - 1;
					}

					result = ic.ReplaceInstUsesWith(ii, ConstantInt.Get(ii.mType, folded));
					return true;
				}
			}
		case .X86SseCvtss2si, .X86SseCvtss2si64, .X86SseCvttss2si, .X86SseCvttss2si64, .X86Sse2Cvtsd2si, .X86Sse2Cvtsd2si64, .X86Sse2Cvttsd2si,
			.X86Sse2Cvttsd2si64, .X86Avx512Vcvtss2si32, .X86Avx512Vcvtss2si64, .X86Avx512Vcvtss2usi32, .X86Avx512Vcvtss2usi64, .X86Avx512Vcvtsd2si32,
			.X86Avx512Vcvtsd2si64, .X86Avx512Vcvtsd2usi32, .X86Avx512Vcvtsd2usi64, .X86Avx512Cvttss2si, .X86Avx512Cvttss2si64, .X86Avx512Cvttss2usi,
			.X86Avx512Cvttss2usi64, .X86Avx512Cvttsd2si, .X86Avx512Cvttsd2si64, .X86Avx512Cvttsd2usi, .X86Avx512Cvttsd2usi64:
			// These intrinsics only demand the 0th element of their input vectors. If
			// we can simplify the input based on that, do so now.
			let arg = ii.GetOperand(0);
			int vWidth = (int)arg.mType.NumElements;
			if (let v = SimplifyDemandedVectorEltsLow(arg, vWidth, 1))
			{
				result = ic.ReplaceOperand(ii, 0, v);
				return true;
			}
		case .X86MmxPmovmskb, .X86SseMovmskPs, .X86Sse2MovmskPd, .X86Sse2Pmovmskb128, .X86AvxMovmskPd256, .X86AvxMovmskPs256, .X86Avx2Pmovmskb:
			if (let v = SimplifyX86movmsk(ii, ic.Builder))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		case .X86SseComieqSs, .X86SseComigeSs, .X86SseComigtSs, .X86SseComileSs, .X86SseComiltSs, .X86SseComineqSs, .X86SseUcomieqSs,
			.X86SseUcomigeSs, .X86SseUcomigtSs, .X86SseUcomileSs, .X86SseUcomiltSs, .X86SseUcomineqSs, .X86Sse2ComieqSd, .X86Sse2ComigeSd,
			.X86Sse2ComigtSd, .X86Sse2ComileSd, .X86Sse2ComiltSd, .X86Sse2ComineqSd, .X86Sse2UcomieqSd, .X86Sse2UcomigeSd, .X86Sse2UcomigtSd,
			.X86Sse2UcomileSd, .X86Sse2UcomiltSd, .X86Sse2UcomineqSd, .X86Avx512VcomiSs, .X86Avx512VcomiSd, .X86Avx512MaskCmpSs, .X86Avx512MaskCmpSd:
			// These intrinsics only demand the 0th element of their input vectors. If
			// we can simplify the input based on that, do so now.
			bool madeChange = false;
			let arg0 = ii.GetOperand(0);
			let arg1 = ii.GetOperand(1);
			int vWidth = (int)arg0.mType.NumElements;
			if (let v = SimplifyDemandedVectorEltsLow(arg0, vWidth, 1))
			{
				ic.ReplaceOperand(ii, 0, v);
				madeChange = true;
			}
			if (let v = SimplifyDemandedVectorEltsLow(arg1, vWidth, 1))
			{
				ic.ReplaceOperand(ii, 1, v);
				madeChange = true;
			}
			if (madeChange)
			{
				result = ii;
				return true;
			}
		case .X86Avx512AddPs512, .X86Avx512DivPs512, .X86Avx512MulPs512, .X86Avx512SubPs512, .X86Avx512AddPd512, .X86Avx512DivPd512,
			.X86Avx512MulPd512, .X86Avx512SubPd512:
			// If the rounding mode is CUR_DIRECTION(4) we can turn these into regular
			// IR operations.
			if (let r = ii.GetOperand(2) as ConstantInt)
			{
				if (r.mValue.IsValue(4))
				{
					let arg0 = ii.GetOperand(0);
					let arg1 = ii.GetOperand(1);

					Value v = null;
					switch (iid)
					{
					case .X86Avx512AddPs512, .X86Avx512AddPd512:
						v = ic.Builder.CreateFAdd(arg0, arg1);
					case .X86Avx512SubPs512, .X86Avx512SubPd512:
						v = ic.Builder.CreateFSub(arg0, arg1);
					case .X86Avx512MulPs512, .X86Avx512MulPd512:
						v = ic.Builder.CreateFMul(arg0, arg1);
					case .X86Avx512DivPs512, .X86Avx512DivPd512:
						v = ic.Builder.CreateFDiv(arg0, arg1);
					default:
						Runtime.FatalError("Case stmts out of sync!");
					}

					result = ic.ReplaceInstUsesWith(ii, v);
					return true;
				}
			}
		case .X86Avx512MaskAddSsRound, .X86Avx512MaskDivSsRound, .X86Avx512MaskMulSsRound, .X86Avx512MaskSubSsRound, .X86Avx512MaskAddSdRound,
			.X86Avx512MaskDivSdRound, .X86Avx512MaskMulSdRound, .X86Avx512MaskSubSdRound:
			// If the rounding mode is CUR_DIRECTION(4) we can turn these into regular
			// IR operations.
			if (let r = ii.GetOperand(4) as ConstantInt)
			{
				if (r.mValue.IsValue(4))
				{
					// Extract the element as scalars.
					let arg0 = ii.GetOperand(0);
					let arg1 = ii.GetOperand(1);
					let lhs = ic.Builder.CreateExtractElement(arg0, (uint64)0);
					let rhs = ic.Builder.CreateExtractElement(arg1, (uint64)0);

					Value v = null;
					switch (iid)
					{
					case .X86Avx512MaskAddSsRound, .X86Avx512MaskAddSdRound:
						v = ic.Builder.CreateFAdd(lhs, rhs);
					case .X86Avx512MaskSubSsRound, .X86Avx512MaskSubSdRound:
						v = ic.Builder.CreateFSub(lhs, rhs);
					case .X86Avx512MaskMulSsRound, .X86Avx512MaskMulSdRound:
						v = ic.Builder.CreateFMul(lhs, rhs);
					case .X86Avx512MaskDivSsRound, .X86Avx512MaskDivSdRound:
						v = ic.Builder.CreateFDiv(lhs, rhs);
					default:
						Runtime.FatalError("Case stmts out of sync!");
					}

					// Handle the masking aspect of the intrinsic.
					var mask = ii.GetOperand(3);
					let c = mask as ConstantInt;
					// We don't need a select if we know the mask bit is a 1.
					if ((c == null) || (!c.mValue[0]))
					{
						// Cast the mask to an i1 vector and then extract the lowest element.
						let maskTy = ic.Builder.mContext.GetVector(ic.Builder.mContext.Int1Type, (uint64)mask.mType.BitWidth);
						mask = ic.Builder.CreateBitCast(mask, maskTy);
						mask = ic.Builder.CreateExtractElement(mask, (uint64)0);
						// Extract the lowest element from the passthru operand.
						let passthru = ic.Builder.CreateExtractElement(ii.GetOperand(2), (uint64)0);
						v = ic.Builder.CreateSelect(mask, v, passthru);
					}

					// Insert the result back into the original argument 0.
					v = ic.Builder.CreateInsertElement(arg0, v, (uint64)0);

					result = ic.ReplaceInstUsesWith(ii, v);
					return true;
				}
			}
		// Generalize SSE/AVX FP to maxnum/minnum.
		case .X86SseMaxPs, .X86Sse2MaxPd, .X86AvxMaxPd256, .X86AvxMaxPs256, .X86Avx512MaxPd512, .X86Avx512MaxPs512, .X86Avx512fp16MaxPh128,
			.X86Avx512fp16MaxPh256, .X86Avx512fp16MaxPh512:
			if (let v = SimplifyX86FPMaxMin(ii, ic, .Maxnum))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		case .X86SseMaxSs, .X86Sse2MaxSd:
			if (let v = SimplifyX86FPMaxMin(ii, ic, .Maxnum, true))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		case .X86SseMinPs, .X86Sse2MinPd, .X86AvxMinPd256, .X86AvxMinPs256, .X86Avx512MinPd512, .X86Avx512MinPs512, .X86Avx512fp16MinPh128,
			.X86Avx512fp16MinPh256, .X86Avx512fp16MinPh512:
			if (let v = SimplifyX86FPMaxMin(ii, ic, .Minnum))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		case .X86SseMinSs, .X86Sse2MinSd:
			if (let v = SimplifyX86FPMaxMin(ii, ic, .Minnum, true))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		// Constant fold ashr( <A x Bi>, Ci ).
		// Constant fold lshr( <A x Bi>, Ci ).
		// Constant fold shl( <A x Bi>, Ci ).
		case .X86Sse2PsraiD, .X86Sse2PsraiW, .X86Avx2PsraiD, .X86Avx2PsraiW, .X86Avx512PsraiQ128, .X86Avx512PsraiQ256, .X86Avx512PsraiD512,
			.X86Avx512PsraiQ512, .X86Avx512PsraiW512, .X86Sse2PsrliD, .X86Sse2PsrliQ, .X86Sse2PsrliW, .X86Avx2PsrliD, .X86Avx2PsrliQ, .X86Avx2PsrliW,
			.X86Avx512PsrliD512, .X86Avx512PsrliQ512, .X86Avx512PsrliW512, .X86Sse2PslliD, .X86Sse2PslliQ, .X86Sse2PslliW, .X86Avx2PslliD,
			.X86Avx2PslliQ, .X86Avx2PslliW, .X86Avx512PslliD512, .X86Avx512PslliQ512, .X86Avx512PslliW512:
			if (let v = SimplifyX86immShift(ii, ic.Builder))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		case .X86Sse2PsraD, .X86Sse2PsraW, .X86Avx2PsraD, .X86Avx2PsraW, .X86Avx512PsraQ128, .X86Avx512PsraQ256, .X86Avx512PsraD512,
			.X86Avx512PsraQ512, .X86Avx512PsraW512, .X86Sse2PsrlD, .X86Sse2PsrlQ, .X86Sse2PsrlW, .X86Avx2PsrlD, .X86Avx2PsrlQ, .X86Avx2PsrlW,
			.X86Avx512PsrlD512, .X86Avx512PsrlQ512, .X86Avx512PsrlW512, .X86Sse2PsllD, .X86Sse2PsllQ, .X86Sse2PsllW, .X86Avx2PsllD, .X86Avx2PsllQ,
			.X86Avx2PsllW, .X86Avx512PsllD512, .X86Avx512PsllQ512, .X86Avx512PsllW512:
			if (let v = SimplifyX86immShift(ii, ic.Builder))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}

			// SSE2/AVX2 uses only the first 64-bits of the 128-bit vector
			// operand to compute the shift amount.
			let arg1 = ii.GetOperand(1);
			int vWidth = (int)arg1.mType.NumElements;

			if (let v = SimplifyDemandedVectorEltsLow(arg1, vWidth, vWidth / 2))
			{
				result = ic.ReplaceOperand(ii, 1, v);
				return true;
			}
		case .X86Avx2PsllvD, .X86Avx2PsllvD256, .X86Avx2PsllvQ, .X86Avx2PsllvQ256, .X86Avx512PsllvD512, .X86Avx512PsllvQ512, .X86Avx512PsllvW128,
			.X86Avx512PsllvW256, .X86Avx512PsllvW512, .X86Avx2PsravD, .X86Avx2PsravD256, .X86Avx512PsravQ128, .X86Avx512PsravQ256,
			.X86Avx512PsravD512, .X86Avx512PsravQ512, .X86Avx512PsravW128, .X86Avx512PsravW256, .X86Avx512PsravW512, .X86Avx2PsrlvD,
			.X86Avx2PsrlvD256, .X86Avx2PsrlvQ, .X86Avx2PsrlvQ256, .X86Avx512PsrlvD512, .X86Avx512PsrlvQ512, .X86Avx512PsrlvW128, .X86Avx512PsrlvW256,
			.X86Avx512PsrlvW512:
			if (let v = SimplifyX86varShift(ii, ic.Builder))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		case .X86Sse2Packssdw128, .X86Sse2Packsswb128, .X86Avx2Packssdw, .X86Avx2Packsswb, .X86Avx512Packssdw512, .X86Avx512Packsswb512:
			if (let v = SimplifyX86pack(ii, ic.Builder, true))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		case .X86Sse2Packuswb128, .X86Sse41Packusdw, .X86Avx2Packusdw, .X86Avx2Packuswb, .X86Avx512Packusdw512, .X86Avx512Packuswb512:
			if (let v = SimplifyX86pack(ii, ic.Builder, false))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		case .X86Sse2PmulhW, .X86Avx2PmulhW, .X86Avx512PmulhW512:
			if (let v = SimplifyX86pmulh(ii, ic.Builder, true, false))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		case .X86Sse2PmulhuW, .X86Avx2PmulhuW, .X86Avx512PmulhuW512:
			if (let v = SimplifyX86pmulh(ii, ic.Builder, false, false))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		case .X86Ssse3PmulHrSw128, .X86Avx2PmulHrSw, .X86Avx512PmulHrSw512:
			if (let v = SimplifyX86pmulh(ii, ic.Builder, true, true))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		case .X86Sse2PmaddWd, .X86Avx2PmaddWd, .X86Avx512PmaddwD512:
			if (let v = SimplifyX86pmadd(ii, ic.Builder, true))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		case .X86Ssse3PmaddUbSw128, .X86Avx2PmaddUbSw, .X86Avx512PmaddubsW512:
			if (let v = SimplifyX86pmadd(ii, ic.Builder, false))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		case .X86Pclmulqdq, .X86Pclmulqdq256, .X86Pclmulqdq512:
			if (let c = ii.GetOperand(2) as ConstantInt)
			{
				int imm = (int)c.ZExtValue;

				bool madeChange = false;
				let arg0 = ii.GetOperand(0);
				let arg1 = ii.GetOperand(1);
				int vWidth = (int)arg0.mType.NumElements;

				var undefElts1 = APInt(vWidth, 0);
				let demandedElts1 = APInt.Splat(vWidth, APInt(2, (uint64)(((imm & 0x01) != 0) ? 2 : 1)));
				if (let v = ic.SimplifyDemandedVectorElts(arg0, demandedElts1, ref undefElts1))
				{
					ic.ReplaceOperand(ii, 0, v);
					madeChange = true;
				}

				var undefElts2 = APInt(vWidth, 0);
				let demandedElts2 = APInt.Splat(vWidth, APInt(2, (uint64)(((imm & 0x10) != 0) ? 2 : 1)));
				if (let v = ic.SimplifyDemandedVectorElts(arg1, demandedElts2, ref undefElts2))
				{
					ic.ReplaceOperand(ii, 1, v);
					madeChange = true;
				}

				// If either input elements are undef, the result is zero.
				if (demandedElts1.IsSubsetOf(undefElts1) || demandedElts2.IsSubsetOf(undefElts2))
				{
					result = ic.ReplaceInstUsesWith(ii, Constant.NullValue(ii.mType));
					return true;
				}

				if (madeChange)
				{
					result = ii;
					return true;
				}
			}
		case .X86Sse41Insertps:
			if (let v = SimplifyX86insertps(ii, ic.Builder))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		case .X86Sse4aExtrq:
			let op0 = ii.GetOperand(0);
			let op1 = ii.GetOperand(1);
			int vWidth0 = (int)op0.mType.NumElements;
			int vWidth1 = (int)op1.mType.NumElements;

			// See if we're dealing with constant values.
			let c1 = op1 as Constant;
			let ciLength = (c1 != null) ? c1.GetAggregateElement((int)0) as ConstantInt : null;
			let ciIndex = (c1 != null) ? c1.GetAggregateElement((int)1) as ConstantInt : null;

			// Attempt to simplify to a constant, shuffle vector or EXTRQI call.
			if (let v = SimplifyX86extrq(ii, op0, ciLength, ciIndex, ic.Builder))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}

			// EXTRQ only uses the lowest 64-bits of the first 128-bit vector
			// operands and the lowest 16-bits of the second.
			bool madeChange = false;
			if (let v = SimplifyDemandedVectorEltsLow(op0, vWidth0, 1))
			{
				ic.ReplaceOperand(ii, 0, v);
				madeChange = true;
			}
			if (let v = SimplifyDemandedVectorEltsLow(op1, vWidth1, 2))
			{
				ic.ReplaceOperand(ii, 1, v);
				madeChange = true;
			}
			if (madeChange)
			{
				result = ii;
				return true;
			}
		case .X86Sse4aExtrqi:
			// EXTRQI: Extract Length bits starting from Index. Zero pad the remaining
			// bits of the lower 64-bits. The upper 64-bits are undefined.
			let op0 = ii.GetOperand(0);
			int vWidth = (int)op0.mType.NumElements;

			// See if we're dealing with constant values.
			let ciLength = ii.GetOperand(1) as ConstantInt;
			let ciIndex = ii.GetOperand(2) as ConstantInt;

			// Attempt to simplify to a constant or shuffle vector.
			if (let v = SimplifyX86extrq(ii, op0, ciLength, ciIndex, ic.Builder))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}

			// EXTRQI only uses the lowest 64-bits of the first 128-bit vector
			// operand.
			if (let v = SimplifyDemandedVectorEltsLow(op0, vWidth, 1))
			{
				result = ic.ReplaceOperand(ii, 0, v);
				return true;
			}
		case .X86Sse4aInsertq:
			let op0 = ii.GetOperand(0);
			let op1 = ii.GetOperand(1);
			int vWidth = (int)op0.mType.NumElements;

			// See if we're dealing with constant values.
			let c1 = op1 as Constant;
			let ci11 = (c1 != null) ? c1.GetAggregateElement((int)1) as ConstantInt : null;

			// Attempt to simplify to a constant, shuffle vector or INSERTQI call.
			if (ci11 != null)
			{
				let v11 = ci11.mValue;
				let len = v11.ZExtOrTrunc(6);
				let idx = v11.LShr(8).ZExtOrTrunc(6);
				if (let v = SimplifyX86insertq(ii, op0, op1, len, idx, ic.Builder))
				{
					result = ic.ReplaceInstUsesWith(ii, v);
					return true;
				}
			}

			// INSERTQ only uses the lowest 64-bits of the first 128-bit vector
			// operand.
			if (let v = SimplifyDemandedVectorEltsLow(op0, vWidth, 1))
			{
				result = ic.ReplaceOperand(ii, 0, v);
				return true;
			}
		case .X86Sse4aInsertqi:
			// INSERTQI: Extract lowest Length bits from lower half of second source and
			// insert over first source starting at Index bit. The upper 64-bits are
			// undefined.
			let op0 = ii.GetOperand(0);
			let op1 = ii.GetOperand(1);
			int vWidth0 = (int)op0.mType.NumElements;
			int vWidth1 = (int)op1.mType.NumElements;

			// See if we're dealing with constant values.
			let ciLength = ii.GetOperand(2) as ConstantInt;
			let ciIndex = ii.GetOperand(3) as ConstantInt;

			// Attempt to simplify to a constant or shuffle vector.
			if ((ciLength != null) && (ciIndex != null))
			{
				let len = ciLength.mValue.ZExtOrTrunc(6);
				let idx = ciIndex.mValue.ZExtOrTrunc(6);
				if (let v = SimplifyX86insertq(ii, op0, op1, len, idx, ic.Builder))
				{
					result = ic.ReplaceInstUsesWith(ii, v);
					return true;
				}
			}

			// INSERTQI only uses the lowest 64-bits of the first two 128-bit vector
			// operands.
			bool madeChange = false;
			if (let v = SimplifyDemandedVectorEltsLow(op0, vWidth0, 1))
			{
				ic.ReplaceOperand(ii, 0, v);
				madeChange = true;
			}
			if (let v = SimplifyDemandedVectorEltsLow(op1, vWidth1, 1))
			{
				ic.ReplaceOperand(ii, 1, v);
				madeChange = true;
			}
			if (madeChange)
			{
				result = ii;
				return true;
			}
		case .X86Sse41Pblendvb, .X86Sse41Blendvps, .X86Sse41Blendvpd, .X86AvxBlendvPs256, .X86AvxBlendvPd256, .X86Avx2Pblendvb:
			// fold (blend A, A, Mask) -> A
			let opTy = ii.mType;
			let op0 = ii.GetOperand(0);
			let op1 = ii.GetOperand(1);
			var mask = ii.GetOperand(2);
			if (op0 == op1)
			{
				result = ic.ReplaceInstUsesWith(ii, op0);
				return true;
			}

			// Zero Mask - select 1st argument.
			if (mask is ConstantAggregateZero)
			{
				result = ic.ReplaceInstUsesWith(ii, op0);
				return true;
			}

			// Constant Mask - select 1st/2nd argument lane based on top bit of mask.
			if (let constantMask = AsConstantDataVector(mask))
			{
				let newSelector = GetNegativeIsTrueBoolVec(constantMask, ic.DataLayout);
				result = Instruction.CreateSelect(newSelector, op1, op0, "blendv");
				return true;
			}
			int bitWidth = mask.mType.ScalarSizeInBits;

			if (mask.mType.IsIntOrIntVector)
			{
				var known = KnownBits(bitWidth);
				if (ic.SimplifyDemandedBits(ii, 2, APInt.SignedMin(bitWidth), ref known))
				{
					result = ii;
					return true;
				}
			}
			else if (let bc = AsBitCastInst(mask))
			{
				if (bc.HasOneUse)
				{
					let src = bc.GetOperand(0);
					if (src.mType.IsIntOrIntVector)
					{
						int srcBitWidth = src.mType.ScalarSizeInBits;
						if (srcBitWidth == bitWidth)
						{
							var knownSrc = KnownBits(srcBitWidth);
							if (ic.SimplifyDemandedBits(bc, 0, APInt.SignedMin(srcBitWidth), ref knownSrc))
							{
								result = ii;
								return true;
							}
						}
					}
				}
			}
			mask = InstCombiner.PeekThroughBitcast(mask);

			// Bitshift upto the signbit can always be converted to an efficient
			// test+select pattern.
			if (Match(mask, m_Shl(m_Value(), m_Value())))
			{
				if (let maskTy = mask.mType.AsFixedVector)
				{
					if (maskTy.ScalarSizeInBits == opTy.ScalarSizeInBits)
					{
						let boolVec = ic.Builder.CreateICmpSGT(Constant.NullValue(maskTy), mask);
						let sel = ic.Builder.CreateSelect(boolVec, op1, op0);
						result = Instruction.CreateCast(.BitCast, sel, ii.mType);
						return true;
					}
				}
			}

			// Peek through a one-use shuffle - VectorCombine should have simplified
			// this for cases where we're splitting wider vectors to use blendv
			// intrinsics.
			Value maskSrc = null;
			Span<int32> shuffleMask = default;
			if (Match(mask, m_OneUse(m_Shuffle(m_Value(ref maskSrc), m_Undef(), m_Mask(ref shuffleMask)))))
			{
				// Bail if the shuffle was irregular or contains undefs.
				int numElts = (int)maskSrc.mType.NumElements;
				if ((numElts < ((int)shuffleMask.Length)) || !MathExtras.IsPowerOf2((uint64)numElts) ||
					AnyOf(shuffleMask, scope (m) => (m < 0) || (m >= numElts)))
					break;
				mask = InstCombiner.PeekThroughBitcast(maskSrc);
			}

			// Convert to a vector select if we can bypass casts and find a boolean
			// vector condition value.
			Value boolVec = null;
			if (Match(mask, m_SExt(m_Value(ref boolVec))) && boolVec.mType.IsVector && (boolVec.mType.ScalarSizeInBits == 1))
			{
				var maskTy = mask.mType;
				int numMaskElts = (int)maskTy.NumElements;
				int numOperandElts = (int)opTy.NumElements;

				// If we peeked through a shuffle, reapply the shuffle to the bool vector.
				if (maskSrc != null)
				{
					int numMaskSrcElts = (int)maskSrc.mType.NumElements;
					numMaskElts = (shuffleMask.Length * numMaskElts) / numMaskSrcElts;
					// Multiple mask bits maps to the same operand element - bail out.
					if (numMaskElts > numOperandElts)
						break;
					let scaledMask = scope List<int32>();
					if (!ScaleShuffleMaskElts(numMaskElts, shuffleMask, scaledMask))
						break;
					boolVec = ic.Builder.CreateShuffleVector(boolVec, scaledMask);
					maskTy = IRType.Vector(maskTy.ElementType, (uint64)numMaskElts);
				}

				if (numMaskElts == numOperandElts)
				{
					result = Instruction.CreateSelect(boolVec, op1, op0);
					return true;
				}

				// If the mask has less elements than the operands, each mask bit maps to
				// multiple elements of the operands. Bitcast back and forth.
				if (numMaskElts < numOperandElts)
				{
					let castOp0 = ic.Builder.CreateBitCast(op0, maskTy);
					let castOp1 = ic.Builder.CreateBitCast(op1, maskTy);
					let sel = ic.Builder.CreateSelect(boolVec, castOp1, castOp0);
					result = Instruction.CreateCast(.BitCast, sel, ii.mType);
					return true;
				}
			}
		case .X86Ssse3PshufB128, .X86Avx2PshufB, .X86Avx512PshufB512:
			if (let v = SimplifyX86pshufb(ii, ic.Builder))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}

			var knownMask = KnownBits(8);
			if (ic.SimplifyDemandedBits(ii, 1, APInt(8, 0b10001111), ref knownMask))
			{
				result = ii;
				return true;
			}
		case .X86AvxVpermilvarPs, .X86AvxVpermilvarPs256, .X86Avx512VpermilvarPs512:
			if (let v = SimplifyX86vpermilvar(ii, ic.Builder))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}

			var knownMask = KnownBits(32);
			if (ic.SimplifyDemandedBits(ii, 1, APInt(32, 0b00011), ref knownMask))
			{
				result = ii;
				return true;
			}
		case .X86AvxVpermilvarPd, .X86AvxVpermilvarPd256, .X86Avx512VpermilvarPd512:
			if (let v = SimplifyX86vpermilvar(ii, ic.Builder))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}

			var knownMask = KnownBits(64);
			if (ic.SimplifyDemandedBits(ii, 1, APInt(64, 0b00010), ref knownMask))
			{
				result = ii;
				return true;
			}
		case .X86Avx2Permd, .X86Avx2Permps, .X86Avx512PermvarDf256, .X86Avx512PermvarDf512, .X86Avx512PermvarDi256, .X86Avx512PermvarDi512,
			.X86Avx512PermvarHi128, .X86Avx512PermvarHi256, .X86Avx512PermvarHi512, .X86Avx512PermvarQi128, .X86Avx512PermvarQi256,
			.X86Avx512PermvarQi512, .X86Avx512PermvarSf512, .X86Avx512PermvarSi512:
			if (let v = SimplifyX86vpermv(ii, ic.Builder))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
			if (SimplifyX86VPERMMask(ii, false, ic))
			{
				result = ii;
				return true;
			}
		case .X86Avx512Vpermi2varD128, .X86Avx512Vpermi2varD256, .X86Avx512Vpermi2varD512, .X86Avx512Vpermi2varHi128, .X86Avx512Vpermi2varHi256,
			.X86Avx512Vpermi2varHi512, .X86Avx512Vpermi2varPd128, .X86Avx512Vpermi2varPd256, .X86Avx512Vpermi2varPd512, .X86Avx512Vpermi2varPs128,
			.X86Avx512Vpermi2varPs256, .X86Avx512Vpermi2varPs512, .X86Avx512Vpermi2varQ128, .X86Avx512Vpermi2varQ256, .X86Avx512Vpermi2varQ512,
			.X86Avx512Vpermi2varQi128, .X86Avx512Vpermi2varQi256, .X86Avx512Vpermi2varQi512:
			if (let v = SimplifyX86vpermv3(ii, ic.Builder))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
			if (SimplifyX86VPERMMask(ii, true, ic))
			{
				result = ii;
				return true;
			}
		case .X86AvxMaskloadPs, .X86AvxMaskloadPd, .X86AvxMaskloadPs256, .X86AvxMaskloadPd256, .X86Avx2MaskloadD, .X86Avx2MaskloadQ,
			.X86Avx2MaskloadD256, .X86Avx2MaskloadQ256:
			if (let inst = SimplifyX86MaskedLoad(ii, ic))
			{
				result = inst;
				return true;
			}
		case .X86Sse2MaskmovDqu, .X86AvxMaskstorePs, .X86AvxMaskstorePd, .X86AvxMaskstorePs256, .X86AvxMaskstorePd256, .X86Avx2MaskstoreD,
			.X86Avx2MaskstoreQ, .X86Avx2MaskstoreD256, .X86Avx2MaskstoreQ256:
			if (SimplifyX86MaskedStore(ii, ic))
				return true;
		case .X86Addcarry32, .X86Addcarry64:
			if (let v = SimplifyX86addcarry(ii, ic.Builder))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		case .X86Avx512PternlogD128, .X86Avx512PternlogD256, .X86Avx512PternlogD512, .X86Avx512PternlogQ128, .X86Avx512PternlogQ256,
			.X86Avx512PternlogQ512:
			if (let v = SimplifyTernarylogic(ii, ic.Builder))
			{
				result = ic.ReplaceInstUsesWith(ii, v);
				return true;
			}
		default:
			break;
		}
		return false;
	}

	public override bool SimplifyDemandedUseBitsIntrinsic(InstCombiner ic, CallBase ii, APInt demandedMask, ref KnownBits known, ref bool knownBitsComputed,
		out Value result)
	{
		result = null;
		switch (ii.IntrinsicID)
		{
		case .X86MmxPmovmskb, .X86SseMovmskPs, .X86Sse2MovmskPd, .X86Sse2Pmovmskb128, .X86AvxMovmskPs256, .X86AvxMovmskPd256, .X86Avx2Pmovmskb:
			// MOVMSK copies the vector elements' sign bits to the low bits
			// and zeros the high bits.
			int argWidth = 0;
			if (ii.IntrinsicID == .X86MmxPmovmskb)
			{
				argWidth = 8;
				// Arg is x86_mmx, but treated as <8 x i8>.
			}
			else
			{
				let argType = ii.GetOperand(0).mType;
				argWidth = (int)argType.NumElements;
			}

			// If we don't need any of low bits then return zero,
			// we know that DemandedMask is non-zero already.
			let demandedElts = demandedMask.ZExtOrTrunc(argWidth);
			let vTy = ii.mType;
			if (demandedElts.IsZero)
			{
				result = Constant.NullValue(vTy);
				return true;
			}

			// We know that the upper bits are set to zero.
			known.mZero.SetBitsFrom(argWidth);
			knownBitsComputed = true;
		default:
			break;
		}
		return false;
	}

	public override bool SimplifyDemandedVectorEltsIntrinsic(InstCombiner ic, CallBase call, APInt demandedElts, ref APInt undefElts, ref APInt undefElts2,
		ref APInt undefElts3, delegate void(Instruction inst, int index, in APInt demanded, ref APInt undef) simplifyAndSetOp, out Value result)
	{
		result = null;
		var ii = call;
		var demandedElts;
		int vWidth = (int)ii.mType.NumElements;
		switch (ii.IntrinsicID)
		{
		case .X86XopVfrczSs, .X86XopVfrczSd:
			// The instructions for these intrinsics are speced to zero upper bits not
			// pass them through like other scalar intrinsics. So we shouldn't just
			// use Arg0 if DemandedElts[0] is clear like we do for other intrinsics.
			// Instead we should return a zero vector.
			if (!demandedElts[0])
			{
				ic.AddToWorklist(ii);
				result = Constant.NullValue(ii.mType);
				return true;
			}

			// Only the lower element is used.
			demandedElts = APInt(vWidth, 1);
			simplifyAndSetOp(ii, 0, demandedElts, ref undefElts);

			// Only the lower element is undefined. The high elements are zero.
			undefElts = APInt(vWidth, undefElts[0] ? 1 : 0);
		// Unary scalar-as-vector operations that work column-wise.
		case .X86SseRcpSs, .X86SseRsqrtSs:
			simplifyAndSetOp(ii, 0, demandedElts, ref undefElts);

			// If lowest element of a scalar op isn't used then use Arg0.
			if (!demandedElts[0])
			{
				ic.AddToWorklist(ii);
				result = ii.GetOperand(0);
				return true;
			}
		// TODO: If only low elt lower SQRT to FSQRT (with rounding/exceptions
		// checks).
		// Binary scalar-as-vector operations that work column-wise. The high
		// elements come from operand 0. The low element is a function of both
		// operands.
		case .X86SseMinSs, .X86SseMaxSs, .X86SseCmpSs, .X86Sse2MinSd, .X86Sse2MaxSd, .X86Sse2CmpSd:
			simplifyAndSetOp(ii, 0, demandedElts, ref undefElts);

			// If lowest element of a scalar op isn't used then use Arg0.
			if (!demandedElts[0])
			{
				ic.AddToWorklist(ii);
				result = ii.GetOperand(0);
				return true;
			}

			// Only lower element is used for operand 1.
			demandedElts = APInt(vWidth, 1);
			simplifyAndSetOp(ii, 1, demandedElts, ref undefElts2);

			// Lower element is undefined if both lower elements are undefined.
			// Consider things like undef&0.  The result is known zero, not undef.
			if (!undefElts2[0])
				undefElts.ClearBit(0);
		// Binary scalar-as-vector operations that work column-wise. The high
		// elements come from operand 0 and the low element comes from operand 1.
		case .X86Sse41RoundSs, .X86Sse41RoundSd:
			// Don't use the low element of operand 0.
			var demandedElts2 = demandedElts;
			demandedElts2.ClearBit(0);
			simplifyAndSetOp(ii, 0, demandedElts2, ref undefElts);

			// If lowest element of a scalar op isn't used then use Arg0.
			if (!demandedElts[0])
			{
				ic.AddToWorklist(ii);
				result = ii.GetOperand(0);
				return true;
			}

			// Only lower element is used for operand 1.
			demandedElts = APInt(vWidth, 1);
			simplifyAndSetOp(ii, 1, demandedElts, ref undefElts2);

			// Take the high undef elements from operand 0 and take the lower element
			// from operand 1.
			undefElts.ClearBit(0);
			if (undefElts2[0])
				undefElts.SetBit(0);
		// Three input scalar-as-vector operations that work column-wise. The high
		// elements come from operand 0 and the low element is a function of all
		// three inputs.
		case .X86Avx512MaskAddSsRound, .X86Avx512MaskDivSsRound, .X86Avx512MaskMulSsRound, .X86Avx512MaskSubSsRound, .X86Avx512MaskMaxSsRound,
			.X86Avx512MaskMinSsRound, .X86Avx512MaskAddSdRound, .X86Avx512MaskDivSdRound, .X86Avx512MaskMulSdRound, .X86Avx512MaskSubSdRound,
			.X86Avx512MaskMaxSdRound, .X86Avx512MaskMinSdRound:
			simplifyAndSetOp(ii, 0, demandedElts, ref undefElts);

			// If lowest element of a scalar op isn't used then use Arg0.
			if (!demandedElts[0])
			{
				ic.AddToWorklist(ii);
				result = ii.GetOperand(0);
				return true;
			}

			// Only lower element is used for operand 1 and 2.
			demandedElts = APInt(vWidth, 1);
			simplifyAndSetOp(ii, 1, demandedElts, ref undefElts2);
			simplifyAndSetOp(ii, 2, demandedElts, ref undefElts3);

			// Lower element is undefined if all three lower elements are undefined.
			// Consider things like undef&0.  The result is known zero, not undef.
			if ((!undefElts2[0]) || (!undefElts3[0]))
				undefElts.ClearBit(0);
		// TODO: Add fmaddsub support?
		case .X86Sse3AddsubPd, .X86Sse3AddsubPs, .X86AvxAddsubPd256, .X86AvxAddsubPs256:
			// If none of the even or none of the odd lanes are required, turn this
			// into a generic FP math instruction.
			let subMask = APInt.Splat(vWidth, APInt(2, 0x1));
			let addMask = APInt.Splat(vWidth, APInt(2, 0x2));
			bool isSubOnly = demandedElts.IsSubsetOf(subMask);
			bool isAddOnly = demandedElts.IsSubsetOf(addMask);
			if (isSubOnly || isAddOnly)
			{
				let guard = scope InsertPointGuard(ic.Builder);
				ic.Builder.SetInsertPoint(ii);
				let arg0 = ii.GetOperand(0);
				let arg1 = ii.GetOperand(1);
				result = ic.Builder.CreateBinOp(isSubOnly ? Opcode.FSub : Opcode.FAdd, arg0, arg1);
				return true;
			}

			simplifyAndSetOp(ii, 0, demandedElts, ref undefElts);
			simplifyAndSetOp(ii, 1, demandedElts, ref undefElts2);
			undefElts &= undefElts2;
		// General per-element vector operations.
		case .X86Avx2PsllvD, .X86Avx2PsllvD256, .X86Avx2PsllvQ, .X86Avx2PsllvQ256, .X86Avx2PsrlvD, .X86Avx2PsrlvD256, .X86Avx2PsrlvQ,
			.X86Avx2PsrlvQ256, .X86Avx2PsravD, .X86Avx2PsravD256:
			simplifyAndSetOp(ii, 0, demandedElts, ref undefElts);
			simplifyAndSetOp(ii, 1, demandedElts, ref undefElts2);
			undefElts &= undefElts2;
		case .X86Sse2PmulhW, .X86Avx2PmulhW, .X86Avx512PmulhW512, .X86Sse2PmulhuW, .X86Avx2PmulhuW, .X86Avx512PmulhuW512, .X86Ssse3PmulHrSw128,
			.X86Avx2PmulHrSw, .X86Avx512PmulHrSw512:
			simplifyAndSetOp(ii, 0, demandedElts, ref undefElts);
			simplifyAndSetOp(ii, 1, demandedElts, ref undefElts2);
		// NOTE: mulh(undef,undef) != undef.
		case .X86Sse2Packssdw128, .X86Sse2Packsswb128, .X86Sse2Packuswb128, .X86Sse41Packusdw, .X86Avx2Packssdw, .X86Avx2Packsswb, .X86Avx2Packusdw,
			.X86Avx2Packuswb, .X86Avx512Packssdw512, .X86Avx512Packsswb512, .X86Avx512Packusdw512, .X86Avx512Packuswb512:
			let ty0 = ii.GetOperand(0).mType;
			int innerVWidth = (int)ty0.NumElements;

			int numLanes = (int)(((uint64)ty0.PrimitiveSizeInBits) / 128);
			int vWidthPerLane = vWidth / numLanes;
			int innerVWidthPerLane = innerVWidth / numLanes;

			// Per lane, pack the elements of the first input and then the second.
			// e.g.
			// v8i16 PACK(v4i32 X, v4i32 Y) - (X[0..3],Y[0..3])
			// v32i8 PACK(v16i16 X, v16i16 Y) - (X[0..7],Y[0..7]),(X[8..15],Y[8..15])
			for (int opNum = 0; opNum != 2; opNum++)
			{
				var opDemandedElts = APInt(innerVWidth, 0);
				for (int lane = 0; lane != numLanes; lane++)
				{
					int laneIdx = lane * vWidthPerLane;
					for (int elt = 0; elt != innerVWidthPerLane; elt++)
					{
						int idx = (laneIdx + elt) + (innerVWidthPerLane * opNum);
						if (demandedElts[idx])
							opDemandedElts.SetBit((lane * innerVWidthPerLane) + elt);
					}
				}

				// Demand elements from the operand.
				var opUndefElts = APInt(innerVWidth, 0);
				simplifyAndSetOp(ii, opNum, opDemandedElts, ref opUndefElts);

				// Pack the operand's UNDEF elements, one lane at a time.
				opUndefElts = opUndefElts.ZExt(vWidth);
				for (int lane = 0; lane != numLanes; lane++)
				{
					var laneElts = opUndefElts.LShr(innerVWidthPerLane * lane);
					laneElts = laneElts.GetLoBits(innerVWidthPerLane);
					laneElts = laneElts.Shl(innerVWidthPerLane * ((2 * lane) + opNum));
					undefElts |= laneElts;
				}
			}
		case .X86Sse2PmaddWd, .X86Avx2PmaddWd, .X86Avx512PmaddwD512, .X86Ssse3PmaddUbSw128, .X86Avx2PmaddUbSw, .X86Avx512PmaddubsW512:
			// PMADD - demand both src elements that map to each dst element.
			let argTy = ii.GetOperand(0).mType;
			int innerVWidth = (int)argTy.NumElements;
			let opDemandedElts = APInt.ScaleBitMask(demandedElts, innerVWidth);
			var op0UndefElts = APInt(innerVWidth, 0);
			var op1UndefElts = APInt(innerVWidth, 0);
			simplifyAndSetOp(ii, 0, opDemandedElts, ref op0UndefElts);
			simplifyAndSetOp(ii, 1, opDemandedElts, ref op1UndefElts);
		// NOTE: madd(undef,undef) != undef.
		// PSHUFB
		case .X86Ssse3PshufB128, .X86Avx2PshufB, .X86Avx512PshufB512, .X86AvxVpermilvarPs, .X86AvxVpermilvarPs256, .X86Avx512VpermilvarPs512,
			.X86AvxVpermilvarPd, .X86AvxVpermilvarPd256, .X86Avx512VpermilvarPd512, .X86Avx2Permd, .X86Avx2Permps:
			// PERMILVAR
			// PERMV
			simplifyAndSetOp(ii, 1, demandedElts, ref undefElts);
		// SSE4A instructions leave the upper 64-bits of the 128-bit result
		// in an undefined state.
		case .X86Sse4aExtrq, .X86Sse4aExtrqi, .X86Sse4aInsertq, .X86Sse4aInsertqi:
			undefElts.SetHighBits(vWidth / 2);
		default:
			break;
		}
		return false;
	}
}
