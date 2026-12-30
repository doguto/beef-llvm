// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/ValueTracking.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

typealias OverflowResult = ConstantRange.OverflowResult;

/// What a select computes together with its comparison.
enum SelectPatternFlavor
{
	case Unknown;
	case SMin, UMin, SMax, UMax;
	case FMinNum, FMaxNum;
	case Abs, NAbs;

	public bool IsIntMinMax => (this >= .SMin) && (this <= .UMax);
}

/// What a floating-point minimum or maximum returns for one NaN operand.
enum SelectPatternNaNBehavior
{
	/// There are no NaNs, or the pattern is not one of floating-point numbers.
	NA,
	ReturnsNaN,
	ReturnsOther,
	ReturnsAny
}

struct SelectPatternResult
{
	public SelectPatternFlavor mFlavor;
	/// Only applicable for FMinNum and FMaxNum.
	public SelectPatternNaNBehavior mNaNBehavior;
	/// The comparison that implements a minimum or maximum has to be an ordered one.
	public bool mOrdered;

	public this(SelectPatternFlavor flavor, SelectPatternNaNBehavior nanBehavior, bool ordered)
	{
		mFlavor = flavor;
		mNaNBehavior = nanBehavior;
		mOrdered = ordered;
	}

	public static bool IsMinOrMax(SelectPatternFlavor flavor) => (flavor != .Unknown) && (flavor != .Abs) && (flavor != .NAbs);
}

/// A part of a constant array of integers.
struct ConstantDataArraySlice
{
	/// Null for an array of zeros.
	public Constant mArray;
	public uint64 mOffset;
	public uint64 mLength;

	public void Move(uint64 delta) mut
	{
		mOffset += delta;
		mLength -= delta;
	}

	public uint64 this[int index] => (mArray == null) ? 0 : mArray.GetElementAsInteger(index + (int)mOffset);
}

extension ValueTracking
{
	public const int cMaxAnalysisRecursionDepth = 6;
	/// The most instructions that GetUnderlyingObject looks through.
	public const int cMaxLookupSearchDepth = 10;

	/// The object that a pointer points into at a constant offset.
	public static Value GetPointerBaseWithConstantOffset(Value ptr, out int64 offset, DataLayout layout, bool allowNonInbounds = true)
	{
		var offsetValue = APInt(layout.IndexBits(ptr.mType.AddressSpace), 0);
		let baseValue = ptr.StripAndAccumulateConstantOffsets(layout, ref offsetValue, allowNonInbounds);
		offset = offsetValue.SExtValue;
		return baseValue;
	}

	/// Whether the instruction could be executed speculatively even if operands were replaced by others, so that facts about their
	/// present values do not count.
	public static bool IsSafeToSpeculativelyExecuteWithVariableReplaced(Instruction inst, bool ignoreUBImplyingAttrs = true) =>
		IsSafeToSpeculativelyExecute(inst, null, null, null, null, false, ignoreUBImplyingAttrs);
}
