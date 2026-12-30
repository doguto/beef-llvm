// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/ValueLattice.h and llvm/lib/Analysis/ValueLattice.cpp
using System;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// How far merging may widen a range before giving up.
struct MergeOptions
{
	public bool mMayIncludeUndef;
	public bool mCheckWiden;
	public int mMaxWidenSteps = 1;

	public static Self WidenSteps(int steps)
	{
		Self result = .();
		result.mCheckWiden = true;
		result.mMaxWidenSteps = steps;
		return result;
	}

	public Self WithUndef(bool value = true)
	{
		var result = this;
		result.mMayIncludeUndef = value;
		return result;
	}
}

/// What is known about a value: nothing yet, undef, one constant, not one constant, a range of integers, or that it can be anything.
struct ValueLatticeElement
{
	enum Kind : uint8
	{
		Unknown,
		Undef,
		Constant,
		NotConstant,
		Range,
		/// Can also be undef.
		RangeOrUndef,
		Overdefined
	}

	Kind mKind;
	uint8 mNumExtensions;
	Constant mConstant;
	ConstantRange mRange;

	public static Self Get(Constant value) { Self result = default; result.MarkConstant(value); return result; }
	public static Self Not(Constant value) { Self result = default; result.MarkNotConstant(value); return result; }
	public static Self Overdefined { get { Self result = default; result.mKind = .Overdefined; return result; } }

	public static Self Range(ConstantRange range, bool mayIncludeUndef = false)
	{
		Self result = default;
		if (range.IsFullSet)
			result.mKind = .Overdefined;
		else if (!range.IsEmptySet)
			result.MarkConstantRange(range, MergeOptions().WithUndef(mayIncludeUndef));
		else if (mayIncludeUndef)
			result.mKind = .Undef;
		return result;
	}

	public bool IsUndef => mKind == .Undef;
	public bool IsUnknown => mKind == .Unknown;
	public bool IsUnknownOrUndef => mKind <= .Undef;
	public bool IsConstant => mKind == .Constant;
	public bool IsNotConstant => mKind == .NotConstant;
	public bool IsRangeOrUndef => mKind == .RangeOrUndef;
	public bool IsOverdefined => mKind == .Overdefined;
	public bool IsConstantRange(bool undefAllowed = true) =>
		(mKind == .Range) || ((mKind == .RangeOrUndef) && (undefAllowed || mRange.IsSingleElement));
	/// Integer constants are ranges with one element.
	public bool HasSingleValue => IsConstant || (IsConstantRange() && mRange.IsSingleElement);

	/// Of a Constant or NotConstant.
	public Constant ConstantValue => mConstant;
	public ConstantRange RangeValue => mRange;
	public int NumRangeExtensions { get => mNumExtensions; set mut { mNumExtensions = (uint8)value; } }

	public ConstantRange AsConstantRange(int width, bool undefAllowed = false)
	{
		if (IsConstantRange(undefAllowed))
			return mRange;
		if (IsConstant)
			return mConstant.ToConstantRange();
		return IsUnknown ? ConstantRange.GetEmpty(width) : ConstantRange.GetFull(width);
	}

	public ConstantRange AsConstantRange(IRType type, bool undefAllowed = false) => AsConstantRange(type.ScalarSizeInBits, undefAllowed);

	// Each of these returns whether anything changed.

	public bool MarkOverdefined() mut
	{
		if (IsOverdefined)
			return false;
		mKind = .Overdefined;
		return true;
	}

	public bool MarkUndef() mut
	{
		if (IsUndef)
			return false;
		mKind = .Undef;
		return true;
	}

	public bool MarkConstant(Constant value, bool mayIncludeUndef = false) mut
	{
		if (value is UndefValue)
			return MarkUndef();
		if (IsConstant)
			return false;
		if (let number = value as ConstantInt)
			return MarkConstantRange(ConstantRange(number.mValue), MergeOptions().WithUndef(mayIncludeUndef));
		mKind = .Constant;
		mConstant = value;
		return true;
	}

	public bool MarkNotConstant(Constant value) mut
	{
		if (let number = value as ConstantInt)
			return MarkConstantRange(ConstantRange(number.mValue + APInt(number.mValue.Width, 1), number.mValue));
		if ((value is UndefValue) || IsNotConstant)
			return false;
		mKind = .NotConstant;
		mConstant = value;
		return true;
	}

	/// Goes to a range that contains the present one.
	public bool MarkConstantRange(ConstantRange range, MergeOptions options = .()) mut
	{
		if (range.IsFullSet)
			return MarkOverdefined();
		let oldKind = mKind;
		let newKind = (IsUndef || IsRangeOrUndef || options.mMayIncludeUndef) ? Kind.RangeOrUndef : Kind.Range;
		if (IsConstantRange())
		{
			mKind = newKind;
			if (mRange == range)
				return mKind != oldKind;
			// Simple widening: stop after some extensions.
			if (options.mCheckWiden && (++mNumExtensions > options.mMaxWidenSteps))
				return MarkOverdefined();
			mRange = range;
			return true;
		}
		mNumExtensions = 0;
		mKind = newKind;
		mRange = range;
		return true;
	}

	/// Includes what other allows.
	public bool MergeIn(Self other, MergeOptions options = .()) mut
	{
		if (other.IsUnknown || IsOverdefined)
			return false;
		if (other.IsOverdefined)
			return MarkOverdefined();
		if (IsUndef)
		{
			if (other.IsUndef)
				return false;
			if (other.IsConstant)
				return MarkConstant(other.mConstant, true);
			if (other.IsConstantRange())
				return MarkConstantRange(other.mRange, options.WithUndef());
			return MarkOverdefined();
		}
		if (IsUnknown)
		{
			this = other;
			return true;
		}
		if (IsConstant)
		{
			if ((other.IsConstant && (mConstant == other.mConstant)) || other.IsUndef)
				return false;
			if (mConstant.mType.IsVector && mConstant.mType.ScalarType.IsInteger)
			{
				let range = mConstant.ToConstantRange();
				return MarkConstantRange(range.UnionWith(other.AsConstantRange(range.BitWidth, true)), options.WithUndef(other.IsRangeOrUndef));
			}
			return MarkOverdefined();
		}
		if (IsNotConstant)
			return !(other.IsNotConstant && (mConstant == other.mConstant)) && MarkOverdefined();
		if (other.IsUndef)
		{
			let oldKind = mKind;
			mKind = .RangeOrUndef;
			return oldKind != mKind;
		}
		return MarkConstantRange(mRange.UnionWith(other.AsConstantRange(mRange.BitWidth, true)), options.WithUndef(other.IsRangeOrUndef));
	}

	/// The result of the comparison if it is the same for all values.
	public Constant GetCompare(CmpPredicate predicate, IRType type, Self other, DataLayout layout)
	{
		if (IsUnknownOrUndef || other.IsUnknownOrUndef)
			return null;
		if (IsConstant && other.IsConstant)
			return ConstantFolding.ConstantFoldCompareInstOperands(predicate, mConstant, other.mConstant, layout);
		if (((predicate == .IEQ) || (predicate == .INE)) && (mConstant == other.mConstant) &&
			((IsNotConstant && other.IsConstant) || (IsConstant && other.IsNotConstant)))
			return (predicate == .INE) ? ConstantInt.True(type) : ConstantInt.False(type);
		if (!IsConstantRange() || !other.IsConstantRange())
			return null;
		if (mRange.Icmp(predicate, other.mRange))
			return ConstantInt.True(type);
		if (mRange.Icmp(predicate.Inverse, other.mRange))
			return ConstantInt.False(type);
		return null;
	}

	/// Combines two facts about the same value at the same place. The result is at least as strong as one of them.
	public Self Intersect(Self other)
	{
		if (IsUnknown)
			return this;
		if (other.IsUnknown || IsOverdefined)
			return other;
		if (other.IsOverdefined || HasSingleValue)
			return this;
		if (other.HasSingleValue)
			return other;
		if (!IsConstantRange() || !other.IsConstantRange())
			return this;
		return Range(mRange.IntersectWith(other.mRange), IsRangeOrUndef || other.IsRangeOrUndef);
	}
}
