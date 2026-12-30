// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/ConstantFPRange.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Analysis;

namespace BeefLLVM.IR;

/// This class represents a range of floating-point values.
struct ConstantFPRange
{
	APFloat mLower;
	APFloat mUpper;
	bool mMayBeQNaN;
	bool mMayBeSNaN;

	/// Create empty constant range with same semantics.
	public ConstantFPRange Empty => ConstantFPRange(Semantics, false);

	/// Create full constant range with same semantics.
	public ConstantFPRange Full => ConstantFPRange(Semantics, true);

	/// Create empty constant range with the given semantics.
	public static ConstantFPRange GetEmpty(FloatKind sem)
	{
		return ConstantFPRange(sem, false);
	}

	/// Create full constant range with the given semantics.
	public static ConstantFPRange GetFull(FloatKind sem)
	{
		return ConstantFPRange(sem, true);
	}

	/// Create a range which doesn't contain NaNs.
	public static ConstantFPRange GetNonNaN(APFloat lowerVal, APFloat upperVal)
	{
		return ConstantFPRange(lowerVal, upperVal, false, false);
	}

	/// Create a range which may contain NaNs.
	public static ConstantFPRange GetMayBeNaN(APFloat lowerVal, APFloat upperVal)
	{
		return ConstantFPRange(lowerVal, upperVal, true, true);
	}

	/// Return the lower value for this range.
	public APFloat Lower => mLower;

	/// Return the upper value for this range.
	public APFloat Upper => mUpper;

	public bool ContainsNaN()
	{
		return mMayBeQNaN || mMayBeSNaN;
	}

	public bool ContainsQNaN()
	{
		return mMayBeQNaN;
	}

	public bool ContainsSNaN()
	{
		return mMayBeSNaN;
	}

	/// Get the semantics of this ConstantFPRange.
	public FloatKind Semantics => mLower.mKind;

	/// Return true if this set contains exactly one member.
	/// If ExcludesNaN is true, return true if this set contains exactly one
	/// non-NaN member.
	public bool IsSingleElement(bool excludesNaN = false)
	{
		return GetSingleElement(excludesNaN) != null;
	}

	/// Get the range without NaNs. It is useful when we apply nnan flag to range
	/// of operands/results.
	public ConstantFPRange WithoutNaN => ConstantFPRange(mLower, mUpper, false, false);

	public void MakeEmpty() mut
	{
		let sem = mLower.mKind;
		mLower = APFloat.Infinity(sem, false);
		mUpper = APFloat.Infinity(sem, true);
		mMayBeQNaN = false;
		mMayBeSNaN = false;
	}

	public void MakeFull() mut
	{
		let sem = mLower.mKind;
		mLower = APFloat.Infinity(sem, true);
		mUpper = APFloat.Infinity(sem, false);
		mMayBeQNaN = true;
		mMayBeSNaN = true;
	}

	public bool IsNaNOnly => (mLower.IsInfinity && !mLower.IsNegative) && (mUpper.IsInfinity && mUpper.IsNegative);

	/// Initialize a full or empty set for the specified semantics.
	public this(FloatKind sem, bool isFullSet)
	{
		this = default;
		mLower = APFloat.Infinity(sem, isFullSet);
		mUpper = APFloat.Infinity(sem, !isFullSet);
		mMayBeQNaN = isFullSet;
		mMayBeSNaN = isFullSet;
	}

	/// Initialize a range to hold the single specified value.
	public this(APFloat value)
	{
		this = default;
		mLower = value;
		if (value.IsNaN)
		{
			MakeEmpty();
			bool isSNaN = value.IsSignaling;
			mMayBeQNaN = !isSNaN;
			mMayBeSNaN = isSNaN;
		}
		else
		{
			mLower = mUpper = value;
			mMayBeSNaN = false;
			mMayBeQNaN = mMayBeSNaN;
		}
	}

	/// Initialize a range of values explicitly.
	/// Note: If \p LowerVal is greater than \p UpperVal, please use the canonical
	/// form [Inf, -Inf].
	public this(APFloat lowerVal, APFloat upperVal, bool mayBeQNaNVal, bool mayBeSNaNVal)
	{
		mLower = lowerVal;
		mUpper = upperVal;
		mMayBeQNaN = mayBeQNaNVal;
		mMayBeSNaN = mayBeSNaNVal;
	}

	/// Helper for (-inf, inf) to represent all finite values.
	public static ConstantFPRange GetFinite(FloatKind sem)
	{
		return ConstantFPRange(APFloat.Largest(sem, true), APFloat.Largest(sem, false), false, false);
	}

	/// Create a range which only contains NaNs.
	public static ConstantFPRange GetNaNOnly(FloatKind sem, bool mayBeQNaN, bool mayBeSNaN)
	{
		return ConstantFPRange(APFloat.Infinity(sem, false), APFloat.Infinity(sem, true), mayBeQNaN, mayBeSNaN);
	}

	/// Helper for [-inf, inf] to represent all non-NaN values.
	public static ConstantFPRange GetNonNaN(FloatKind sem)
	{
		return ConstantFPRange(APFloat.Infinity(sem, true), APFloat.Infinity(sem, false), false, false);
	}

	/// Produce the smallest range such that all values that may satisfy the given
	/// predicate with any value contained within Other is contained in the
	/// returned range.  Formally, this returns a superset of
	/// 'union over all y in Other . { x : fcmp op x y is true }'.  If the exact
	/// answer is not representable as a ConstantFPRange, the return value will be
	/// a proper superset of the above.
	///
	/// Example: Pred = ole and Other = float [2, 5] returns Result = [-inf, 5]
	public static ConstantFPRange MakeAllowedFCmpRegion(CmpPredicate pred, ConstantFPRange other)
	{
		if (other.IsEmptySet)
			return other;
		if (other.ContainsNaN() && pred.IsUnordered)
			return ConstantFPRange.GetFull(other.Semantics);
		if (other.IsNaNOnly && pred.IsOrdered)
			return ConstantFPRange.GetEmpty(other.Semantics);

		switch (pred)
		{
		case .FTrue:
			return ConstantFPRange.GetFull(other.Semantics);
		case .FFalse:
			return ConstantFPRange.GetEmpty(other.Semantics);
		case .ORD:
			return ConstantFPRange.GetNonNaN(other.Semantics);
		case .UNO:
			return ConstantFPRange.GetNaNOnly(other.Semantics, true, true);
		case .OEQ, .UEQ:
			return SetNaNField(ExtendZeroIfEqual(other, pred), pred);
		case .ONE, .UNE:
			if (let singleElement = other.GetSingleElement(true))
			{
				let sem = singleElement.mKind;
				if ((singleElement.IsInfinity && !singleElement.IsNegative))
					return SetNaNField(ConstantFPRange.GetNonNaN(APFloat.Infinity(sem, true), APFloat.Largest(sem, false)), pred);
				if ((singleElement.IsInfinity && singleElement.IsNegative))
					return SetNaNField(ConstantFPRange.GetNonNaN(APFloat.Largest(sem, true), APFloat.Infinity(sem, false)), pred);
			}
			return (pred == .ONE) ? ConstantFPRange.GetNonNaN(other.Semantics) : ConstantFPRange.GetFull(other.Semantics);
		case .OLT, .OLE, .ULT, .ULE:
			return SetNaNField(ExtendZeroIfEqual(MakeLessThan(other.Upper, pred), pred), pred);
		case .OGT, .OGE, .UGT, .UGE:
			return SetNaNField(ExtendZeroIfEqual(MakeGreaterThan(other.Lower, pred), pred), pred);
		default:
			Runtime.FatalError("Unexpected predicate");
		}
	}

	/// Produce the largest range such that all values in the returned range
	/// satisfy the given predicate with all values contained within Other.
	/// Formally, this returns a subset of
	/// 'intersection over all y in Other . { x : fcmp op x y is true }'.  If the
	/// exact answer is not representable as a ConstantFPRange, the return value
	/// will be a proper subset of the above.
	///
	/// Example: Pred = ole and Other = float [2, 5] returns [-inf, 2]
	public static ConstantFPRange MakeSatisfyingFCmpRegion(CmpPredicate pred, ConstantFPRange other)
	{
		if (other.IsEmptySet)
			return ConstantFPRange.GetFull(other.Semantics);
		if (other.ContainsNaN() && pred.IsOrdered)
			return ConstantFPRange.GetEmpty(other.Semantics);
		if (other.IsNaNOnly && pred.IsUnordered)
			return ConstantFPRange.GetFull(other.Semantics);

		switch (pred)
		{
		case .FTrue:
			return ConstantFPRange.GetFull(other.Semantics);
		case .FFalse:
			return ConstantFPRange.GetEmpty(other.Semantics);
		case .ORD:
			return ConstantFPRange.GetNonNaN(other.Semantics);
		case .UNO:
			return ConstantFPRange.GetNaNOnly(other.Semantics, true, true);
		case .OEQ, .UEQ:
			return SetNaNField((other.IsSingleElement(true) || ((other.Classify() & (~FPClassTest.NaN)) == .Zero)) ? ExtendZeroIfEqual(other, pred) :
				ConstantFPRange.GetEmpty(other.Semantics), pred);
		case .ONE, .UNE:
			return ConstantFPRange.GetEmpty(other.Semantics);
		case .OLT, .OLE, .ULT, .ULE:
			return SetNaNField(ExtendZeroIfEqual(MakeLessThan(other.Lower, pred), pred), pred);
		case .OGT, .OGE, .UGT, .UGE:
			return SetNaNField(ExtendZeroIfEqual(MakeGreaterThan(other.Upper, pred), pred), pred);
		default:
			Runtime.FatalError("Unexpected predicate");
		}
	}

	/// Produce the exact range such that all values in the returned range satisfy
	/// the given predicate with any value contained within Other. Formally, this
	/// returns { x : fcmp op x Other is true }.
	///
	/// Example: Pred = olt and Other = float 3 returns [-inf, 3)
	/// If the exact answer is not representable as a ConstantFPRange, returns
	/// std::nullopt.
	public static ConstantFPRange? MakeExactFCmpRegion(CmpPredicate pred, APFloat other)
	{
		if (((pred == .UNE) || (pred == .ONE)) && (!other.IsNaN))
			return null;
		return ConstantFPRange.MakeSatisfyingFCmpRegion(pred, ConstantFPRange(other));
	}

	/// Return true if this set contains all of the elements possible
	/// for this data-type.
	public bool IsFullSet => (mLower.IsInfinity && mLower.IsNegative) && (mUpper.IsInfinity && !mUpper.IsNegative) && mMayBeQNaN && mMayBeSNaN;

	/// Return true if this set contains no members.
	public bool IsEmptySet => (mLower.IsInfinity && !mLower.IsNegative) && (mUpper.IsInfinity && mUpper.IsNegative) && (!mMayBeQNaN) && (!mMayBeSNaN);

	/// Return true if the specified value is in the set.
	public bool Contains(APFloat val)
	{
		if (val.IsNaN)
			return val.IsSignaling ? mMayBeSNaN : mMayBeQNaN;
		return (StrictCompare(mLower, val) != .Greater) && (StrictCompare(val, mUpper) != .Greater);
	}

	/// Return true if the other range is a subset of this one.
	public bool Contains(ConstantFPRange cr)
	{
		if (cr.mMayBeQNaN && (!mMayBeQNaN))
			return false;

		if (cr.mMayBeSNaN && (!mMayBeSNaN))
			return false;

		return (StrictCompare(mLower, cr.mLower) != .Greater) && (StrictCompare(cr.mUpper, mUpper) != .Greater);
	}

	/// If this set contains a single element, return it, otherwise return null.
	/// If \p ExcludesNaN is true, return the non-NaN single element.
	public APFloat? GetSingleElement(bool excludesNaN = false)
	{
		if ((!excludesNaN) && (mMayBeSNaN || mMayBeQNaN))
			return null;
		return (mLower == mUpper) ? mLower : (APFloat?)null;
	}

	/// Return true if the sign bit of all values in this range is 1.
	/// Return false if the sign bit of all values in this range is 0.
	/// Otherwise, return std::nullopt.
	public bool? SignBit
	{
	get
	{
			if ((!mMayBeSNaN) && (!mMayBeQNaN) && (mLower.IsNegative == mUpper.IsNegative))
				return mLower.IsNegative;
			return null;
	}
	}

	/// Return the FPClassTest which will return true for the value.
	public FPClassTest Classify()
	{
		int mask = (int)FPClassTest.None;
		if (mMayBeSNaN)
			mask |= (int)FPClassTest.SNaN;
		if (mMayBeQNaN)
			mask |= (int)FPClassTest.QNaN;
		if (!IsNaNOnly)
		{
			FPClassTest lowerMask = FPClasses.Classify(mLower);
			FPClassTest upperMask = FPClasses.Classify(mUpper);
			// Set all bits from log2(LowerMask) to log2(UpperMask).
			mask |= ((int)upperMask << 1) - (int)lowerMask;
		}
		return (FPClassTest)mask;
	}

	/// Return the range that results from the intersection of this range with
	/// another range.
	public ConstantFPRange IntersectWith(ConstantFPRange cr)
	{
		var newLower = APFloat.MaxNum(mLower, cr.mLower);
		var newUpper = APFloat.MinNum(mUpper, cr.mUpper);
		CanonicalizeRange(ref newLower, ref newUpper);
		return ConstantFPRange(newLower, newUpper, mMayBeQNaN && cr.mMayBeQNaN, mMayBeSNaN && cr.mMayBeSNaN);
	}

	/// Return the smallest range that results from the union of this range
	/// with another range.  The resultant range is guaranteed to include the
	/// elements of both sets, but may contain more.
	public ConstantFPRange UnionWith(ConstantFPRange cr)
	{
		return ConstantFPRange(APFloat.MinNum(mLower, cr.mLower), APFloat.MaxNum(mUpper, cr.mUpper), mMayBeQNaN || cr.mMayBeQNaN,
			mMayBeSNaN || cr.mMayBeSNaN);
	}

	/// Calculate absolute value range.
	public ConstantFPRange Abs()
	{
		if (IsNaNOnly)
			return this;
		// Check if the range is all non-negative or all non-positive.
		if (mLower.IsNegative == mUpper.IsNegative)
		{
			if (mLower.IsNegative)
				return Negate();
			return this;
		}
		// The range contains both positive and negative values.
		var newLower = APFloat.Zero(Semantics);
		var newUpper = APFloat.MaxNum(-mLower, mUpper);
		return ConstantFPRange(newLower, newUpper, mMayBeQNaN, mMayBeSNaN);
	}

	/// Calculate range of negated values.
	public ConstantFPRange Negate()
	{
		return ConstantFPRange(-mUpper, -mLower, mMayBeQNaN, mMayBeSNaN);
	}

	/// Get the range without infinities. It is useful when we apply ninf flag to
	/// range of operands/results.
	public ConstantFPRange WithoutInf
	{
	get
	{
			if (IsNaNOnly)
				return this;
			var newLower = mLower;
			var newUpper = mUpper;
			bool unusedFlag = false;
			RemoveInf(ref newLower, ref newUpper, ref unusedFlag, ref unusedFlag);
			CanonicalizeRange(ref newLower, ref newUpper);
			return ConstantFPRange(newLower, newUpper, mMayBeQNaN, mMayBeSNaN);
	}
	}

	/// Return a new range representing the possible values resulting
	/// from an addition of a value in this range and a value in \p Other.
	public ConstantFPRange Add(ConstantFPRange other)
	{
		bool resMayBeQNaN = ((mMayBeQNaN || mMayBeSNaN) && (!other.IsEmptySet)) || ((other.mMayBeQNaN || other.mMayBeSNaN) && (!IsEmptySet));
		if (IsNaNOnly || other.IsNaNOnly)
			return ConstantFPRange.GetNaNOnly(Semantics, resMayBeQNaN, false);
		bool lhsHasNegInf = false;
		bool lhsHasPosInf = false;
		var lhsLower = mLower;
		var lhsUpper = mUpper;
		bool lhsFiniteIsNonEmpty = RemoveInf(ref lhsLower, ref lhsUpper, ref lhsHasPosInf, ref lhsHasNegInf);
		bool rhsHasNegInf = false;
		bool rhsHasPosInf = false;
		var rhsLower = other.mLower;
		var rhsUpper = other.mUpper;
		bool rhsFiniteIsNonEmpty = RemoveInf(ref rhsLower, ref rhsUpper, ref rhsHasPosInf, ref rhsHasNegInf);
		// -inf + +inf = QNaN
		resMayBeQNaN |= (lhsHasNegInf && rhsHasPosInf) || (lhsHasPosInf && rhsHasNegInf);
		// +inf + finite/+inf = +inf, -inf + finite/-inf = -inf
		bool hasNegInf = (lhsHasNegInf && (rhsFiniteIsNonEmpty || rhsHasNegInf)) || (rhsHasNegInf && (lhsFiniteIsNonEmpty || lhsHasNegInf));
		bool hasPosInf = (lhsHasPosInf && (rhsFiniteIsNonEmpty || rhsHasPosInf)) || (rhsHasPosInf && (lhsFiniteIsNonEmpty || lhsHasPosInf));
		if (lhsFiniteIsNonEmpty && rhsFiniteIsNonEmpty)
		{
			let newLower = hasNegInf ? APFloat.Infinity(lhsLower.mKind, true) : lhsLower + rhsLower;
			let newUpper = hasPosInf ? APFloat.Infinity(lhsUpper.mKind, false) : lhsUpper + rhsUpper;
			return ConstantFPRange(newLower, newUpper, resMayBeQNaN, false);
		}
		// If both HasNegInf and HasPosInf are false, the non-NaN part is empty.
		// We just return the canonical form [+inf, -inf] for the empty non-NaN set.
		return ConstantFPRange(APFloat.Infinity(mLower.mKind, hasNegInf), APFloat.Infinity(mUpper.mKind, !hasPosInf), resMayBeQNaN, false);
	}

	/// Return a new range representing the possible values resulting
	/// from a subtraction of a value in this range and a value in \p Other.
	public ConstantFPRange Sub(ConstantFPRange other)
	{
		// fsub X, Y = fadd X, (fneg Y)
		return Add(other.Negate());
	}

	// We treat that -0 is less than 0 here.
	static FloatCompare StrictCompare(APFloat lhs, APFloat rhs)
	{
		if (lhs.IsZero && rhs.IsZero)
		{
			if (lhs.IsNegative == rhs.IsNegative)
				return .Equal;
			return lhs.IsNegative ? FloatCompare.Less : FloatCompare.Greater;
		}
		return lhs.Compare(rhs);
	}

	static bool IsNonCanonicalEmptySet(APFloat lower, APFloat upper)
	{
		return (StrictCompare(lower, upper) == .Greater) && (!(lower.IsInfinity && upper.IsInfinity));
	}

	static void CanonicalizeRange(ref APFloat lower, ref APFloat upper)
	{
		if (IsNonCanonicalEmptySet(lower, upper))
		{
			lower = APFloat.Infinity(lower.mKind, false);
			upper = APFloat.Infinity(upper.mKind, true);
		}
	}

	/// Return true for ULT/UGT/OLT/OGT
	static bool FcmpPredExcludesEqual(CmpPredicate pred)
	{
		return ((int)pred & (int)CmpPredicate.OEQ) == 0;
	}

	/// Return [-inf, V) or [-inf, V]
	static ConstantFPRange MakeLessThan(APFloat v, CmpPredicate pred)
	{
		var v;
		let sem = v.mKind;
		if (FcmpPredExcludesEqual(pred))
		{
			if ((v.IsInfinity && v.IsNegative))
				return ConstantFPRange.GetEmpty(sem);
			v = v.Next(true);
		}
		return ConstantFPRange.GetNonNaN(APFloat.Infinity(sem, true), v);
	}

	/// Return (V, +inf] or [V, +inf]
	static ConstantFPRange MakeGreaterThan(APFloat v, CmpPredicate pred)
	{
		var v;
		let sem = v.mKind;
		if (FcmpPredExcludesEqual(pred))
		{
			if ((v.IsInfinity && !v.IsNegative))
				return ConstantFPRange.GetEmpty(sem);
			v = v.Next(false);
		}
		return ConstantFPRange.GetNonNaN(v, APFloat.Infinity(sem, false));
	}

	/// Make sure that +0/-0 are both included in the range.
	static ConstantFPRange ExtendZeroIfEqual(ConstantFPRange cr, CmpPredicate pred)
	{
		if (FcmpPredExcludesEqual(pred))
			return cr;

		var lower = cr.Lower;
		var upper = cr.Upper;
		if ((lower.IsZero && !lower.IsNegative))
			lower = APFloat.Zero(lower.mKind, true);
		if ((upper.IsZero && upper.IsNegative))
			upper = APFloat.Zero(upper.mKind, false);
		return ConstantFPRange(lower, upper, cr.ContainsQNaN(), cr.ContainsSNaN());
	}

	static ConstantFPRange SetNaNField(ConstantFPRange cr, CmpPredicate pred)
	{
		bool containsNaN = pred.IsUnordered;
		return ConstantFPRange(cr.Lower, cr.Upper, containsNaN, containsNaN);
	}

	/// Return true if the finite part is not empty after removing infinities.
	static bool RemoveInf(ref APFloat lower, ref APFloat upper, ref bool hasPosInf, ref bool hasNegInf)
	{
		let sem = lower.mKind;
		if ((lower.IsInfinity && lower.IsNegative))
		{
			lower = APFloat.Largest(sem, true);
			hasNegInf = true;
		}
		if ((upper.IsInfinity && !upper.IsNegative))
		{
			upper = APFloat.Largest(sem, false);
			hasPosInf = true;
		}
		return StrictCompare(lower, upper) != .Greater;
	}
}
