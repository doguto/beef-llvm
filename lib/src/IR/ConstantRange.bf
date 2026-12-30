// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/ConstantRange.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Analysis;

namespace BeefLLVM.IR;

/// This class represents a range of values.
struct ConstantRange
{
	APInt mLower;
	APInt mUpper;

	/// Create empty constant range with same bitwidth.
	public ConstantRange Empty => ConstantRange(BitWidth, false);

	/// Create full constant range with same bitwidth.
	public ConstantRange Full => ConstantRange(BitWidth, true);

	/// Create empty constant range with the given bit width.
	public static ConstantRange GetEmpty(int bitWidth)
	{
		return ConstantRange(bitWidth, false);
	}

	/// Create full constant range with the given bit width.
	public static ConstantRange GetFull(int bitWidth)
	{
		return ConstantRange(bitWidth, true);
	}

	/// Create non-empty constant range with the given bounds. If Lower and
	/// Upper are the same, a full range is returned.
	public static ConstantRange GetNonEmpty(APInt lower, APInt upper)
	{
		var lower;
		var upper;
		if (lower == upper)
			return ConstantRange.GetFull(lower.Width);
		return ConstantRange(lower, upper);
	}

	/// The smallest range, as signed numbers, that has all of the values.
	static ConstantRange SignedHull(params Span<APInt> values)
	{
		var min = values[0];
		var max = values[0];
		for (let value in values)
		{
			min = APInt.SMin(min, value);
			max = APInt.SMax(max, value);
		}
		return GetNonEmpty(min, max + APInt.One(max.Width));
	}

	/// Return the lower value for this range.
	public APInt Lower => mLower;

	/// Return the upper value for this range.
	public APInt Upper => mUpper;

	/// Get the bit width of this ConstantRange.
	public int BitWidth => mLower.Width;

	/// If this set contains a single element, return it, otherwise return null.
	public APInt? SingleElement
	{
		get
		{
			if (mUpper == (mLower + APInt(mLower.Width, 1)))
				return mLower;
			return null;
		}
	}

	/// If this set contains all but a single element, return it, otherwise return
	/// null.
	public APInt? SingleMissingElement
	{
		get
		{
			if (mLower == (mUpper + APInt(mUpper.Width, 1)))
				return mUpper;
			return null;
		}
	}

	/// Return true if this set contains exactly one member.
	public bool IsSingleElement => SingleElement != null;

	public enum PreferredRangeType
	{
		// If represented precisely, the result of some range operations may consist
		// of multiple disjoint ranges. As only a single range may be returned, any
		// range covering these disjoint ranges constitutes a valid result, but some
		// may be more useful than others depending on context. The preferred range
		// type specifies whether a range that is non-wrapping in the unsigned or
		// signed domain, or has the smallest size, is preferred. If a signedness is
		// preferred but all ranges are non-wrapping or all wrapping, then the
		// smallest set size is preferred. If there are multiple smallest sets, any
		// one of them may be returned.
		Smallest,
		Unsigned,
		Signed
	}

	public enum OverflowResult
	{
		// Represents whether an operation on the given constant range is known to
		// always or never overflow.
		// Always overflows in the direction of signed/unsigned min value.
		AlwaysOverflowsLow,
		// Always overflows in the direction of signed/unsigned max value.
		AlwaysOverflowsHigh,
		// May or may not overflow.
		MayOverflow,
		// Never overflows.
		NeverOverflows
	}

	/// Initialize a full or empty set for the specified bit width.
	public this(int bitWidth, bool full)
	{
		mLower = full ? APInt.AllOnes(bitWidth) : APInt.Zero(bitWidth);
		mUpper = mLower;
	}

	/// Initialize a range to hold the single specified value.
	public this(APInt v)
	{
		mLower = v;
		mUpper = mLower + APInt(mLower.Width, 1);
	}

	/// Initialize a range of values explicitly. This will assert out if
	/// Lower==Upper and Lower != Min or Max value for its type. It will also
	/// assert out if the two APInt's are not the same bit width.
	public this(APInt l, APInt u)
	{
		mLower = l;
		mUpper = u;
	}

	/// Initialize a range based on a known bits constraint. The IsSigned flag
	/// indicates whether the constant range should not wrap in the signed or
	/// unsigned domain.
	public static ConstantRange FromKnownBits(KnownBits known, bool isSigned)
	{
		if (known.HasConflict)
			return ConstantRange.GetEmpty(known.BitWidth);
		if (known.IsUnknown)
			return ConstantRange.GetFull(known.BitWidth);

		// For unsigned ranges, or signed ranges with known sign bit, create a simple
		// range between the smallest and largest possible value.
		if ((!isSigned) || known.IsNegative || known.IsNonNegative)
			return ConstantRange(known.MinValue, known.MaxValue + APInt(known.MaxValue.Width, 1));

		// If we don't know the sign bit, pick the lower bound as a negative number
		// and the upper bound as a non-negative one.
		var lower = known.MinValue;
		var upper = known.MaxValue;
		lower.SetSignBit();
		upper.ClearSignBit();
		return ConstantRange(lower, upper + APInt(upper.Width, 1));
	}

	/// Return known bits for values in this range.
	public KnownBits ToKnownBits()
	{
		// TODO: We could return conflicting known bits here, but consumers are
		// likely not prepared for that.
		if (IsEmptySet)
			return KnownBits(BitWidth);

		// We can only retain the top bits that are the same between min and max.
		let min = UnsignedMin;
		let max = UnsignedMax;
		var known = KnownBits.MakeConstant(min);
		if (let differentBit = APInt.GetMostSignificantDifferentBit(min, max))
		{
			known.mZero.ClearLowBits(differentBit + 1);
			known.mOne.ClearLowBits(differentBit + 1);
		}
		return known;
	}

	/// Split the ConstantRange into positive and negative components, ignoring
	/// zero values.
	public (ConstantRange, ConstantRange) SplitPosNeg()
	{
		int bw = BitWidth;
		let zero = APInt.Zero(bw);
		let one = APInt(bw, 1);
		let signedMin = APInt.SignedMin(bw);
		// There are no positive 1-bit values. The 1 would get interpreted as -1.
		let posFilter = (bw == 1) ? Empty : ConstantRange(one, signedMin);
		let negFilter = ConstantRange(signedMin, zero);
		return (IntersectWith(posFilter), IntersectWith(negFilter));
	}

	/// Produce the smallest range such that all values that may satisfy the given
	/// predicate with any value contained within Other is contained in the
	/// returned range.  Formally, this returns a superset of
	/// 'union over all y in Other . { x : icmp op x y is true }'.  If the exact
	/// answer is not representable as a ConstantRange, the return value will be a
	/// proper superset of the above.
	///
	/// Example: Pred = ult and Other = i8 [2, 5) returns Result = [0, 4)
	public static ConstantRange MakeAllowedICmpRegion(CmpPredicate pred, ConstantRange cr)
	{
		if (cr.IsEmptySet)
			return cr;

		int w = cr.BitWidth;
		switch (pred)
		{
		case .IEQ:
			return cr;
		case .INE:
			if (cr.IsSingleElement)
				return ConstantRange(cr.Upper, cr.Lower);
			return ConstantRange.GetFull(w);
		case .IULT:
			var uMax = cr.UnsignedMax;
			if (uMax.IsZero)
				return ConstantRange.GetEmpty(w);
			return ConstantRange(APInt.Zero(w), uMax);
		case .ISLT:
			var sMax = cr.SignedMax;
			if (sMax.IsSignedMin)
				return ConstantRange.GetEmpty(w);
			return ConstantRange(APInt.SignedMin(w), sMax);
		case .IULE:
			return ConstantRange.GetNonEmpty(APInt.Zero(w), cr.UnsignedMax + APInt(cr.UnsignedMax.Width, 1));
		case .ISLE:
			return ConstantRange.GetNonEmpty(APInt.SignedMin(w), cr.SignedMax + APInt(cr.SignedMax.Width, 1));
		case .IUGT:
			var uMin = cr.UnsignedMin;
			if (uMin.IsAllOnes)
				return ConstantRange.GetEmpty(w);
			return ConstantRange(uMin + APInt(uMin.Width, 1), APInt.Zero(w));
		case .ISGT:
			var sMin = cr.SignedMin;
			if (sMin.IsSignedMax)
				return ConstantRange.GetEmpty(w);
			return ConstantRange(sMin + APInt(sMin.Width, 1), APInt.SignedMin(w));
		case .IUGE:
			return ConstantRange.GetNonEmpty(cr.UnsignedMin, APInt.Zero(w));
		case .ISGE:
			return ConstantRange.GetNonEmpty(cr.SignedMin, APInt.SignedMin(w));
		default:
			Runtime.FatalError("Invalid ICmp predicate to makeAllowedICmpRegion()");
		}
	}

	/// Produce the largest range such that all values in the returned range
	/// satisfy the given predicate with all values contained within Other.
	/// Formally, this returns a subset of
	/// 'intersection over all y in Other . { x : icmp op x y is true }'.  If the
	/// exact answer is not representable as a ConstantRange, the return value
	/// will be a proper subset of the above.
	///
	/// Example: Pred = ult and Other = i8 [2, 5) returns [0, 2)
	public static ConstantRange MakeSatisfyingICmpRegion(CmpPredicate pred, ConstantRange cr)
	{
		// Follows from De-Morgan's laws:
		//
		// ~(~A union ~B) == A intersect B.
		//
		return ConstantRange.MakeAllowedICmpRegion(pred.Inverse, cr).Inverse();
	}

	/// Produce the exact range such that all values in the returned range satisfy
	/// the given predicate with any value contained within Other. Formally, this
	/// returns the exact answer when the superset of 'union over all y in Other
	/// is exactly same as the subset of intersection over all y in Other.
	/// { x : icmp op x y is true}'.
	///
	/// Example: Pred = ult and Other = i8 3 returns [0, 3)
	public static ConstantRange MakeExactICmpRegion(CmpPredicate pred, APInt c)
	{
		// Computes the exact range that is equal to both the constant ranges returned
		// by makeAllowedICmpRegion and makeSatisfyingICmpRegion. This is always true
		// when RHS is a singleton such as an APInt. However for non-singleton RHS,
		// for example ult [2,5) makeAllowedICmpRegion returns [0,4) but
		// makeSatisfyICmpRegion returns [0,2).
		//
		return ConstantRange.MakeAllowedICmpRegion(pred, ConstantRange(c));
	}

	/// Return true iff CR1 ult CR2 is equivalent to CR1 slt CR2.
	/// Does not depend on strictness/direction of the predicate.
	public static bool AreInsensitiveToSignednessOfICmpPredicate(ConstantRange cr1, ConstantRange cr2)
	{
		if (cr1.IsEmptySet || cr2.IsEmptySet)
			return true;

		return (cr1.IsAllNonNegative && cr2.IsAllNonNegative) || (cr1.IsAllNegative && cr2.IsAllNegative);
	}

	/// Return true iff CR1 ult CR2 is equivalent to CR1 sge CR2.
	/// Does not depend on strictness/direction of the predicate.
	public static bool AreInsensitiveToSignednessOfInvertedICmpPredicate(ConstantRange cr1, ConstantRange cr2)
	{
		if (cr1.IsEmptySet || cr2.IsEmptySet)
			return true;

		return (cr1.IsAllNonNegative && cr2.IsAllNegative) || (cr1.IsAllNegative && cr2.IsAllNonNegative);
	}

	/// If the comparison between constant ranges this and Other
	/// is insensitive to the signedness of the comparison predicate,
	/// return a predicate equivalent to \p Pred, with flipped signedness
	/// (i.e. unsigned instead of signed or vice versa), and maybe inverted,
	/// otherwise returns CmpInst::Predicate::BAD_ICMP_PREDICATE.
	public static CmpPredicate GetEquivalentPredWithFlippedSignedness(CmpPredicate pred, ConstantRange cr1, ConstantRange cr2)
	{
		CmpPredicate flippedSignednessPred = pred.FlippedSignedness;

		if (ConstantRange.AreInsensitiveToSignednessOfICmpPredicate(cr1, cr2))
			return flippedSignednessPred;

		if (ConstantRange.AreInsensitiveToSignednessOfInvertedICmpPredicate(cr1, cr2))
			return flippedSignednessPred.Inverse;

		return .FFalse;
	}

	/// Set up \p Pred, \p RHS and \p Offset such that (V + Offset) Pred RHS
	/// is true iff V is in the range. Prefers using Offset == 0 if possible.
	public void GetEquivalentICmp(ref CmpPredicate pred, ref APInt rhs, ref APInt offset)
	{
		offset = APInt(BitWidth, 0);
		if (IsFullSet || IsEmptySet)
		{
			pred = IsEmptySet ? CmpPredicate.IULT : CmpPredicate.IUGE;
			rhs = APInt(BitWidth, 0);
		}
		else if (let onlyElt = SingleElement)
		{
			pred = .IEQ;
			rhs = onlyElt;
		}
		else if (let onlyMissingElt = SingleMissingElement)
		{
			pred = .INE;
			rhs = onlyMissingElt;
		}
		else if (Lower.IsSignedMin || Lower.IsZero)
		{
			pred = Lower.IsSignedMin ? CmpPredicate.ISLT : CmpPredicate.IULT;
			rhs = Upper;
		}
		else if (Upper.IsSignedMin || Upper.IsZero)
		{
			pred = Upper.IsSignedMin ? CmpPredicate.ISGE : CmpPredicate.IUGE;
			rhs = Lower;
		}
		else
		{
			pred = .IULT;
			rhs = Upper - Lower;
			offset = -Lower;
		}
	}

	/// Set up \p Pred and \p RHS such that
	/// ConstantRange::makeExactICmpRegion(Pred, RHS) == *this.  Return true if
	/// successful.
	public bool GetEquivalentICmp(ref CmpPredicate pred, ref APInt rhs)
	{
		APInt offset = default;
		GetEquivalentICmp(ref pred, ref rhs, ref offset);
		return offset.IsZero;
	}

	/// Does the predicate \p Pred hold between ranges this and \p Other?
	/// NOTE: false does not mean that inverse predicate holds!
	public bool Icmp(CmpPredicate pred, ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return true;

		switch (pred)
		{
		case .IEQ:
			if (let l = SingleElement)
			{
				if (let r = other.SingleElement)
					return l == r;
			}
			return false;
		case .INE:
			return Inverse().Contains(other);
		case .IULT:
			return UnsignedMax.ULt(other.UnsignedMin);
		case .IULE:
			return UnsignedMax.ULe(other.UnsignedMin);
		case .IUGT:
			return UnsignedMin.UGt(other.UnsignedMax);
		case .IUGE:
			return UnsignedMin.UGe(other.UnsignedMax);
		case .ISLT:
			return SignedMax.SLt(other.SignedMin);
		case .ISLE:
			return SignedMax.SLe(other.SignedMin);
		case .ISGT:
			return SignedMin.SGt(other.SignedMax);
		case .ISGE:
			return SignedMin.SGe(other.SignedMax);
		default:
			Runtime.FatalError("Invalid ICmp predicate");
		}
	}

	/// Produce the largest range containing all X such that "X BinOp Y" is
	/// guaranteed not to wrap (overflow) for *all* Y in Other. However, there may
	/// be *some* Y in Other for which additional X not contained in the result
	/// also do not overflow.
	///
	/// NoWrapKind must be one of OBO::NoUnsignedWrap or OBO::NoSignedWrap.
	///
	/// Examples:
	///  typedef OverflowingBinaryOperator OBO;
	///  #define MGNR makeGuaranteedNoWrapRegion
	///  MGNR(Add, [i8 1, 2), OBO::NoSignedWrap) == [-128, 127)
	///  MGNR(Add, [i8 1, 2), OBO::NoUnsignedWrap) == [0, -1)
	///  MGNR(Add, [i8 0, 1), OBO::NoUnsignedWrap) == Full Set
	///  MGNR(Add, [i8 -1, 6), OBO::NoSignedWrap) == [INT_MIN+1, INT_MAX-4)
	///  MGNR(Sub, [i8 1, 2), OBO::NoSignedWrap) == [-127, 128)
	///  MGNR(Sub, [i8 1, 2), OBO::NoUnsignedWrap) == [1, 0)
	public static ConstantRange MakeGuaranteedNoWrapRegion(Opcode binOp, ConstantRange other, InstFlags noWrapKind)
	{
		bool unsigned = noWrapKind == .NUW;
		int bitWidth = other.BitWidth;

		switch (binOp)
		{
		case .Add:
			if (unsigned)
				return ConstantRange.GetNonEmpty(APInt.Zero(bitWidth), -other.UnsignedMax);

			let signedMinVal = APInt.SignedMin(bitWidth);
			let sMin = other.SignedMin;
			let sMax = other.SignedMax;
			return ConstantRange.GetNonEmpty(sMin.IsNegative ? signedMinVal - sMin : signedMinVal, sMax.IsStrictlyPositive ? signedMinVal - sMax :
				signedMinVal);
		case .Sub:
			if (unsigned)
				return ConstantRange.GetNonEmpty(other.UnsignedMax, APInt.Zero(bitWidth));

			let signedMinVal = APInt.SignedMin(bitWidth);
			let sMin = other.SignedMin;
			let sMax = other.SignedMax;
			return ConstantRange.GetNonEmpty(sMax.IsStrictlyPositive ? signedMinVal + sMax : signedMinVal, sMin.IsNegative ? signedMinVal + sMin :
				signedMinVal);
		case .Mul:
			if (unsigned)
				return MakeExactMulNUWRegion(other.UnsignedMax);

			// Avoid one makeExactMulNSWRegion() call for the common case of constants.
			if (let c = other.SingleElement)
				return MakeExactMulNSWRegion(c);

			return MakeExactMulNSWRegion(other.SignedMin).IntersectWith(MakeExactMulNSWRegion(other.SignedMax));
		case .Shl:
			// For given range of shift amounts, if we ignore all illegal shift amounts
			// (that always produce poison), what shift amount range is left?
			let shAmt = other.IntersectWith(ConstantRange(APInt(bitWidth, 0), APInt(bitWidth, (uint64)((bitWidth - 1) + 1))));
			if (shAmt.IsEmptySet)
			{
				// If the entire range of shift amounts is already poison-producing,
				// then we can freely add more poison-producing flags ontop of that.
				return ConstantRange.GetFull(bitWidth);
			}
			// There are some legal shift amounts, we can compute conservatively-correct
			// range of no-wrap inputs. Note that by now we have clamped the ShAmtUMax
			// to be at most bitwidth-1, which results in most conservative range.
			let shAmtUMax = shAmt.UnsignedMax;
			if (unsigned)
				return ConstantRange.GetNonEmpty(APInt.Zero(bitWidth),
					APInt.AllOnes(bitWidth).LShr(shAmtUMax) + APInt(APInt.AllOnes(bitWidth).LShr(shAmtUMax).Width, 1));
			return ConstantRange.GetNonEmpty(APInt.SignedMin(bitWidth).AShr(shAmtUMax),
				APInt.SignedMax(bitWidth).AShr(shAmtUMax) + APInt(APInt.SignedMax(bitWidth).AShr(shAmtUMax).Width, 1));
		default:
			Runtime.FatalError("Unsupported binary op");
		}
	}

	/// Produce the range that contains X if and only if "X BinOp Other" does
	/// not wrap.
	public static ConstantRange MakeExactNoWrapRegion(Opcode binOp, APInt other, InstFlags noWrapKind)
	{
		// makeGuaranteedNoWrapRegion() is exact for single-element ranges, as
		// "for all" and "for any" coincide in this case.
		return ConstantRange.MakeGuaranteedNoWrapRegion(binOp, ConstantRange(other), noWrapKind);
	}

	/// Initialize a range containing all values X that satisfy `(X & Mask)
	/// != C`. Note that the range returned may contain values where `(X & Mask)
	/// == C` holds, making it less precise, but still conservative.
	public static ConstantRange MakeMaskNotEqualRange(APInt mask, APInt c)
	{
		int bitWidth = mask.Width;

		if ((mask & c) != c)
			return ConstantRange.GetFull(bitWidth);

		if (mask.IsZero)
			return ConstantRange.GetEmpty(bitWidth);

		// If (Val & Mask) != C, constrained to the non-equality being
		// satisfiable, then the value must be larger than the lowest set bit of
		// Mask, offset by constant C.
		return ConstantRange.GetNonEmpty(APInt.OneBit(bitWidth, mask.CountTrailingZeros()) + c, c);
	}

	/// Return true if this set contains all of the elements possible
	/// for this data-type.
	public bool IsFullSet => (mLower == mUpper) && mLower.IsAllOnes;

	/// Return true if this set contains no members.
	public bool IsEmptySet => (mLower == mUpper) && mLower.IsZero;

	/// Return true if this set wraps around the unsigned domain. Special cases:
	///  * Empty set: Not wrapped.
	///  * Full set: Not wrapped.
	///  * [X, 0) == [X, Max]: Not wrapped.
	public bool IsWrappedSet => mLower.UGt(mUpper) && (!mUpper.IsZero);

	/// Return true if the exclusive upper bound wraps around the unsigned
	/// domain. Special cases:
	///  * Empty set: Not wrapped.
	///  * Full set: Not wrapped.
	///  * [X, 0): Wrapped.
	public bool IsUpperWrapped => mLower.UGt(mUpper);

	/// Return true if this set wraps around the signed domain. Special cases:
	///  * Empty set: Not wrapped.
	///  * Full set: Not wrapped.
	///  * [X, SignedMin) == [X, SignedMax]: Not wrapped.
	public bool IsSignWrappedSet => mLower.SGt(mUpper) && (!mUpper.IsSignedMin);

	/// Return true if the (exclusive) upper bound wraps around the signed
	/// domain. Special cases:
	///  * Empty set: Not wrapped.
	///  * Full set: Not wrapped.
	///  * [X, SignedMin): Wrapped.
	public bool IsUpperSignWrapped => mLower.SGt(mUpper);

	/// Compare set size of this range with the range CR.
	public bool IsSizeStrictlySmallerThan(ConstantRange other)
	{
		if (IsFullSet)
			return false;
		if (other.IsFullSet)
			return true;
		return (mUpper - mLower).ULt(other.mUpper - other.mLower);
	}

	/// Compare set size of this range with Value.
	public bool IsSizeLargerThan(uint64 maxSize)
	{
		// If this a full set, we need special handling to avoid needing an extra bit
		// to represent the size.
		if (IsFullSet)
			return (maxSize == 0) || APInt.AllOnes(BitWidth).UGt(maxSize - 1);

		return (mUpper - mLower).UGt(maxSize);
	}

	/// Return true if all values in this range are negative.
	public bool IsAllNegative
	{
	get
	{
			// Empty set is all negative, full set is not.
			if (IsEmptySet)
				return true;
			if (IsFullSet)
				return false;

			return (!IsUpperSignWrapped) && (!mUpper.IsStrictlyPositive);
	}
	}

	/// Return true if all values in this range are non-negative.
	public bool IsAllNonNegative
	{
	get
	{
			// Empty and full set are automatically treated correctly.
			return (!IsSignWrappedSet) && (!mLower.IsNegative);
	}
	}

	/// Return true if all values in this range are positive.
	public bool IsAllPositive
	{
	get
	{
			// Empty set is all positive, full set is not.
			if (IsEmptySet)
				return true;
			if (IsFullSet)
				return false;

			return (!IsSignWrappedSet) && mLower.IsStrictlyPositive;
	}
	}

	/// Return the largest unsigned value contained in the ConstantRange.
	public APInt UnsignedMax
	{
	get
	{
			if (IsFullSet || IsUpperWrapped)
				return APInt.AllOnes(BitWidth);
			return Upper - APInt(Upper.Width, 1);
	}
	}

	/// Return the smallest unsigned value contained in the ConstantRange.
	public APInt UnsignedMin
	{
	get
	{
			if (IsFullSet || IsWrappedSet)
				return APInt.Zero(BitWidth);
			return Lower;
	}
	}

	/// Return the largest signed value contained in the ConstantRange.
	public APInt SignedMax
	{
	get
	{
			if (IsFullSet || IsUpperSignWrapped)
				return APInt.SignedMax(BitWidth);
			return Upper - APInt(Upper.Width, 1);
	}
	}

	/// Return the smallest signed value contained in the ConstantRange.
	public APInt SignedMin
	{
	get
	{
			if (IsFullSet || IsSignWrappedSet)
				return APInt.SignedMin(BitWidth);
			return Lower;
	}
	}

	/// Return true if the specified value is in the set.
	public bool Contains(APInt v)
	{
		if (mLower == mUpper)
			return IsFullSet;

		if (!IsUpperWrapped)
			return mLower.ULe(v) && v.ULt(mUpper);
		return mLower.ULe(v) || v.ULt(mUpper);
	}

	/// Return true if the other range is a subset of this one.
	public bool Contains(ConstantRange other)
	{
		if (IsFullSet || other.IsEmptySet)
			return true;
		if (IsEmptySet || other.IsFullSet)
			return false;

		if (!IsUpperWrapped)
		{
			if (other.IsUpperWrapped)
				return false;

			return mLower.ULe(other.Lower) && other.Upper.ULe(mUpper);
		}

		if (!other.IsUpperWrapped)
			return other.Upper.ULe(mUpper) || mLower.ULe(other.Lower);

		return other.Upper.ULe(mUpper) && mLower.ULe(other.Lower);
	}

	/// Compute the maximal number of active bits needed to represent every value
	/// in this range.
	public int ActiveBits
	{
	get
	{
			if (IsEmptySet)
				return 0;

			return UnsignedMax.ActiveBits;
	}
	}

	/// Compute the maximal number of bits needed to represent every value
	/// in this signed range.
	public int MinSignedBits
	{
	get
	{
			if (IsEmptySet)
				return 0;

			return Math.Max(SignedMin.SignificantBits, SignedMax.SignificantBits);
	}
	}

	/// Subtract the specified constant from the endpoints of this constant range.
	public ConstantRange Subtract(APInt val)
	{
		// If the set is empty or full, don't modify the endpoints.
		if (mLower == mUpper)
			return this;
		return ConstantRange(mLower - val, mUpper - val);
	}

	/// Subtract the specified range from this range (aka relative complement of
	/// the sets).
	public ConstantRange Difference(ConstantRange cr)
	{
		return IntersectWith(cr.Inverse());
	}

	/// Return the range that results from the intersection of this range with
	/// another range. If the intersection is disjoint, such that two results
	/// are possible, the preferred range is determined by the PreferredRangeType.
	public ConstantRange IntersectWith(ConstantRange cr, PreferredRangeType type = .Smallest)
	{
		// Handle common cases.
		if (IsEmptySet || cr.IsFullSet)
			return this;
		if (cr.IsEmptySet || IsFullSet)
			return cr;

		if ((!IsUpperWrapped) && cr.IsUpperWrapped)
			return cr.IntersectWith(this, type);

		if ((!IsUpperWrapped) && (!cr.IsUpperWrapped))
		{
			if (mLower.ULt(cr.mLower))
			{
				// L---U       : this
				//       L---U : CR
				if (mUpper.ULe(cr.mLower))
					return Empty;

				// L---U       : this
				//   L---U     : CR
				if (mUpper.ULt(cr.mUpper))
					return ConstantRange(cr.mLower, mUpper);

				// L-------U   : this
				//   L---U     : CR
				return cr;
			}
			//   L---U     : this
			// L-------U   : CR
			if (mUpper.ULt(cr.mUpper))
				return this;

			//   L-----U   : this
			// L-----U     : CR
			if (mLower.ULt(cr.mUpper))
				return ConstantRange(mLower, cr.mUpper);

			//       L---U : this
			// L---U       : CR
			return Empty;
		}

		if (IsUpperWrapped && (!cr.IsUpperWrapped))
		{
			if (cr.mLower.ULt(mUpper))
			{
				// ------U   L--- : this
				//  L--U          : CR
				if (cr.mUpper.ULt(mUpper))
					return cr;

				// ------U   L--- : this
				//  L------U      : CR
				if (cr.mUpper.ULe(mLower))
					return ConstantRange(cr.mLower, mUpper);

				// ------U   L--- : this
				//  L----------U  : CR
				return GetPreferredRange(this, cr, type);
			}
			if (cr.mLower.ULt(mLower))
			{
				// --U      L---- : this
				//     L--U       : CR
				if (cr.mUpper.ULe(mLower))
					return Empty;

				// --U      L---- : this
				//     L------U   : CR
				return ConstantRange(mLower, cr.mUpper);
			}

			// --U  L------ : this
			//        L--U  : CR
			return cr;
		}

		if (cr.mUpper.ULt(mUpper))
		{
			// ------U L-- : this
			// --U L------ : CR
			if (cr.mLower.ULt(mUpper))
				return GetPreferredRange(this, cr, type);

			// ----U   L-- : this
			// --U   L---- : CR
			if (cr.mLower.ULt(mLower))
				return ConstantRange(mLower, cr.mUpper);

			// ----U L---- : this
			// --U     L-- : CR
			return cr;
		}
		if (cr.mUpper.ULe(mLower))
		{
			// --U     L-- : this
			// ----U L---- : CR
			if (cr.mLower.ULt(mLower))
				return this;

			// --U   L---- : this
			// ----U   L-- : CR
			return ConstantRange(cr.mLower, mUpper);
		}

		// --U L------ : this
		// ------U L-- : CR
		return GetPreferredRange(this, cr, type);
	}

	/// Return the range that results from the union of this range
	/// with another range.  The resultant range is guaranteed to include the
	/// elements of both sets, but may contain more.  For example, [3, 9) union
	/// [12,15) is [3, 15), which includes 9, 10, and 11, which were not included
	/// in either set before.
	public ConstantRange UnionWith(ConstantRange cr, PreferredRangeType type = .Smallest)
	{
		if (IsFullSet || cr.IsEmptySet)
			return this;
		if (cr.IsFullSet || IsEmptySet)
			return cr;

		if ((!IsUpperWrapped) && cr.IsUpperWrapped)
			return cr.UnionWith(this, type);

		if ((!IsUpperWrapped) && (!cr.IsUpperWrapped))
		{
			//        L---U  and  L---U        : this
			//  L---U                   L---U  : CR
			// result in one of
			//  L---------U
			// -----U L-----
			if (cr.mUpper.ULt(mLower) || mUpper.ULt(cr.mLower))
				return GetPreferredRange(ConstantRange(mLower, cr.mUpper), ConstantRange(cr.mLower, mUpper), type);

			var l = cr.mLower.ULt(mLower) ? cr.mLower : mLower;
			var u = (cr.mUpper - APInt(cr.mUpper.Width, 1)).UGt(mUpper - APInt(mUpper.Width, 1)) ? cr.mUpper : mUpper;

			if (l.IsZero && u.IsZero)
				return Full;

			return ConstantRange(l, u);
		}

		if (!cr.IsUpperWrapped)
		{
			// ------U   L-----  and  ------U   L----- : this
			//   L--U                            L--U  : CR
			if (cr.mUpper.ULe(mUpper) || cr.mLower.UGe(mLower))
				return this;

			// ------U   L----- : this
			//    L---------U   : CR
			if (cr.mLower.ULe(mUpper) && mLower.ULe(cr.mUpper))
				return Full;

			// ----U       L---- : this
			//       L---U       : CR
			// results in one of
			// ----------U L----
			// ----U L----------
			if (mUpper.ULt(cr.mLower) && cr.mUpper.ULt(mLower))
				return GetPreferredRange(ConstantRange(mLower, cr.mUpper), ConstantRange(cr.mLower, mUpper), type);

			// ----U     L----- : this
			//        L----U    : CR
			if (mUpper.ULt(cr.mLower) && mLower.ULe(cr.mUpper))
				return ConstantRange(cr.mLower, mUpper);

			// ------U    L---- : this
			//    L-----U       : CR
			return ConstantRange(mLower, cr.mUpper);
		}

		// ------U    L----  and  ------U    L---- : this
		// -U  L-----------  and  ------------U  L : CR
		if (cr.mLower.ULe(mUpper) || mLower.ULe(cr.mUpper))
			return Full;

		var l = cr.mLower.ULt(mLower) ? cr.mLower : mLower;
		var u = cr.mUpper.UGt(mUpper) ? cr.mUpper : mUpper;

		return ConstantRange(l, u);
	}

	/// Intersect the two ranges and return the result if it can be represented
	/// exactly, otherwise return std::nullopt.
	public ConstantRange? ExactIntersectWith(ConstantRange cr)
	{
		// TODO: This can be implemented more efficiently.
		let result = IntersectWith(cr);
		if (result == Inverse().UnionWith(cr.Inverse()).Inverse())
			return result;
		return null;
	}

	/// Union the two ranges and return the result if it can be represented
	/// exactly, otherwise return std::nullopt.
	public ConstantRange? ExactUnionWith(ConstantRange cr)
	{
		// TODO: This can be implemented more efficiently.
		let result = UnionWith(cr);
		if (result == Inverse().IntersectWith(cr.Inverse()).Inverse())
			return result;
		return null;
	}

	/// Return a new range representing the possible values resulting
	/// from an application of the specified cast operator to this range. \p
	/// BitWidth is the target bitwidth of the cast.  For casts which don't
	/// change bitwidth, it must be the same as the source bitwidth.  For casts
	/// which do change bitwidth, the bitwidth must be consistent with the
	/// requested cast and source bitwidth.
	public ConstantRange CastOp(Opcode castOp, int resultBitWidth)
	{
		switch (castOp)
		{
		case .Trunc:
			return Truncate(resultBitWidth);
		case .SExt:
			return SignExtend(resultBitWidth);
		case .ZExt:
			return ZeroExtend(resultBitWidth);
		case .BitCast:
			return this;
		case .FPToUI, .FPToSI:
			if (BitWidth == resultBitWidth)
				return this;
			else
				return ConstantRange.GetFull(resultBitWidth);
		case .UIToFP:
			// TODO: use input range if available
			int bw = BitWidth;
			var min = APInt.Zero(bw);
			var max = APInt.AllOnes(bw);
			if (resultBitWidth > bw)
			{
				min = min.ZExt(resultBitWidth);
				max = max.ZExt(resultBitWidth);
			}
			return ConstantRange.GetNonEmpty(min, max + APInt(max.Width, 1));
		case .SIToFP:
			// TODO: use input range if available
			int bw = BitWidth;
			var sMin = APInt.SignedMin(bw);
			var sMax = APInt.SignedMax(bw);
			if (resultBitWidth > bw)
			{
				sMin = sMin.SExt(resultBitWidth);
				sMax = sMax.SExt(resultBitWidth);
			}
			return ConstantRange.GetNonEmpty(sMin, sMax + APInt(sMax.Width, 1));
		case .FPTrunc, .FPExt, .IntToPtr, .PtrToAddr, .PtrToInt, .AddrSpaceCast:
			// Conservatively return getFull set.
			return ConstantRange.GetFull(resultBitWidth);
		default:
			Runtime.FatalError("unsupported cast type");
		}
	}

	/// Return a new range in the specified integer type, which must
	/// be strictly larger than the current type.  The returned range will
	/// correspond to the possible range of values if the source range had been
	/// zero extended to BitWidth.
	public ConstantRange ZeroExtend(int dstTySize)
	{
		if (IsEmptySet)
			return ConstantRange.GetEmpty(dstTySize);

		int srcTySize = BitWidth;
		if (dstTySize == srcTySize)
			return this;
		if (IsFullSet || IsUpperWrapped)
		{
			// Change into [0, 1 << src bit width)
			var lowerExt = APInt(dstTySize, 0);
			if (mUpper.IsZero)
			{
				// special case: [X, 0) -- not really wrapping around
				lowerExt = mLower.ZExt(dstTySize);
			}
			return ConstantRange(lowerExt, APInt.OneBit(dstTySize, srcTySize));
		}

		return ConstantRange(mLower.ZExt(dstTySize), mUpper.ZExt(dstTySize));
	}

	/// Return a new range in the specified integer type, which must
	/// be strictly larger than the current type.  The returned range will
	/// correspond to the possible range of values if the source range had been
	/// sign extended to BitWidth.
	public ConstantRange SignExtend(int dstTySize)
	{
		if (IsEmptySet)
			return ConstantRange.GetEmpty(dstTySize);

		int srcTySize = BitWidth;
		if (dstTySize == srcTySize)
			return this;

		// special case: [X, INT_MIN) -- not really wrapping around
		if (mUpper.IsSignedMin)
			return ConstantRange(mLower.SExt(dstTySize), mUpper.ZExt(dstTySize));

		if (IsFullSet || IsSignWrappedSet)
			return ConstantRange(APInt.HighBitsSet(dstTySize, (dstTySize - srcTySize) + 1),
				APInt.LowBitsSet(dstTySize, srcTySize - 1) + APInt(APInt.LowBitsSet(dstTySize, srcTySize - 1).Width, 1));

		return ConstantRange(mLower.SExt(dstTySize), mUpper.SExt(dstTySize));
	}

	/// Return a new range in the specified integer type, which must be
	/// strictly smaller than the current type.  The returned range will
	/// correspond to the possible range of values if the source range had been
	/// truncated to the specified type with wrap type \p NoWrapKind.
	/// Note that the result of trunc nuw is exact.
	public ConstantRange Truncate(int dstTySize, InstFlags noWrapKind = 0)
	{
		if (dstTySize == BitWidth)
			return this;
		if (IsEmptySet)
			return ConstantRange.GetEmpty(dstTySize);
		if (IsFullSet)
			return ConstantRange.GetFull(dstTySize);

		var lowerDiv = mLower;
		var upperDiv = mUpper;
		var union = ConstantRange(dstTySize, false);

		// Analyze wrapped sets in their two parts: [0, Upper) \/ [Lower, MaxValue]
		// We use the non-wrapped set code to analyze the [Lower, MaxValue) part, and
		// then we do the union with [MaxValue, Upper)
		if (IsUpperWrapped)
		{
			// If Upper is greater than MaxValue(DstTy), it covers the whole truncated
			// range.
			if (mUpper.ActiveBits > dstTySize)
				return ConstantRange.GetFull(dstTySize);

			// For nuw the two parts are: [0, Upper) \/ [Lower, MaxValue(DstTy)]
			if ((noWrapKind & InstFlags.NUW) != 0)
			{
				union = ConstantRange(APInt.Zero(dstTySize), mUpper.Trunc(dstTySize));
				upperDiv = APInt.OneBit(BitWidth, dstTySize);
			}
			else
			{
				// If Upper is equal to MaxValue(DstTy), it covers the whole truncated
				// range.
				if (mUpper.CountTrailingOnes() == dstTySize)
					return ConstantRange.GetFull(dstTySize);
				union = ConstantRange(APInt.AllOnes(dstTySize), mUpper.Trunc(dstTySize));
				upperDiv.SetAllBits();
				// Union covers the MaxValue case, so return if the remaining range is
				// just MaxValue(DstTy).
				if (lowerDiv == upperDiv)
					return union;
			}
		}

		// Chop off the most significant bits that are past the destination bitwidth.
		if (lowerDiv.ActiveBits > dstTySize)
		{
			// For trunc nuw if LowerDiv is greater than MaxValue(DstTy), the range is
			// outside the whole truncated range.
			if ((noWrapKind & InstFlags.NUW) != 0)
				return union;
			// Mask to just the signficant bits and subtract from LowerDiv/UpperDiv.
			let adjust = lowerDiv & APInt.BitsSet(BitWidth, dstTySize, BitWidth);
			lowerDiv -= adjust;
			upperDiv -= adjust;
		}

		int upperDivWidth = upperDiv.ActiveBits;
		if (upperDivWidth <= dstTySize)
			return ConstantRange(lowerDiv.Trunc(dstTySize), upperDiv.Trunc(dstTySize)).UnionWith(union);

		if ((!lowerDiv.IsZero) && ((noWrapKind & InstFlags.NUW) != 0))
			return ConstantRange(lowerDiv.Trunc(dstTySize), APInt.Zero(dstTySize)).UnionWith(union);

		// The truncated value wraps around. Check if we can do better than fullset.
		if (upperDivWidth == (dstTySize + 1))
		{
			// Clear the MSB so that UpperDiv wraps around.
			upperDiv.ClearBit(dstTySize);
			if (upperDiv.ULt(lowerDiv))
				return ConstantRange(lowerDiv.Trunc(dstTySize), upperDiv.Trunc(dstTySize)).UnionWith(union);
		}

		return ConstantRange.GetFull(dstTySize);
	}

	/// Make this range have the bit width given by \p BitWidth. The
	/// value is zero extended, truncated, or left alone to make it that width.
	public ConstantRange ZExtOrTrunc(int dstTySize)
	{
		int srcTySize = BitWidth;
		if (srcTySize > dstTySize)
			return Truncate(dstTySize);
		if (srcTySize < dstTySize)
			return ZeroExtend(dstTySize);
		return this;
	}

	/// Make this range have the bit width given by \p BitWidth. The
	/// value is sign extended, truncated, or left alone to make it that width.
	public ConstantRange SExtOrTrunc(int dstTySize)
	{
		int srcTySize = BitWidth;
		if (srcTySize > dstTySize)
			return Truncate(dstTySize);
		if (srcTySize < dstTySize)
			return SignExtend(dstTySize);
		return this;
	}

	/// Return a new range representing the possible values resulting
	/// from an application of the specified binary operator to an left hand side
	/// of this range and a right hand side of \p Other.
	public ConstantRange BinaryOp(Opcode binOp, ConstantRange other)
	{
		switch (binOp)
		{
		case .Add:
			return Add(other);
		case .Sub:
			return Sub(other);
		case .Mul:
			return Multiply(other);
		case .UDiv:
			return this.UDiv(other);
		case .SDiv:
			return this.SDiv(other);
		case .URem:
			return this.URem(other);
		case .SRem:
			return this.SRem(other);
		case .Shl:
			return this.Shl(other);
		case .LShr:
			return this.LShr(other);
		case .AShr:
			return this.AShr(other);
		case .And:
			return BinaryAnd(other);
		case .Or:
			return BinaryOr(other);
		case .Xor:
			return BinaryXor(other);
		// Note: floating point operations applied to abstract ranges are just
		// ideal integer operations with a lossy representation
		case .FAdd:
			return Add(other);
		case .FSub:
			return Sub(other);
		case .FMul:
			return Multiply(other);
		default:
			// Conservatively return getFull set.
			return Full;
		}
	}

	/// Return a new range representing the possible values resulting
	/// from an application of the specified overflowing binary operator to a
	/// left hand side of this range and a right hand side of \p Other given
	/// the provided knowledge about lack of wrapping \p NoWrapKind.
	public ConstantRange OverflowingBinaryOp(Opcode binOp, ConstantRange other, InstFlags noWrapKind)
	{
		switch (binOp)
		{
		case .Add:
			return AddWithNoWrap(other, noWrapKind);
		case .Sub:
			return SubWithNoWrap(other, noWrapKind);
		case .Mul:
			return MultiplyWithNoWrap(other, noWrapKind);
		case .Shl:
			return ShlWithNoWrap(other, noWrapKind);
		default:
			// Don't know about this Overflowing Binary Operation.
			// Conservatively fallback to plain binop handling.
			return BinaryOp(binOp, other);
		}
	}

	/// Returns true if ConstantRange calculations are supported for intrinsic
	/// with \p IntrinsicID.
	public static bool IsIntrinsicSupported(IntrinsicID intrinsicID)
	{
		switch (intrinsicID)
		{
		case .UaddSat, .UsubSat, .SaddSat, .SsubSat, .Umin, .Umax, .Smin, .Smax, .Abs, .Ctlz, .Cttz, .Ctpop:
			return true;
		default:
			return false;
		}
	}

	/// Compute range of intrinsic result for the given operand ranges.
	public static ConstantRange Intrinsic(IntrinsicID intrinsicID, Span<ConstantRange> ops)
	{
		switch (intrinsicID)
		{
		case .UaddSat:
			return ops[0].UaddSat(ops[1]);
		case .UsubSat:
			return ops[0].UsubSat(ops[1]);
		case .SaddSat:
			return ops[0].SaddSat(ops[1]);
		case .SsubSat:
			return ops[0].SsubSat(ops[1]);
		case .Umin:
			return (ops[0]).UMin(ops[1]);
		case .Umax:
			return (ops[0]).UMax(ops[1]);
		case .Smin:
			return (ops[0]).SMin(ops[1]);
		case .Smax:
			return (ops[0]).SMax(ops[1]);
		case .Abs:
			let intMinIsPoison = ops[1].SingleElement.Value;
			return ops[0].Abs(!intMinIsPoison.IsZero);
		case .Ctlz:
			let zeroIsPoison = ops[1].SingleElement.Value;
			return ops[0].Ctlz(!zeroIsPoison.IsZero);
		case .Cttz:
			let zeroIsPoison = ops[1].SingleElement.Value;
			return ops[0].Cttz(!zeroIsPoison.IsZero);
		case .Ctpop:
			return ops[0].Ctpop();
		default:
			Runtime.FatalError("Unsupported intrinsic");
		}
	}

	/// Return a new range representing the possible values resulting
	/// from an addition of a value in this range and a value in \p Other.
	public ConstantRange Add(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;
		if (IsFullSet || other.IsFullSet)
			return Full;

		var newLower = Lower + other.Lower;
		var newUpper = (Upper + other.Upper) - APInt((Upper + other.Upper).Width, 1);
		if (newLower == newUpper)
			return Full;

		let x = ConstantRange(newLower, newUpper);
		if (x.IsSizeStrictlySmallerThan(this) || x.IsSizeStrictlySmallerThan(other))
		{
			// We've wrapped, therefore, full set.
			return Full;
		}
		return x;
	}

	/// Return a new range representing the possible values resulting
	/// from an addition with wrap type \p NoWrapKind of a value in this
	/// range and a value in \p Other.
	/// If the result range is disjoint, the preferred range is determined by the
	/// \p PreferredRangeType.
	public ConstantRange AddWithNoWrap(ConstantRange other, InstFlags noWrapKind, PreferredRangeType rangeType = .Smallest)
	{
		// Calculate the range for "X + Y" which is guaranteed not to wrap(overflow).
		// (X is from this, and Y is from Other)
		if (IsEmptySet || other.IsEmptySet)
			return Empty;
		if (IsFullSet && other.IsFullSet)
			return Full;

		var result = Add(other);

		// If an overflow happens for every value pair in these two constant ranges,
		// we must return Empty set. In this case, we get that for free, because we
		// get lucky that intersection of add() with uadd_sat()/sadd_sat() results
		// in an empty set.
		if ((noWrapKind & InstFlags.NSW) != 0)
			result = result.IntersectWith(SaddSat(other), rangeType);

		if ((noWrapKind & InstFlags.NUW) != 0)
			result = result.IntersectWith(UaddSat(other), rangeType);

		return result;
	}

	/// Return a new range representing the possible values resulting
	/// from a subtraction of a value in this range and a value in \p Other.
	public ConstantRange Sub(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;
		if (IsFullSet || other.IsFullSet)
			return Full;

		var newLower = (Lower - other.Upper) + APInt((Lower - other.Upper).Width, 1);
		var newUpper = Upper - other.Lower;
		if (newLower == newUpper)
			return Full;

		let x = ConstantRange(newLower, newUpper);
		if (x.IsSizeStrictlySmallerThan(this) || x.IsSizeStrictlySmallerThan(other))
		{
			// We've wrapped, therefore, full set.
			return Full;
		}
		return x;
	}

	/// Return a new range representing the possible values resulting
	/// from an subtraction with wrap type \p NoWrapKind of a value in this
	/// range and a value in \p Other.
	/// If the result range is disjoint, the preferred range is determined by the
	/// \p PreferredRangeType.
	public ConstantRange SubWithNoWrap(ConstantRange other, InstFlags noWrapKind, PreferredRangeType rangeType = .Smallest)
	{
		// Calculate the range for "X - Y" which is guaranteed not to wrap(overflow).
		// (X is from this, and Y is from Other)
		if (IsEmptySet || other.IsEmptySet)
			return Empty;
		if (IsFullSet && other.IsFullSet)
			return Full;

		var result = Sub(other);

		// If an overflow happens for every value pair in these two constant ranges,
		// we must return Empty set. In signed case, we get that for free, because we
		// get lucky that intersection of sub() with ssub_sat() results in an
		// empty set. But for unsigned we must perform the overflow check manually.
		if ((noWrapKind & InstFlags.NSW) != 0)
			result = result.IntersectWith(SsubSat(other), rangeType);

		if ((noWrapKind & InstFlags.NUW) != 0)
		{
			if (UnsignedMax.ULt(other.UnsignedMin))
				return Empty;
			// Always overflows.
			result = result.IntersectWith(UsubSat(other), rangeType);
		}

		return result;
	}

	/// Return a new range representing the possible values resulting
	/// from a multiplication of a value in this range and a value in \p Other,
	/// treating both this and \p Other as unsigned ranges.
	public ConstantRange Multiply(ConstantRange other)
	{
		// TODO: If either operand is a single element and the multiply is known to
		// be non-wrapping, round the result min and max value to the appropriate
		// multiple of that element. If wrapping is possible, at least adjust the
		// range according to the greatest power-of-two factor of the single element.
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		if (let c = SingleElement)
		{
			if (c.IsOne)
				return other;
			if (c.IsAllOnes)
				return ConstantRange(APInt.Zero(BitWidth)).Sub(other);
		}

		if (let c = other.SingleElement)
		{
			if (c.IsOne)
				return this;
			if (c.IsAllOnes)
				return ConstantRange(APInt.Zero(BitWidth)).Sub(this);
		}

		// Multiplication is signedness-independent. However different ranges can be
		// obtained depending on how the input ranges are treated. These different
		// ranges are all conservatively correct, but one might be better than the
		// other. We calculate two ranges; one treating the inputs as unsigned
		// and the other signed, then return the smallest of these ranges.
		// Unsigned range first.
		var thisMin = UnsignedMin.ZExt(BitWidth * 2);
		var thisMax = UnsignedMax.ZExt(BitWidth * 2);
		var otherMin = other.UnsignedMin.ZExt(BitWidth * 2);
		var otherMax = other.UnsignedMax.ZExt(BitWidth * 2);

		let resultZExt = ConstantRange(thisMin * otherMin, (thisMax * otherMax) + APInt((thisMax * otherMax).Width, 1));
		let ur = resultZExt.Truncate(BitWidth);

		// If the unsigned range doesn't wrap, and isn't negative then it's a range
		// from one positive number to another which is as good as we can generate.
		// In this case, skip the extra work of generating signed ranges which aren't
		// going to be better than this range.
		if ((!ur.IsUpperWrapped) && ((!ur.Upper.IsNegative) || ur.Upper.IsSignedMin))
			return ur;

		// Now the signed range. Because we could be dealing with negative numbers
		// here, the lower bound is the smallest of the cartesian product of the
		// lower and upper ranges; for example:
		//   [-1,4) * [-2,3) = min(-1*-2, -1*2, 3*-2, 3*2) = -6.
		// Similarly for the upper bound, swapping min for max.
		thisMin = SignedMin.SExt(BitWidth * 2);
		thisMax = SignedMax.SExt(BitWidth * 2);
		otherMin = other.SignedMin.SExt(BitWidth * 2);
		otherMax = other.SignedMax.SExt(BitWidth * 2);

		let l = SignedHull(thisMin * otherMin, thisMin * otherMax, thisMax * otherMin, thisMax * otherMax);
				let resultSExt = l;
		let sr = resultSExt.Truncate(BitWidth);

		return ur.IsSizeStrictlySmallerThan(sr) ? ur : sr;
	}

	/// Return a new range representing the possible values resulting
	/// from a multiplication with wrap type \p NoWrapKind of a value in this
	/// range and a value in \p Other.
	/// If the result range is disjoint, the preferred range is determined by the
	/// \p PreferredRangeType.
	public ConstantRange MultiplyWithNoWrap(ConstantRange other, InstFlags noWrapKind, PreferredRangeType rangeType = .Smallest)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;
		if (IsFullSet && other.IsFullSet)
			return Full;

		var result = Multiply(other);

		if ((noWrapKind & InstFlags.NSW) != 0)
			result = result.IntersectWith(SmulSat(other), rangeType);

		if ((noWrapKind & InstFlags.NUW) != 0)
			result = result.IntersectWith(UmulSat(other), rangeType);

		// mul nsw nuw X, Y s>= 0 if X s> 1 or Y s> 1
		if ((noWrapKind == (InstFlags.NSW | InstFlags.NUW)) && (!result.IsAllNonNegative))
		{
			if (SignedMin.SGt(1) || other.SignedMin.SGt(1))
				result = result.IntersectWith(ConstantRange.GetNonEmpty(APInt.Zero(BitWidth), APInt.SignedMin(BitWidth)), rangeType);
		}

		return result;
	}

	/// Return range of possible values for a signed multiplication of this and
	/// \p Other. However, if overflow is possible always return a full range
	/// rather than trying to determine a more precise result.
	public ConstantRange SmulFast(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		let min = SignedMin;
		let max = SignedMax;
		let otherMin = other.SignedMin;
		let otherMax = other.SignedMax;

		bool o1 = false;
		bool o2 = false;
		bool o3 = false;
		bool o4 = false;
		let muls = SignedHull(min.SMulOv(otherMin, out o1), min.SMulOv(otherMax, out o2), max.SMulOv(otherMin, out o3), max.SMulOv(otherMax, out o4));
		if (o1 || o2 || o3 || o4)
			return Full;

				return muls;
	}

	/// Return a new range representing the possible values resulting
	/// from a signed maximum of a value in this range and a value in \p Other.
	public ConstantRange SMax(ConstantRange other)
	{
		// X smax Y is: range(smax(X_smin, Y_smin),
		//                    smax(X_smax, Y_smax))
		if (IsEmptySet || other.IsEmptySet)
			return Empty;
		var newL = APInt.SMax(SignedMin, other.SignedMin);
		var newU = APInt.SMax(SignedMax, other.SignedMax) + APInt(APInt.SMax(SignedMax, other.SignedMax).Width, 1);
		let res = ConstantRange.GetNonEmpty(newL, newU);
		if (IsSignWrappedSet || other.IsSignWrappedSet)
			return res.IntersectWith(UnionWith(other, .Signed), .Signed);
		return res;
	}

	/// Return a new range representing the possible values resulting
	/// from an unsigned maximum of a value in this range and a value in \p Other.
	public ConstantRange UMax(ConstantRange other)
	{
		// X umax Y is: range(umax(X_umin, Y_umin),
		//                    umax(X_umax, Y_umax))
		if (IsEmptySet || other.IsEmptySet)
			return Empty;
		var newL = APInt.UMax(UnsignedMin, other.UnsignedMin);
		var newU = APInt.UMax(UnsignedMax, other.UnsignedMax) + APInt(APInt.UMax(UnsignedMax, other.UnsignedMax).Width, 1);
		let res = ConstantRange.GetNonEmpty(newL, newU);
		if (IsWrappedSet || other.IsWrappedSet)
			return res.IntersectWith(UnionWith(other, .Unsigned), .Unsigned);
		return res;
	}

	/// Return a new range representing the possible values resulting
	/// from a signed minimum of a value in this range and a value in \p Other.
	public ConstantRange SMin(ConstantRange other)
	{
		// X smin Y is: range(smin(X_smin, Y_smin),
		//                    smin(X_smax, Y_smax))
		if (IsEmptySet || other.IsEmptySet)
			return Empty;
		var newL = APInt.SMin(SignedMin, other.SignedMin);
		var newU = APInt.SMin(SignedMax, other.SignedMax) + APInt(APInt.SMin(SignedMax, other.SignedMax).Width, 1);
		let res = ConstantRange.GetNonEmpty(newL, newU);
		if (IsSignWrappedSet || other.IsSignWrappedSet)
			return res.IntersectWith(UnionWith(other, .Signed), .Signed);
		return res;
	}

	/// Return a new range representing the possible values resulting
	/// from an unsigned minimum of a value in this range and a value in \p Other.
	public ConstantRange UMin(ConstantRange other)
	{
		// X umin Y is: range(umin(X_umin, Y_umin),
		//                    umin(X_umax, Y_umax))
		if (IsEmptySet || other.IsEmptySet)
			return Empty;
		var newL = APInt.UMin(UnsignedMin, other.UnsignedMin);
		var newU = APInt.UMin(UnsignedMax, other.UnsignedMax) + APInt(APInt.UMin(UnsignedMax, other.UnsignedMax).Width, 1);
		let res = ConstantRange.GetNonEmpty(newL, newU);
		if (IsWrappedSet || other.IsWrappedSet)
			return res.IntersectWith(UnionWith(other, .Unsigned), .Unsigned);
		return res;
	}

	/// Return a new range representing the possible values resulting
	/// from an unsigned division of a value in this range and a value in
	/// \p Other.
	public ConstantRange UDiv(ConstantRange rhs)
	{
		if (IsEmptySet || rhs.IsEmptySet || rhs.UnsignedMax.IsZero)
			return Empty;

		var lower = UnsignedMin.UDiv(rhs.UnsignedMax);

		var rhsUMin = rhs.UnsignedMin;
		if (rhsUMin.IsZero)
		{
			// We want the lowest value in RHS excluding zero. Usually that would be 1
			// except for a range in the form of [X, 1) in which case it would be X.
			if (rhs.Upper.IsValue(1))
				rhsUMin = rhs.Lower;
			else
				rhsUMin = APInt.One(BitWidth);
		}

		var upper = UnsignedMax.UDiv(rhsUMin) + APInt(UnsignedMax.UDiv(rhsUMin).Width, 1);
		return ConstantRange.GetNonEmpty(lower, upper);
	}

	/// Return a new range representing the possible values resulting
	/// from a signed division of a value in this range and a value in
	/// \p Other. Division by zero and division of SignedMin by -1 are considered
	/// undefined behavior, in line with IR, and do not contribute towards the
	/// result.
	public ConstantRange SDiv(ConstantRange rhs)
	{
		let zero = APInt.Zero(BitWidth);
		let signedMin = APInt.SignedMin(BitWidth);

		// We split up the LHS and RHS into positive and negative components
		// and then also compute the positive and negative components of the result
		// separately by combining division results with the appropriate signs.
		let (posL, negL) = SplitPosNeg();
		let (posR, negR) = rhs.SplitPosNeg();

		var posRes = Empty;
		if ((!posL.IsEmptySet) && (!posR.IsEmptySet))
		{
			// pos / pos = pos.
			posRes = ConstantRange(posL.mLower.SDiv(posR.mUpper - APInt(posR.mUpper.Width, 1)),
				(posL.mUpper - APInt(posL.mUpper.Width, 1)).SDiv(posR.mLower) +
				APInt((posL.mUpper - APInt(posL.mUpper.Width, 1)).SDiv(posR.mLower).Width, 1));
		}

		if ((!negL.IsEmptySet) && (!negR.IsEmptySet))
		{
			// neg / neg = pos.
			//
			// We need to deal with one tricky case here: SignedMin / -1 is UB on the
			// IR level, so we'll want to exclude this case when calculating bounds.
			// (For APInts the operation is well-defined and yields SignedMin.) We
			// handle this by dropping either SignedMin from the LHS or -1 from the RHS.
			var lo = (negL.mUpper - APInt(negL.mUpper.Width, 1)).SDiv(negR.mLower);
			if (negL.mLower.IsSignedMin && negR.mUpper.IsZero)
			{
				// Remove -1 from the LHS. Skip if it's the only element, as this would
				// leave us with an empty set.
				if (!negR.mLower.IsAllOnes)
				{
					APInt adjNegRUpper = default;
					if (rhs.mLower.IsAllOnes)
					{
						// Negative part of [-1, X] without -1 is [SignedMin, X].
						adjNegRUpper = rhs.mUpper;
					}
					else
					{
						// [X, -1] without -1 is [X, -2].
						adjNegRUpper = negR.mUpper - APInt(negR.mUpper.Width, 1);
					}

					posRes = posRes.UnionWith(ConstantRange(lo,
						negL.mLower.SDiv(adjNegRUpper - APInt(adjNegRUpper.Width, 1)) +
						APInt(negL.mLower.SDiv(adjNegRUpper - APInt(adjNegRUpper.Width, 1)).Width, 1)));
				}

				// Remove SignedMin from the RHS. Skip if it's the only element, as this
				// would leave us with an empty set.
				if (negL.mUpper != (signedMin + APInt(signedMin.Width, 1)))
				{
					APInt adjNegLLower = default;
					if (mUpper == (signedMin + APInt(signedMin.Width, 1)))
					{
						// Negative part of [X, SignedMin] without SignedMin is [X, -1].
						adjNegLLower = mLower;
					}
					else
					{
						// [SignedMin, X] without SignedMin is [SignedMin + 1, X].
						adjNegLLower = negL.mLower + APInt(negL.mLower.Width, 1);
					}

					posRes = posRes.UnionWith(ConstantRange(lo,
						adjNegLLower.SDiv(negR.mUpper - APInt(negR.mUpper.Width, 1)) +
						APInt(adjNegLLower.SDiv(negR.mUpper - APInt(negR.mUpper.Width, 1)).Width, 1)));
				}
			}
			else
				posRes = posRes.UnionWith(ConstantRange(lo,
					negL.mLower.SDiv(negR.mUpper - APInt(negR.mUpper.Width, 1)) +
					APInt(negL.mLower.SDiv(negR.mUpper - APInt(negR.mUpper.Width, 1)).Width, 1)));
		}

		var negRes = Empty;
		if ((!posL.IsEmptySet) && (!negR.IsEmptySet))
		{
			// pos / neg = neg.
			negRes = ConstantRange((posL.mUpper - APInt(posL.mUpper.Width, 1)).SDiv(negR.mUpper - APInt(negR.mUpper.Width, 1)),
				posL.mLower.SDiv(negR.mLower) + APInt(posL.mLower.SDiv(negR.mLower).Width, 1));
		}

		if ((!negL.IsEmptySet) && (!posR.IsEmptySet))
		{
			// neg / pos = neg.
			negRes = negRes.UnionWith(ConstantRange(negL.mLower.SDiv(posR.mLower),
				(negL.mUpper - APInt(negL.mUpper.Width, 1)).SDiv(posR.mUpper - APInt(posR.mUpper.Width, 1)) +
				APInt((negL.mUpper - APInt(negL.mUpper.Width, 1)).SDiv(posR.mUpper - APInt(posR.mUpper.Width, 1)).Width, 1)));
		}

		// Prefer a non-wrapping signed range here.
		var res = negRes.UnionWith(posRes, .Signed);

		// Preserve the zero that we dropped when splitting the LHS by sign.
		if (this.Contains(zero) && ((!posR.IsEmptySet) || (!negR.IsEmptySet)))
			res = res.UnionWith(ConstantRange(zero));
		return res;
	}

	/// Return a new range representing the possible values resulting
	/// from an unsigned remainder operation of a value in this range and a
	/// value in \p Other.
	public ConstantRange URem(ConstantRange rhs)
	{
		if (IsEmptySet || rhs.IsEmptySet || rhs.UnsignedMax.IsZero)
			return Empty;

		if (let rhsInt = rhs.SingleElement)
		{
			// UREM by null is UB.
			if (rhsInt.IsZero)
				return Empty;
			// Use APInt's implementation of UREM for single element ranges.
			if (let lhsInt = SingleElement)
				return ConstantRange(lhsInt.URem(rhsInt));
		}

		// L % R for L < R is L.
		if (UnsignedMax.ULt(rhs.UnsignedMin))
			return this;

		// L % R is <= L and < R.
		var upper = APInt.UMin(UnsignedMax, rhs.UnsignedMax - APInt(rhs.UnsignedMax.Width, 1)) +
			APInt(APInt.UMin(UnsignedMax, rhs.UnsignedMax - APInt(rhs.UnsignedMax.Width, 1)).Width, 1);
		return ConstantRange.GetNonEmpty(APInt.Zero(BitWidth), upper);
	}

	/// Return a new range representing the possible values resulting
	/// from a signed remainder operation of a value in this range and a
	/// value in \p Other.
	public ConstantRange SRem(ConstantRange rhs)
	{
		if (IsEmptySet || rhs.IsEmptySet)
			return Empty;

		if (let rhsInt = rhs.SingleElement)
		{
			// SREM by null is UB.
			if (rhsInt.IsZero)
				return Empty;
			// Use APInt's implementation of SREM for single element ranges.
			if (let lhsInt = SingleElement)
				return ConstantRange(lhsInt.SRem(rhsInt));
		}

		let absRHS = rhs.Abs();
		var minAbsRHS = absRHS.UnsignedMin;
		let maxAbsRHS = absRHS.UnsignedMax;

		// Modulus by zero is UB.
		if (maxAbsRHS.IsZero)
			return Empty;

		if (minAbsRHS.IsZero)
			minAbsRHS += APInt.One(BitWidth);

		let minLHS = SignedMin;
		let maxLHS = SignedMax;

		if (!minLHS.IsNegative)
		{
			// L % R for L < R is L.
			if (maxLHS.ULt(minAbsRHS))
				return this;

			// L % R is <= L and < R.
			var upper = APInt.UMin(maxLHS, maxAbsRHS - APInt(maxAbsRHS.Width, 1)) +
				APInt(APInt.UMin(maxLHS, maxAbsRHS - APInt(maxAbsRHS.Width, 1)).Width, 1);
			return ConstantRange(APInt.Zero(BitWidth), upper);
		}

		// Same basic logic as above, but the result is negative.
		if (maxLHS.IsNegative)
		{
			if (minLHS.UGt(-minAbsRHS))
				return this;

			var lower = APInt.UMax(minLHS, (-maxAbsRHS) + APInt((-maxAbsRHS).Width, 1));
			return ConstantRange(lower, APInt(BitWidth, 1));
		}

		// LHS range crosses zero.
		var lower = APInt.UMax(minLHS, (-maxAbsRHS) + APInt((-maxAbsRHS).Width, 1));
		var upper = APInt.UMin(maxLHS, maxAbsRHS - APInt(maxAbsRHS.Width, 1)) +
			APInt(APInt.UMin(maxLHS, maxAbsRHS - APInt(maxAbsRHS.Width, 1)).Width, 1);
		return ConstantRange(lower, upper);
	}

	/// Return a new range representing the possible values resulting from
	/// a binary-xor of a value in this range by an all-one value,
	/// aka bitwise complement operation.
	public ConstantRange BinaryNot()
	{
		return ConstantRange(APInt.AllOnes(BitWidth)).Sub(this);
	}

	/// Return a new range representing the possible values resulting
	/// from a binary-and of a value in this range by a value in \p Other.
	public ConstantRange BinaryAnd(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		let knownBitsRange = ConstantRange.FromKnownBits(ToKnownBits() & other.ToKnownBits(), false);
		let lowerBound = EstimateBitMaskedAndLowerBound(this, other);
		let uMinUMaxRange = ConstantRange.GetNonEmpty(lowerBound,
			APInt.UMin(other.UnsignedMax, UnsignedMax) + APInt(APInt.UMin(other.UnsignedMax, UnsignedMax).Width, 1));
		return knownBitsRange.IntersectWith(uMinUMaxRange);
	}

	/// Return a new range representing the possible values resulting
	/// from a binary-or of a value in this range by a value in \p Other.
	public ConstantRange BinaryOr(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		let knownBitsRange = ConstantRange.FromKnownBits(ToKnownBits() | other.ToKnownBits(), false);

		//      ~a & ~b    >= x
		// <=>  ~(~a & ~b) <= ~x
		// <=>  a | b      <= ~x
		// <=>  a | b      <  ~x + 1 = -x
		// thus, UpperBound(a | b) == -LowerBound(~a & ~b)
		let upperBound = -EstimateBitMaskedAndLowerBound(BinaryNot(), other.BinaryNot());
		// Upper wrapped range.
		let uMaxUMinRange = ConstantRange.GetNonEmpty(APInt.UMax(UnsignedMin, other.UnsignedMin), upperBound);
		return knownBitsRange.IntersectWith(uMaxUMinRange);
	}

	/// Return a new range representing the possible values resulting
	/// from a binary-xor of a value in this range by a value in \p Other.
	public ConstantRange BinaryXor(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		// Use APInt's implementation of XOR for single element ranges.
		if (IsSingleElement && other.IsSingleElement)
			return ConstantRange(SingleElement.Value ^ other.SingleElement.Value);

		// Special-case binary complement, since we can give a precise answer.
		if (other.IsSingleElement && other.SingleElement.Value.IsAllOnes)
			return BinaryNot();
		if (IsSingleElement && SingleElement.Value.IsAllOnes)
			return other.BinaryNot();

		let lhsKnown = ToKnownBits();
		let rhsKnown = other.ToKnownBits();
		let known = lhsKnown ^ rhsKnown;
		var cr = ConstantRange.FromKnownBits(known, false);
		// Typically the following code doesn't improve the result if BW = 1.
		if (BitWidth == 1)
			return cr;

		// If LHS is known to be the subset of RHS, treat LHS ^ RHS as RHS -nuw/nsw
		// LHS. If RHS is known to be the subset of LHS, treat LHS ^ RHS as LHS
		// -nuw/nsw RHS.
		if ((~lhsKnown.mZero).IsSubsetOf(rhsKnown.mOne))
			cr = cr.IntersectWith(other.Sub(this), .Unsigned);
		else if ((~rhsKnown.mZero).IsSubsetOf(lhsKnown.mOne))
			cr = cr.IntersectWith(Sub(other), .Unsigned);
		return cr;
	}

	/// Return a new range representing the possible values resulting
	/// from a left shift of a value in this range by a value in \p Other.
	/// TODO: This isn't fully implemented yet.
	public ConstantRange Shl(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		var min = UnsignedMin;
		var max = UnsignedMax;
		if (let rhs = other.SingleElement)
		{
			int bw = BitWidth;
			if (rhs.UGe((uint64)bw))
				return Empty;

			int equalLeadingBits = (min ^ max).CountLeadingZeros();
			if (rhs.ULe((uint64)equalLeadingBits))
				return ConstantRange.GetNonEmpty(min.Shl(rhs), max.Shl(rhs) + APInt(max.Shl(rhs).Width, 1));

			return ConstantRange.GetNonEmpty(APInt.Zero(bw),
				APInt.BitsSet(bw, (int)rhs.ZExtValue, bw) + APInt(APInt.BitsSet(bw, (int)rhs.ZExtValue, bw).Width, 1));
		}

		let otherMax = other.UnsignedMax;
		if (IsAllNegative && otherMax.ULe((uint64)min.CountLeadingOnes()))
		{
			// For negative numbers, if the shift does not overflow in a signed sense,
			// a larger shift will make the number smaller.
			max = max.Shl(other.UnsignedMin);
			min = min.Shl(otherMax);
			return ConstantRange.GetNonEmpty(min, max + APInt(max.Width, 1));
		}

		// There's overflow!
		if (otherMax.UGt((uint64)max.CountLeadingZeros()))
			return Full;

		// FIXME: implement the other tricky cases
		min = min.Shl(other.UnsignedMin);
		max = max.Shl(otherMax);

		return ConstantRange.GetNonEmpty(min, max + APInt(max.Width, 1));
	}

	/// Return a new range representing the possible values resulting
	/// from a left shift with wrap type \p NoWrapKind of a value in this
	/// range and a value in \p Other.
	/// If the result range is disjoint, the preferred range is determined by the
	/// \p PreferredRangeType.
	public ConstantRange ShlWithNoWrap(ConstantRange other, InstFlags noWrapKind, PreferredRangeType rangeType = .Smallest)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		switch (noWrapKind)
		{
		case 0:
			return this.Shl(other);
		case .NSW:
			return ComputeShlNSW(this, other);
		case .NUW:
			return ComputeShlNUW(this, other);
		case .NSW | InstFlags.NUW:
			return ComputeShlNSW(this, other).IntersectWith(ComputeShlNUW(this, other), rangeType);
		default:
			Runtime.FatalError("Invalid NoWrapKind");
		}
	}

	/// Return a new range representing the possible values resulting from a
	/// logical right shift of a value in this range and a value in \p Other.
	public ConstantRange LShr(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		var max = UnsignedMax.LShr(other.UnsignedMin) + APInt(UnsignedMax.LShr(other.UnsignedMin).Width, 1);
		var min = UnsignedMin.LShr(other.UnsignedMax);
		return ConstantRange.GetNonEmpty(min, max);
	}

	/// Return a new range representing the possible values resulting from a
	/// arithmetic right shift of a value in this range and a value in \p Other.
	public ConstantRange AShr(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		// May straddle zero, so handle both positive and negative cases.
		// 'PosMax' is the upper bound of the result of the ashr
		// operation, when Upper of the LHS of ashr is a non-negative.
		// number. Since ashr of a non-negative number will result in a
		// smaller number, the Upper value of LHS is shifted right with
		// the minimum value of 'Other' instead of the maximum value.
		let posMax = SignedMax.AShr(other.UnsignedMin) + APInt(SignedMax.AShr(other.UnsignedMin).Width, 1);

		// 'PosMin' is the lower bound of the result of the ashr
		// operation, when Lower of the LHS is a non-negative number.
		// Since ashr of a non-negative number will result in a smaller
		// number, the Lower value of LHS is shifted right with the
		// maximum value of 'Other'.
		let posMin = SignedMin.AShr(other.UnsignedMax);

		// 'NegMax' is the upper bound of the result of the ashr
		// operation, when Upper of the LHS of ashr is a negative number.
		// Since 'ashr' of a negative number will result in a bigger
		// number, the Upper value of LHS is shifted right with the
		// maximum value of 'Other'.
		let negMax = SignedMax.AShr(other.UnsignedMax) + APInt(SignedMax.AShr(other.UnsignedMax).Width, 1);

		// 'NegMin' is the lower bound of the result of the ashr
		// operation, when Lower of the LHS of ashr is a negative number.
		// Since 'ashr' of a negative number will result in a bigger
		// number, the Lower value of LHS is shifted right with the
		// minimum value of 'Other'.
		let negMin = SignedMin.AShr(other.UnsignedMin);

		APInt max = default;
		APInt min = default;
		if (!SignedMin.IsNegative)
		{
			// Upper and Lower of LHS are non-negative.
			min = posMin;
			max = posMax;
		}
		else if (SignedMax.IsNegative)
		{
			// Upper and Lower of LHS are negative.
			min = negMin;
			max = negMax;
		}
		else
		{
			// Upper is non-negative and Lower is negative.
			min = negMin;
			max = posMax;
		}
		return ConstantRange.GetNonEmpty(min, max);
	}

	/// Perform an unsigned saturating addition of two constant ranges.
	public ConstantRange UaddSat(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		var newL = UnsignedMin.UAddSat(other.UnsignedMin);
		var newU = UnsignedMax.UAddSat(other.UnsignedMax) + APInt(UnsignedMax.UAddSat(other.UnsignedMax).Width, 1);
		return ConstantRange.GetNonEmpty(newL, newU);
	}

	/// Perform a signed saturating addition of two constant ranges.
	public ConstantRange SaddSat(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		var newL = SignedMin.SAddSat(other.SignedMin);
		var newU = SignedMax.SAddSat(other.SignedMax) + APInt(SignedMax.SAddSat(other.SignedMax).Width, 1);
		return ConstantRange.GetNonEmpty(newL, newU);
	}

	/// Perform an unsigned saturating subtraction of two constant ranges.
	public ConstantRange UsubSat(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		var newL = UnsignedMin.USubSat(other.UnsignedMax);
		var newU = UnsignedMax.USubSat(other.UnsignedMin) + APInt(UnsignedMax.USubSat(other.UnsignedMin).Width, 1);
		return ConstantRange.GetNonEmpty(newL, newU);
	}

	/// Perform a signed saturating subtraction of two constant ranges.
	public ConstantRange SsubSat(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		var newL = SignedMin.SSubSat(other.SignedMax);
		var newU = SignedMax.SSubSat(other.SignedMin) + APInt(SignedMax.SSubSat(other.SignedMin).Width, 1);
		return ConstantRange.GetNonEmpty(newL, newU);
	}

	/// Perform an unsigned saturating multiplication of two constant ranges.
	public ConstantRange UmulSat(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		var newL = UnsignedMin.UMulSat(other.UnsignedMin);
		var newU = UnsignedMax.UMulSat(other.UnsignedMax) + APInt(UnsignedMax.UMulSat(other.UnsignedMax).Width, 1);
		return ConstantRange.GetNonEmpty(newL, newU);
	}

	/// Perform a signed saturating multiplication of two constant ranges.
	public ConstantRange SmulSat(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		// Because we could be dealing with negative numbers here, the lower bound is
		// the smallest of the cartesian product of the lower and upper ranges;
		// for example:
		//   [-1,4) * [-2,3) = min(-1*-2, -1*2, 3*-2, 3*2) = -6.
		// Similarly for the upper bound, swapping min for max.
		let min = SignedMin;
		let max = SignedMax;
		let otherMin = other.SignedMin;
		let otherMax = other.SignedMax;

		let l = SignedHull(min.SMulSat(otherMin), min.SMulSat(otherMax), max.SMulSat(otherMin), max.SMulSat(otherMax));
				return l;
	}

	/// Perform an unsigned saturating left shift of this constant range by a
	/// value in \p Other.
	public ConstantRange UshlSat(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		var newL = UnsignedMin.UShlSat(other.UnsignedMin);
		var newU = UnsignedMax.UShlSat(other.UnsignedMax) + APInt(UnsignedMax.UShlSat(other.UnsignedMax).Width, 1);
		return ConstantRange.GetNonEmpty(newL, newU);
	}

	/// Perform a signed saturating left shift of this constant range by a
	/// value in \p Other.
	public ConstantRange SshlSat(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return Empty;

		let min = SignedMin;
		let max = SignedMax;
		let shAmtMin = other.UnsignedMin;
		let shAmtMax = other.UnsignedMax;
		var newL = min.SShlSat((!min.IsNegative) ? shAmtMin : shAmtMax);
		var newU = max.SShlSat(max.IsNegative ? shAmtMin : shAmtMax) + APInt(max.SShlSat(max.IsNegative ? shAmtMin : shAmtMax).Width, 1);
		return ConstantRange.GetNonEmpty(newL, newU);
	}

	/// Return a new range that is the logical not of the current set.
	public ConstantRange Inverse()
	{
		if (IsFullSet)
			return Empty;
		if (IsEmptySet)
			return Full;
		return ConstantRange(mUpper, mLower);
	}

	/// Calculate absolute value range. If the original range contains signed
	/// min, then the resulting range will contain signed min if and only if
	/// \p IntMinIsPoison is false.
	public ConstantRange Abs(bool intMinIsPoison = false)
	{
		if (IsEmptySet)
			return Empty;

		if (IsSignWrappedSet)
		{
			APInt lo = default;
			// Check whether the range crosses zero.
			if (mUpper.IsStrictlyPositive || (!mLower.IsStrictlyPositive))
				lo = APInt.Zero(BitWidth);
			else
				lo = APInt.UMin(mLower, (-mUpper) + APInt((-mUpper).Width, 1));

			// If SignedMin is not poison, then it is included in the result range.
			if (intMinIsPoison)
				return ConstantRange(lo, APInt.SignedMin(BitWidth));
			else
				return ConstantRange(lo, APInt.SignedMin(BitWidth) + APInt(APInt.SignedMin(BitWidth).Width, 1));
		}

		var sMin = SignedMin;
		let sMax = SignedMax;

		// Skip SignedMin if it is poison.
		if (intMinIsPoison && sMin.IsSignedMin)
		{
			// The range may become empty if it *only* contains SignedMin.
			if (sMax.IsSignedMin)
				return Empty;
			sMin += APInt.One(BitWidth);
		}

		// All non-negative.
		if (!sMin.IsNegative)
			return ConstantRange(sMin, sMax + APInt(sMax.Width, 1));

		// All negative.
		if (sMax.IsNegative)
			return ConstantRange(-sMax, (-sMin) + APInt((-sMin).Width, 1));

		// Range crosses zero.
		return ConstantRange.GetNonEmpty(APInt.Zero(BitWidth), APInt.UMax(-sMin, sMax) + APInt(APInt.UMax(-sMin, sMax).Width, 1));
	}

	/// Calculate ctlz range. If \p ZeroIsPoison is set, the range is computed
	/// ignoring a possible zero value contained in the input range.
	public ConstantRange Ctlz(bool zeroIsPoison = false)
	{
		if (IsEmptySet)
			return Empty;

		let zero = APInt.Zero(BitWidth);
		if (zeroIsPoison && this.Contains(zero))
		{
			// ZeroIsPoison is set, and zero is contained. We discern three cases, in
			// which a zero can appear:
			// 1) Lower is zero, handling cases of kind [0, 1), [0, 2), etc.
			// 2) Upper is zero, wrapped set, handling cases of kind [3, 0], etc.
			// 3) Zero contained in a wrapped set, e.g., [3, 2), [3, 1), etc.
			if (Lower.IsZero)
			{
				if ((Upper - APInt(Upper.Width, 1)).IsZero)
				{
					// We have in input interval of kind [0, 1). In this case we cannot
					// really help but return empty-set.
					return Empty;
				}

				// Compute the resulting range by excluding zero from Lower.
				return ConstantRange(APInt(BitWidth, (uint64)(Upper - APInt(Upper.Width, 1)).CountLeadingZeros()),
					APInt(BitWidth, (uint64)((Lower + APInt(Lower.Width, 1)).CountLeadingZeros() + 1)));
			}
			else if ((Upper - APInt(Upper.Width, 1)).IsZero)
			{
				// Compute the resulting range by excluding zero from Upper.
				return ConstantRange(zero, APInt(BitWidth, (uint64)(Lower.CountLeadingZeros() + 1)));
			}
			else
				return ConstantRange(zero, APInt(BitWidth, (uint64)BitWidth));
		}

		// Zero is either safe or not in the range. The output range is composed by
		// the result of countLeadingZero of the two extremes.
		return ConstantRange.GetNonEmpty(APInt(BitWidth, (uint64)UnsignedMax.CountLeadingZeros()),
			APInt(BitWidth, (uint64)UnsignedMin.CountLeadingZeros()) + APInt(APInt(BitWidth, (uint64)UnsignedMin.CountLeadingZeros()).Width, 1));
	}

	/// Calculate cttz range. If \p ZeroIsPoison is set, the range is computed
	/// ignoring a possible zero value contained in the input range.
	public ConstantRange Cttz(bool zeroIsPoison = false)
	{
		if (IsEmptySet)
			return Empty;

		int bitWidth = BitWidth;
		let zero = APInt.Zero(bitWidth);
		if (zeroIsPoison && this.Contains(zero))
		{
			// ZeroIsPoison is set, and zero is contained. We discern three cases, in
			// which a zero can appear:
			// 1) Lower is zero, handling cases of kind [0, 1), [0, 2), etc.
			// 2) Upper is zero, wrapped set, handling cases of kind [3, 0], etc.
			// 3) Zero contained in a wrapped set, e.g., [3, 2), [3, 1), etc.
			if (mLower.IsZero)
			{
				if (mUpper.IsValue(1))
				{
					// We have in input interval of kind [0, 1). In this case we cannot
					// really help but return empty-set.
					return Empty;
				}

				// Compute the resulting range by excluding zero from Lower.
				return GetUnsignedCountTrailingZerosRange(APInt(bitWidth, 1), mUpper);
			}
			else if (mUpper.IsValue(1))
			{
				// Compute the resulting range by excluding zero from Upper.
				return GetUnsignedCountTrailingZerosRange(mLower, zero);
			}
			else
			{
				let cr1 = GetUnsignedCountTrailingZerosRange(mLower, zero);
				let cr2 = GetUnsignedCountTrailingZerosRange(APInt(bitWidth, 1), mUpper);
				return cr1.UnionWith(cr2);
			}
		}

		if (IsFullSet)
			return ConstantRange.GetNonEmpty(zero, APInt(bitWidth, (uint64)bitWidth) + APInt(APInt(bitWidth, (uint64)bitWidth).Width, 1));
		if (!IsWrappedSet)
			return GetUnsignedCountTrailingZerosRange(mLower, mUpper);
		// The range is wrapped. We decompose it into two ranges, [0, Upper) and
		// [Lower, 0).
		// Handle [Lower, 0)
		let cr1 = GetUnsignedCountTrailingZerosRange(mLower, zero);
		// Handle [0, Upper)
		let cr2 = GetUnsignedCountTrailingZerosRange(zero, mUpper);
		return cr1.UnionWith(cr2);
	}

	/// Calculate ctpop range.
	public ConstantRange Ctpop()
	{
		if (IsEmptySet)
			return Empty;

		int bitWidth = BitWidth;
		let zero = APInt.Zero(bitWidth);
		if (IsFullSet)
			return ConstantRange.GetNonEmpty(zero, APInt(bitWidth, (uint64)bitWidth) + APInt(APInt(bitWidth, (uint64)bitWidth).Width, 1));
		if (!IsWrappedSet)
			return GetUnsignedPopCountRange(mLower, mUpper);
		// The range is wrapped. We decompose it into two ranges, [0, Upper) and
		// [Lower, 0).
		// Handle [Lower, 0) == [Lower, Max]
		let cr1 = ConstantRange(APInt(bitWidth, (uint64)mLower.CountLeadingOnes()), APInt(bitWidth, (uint64)(bitWidth + 1)));
		// Handle [0, Upper)
		let cr2 = GetUnsignedPopCountRange(zero, mUpper);
		return cr1.UnionWith(cr2);
	}

	/// Return whether unsigned add of the two ranges always/never overflows.
	public OverflowResult UnsignedAddMayOverflow(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return .MayOverflow;

		let min = UnsignedMin;
		let max = UnsignedMax;
		let otherMin = other.UnsignedMin;
		let otherMax = other.UnsignedMax;

		// a u+ b overflows high iff a u> ~b.
		if (min.UGt(~otherMin))
			return .AlwaysOverflowsHigh;
		if (max.UGt(~otherMax))
			return .MayOverflow;
		return .NeverOverflows;
	}

	/// Return whether signed add of the two ranges always/never overflows.
	public OverflowResult SignedAddMayOverflow(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return .MayOverflow;

		let min = SignedMin;
		let max = SignedMax;
		let otherMin = other.SignedMin;
		let otherMax = other.SignedMax;

		let signedMin = APInt.SignedMin(BitWidth);
		let signedMax = APInt.SignedMax(BitWidth);

		// a s+ b overflows high iff a s>=0 && b s>= 0 && a s> smax - b.
		// a s+ b overflows low iff a s< 0 && b s< 0 && a s< smin - b.
		if ((!min.IsNegative) && (!otherMin.IsNegative) && min.SGt(signedMax - otherMin))
			return .AlwaysOverflowsHigh;
		if (max.IsNegative && otherMax.IsNegative && max.SLt(signedMin - otherMax))
			return .AlwaysOverflowsLow;

		if ((!max.IsNegative) && (!otherMax.IsNegative) && max.SGt(signedMax - otherMax))
			return .MayOverflow;
		if (min.IsNegative && otherMin.IsNegative && min.SLt(signedMin - otherMin))
			return .MayOverflow;

		return .NeverOverflows;
	}

	/// Return whether unsigned sub of the two ranges always/never overflows.
	public OverflowResult UnsignedSubMayOverflow(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return .MayOverflow;

		let min = UnsignedMin;
		let max = UnsignedMax;
		let otherMin = other.UnsignedMin;
		let otherMax = other.UnsignedMax;

		// a u- b overflows low iff a u< b.
		if (max.ULt(otherMin))
			return .AlwaysOverflowsLow;
		if (min.ULt(otherMax))
			return .MayOverflow;
		return .NeverOverflows;
	}

	/// Return whether signed sub of the two ranges always/never overflows.
	public OverflowResult SignedSubMayOverflow(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return .MayOverflow;

		let min = SignedMin;
		let max = SignedMax;
		let otherMin = other.SignedMin;
		let otherMax = other.SignedMax;

		let signedMin = APInt.SignedMin(BitWidth);
		let signedMax = APInt.SignedMax(BitWidth);

		// a s- b overflows high iff a s>=0 && b s< 0 && a s> smax + b.
		// a s- b overflows low iff a s< 0 && b s>= 0 && a s< smin + b.
		if ((!min.IsNegative) && otherMax.IsNegative && min.SGt(signedMax + otherMax))
			return .AlwaysOverflowsHigh;
		if (max.IsNegative && (!otherMin.IsNegative) && max.SLt(signedMin + otherMin))
			return .AlwaysOverflowsLow;

		if ((!max.IsNegative) && otherMin.IsNegative && max.SGt(signedMax + otherMin))
			return .MayOverflow;
		if (min.IsNegative && (!otherMax.IsNegative) && min.SLt(signedMin + otherMax))
			return .MayOverflow;

		return .NeverOverflows;
	}

	/// Return whether unsigned mul of the two ranges always/never overflows.
	public OverflowResult UnsignedMulMayOverflow(ConstantRange other)
	{
		if (IsEmptySet || other.IsEmptySet)
			return .MayOverflow;

		let min = UnsignedMin;
		let max = UnsignedMax;
		let otherMin = other.UnsignedMin;
		let otherMax = other.UnsignedMax;
		bool overflow = false;

		min.UMulOv(otherMin, out overflow);
		if (overflow)
			return .AlwaysOverflowsHigh;

		max.UMulOv(otherMax, out overflow);
		if (overflow)
			return .MayOverflow;

		return .NeverOverflows;
	}

	/// Exact mul nuw region for single element RHS.
	static ConstantRange MakeExactMulNUWRegion(APInt v)
	{
		int bitWidth = v.Width;
		if (v.IsValue(0))
			return ConstantRange.GetFull(v.Width);

		return ConstantRange.GetNonEmpty(APInt.RoundingUDiv(APInt.Zero(bitWidth), v, .Up),
			APInt.RoundingUDiv(APInt.AllOnes(bitWidth), v, .Down) + APInt(APInt.RoundingUDiv(APInt.AllOnes(bitWidth), v, .Down).Width, 1));
	}

	/// Exact mul nsw region for single element RHS.
	static ConstantRange MakeExactMulNSWRegion(APInt v)
	{
		// Handle 0 and -1 separately to avoid division by zero or overflow.
		int bitWidth = v.Width;
		if (v.IsValue(0))
			return ConstantRange.GetFull(bitWidth);

		let minValue = APInt.SignedMin(bitWidth);
		let maxValue = APInt.SignedMax(bitWidth);
		// e.g. Returning [-127, 127], represented as [-127, -128).
		if (v.IsAllOnes)
			return ConstantRange(-maxValue, minValue);

		APInt lower = default;
		APInt upper = default;
		if (v.IsNegative)
		{
			lower = APInt.RoundingSDiv(maxValue, v, .Up);
			upper = APInt.RoundingSDiv(minValue, v, .Down);
		}
		else
		{
			lower = APInt.RoundingSDiv(minValue, v, .Up);
			upper = APInt.RoundingSDiv(maxValue, v, .Down);
		}
		return ConstantRange.GetNonEmpty(lower, upper + APInt(upper.Width, 1));
	}

	static ConstantRange GetPreferredRange(ConstantRange cr1, ConstantRange cr2, PreferredRangeType type)
	{
		if (type == .Unsigned)
		{
			if ((!cr1.IsWrappedSet) && cr2.IsWrappedSet)
				return cr1;
			if (cr1.IsWrappedSet && (!cr2.IsWrappedSet))
				return cr2;
		}
		else if (type == .Signed)
		{
			if ((!cr1.IsSignWrappedSet) && cr2.IsSignWrappedSet)
				return cr1;
			if (cr1.IsSignWrappedSet && (!cr2.IsSignWrappedSet))
				return cr2;
		}

		if (cr1.IsSizeStrictlySmallerThan(cr2))
			return cr1;
		return cr2;
	}

	/// Estimate the 'bit-masked AND' operation's lower bound.
	///
	/// E.g., given two ranges as follows (single quotes are separators and
	/// have no meaning here),
	///
	///   LHS = [10'00101'1,  ; LLo
	///          10'10000'0]  ; LHi
	///   RHS = [10'11111'0,  ; RLo
	///          10'11111'1]  ; RHi
	///
	/// we know that the higher 2 bits of the result is always 10; and we also
	/// notice that RHS[1:6] are always 1, so the result[1:6] cannot be less than
	/// LHS[1:6] (i.e., 00101). Thus, the lower bound is 10'00101'0.
	///
	/// The algorithm is as follows,
	/// 1. we first calculate a mask to find the higher common bits by
	///       Mask = ~((LLo ^ LHi) | (RLo ^ RHi) | (LLo ^ RLo));
	///       Mask = clear all non-leading-ones bits in Mask;
	///    in the example, the Mask is set to 11'00000'0;
	/// 2. calculate a new mask by setting all common leading bits to 1 in RHS, and
	///    keeping the longest leading ones (i.e., 11'11111'0 in the example);
	/// 3. return (LLo & new mask) as the lower bound;
	/// 4. repeat the step 2 and 3 with LHS and RHS swapped, and update the lower
	///    bound with the larger one.
	static APInt EstimateBitMaskedAndLowerBound(ConstantRange lhs, ConstantRange rhs)
	{
		int bitWidth = lhs.BitWidth;
		// If either is full set or unsigned wrapped, then the range must contain '0'
		// which leads the lower bound to 0.
		if ((lhs.IsFullSet || rhs.IsFullSet) || (lhs.IsWrappedSet || rhs.IsWrappedSet))
			return APInt.Zero(bitWidth);

		let lLo = lhs.Lower;
		let lHi = lhs.Upper - APInt(lhs.Upper.Width, 1);
		let rLo = rhs.Lower;
		let rHi = rhs.Upper - APInt(rhs.Upper.Width, 1);

		// Calculate the mask for the higher common bits.
		var mask = ~(((lLo ^ lHi) | (rLo ^ rHi)) | (lLo ^ rLo));
		int leadingOnes = mask.CountLeadingOnes();
		mask.ClearLowBits(bitWidth - leadingOnes);

		APInt EstimateBound(APInt aLo, APInt bLo, APInt bHi)
		{
			var aLo;
			int leadingOnes = ((bLo & bHi) | mask).CountLeadingOnes();
			int startBit = bitWidth - leadingOnes;
			aLo.ClearLowBits(startBit);
			return aLo;
		}

		let lowerBoundByLHS = EstimateBound(lLo, rLo, rHi);
		let lowerBoundByRHS = EstimateBound(rLo, lLo, lHi);

		return APInt.UMax(lowerBoundByLHS, lowerBoundByRHS);
	}

	static ConstantRange ComputeShlNUW(ConstantRange lhs, ConstantRange rhs)
	{
		int bitWidth = lhs.BitWidth;
		bool overflow = false;
		let lhsMin = lhs.UnsignedMin;
		int rhsMin = (int)rhs.UnsignedMin.LimitedValue((uint64)bitWidth);
		let minShl = lhsMin.UShlOv(rhsMin, out overflow);
		if (overflow)
			return ConstantRange.GetEmpty(bitWidth);
		let lhsMax = lhs.UnsignedMax;
		int rhsMax = (int)rhs.UnsignedMax.LimitedValue((uint64)bitWidth);
		var maxShl = minShl;
		int maxShAmt = lhsMax.CountLeadingZeros();
		if (rhsMin <= maxShAmt)
			maxShl = lhsMax.Shl(Math.Min(rhsMax, maxShAmt));
		rhsMin = Math.Max(rhsMin, maxShAmt + 1);
		rhsMax = Math.Min(rhsMax, lhsMin.CountLeadingZeros());
		if (rhsMin <= rhsMax)
			maxShl = APInt.UMax(maxShl, APInt.HighBitsSet(bitWidth, bitWidth - rhsMin));
		return ConstantRange.GetNonEmpty(minShl, maxShl + APInt(maxShl.Width, 1));
	}

	static ConstantRange ComputeShlNSWWithNNegLHS(APInt lhsMin, APInt lhsMax, int rhsMin, int rhsMax)
	{
		var rhsMin;
		var rhsMax;
		int bitWidth = lhsMin.Width;
		bool overflow = false;
		let minShl = lhsMin.SShlOv(rhsMin, out overflow);
		if (overflow)
			return ConstantRange.GetEmpty(bitWidth);
		var maxShl = minShl;
		int maxShAmt = lhsMax.CountLeadingZeros() - 1;
		if (rhsMin <= maxShAmt)
			maxShl = lhsMax.Shl(Math.Min(rhsMax, maxShAmt));
		rhsMin = Math.Max(rhsMin, maxShAmt + 1);
		rhsMax = Math.Min(rhsMax, lhsMin.CountLeadingZeros() - 1);
		if (rhsMin <= rhsMax)
			maxShl = APInt.UMax(maxShl, APInt.BitsSet(bitWidth, rhsMin, bitWidth - 1));
		return ConstantRange.GetNonEmpty(minShl, maxShl + APInt(maxShl.Width, 1));
	}

	static ConstantRange ComputeShlNSWWithNegLHS(APInt lhsMin, APInt lhsMax, int rhsMin, int rhsMax)
	{
		var rhsMin;
		var rhsMax;
		int bitWidth = lhsMin.Width;
		bool overflow = false;
		let maxShl = lhsMax.SShlOv(rhsMin, out overflow);
		if (overflow)
			return ConstantRange.GetEmpty(bitWidth);
		var minShl = maxShl;
		int maxShAmt = lhsMin.CountLeadingOnes() - 1;
		if (rhsMin <= maxShAmt)
			minShl = lhsMin.Shl(Math.Min(rhsMax, maxShAmt));
		rhsMin = Math.Max(rhsMin, maxShAmt + 1);
		rhsMax = Math.Min(rhsMax, lhsMax.CountLeadingOnes() - 1);
		if (rhsMin <= rhsMax)
			minShl = APInt.SignedMin(bitWidth);
		return ConstantRange.GetNonEmpty(minShl, maxShl + APInt(maxShl.Width, 1));
	}

	static ConstantRange ComputeShlNSW(ConstantRange lhs, ConstantRange rhs)
	{
		int bitWidth = lhs.BitWidth;
		int rhsMin = (int)rhs.UnsignedMin.LimitedValue((uint64)bitWidth);
		int rhsMax = (int)rhs.UnsignedMax.LimitedValue((uint64)bitWidth);
		let lhsMin = lhs.SignedMin;
		let lhsMax = lhs.SignedMax;
		if (!lhsMin.IsNegative)
			return ComputeShlNSWWithNNegLHS(lhsMin, lhsMax, rhsMin, rhsMax);
		else if (lhsMax.IsNegative)
			return ComputeShlNSWWithNegLHS(lhsMin, lhsMax, rhsMin, rhsMax);
		return ComputeShlNSWWithNNegLHS(APInt.Zero(bitWidth), lhsMax, rhsMin,
			rhsMax).UnionWith(ComputeShlNSWWithNegLHS(lhsMin, APInt.AllOnes(bitWidth), rhsMin, rhsMax), .Signed);
	}

	static ConstantRange GetUnsignedCountTrailingZerosRange(APInt lower, APInt upper)
	{
		int bitWidth = lower.Width;
		if ((lower + APInt(lower.Width, 1)) == upper)
			return ConstantRange(APInt(bitWidth, (uint64)lower.CountTrailingZeros()));
		if (lower.IsZero)
			return ConstantRange(APInt.Zero(bitWidth), APInt(bitWidth, (uint64)(bitWidth + 1)));

		// Calculate longest common prefix.
		int lcpLength = (lower ^ (upper - APInt(upper.Width, 1))).CountLeadingZeros();
		// If Lower is {LCP, 000...}, the maximum is Lower.countr_zero().
		// Otherwise, the maximum is BitWidth - LCPLength - 1 ({LCP, 100...}).
		return ConstantRange(APInt.Zero(bitWidth), APInt(bitWidth, (uint64)(Math.Max((bitWidth - lcpLength) - 1, lower.CountTrailingZeros()) + 1)));
	}

	static ConstantRange GetUnsignedPopCountRange(APInt lower, APInt upper)
	{
		int bitWidth = lower.Width;
		if ((lower + APInt(lower.Width, 1)) == upper)
			return ConstantRange(APInt(bitWidth, (uint64)lower.PopCount()));

		let max = upper - APInt(upper.Width, 1);
		// Calculate longest common prefix.
		int lcpLength = (lower ^ max).CountLeadingZeros();
		int lcpPopCount = lower.GetHiBits(lcpLength).PopCount();
		// If Lower is {LCP, 000...}, the minimum is the popcount of LCP.
		// Otherwise, the minimum is the popcount of LCP + 1.
		int minBits = lcpPopCount + ((lower.CountTrailingZeros() < (bitWidth - lcpLength)) ? 1 : 0);
		// If Max is {LCP, 111...}, the maximum is the popcount of LCP + (BitWidth -
		// length of LCP).
		// Otherwise, the minimum is the popcount of LCP + (BitWidth -
		// length of LCP - 1).
		int maxBits = (lcpPopCount + (bitWidth - lcpLength)) - ((max.CountTrailingOnes() < (bitWidth - lcpLength)) ? 1 : 0);
		return ConstantRange(APInt(bitWidth, (uint64)minBits), APInt(bitWidth, (uint64)(maxBits + 1)));
	}

	/// Parse out a conservative ConstantRange from !range metadata.
	///
	/// E.g. if RangeMD is !{i32 0, i32 10, i32 15, i32 20} then return [0, 20).
	public static ConstantRange GetConstantRangeFromMetadata(MDNode ranges)
	{
		int numRanges = ranges.mOperands.Count / 2;

		let firstLow = (ConstantInt)((ValueAsMetadata)ranges.mOperands[0]).mValue;
		let firstHigh = (ConstantInt)((ValueAsMetadata)ranges.mOperands[1]).mValue;

		var cr = ConstantRange(firstLow.mValue, firstHigh.mValue);

		for (int i = 1; i < numRanges; i++)
		{
			let low = (ConstantInt)((ValueAsMetadata)ranges.mOperands[(2 * i) + 0]).mValue;
			let high = (ConstantInt)((ValueAsMetadata)ranges.mOperands[(2 * i) + 1]).mValue;

			// Note: unionWith will potentially create a range that contains values not
			// contained in any of the original N ranges.
			cr = cr.UnionWith(ConstantRange(low.mValue, high.mValue));
		}

		return cr;
	}

	public override void ToString(String strBuffer)
	{
		if (IsFullSet)
			strBuffer.Append("full-set");
		else if (IsEmptySet)
			strBuffer.Append("empty-set");
		else
			strBuffer.AppendF($"[{Lower},{Upper})");
	}
}
