// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/KnownFPClass.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Analysis;

namespace BeefLLVM.Support;

struct KnownFPClass
{
	public const FPClassTest cOrderedLessThanZeroMask = .NegSubnormal | .NegNormal | .NegInf;
	public const FPClassTest cOrderedGreaterThanZeroMask = .PosSubnormal | .PosNormal | .PosInf;

	/// Floating-point classes the value could be one of.
	public FPClassTest mKnownFPClasses = .All;
	/// std::nullopt if the sign bit is unknown, true if the sign bit is
	/// definitely set or false if the sign bit is definitely unset.
	public bool? mSignBit;

	public static bool operator==(KnownFPClass a, KnownFPClass b) => (a.mKnownFPClasses == b.mKnownFPClasses) && (a.mSignBit == b.mSignBit);

	/// What is known when the value is either of the two.
	public static KnownFPClass operator|(KnownFPClass lhs, KnownFPClass rhs)
	{
		var result = lhs;
		result |= rhs;
		return result;
	}

	public this(FPClassTest known = .All, bool? sign = null)
	{
		mKnownFPClasses = known;
		mSignBit = sign;
	}

	/// Return true if it's known this can never be one of the mask entries.
	public bool IsKnownNever(FPClassTest mask)
	{
		return (mKnownFPClasses & mask) == .None;
	}

	public bool IsKnownAlways(FPClassTest mask)
	{
		return IsKnownNever(~mask);
	}

	public bool IsUnknown => (mKnownFPClasses == .All) && (!mSignBit.HasValue);

	/// Return true if it's known this can never be a nan.
	public bool IsKnownNeverNaN => IsKnownNever(.NaN);

	/// Return true if it's known this must always be a nan.
	public bool IsKnownAlwaysNaN => IsKnownAlways(.NaN);

	/// Return true if it's known this can never be an infinity.
	public bool IsKnownNeverInfinity => IsKnownNever(.Inf);

	/// Return true if it's known this can never be an infinity or nan
	public bool IsKnownNeverInfOrNaN => IsKnownNever(FPClassTest.Inf | FPClassTest.NaN);

	/// Return true if it's known this can never be +infinity.
	public bool IsKnownNeverPosInfinity => IsKnownNever(.PosInf);

	/// Return true if it's known this can never be -infinity.
	public bool IsKnownNeverNegInfinity => IsKnownNever(.NegInf);

	/// Return true if it's known this can never be a subnormal
	public bool IsKnownNeverSubnormal => IsKnownNever(.Subnormal);

	/// Return true if it's known this can never be a positive subnormal
	public bool IsKnownNeverPosSubnormal => IsKnownNever(.PosSubnormal);

	/// Return true if it's known this can never be a negative subnormal
	public bool IsKnownNeverNegSubnormal => IsKnownNever(.NegSubnormal);

	/// Return true if it's known this can never be a zero. This means a literal
	/// [+-]0, and does not include denormal inputs implicitly treated as [+-]0.
	public bool IsKnownNeverZero => IsKnownNever(.Zero);

	/// Return true if it's known this can never be a literal positive zero.
	public bool IsKnownNeverPosZero => IsKnownNever(.PosZero);

	/// Return true if it's known this can never be a negative zero. This means a
	/// literal -0 and does not include denormal inputs implicitly treated as -0.
	public bool IsKnownNeverNegZero => IsKnownNever(.NegZero);

	/// Return true if we can prove that the analyzed floating-point value is
	/// either NaN or never less than -0.0.
	///
	///      NaN --> true
	///       +0 --> true
	///       -0 --> true
	///   x > +0 --> true
	///   x < -0 --> false
	public bool CannotBeOrderedLessThanZero => IsKnownNever(cOrderedLessThanZeroMask);

	/// Return true if we can prove that the analyzed floating-point value is
	/// either NaN or never greater than -0.0.
	///      NaN --> true
	///       +0 --> true
	///       -0 --> true
	///   x > +0 --> false
	///   x < -0 --> true
	public bool CannotBeOrderedGreaterThanZero => IsKnownNever(cOrderedGreaterThanZeroMask);

	/// Return true if it's know this can never be a negative value or a logical
	/// 0.
	///
	///      NaN --> true
	///  x >= -0 --> false
	///     nsub --> true if mode is ieee, false otherwise.
	///   x < -0 --> true
	public bool CannotBeOrderedGreaterEqZero(DenormalMode mode)
	{
		return IsKnownNever(.Positive) && IsKnownNeverLogicalNegZero(mode);
	}

	public KnownFPClass IntersectWith(KnownFPClass rhs) mut
	{
		return KnownFPClass(~((~mKnownFPClasses) & (~rhs.mKnownFPClasses)), (mSignBit == rhs.mSignBit) ? mSignBit : null);
	}

	public void operator|=(KnownFPClass rhs) mut
	{
		mKnownFPClasses = mKnownFPClasses | rhs.mKnownFPClasses;

		if (mSignBit != rhs.mSignBit)
			mSignBit = null;
	}

	public void KnownNot(FPClassTest ruleOut) mut
	{
		mKnownFPClasses = mKnownFPClasses & (~ruleOut);
		if (IsKnownNever(.NaN) && (!mSignBit.HasValue))
		{
			if (IsKnownNever(.Negative))
				mSignBit = false;
			else if (IsKnownNever(.Positive))
				mSignBit = true;
		}
	}

	public void Fneg() mut
	{
		mKnownFPClasses = FPClasses.Fneg(mKnownFPClasses);
		if (mSignBit.HasValue)
			mSignBit = !mSignBit.Value;
	}

	public void Fabs() mut
	{
		if ((mKnownFPClasses & FPClassTest.NegZero) != 0)
			mKnownFPClasses |= FPClassTest.PosZero;

		if ((mKnownFPClasses & FPClassTest.NegInf) != 0)
			mKnownFPClasses |= FPClassTest.PosInf;

		if ((mKnownFPClasses & FPClassTest.NegSubnormal) != 0)
			mKnownFPClasses |= FPClassTest.PosSubnormal;

		if ((mKnownFPClasses & FPClassTest.NegNormal) != 0)
			mKnownFPClasses |= FPClassTest.PosNormal;

		SignBitMustBeZero();
	}
	public enum MinMaxKind
	{
		// Enum of min/max intrinsics to avoid dependency on IR.
		Minimum,
		Maximum,
		Minimumnum,
		Maximumnum,
		Minnum,
		Maxnum
	}

	// Special case of fmul x, x.
	public static KnownFPClass Square(KnownFPClass src, DenormalMode mode = DenormalMode.Dynamic())
	{
		var known = KnownFPClass.Fmul(src, src, mode);

		// X * X is always non-negative or a NaN.
		known.KnownNot(.Negative);
		return known;
	}

	/// Return true if the sign bit must be 0, ignoring the sign of nans.
	public bool SignBitIsZeroOrNaN()
	{
		return IsKnownNever(.Negative);
	}

	/// Assume the sign bit is zero.
	public void SignBitMustBeZero() mut
	{
		mKnownFPClasses &= FPClassTest.Positive | FPClassTest.NaN;
		mSignBit = false;
	}

	/// Assume the sign bit is one.
	public void SignBitMustBeOne() mut
	{
		mKnownFPClasses &= FPClassTest.Negative | FPClassTest.NaN;
		mSignBit = true;
	}

	public void Copysign(KnownFPClass sign) mut
	{
		// Don't know anything about the sign of the source. Expand the possible set
		// to its opposite sign pair.
		if ((mKnownFPClasses & FPClassTest.Zero) != 0)
			mKnownFPClasses |= FPClassTest.Zero;
		if ((mKnownFPClasses & FPClassTest.Subnormal) != 0)
			mKnownFPClasses |= FPClassTest.Subnormal;
		if ((mKnownFPClasses & FPClassTest.Normal) != 0)
			mKnownFPClasses |= FPClassTest.Normal;
		if ((mKnownFPClasses & FPClassTest.Inf) != 0)
			mKnownFPClasses |= FPClassTest.Inf;

		// Sign bit is exactly preserved even for nans.
		mSignBit = sign.mSignBit;

		// Clear sign bits based on the input sign mask.
		if (sign.IsKnownNever(FPClassTest.Positive | FPClassTest.NaN) || (mSignBit.HasValue && mSignBit.Value))
			mKnownFPClasses &= FPClassTest.Negative | FPClassTest.NaN;
		if (sign.IsKnownNever(FPClassTest.Negative | FPClassTest.NaN) || (mSignBit.HasValue && (!mSignBit.Value)))
			mKnownFPClasses &= FPClassTest.Positive | FPClassTest.NaN;
	}

	// Propagate knowledge that a non-NaN source implies the result can also not
	// be a NaN. For unconstrained operations, signaling nans are not guaranteed
	// to be quieted but cannot be introduced.
	public void PropagateNaN(KnownFPClass src, bool preserveSign = false) mut
	{
		if (src.IsKnownNever(.NaN))
		{
			KnownNot(.NaN);
			if (preserveSign)
				mSignBit = src.mSignBit;
		}
		else if (src.IsKnownNever(.SNaN))
			KnownNot(.SNaN);
	}

	public void ResetAll() mut
	{
		this = KnownFPClass();
	}

	//
	// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
	// See https://llvm.org/LICENSE.txt for license information.
	// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
	//
	//
	// This file contains a class for representing known fpclasses used by
	// computeKnownFPClass.
	//
	public this(APFloat c)
	{
		mKnownFPClasses = FPClasses.Classify(c);
		mSignBit = c.IsNegative;
	}

	/// Return true if it's known this can never be interpreted as a zero. This
	/// extends isKnownNeverZero to cover the case where the assumed
	/// floating-point mode for the function interprets denormals as zero.
	public bool IsKnownNeverLogicalZero(DenormalMode mode)
	{
		return IsKnownNeverZero && (IsKnownNeverSubnormal || InputDenormalIsIEEE(mode));
	}

	/// Return true if it's known this can never be interpreted as a negative
	/// zero.
	public bool IsKnownNeverLogicalNegZero(DenormalMode mode)
	{
		return IsKnownNeverNegZero && (IsKnownNeverNegSubnormal || InputDenormalIsIEEEOrPosZero(mode));
	}

	/// Return true if it's known this can never be interpreted as a positive
	/// zero.
	public bool IsKnownNeverLogicalPosZero(DenormalMode mode)
	{
		if (!IsKnownNeverPosZero)
			return false;

		// If we know there are no denormals, nothing can be flushed to zero.
		if (IsKnownNeverSubnormal)
			return true;

		switch (mode.mInput)
		{
		case .IEEE:
			return true;
		case .PreserveSign:
			// Negative subnormal won't flush to +0
			return IsKnownNeverPosSubnormal;
		default:
			// Both positive and negative subnormal could flush to +0
			return false;
		}

		Runtime.FatalError("covered switch over denormal mode");
	}

	/// Propagate knowledge from a source value that could be a denormal or
	/// zero. We have to be conservative since output flushing is not guaranteed,
	/// so known-never-zero may not hold.
	///
	/// This assumes a copy-like operation and will replace any currently known
	/// information.
	public void PropagateDenormal(KnownFPClass src, DenormalMode mode) mut
	{
		mKnownFPClasses = src.mKnownFPClasses;
		// If we aren't assuming the source can't be a zero, we don't have to check if
		// a denormal input could be flushed.
		if ((!src.IsKnownNeverPosZero) && (!src.IsKnownNeverNegZero))
			return;

		// If we know the input can't be a denormal, it can't be flushed to 0.
		if (src.IsKnownNeverSubnormal)
			return;

		if ((!src.IsKnownNeverPosSubnormal) && (mode != DenormalMode.IEEE()))
			mKnownFPClasses |= FPClassTest.PosZero;

		if ((!src.IsKnownNeverNegSubnormal) && (mode != DenormalMode.IEEE()))
		{
			if (mode != DenormalMode.PositiveZero())
				mKnownFPClasses |= FPClassTest.NegZero;

			if ((mode.mInput == .PositiveZero) || (mode.mOutput == .PositiveZero) || (mode.mInput == .Dynamic) || (mode.mOutput == .Dynamic))
				mKnownFPClasses |= FPClassTest.PosZero;
		}
	}

	public static KnownFPClass MinMaxLike(KnownFPClass lhs_, KnownFPClass rhs_, MinMaxKind kind, DenormalMode mode = DenormalMode.Dynamic())
	{
		var knownLHS = lhs_;
		var knownRHS = rhs_;

		bool neverNaN = knownLHS.IsKnownNeverNaN || knownRHS.IsKnownNeverNaN;
		var known = knownLHS | knownRHS;

		// If either operand is not NaN, the result is not NaN.
		if (neverNaN && ((kind == .Minnum) || (kind == .Maxnum) || (kind == .Minimumnum) || (kind == .Maximumnum)))
			known.KnownNot(.NaN);

		if ((kind == .Maxnum) || (kind == .Maximumnum))
		{
			// If at least one operand is known to be positive, the result must be
			// positive.
			if ((knownLHS.CannotBeOrderedLessThanZero && knownLHS.IsKnownNeverNaN) ||
				(knownRHS.CannotBeOrderedLessThanZero && knownRHS.IsKnownNeverNaN))
				known.KnownNot(cOrderedLessThanZeroMask);
		}
		else if (kind == .Maximum)
		{
			// If at least one operand is known to be positive, the result must be
			// positive.
			if (knownLHS.CannotBeOrderedLessThanZero || knownRHS.CannotBeOrderedLessThanZero)
				known.KnownNot(cOrderedLessThanZeroMask);
		}
		else if ((kind == .Minnum) || (kind == .Minimumnum))
		{
			// If at least one operand is known to be negative, the result must be
			// negative.
			if ((knownLHS.CannotBeOrderedGreaterThanZero && knownLHS.IsKnownNeverNaN) ||
				(knownRHS.CannotBeOrderedGreaterThanZero && knownRHS.IsKnownNeverNaN))
				known.KnownNot(cOrderedGreaterThanZeroMask);
		}
		else if (kind == .Minimum)
		{
			// If at least one operand is known to be negative, the result must be
			// negative.
			if (knownLHS.CannotBeOrderedGreaterThanZero || knownRHS.CannotBeOrderedGreaterThanZero)
				known.KnownNot(cOrderedGreaterThanZeroMask);
		}
		else
			Runtime.FatalError("unhandled intrinsic");

		// Fixup zero handling if denormals could be returned as a zero.
		//
		// As there's no spec for denormal flushing, be conservative with the
		// treatment of denormals that could be flushed to zero. For older
		// subtargets on AMDGPU the min/max instructions would not flush the
		// output and return the original value.
		//
		if (((known.mKnownFPClasses & FPClassTest.Zero) != .None) && (!known.IsKnownNeverSubnormal))
		{
			if (mode != DenormalMode.IEEE())
				known.mKnownFPClasses |= FPClassTest.Zero;
		}

		if (known.IsKnownNeverNaN)
		{
			if (knownLHS.mSignBit.HasValue && knownRHS.mSignBit.HasValue && (knownLHS.mSignBit.Value == knownRHS.mSignBit.Value))
			{
				if (knownLHS.mSignBit.Value)
					known.SignBitMustBeOne();
				else
					known.SignBitMustBeZero();
			}
			else if (((kind == .Maximum) || (kind == .Minimum) || (kind == .Maximumnum) || (kind == .Minimumnum)) ||
				((knownLHS.IsKnownNeverNegZero || knownRHS.IsKnownNeverPosZero) && (knownLHS.IsKnownNeverPosZero || knownRHS.IsKnownNeverNegZero)))
			{
				// FIXME: Should be using logical zero versions
				// Don't take sign bit from NaN operands.
				if (!knownLHS.IsKnownNeverNaN)
					knownLHS.mSignBit = null;
				if (!knownRHS.IsKnownNeverNaN)
					knownRHS.mSignBit = null;
				if (((kind == .Maximum) || (kind == .Maximumnum) || (kind == .Maxnum)) &&
					((knownLHS.mSignBit == false) || (knownRHS.mSignBit == false)))
					known.SignBitMustBeZero();
				else if (((kind == .Minimum) || (kind == .Minimumnum) || (kind == .Minnum)) &&
					((knownLHS.mSignBit == true) || (knownRHS.mSignBit == true)))
					known.SignBitMustBeOne();
			}
		}

		return known;
	}

	/// Apply the canonicalize intrinsic to this value. This is essentially a
	/// stronger form of propagateCanonicalizingSrc.
	public static KnownFPClass Canonicalize(KnownFPClass knownSrc, DenormalMode denormMode = DenormalMode.Dynamic())
	{
		var known = KnownFPClass();

		// This is essentially a stronger form of
		// propagateCanonicalizingSrc. Other "canonicalizing" operations don't
		// actually have an IR canonicalization guarantee.
		// Canonicalize may flush denormals to zero, so we have to consider the
		// denormal mode to preserve known-not-0 knowledge.
		known.mKnownFPClasses = (knownSrc.mKnownFPClasses | FPClassTest.Zero) | FPClassTest.QNaN;

		// Stronger version of propagateNaN
		// Canonicalize is guaranteed to quiet signaling nans.
		if (knownSrc.IsKnownNeverNaN)
			known.KnownNot(.NaN);
		else
			known.KnownNot(.SNaN);

		// FIXME: Missing check of IEEE like types.
		// If the parent function flushes denormals, the canonical output cannot be a
		// denormal.
		if (denormMode == DenormalMode.IEEE())
		{
			if (knownSrc.IsKnownNever(.PosZero))
				known.KnownNot(.PosZero);
			if (knownSrc.IsKnownNever(.NegZero))
				known.KnownNot(.NegZero);
			return known;
		}

		if (denormMode.InputsAreZero || denormMode.OutputsAreZero)
			known.KnownNot(.Subnormal);

		if (denormMode == DenormalMode.PreserveSign())
		{
			if (knownSrc.IsKnownNever(FPClassTest.PosZero | FPClassTest.PosSubnormal))
				known.KnownNot(.PosZero);
			if (knownSrc.IsKnownNever(FPClassTest.NegZero | FPClassTest.NegSubnormal))
				known.KnownNot(.NegZero);
			return known;
		}

		if ((denormMode.mInput == .PositiveZero) || ((denormMode.mOutput == .PositiveZero) && (denormMode.mInput == .IEEE)))
			known.KnownNot(.NegZero);

		return known;
	}

	/// Report known values for fmul
	public static KnownFPClass Fmul(KnownFPClass knownLHS, KnownFPClass knownRHS, DenormalMode mode = DenormalMode.Dynamic())
	{
		var known = KnownFPClass();

		// xor sign bit.
		if ((knownLHS.IsKnownNever(.Negative) && knownRHS.IsKnownNever(.Negative)) ||
			(knownLHS.IsKnownNever(.Positive) && knownRHS.IsKnownNever(.Positive)))
			known.KnownNot(.Negative);

		if ((knownLHS.IsKnownNever(.Positive) && knownRHS.IsKnownNever(.Negative)) ||
			(knownLHS.IsKnownNever(.Negative) && knownRHS.IsKnownNever(.Positive)))
			known.KnownNot(.Positive);

		// inf * anything => inf or nan
		if (knownLHS.IsKnownAlways(FPClassTest.Inf | FPClassTest.NaN) || knownRHS.IsKnownAlways(FPClassTest.Inf | FPClassTest.NaN))
			known.KnownNot((FPClassTest.Normal | FPClassTest.Subnormal) | FPClassTest.Zero);

		// 0 * anything => 0 or nan
		if (knownRHS.IsKnownAlways(FPClassTest.Zero | FPClassTest.NaN) || knownLHS.IsKnownAlways(FPClassTest.Zero | FPClassTest.NaN))
			known.KnownNot((FPClassTest.Normal | FPClassTest.Subnormal) | FPClassTest.Inf);

		// +/-0 * +/-inf = nan
		if ((knownLHS.IsKnownAlways(FPClassTest.Zero | FPClassTest.NaN) && knownRHS.IsKnownAlways(FPClassTest.Inf | FPClassTest.NaN)) ||
			(knownLHS.IsKnownAlways(FPClassTest.Inf | FPClassTest.NaN) && knownRHS.IsKnownAlways(FPClassTest.Zero | FPClassTest.NaN)))
			known.KnownNot(~FPClassTest.NaN);

		if ((!knownLHS.IsKnownNeverNaN) || (!knownRHS.IsKnownNeverNaN))
			return known;

		if (knownLHS.mSignBit.HasValue && knownRHS.mSignBit.HasValue)
		{
			if (knownLHS.mSignBit.Value == knownRHS.mSignBit.Value)
				known.SignBitMustBeZero();
			else
				known.SignBitMustBeOne();
		}

		// If 0 * +/-inf produces NaN.
		if ((knownRHS.IsKnownNeverInfinity || knownLHS.IsKnownNeverLogicalZero(mode)) &&
			(knownLHS.IsKnownNeverInfinity || knownRHS.IsKnownNeverLogicalZero(mode)))
			known.KnownNot(.NaN);

		return known;
	}

	/// Report known values for exp, exp2 and exp10.
	public static KnownFPClass Exp(KnownFPClass knownSrc)
	{
		var known = KnownFPClass();
		known.KnownNot(.Negative);

		known.PropagateNaN(knownSrc);

		if (knownSrc.CannotBeOrderedLessThanZero)
		{
			// If the source is positive this cannot underflow.
			known.KnownNot(.PosZero);

			// Cannot introduce denormal values.
			known.KnownNot(.PosSubnormal);
		}

		// If the source is negative, this cannot overflow to infinity.
		if (knownSrc.CannotBeOrderedGreaterThanZero)
			known.KnownNot(.PosInf);

		return known;
	}

	/// Report known classes if \p Src is evaluated through a potentially
	/// canonicalizing operation. We can assume signaling nans will not be
	/// introduced, but cannot assume a denormal will be flushed under FTZ/DAZ.
	///
	/// This assumes a copy-like operation and will replace any currently known
	/// information.
	public void PropagateCanonicalizingSrc(KnownFPClass src, DenormalMode mode) mut
	{
		PropagateDenormal(src, mode);
		PropagateNaN(src, true);
	}

	/// Propagate known class for log/log2/log10
	public static KnownFPClass Log(KnownFPClass knownSrc, DenormalMode mode = DenormalMode.Dynamic())
	{
		var known = KnownFPClass();
		known.KnownNot(.NegZero);

		if (knownSrc.IsKnownNeverPosInfinity)
			known.KnownNot(.PosInf);

		if (knownSrc.IsKnownNeverNaN && knownSrc.CannotBeOrderedLessThanZero)
			known.KnownNot(.NaN);

		if (knownSrc.IsKnownNeverLogicalZero(mode))
			known.KnownNot(.NegInf);

		return known;
	}

	/// Propagate known class for sqrt
	public static KnownFPClass Sqrt(KnownFPClass knownSrc, DenormalMode mode = DenormalMode.Dynamic())
	{
		var known = KnownFPClass();
		known.KnownNot(.PosSubnormal);

		if (knownSrc.IsKnownNeverPosInfinity)
			known.KnownNot(.PosInf);
		if (knownSrc.IsKnownNever(.SNaN))
			known.KnownNot(.SNaN);

		// Any negative value besides -0 returns a nan.
		if (knownSrc.IsKnownNeverNaN && knownSrc.CannotBeOrderedLessThanZero)
			known.KnownNot(.NaN);

		// The only negative value that can be returned is -0 for -0 inputs.
		known.KnownNot((FPClassTest.NegInf | FPClassTest.NegSubnormal) | FPClassTest.NegNormal);

		// If the input denormal mode could be PreserveSign, a negative
		// subnormal input could produce a negative zero output.
		if (knownSrc.IsKnownNeverLogicalNegZero(mode))
			known.KnownNot(.NegZero);

		return known;
	}

	/// Propagate known class for fpext.
	public static KnownFPClass Fpext(KnownFPClass knownSrc, FloatKind dstTy, FloatKind srcTy)
	{
		// Infinity, nan and zero propagate from source.
		var known = knownSrc;

		// All subnormal inputs should be in the normal range in the result type.
		if (FloatKind.IsRepresentableAsNormalIn(srcTy, dstTy))
		{
			if ((known.mKnownFPClasses & FPClassTest.PosSubnormal) != 0)
				known.mKnownFPClasses |= FPClassTest.PosNormal;
			if ((known.mKnownFPClasses & FPClassTest.NegSubnormal) != 0)
				known.mKnownFPClasses |= FPClassTest.NegNormal;
			known.KnownNot(.Subnormal);
		}

		// Sign bit of a nan isn't guaranteed.
		if (!known.IsKnownNeverNaN)
			known.mSignBit = null;

		return known;
	}

	/// Propagate known class for rounding intrinsics (trunc, floor, ceil, rint,
	/// nearbyint, round, roundeven). This is trunc if \p IsTrunc. \p
	/// IsMultiUnitFPType if this is for a multi-unit floating-point type.
	public static KnownFPClass RoundToIntegral(KnownFPClass knownSrc, bool isTrunc, bool isMultiUnitFPType)
	{
		var known = KnownFPClass();

		// Integer results cannot be subnormal.
		known.KnownNot(.Subnormal);

		known.PropagateNaN(knownSrc, true);

		// Pass through infinities, except PPC_FP128 is a special case for
		// intrinsics other than trunc.
		if (isTrunc || (!isMultiUnitFPType))
		{
			if (knownSrc.IsKnownNeverPosInfinity)
				known.KnownNot(.PosInf);
			if (knownSrc.IsKnownNeverNegInfinity)
				known.KnownNot(.NegInf);
		}

		// Negative round ups to 0 produce -0
		if (knownSrc.IsKnownNever(.PosFinite))
			known.KnownNot(.PosFinite);
		if (knownSrc.IsKnownNever(.NegFinite))
			known.KnownNot(.NegFinite);

		return known;
	}
	/// Return true if it's possible to assume IEEE treatment of input denormals in
	/// F for Val.
	static bool InputDenormalIsIEEE(DenormalMode mode)
	{
		return mode.mInput == .IEEE;
	}

	static bool InputDenormalIsIEEEOrPosZero(DenormalMode mode)
	{
		return (mode.mInput == .IEEE) || (mode.mInput == .PositiveZero);
	}
}

