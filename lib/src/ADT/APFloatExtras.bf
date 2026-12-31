// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of further parts of llvm/include/llvm/ADT/APFloat.h and llvm/lib/Support/APFloat.cpp
using System;

namespace BeefLLVM.ADT;

extension APFloat
{
	public bool IsNormal => IsFinite && !IsZero && !IsDenormal;
	public bool IsInteger => IsFinite && (RoundToIntegral(.TowardZero) == this);
	public bool IsNegZero => IsZero && IsNegative;
	public bool IsPosZero => IsZero && !IsNegative;
	public bool IsPosInfinity => IsInfinity && !IsNegative;
	public bool IsNegInfinity => IsInfinity && IsNegative;
	/// The neighbouring value towards +infinity, or towards -infinity. This value is not NaN.
	public APFloat Next(bool down)
	{
		if (IsZero)
			return Smallest(mKind, down);
		if (IsNegative == down)
			return IsInfinity ? this : Step(true);
		return IsInfinity ? Largest(mKind, IsNegative) : Step(false);
	}

	/// Moves by one unit in the last place away from zero, or towards it. The bit pattern counts through the exponents, except that x87 needs
	/// its integer bit adjusted.
	APFloat Step(bool away)
	{
		if (mKind.IsPair)
			Runtime.FatalError("neighbours of ppc_fp128 numbers are not supported yet");
		let one = APInt.One(mBits.Width);
		if (!mKind.HasExplicitIntegerBit)
			return .(mKind, away ? mBits + one : mBits - one);
		let low = mBits.Trunc(mKind.MantissaBits - 1);
		let high = mBits.LShr(mKind.MantissaBits);
		var mantissa = away ? low + APInt.One(low.Width) : low - APInt.One(low.Width);
		var head = high;
		if (away ? mantissa.IsZero : low.IsZero)
			head = away ? head + APInt.One(head.Width) : head - APInt.One(head.Width);
		// Without the exponent there is no integer bit.
		let isDenormal = head.Shl(1).Trunc(mKind.ExponentBits + 1).IsZero;
		return .(mKind, head.Shl(mKind.MantissaBits) | mantissa.ZExt(mBits.Width).WithBit(mKind.MantissaBits - 1, !isDenormal));
	}

	public bool IsSmallestNormalized => Abs() == SmallestNormalized(mKind);

	/// Turns a signaling NaN into a quiet one with the same payload.
	public APFloat MakeQuiet() => IsNaN ? Quieted() : this;

	public static APFloat FromValue(FloatKind kind, double value) => FromDouble(value).Convert(kind);
	public static APFloat One(FloatKind kind) => FromInt(kind, APInt.One(2), false);
	public static APFloat Smallest(FloatKind kind, bool sign = false)
	{
		let tiny = APFloat(kind, APInt.One(kind.SizeInBits));
		return sign ? -tiny : tiny;
	}
	public static APFloat SmallestNormalized(FloatKind kind, bool sign = false) => Pack(kind, sign, APInt.One(kind.Precision), kind.MinExponent);

	/// The nearest integer after rounding. A value out of range saturates and NaN gives zero.
	/// The result is exact only when it has the same value; negative zero is not exact.
	public APInt ConvertToInteger(int width, bool isUnsigned, RoundingMode mode, out bool isExact)
	{
		isExact = false;
		if (IsNaN)
			return APInt.Zero(width);
		if (IsFinite)
		{
			let rounded = RoundToIntegral(mode);
			if (rounded.ToInt(width, !isUnsigned) case .Ok(let value))
			{
				isExact = (rounded == this) && !(IsZero && IsNegative);
				return value;
			}
		}
		if (IsNegative)
			return isUnsigned ? APInt.Zero(width) : APInt.SignedMin(width);
		return isUnsigned ? APInt.AllOnes(width) : APInt.SignedMax(width);
	}

	public double ToDouble() => BitConverter.Convert<uint64, double>(Convert(.Double).mBits.ZExtValue);

	/// Equal to a number that double can represent, including the sign of zero.
	public bool IsExactlyValue(double value) => FromDouble(value).Convert(mKind) == this;

	/// The exponent of the leading bit. Finite numbers other than zero only.
	public int Ilogb()
	{
		let value = Unpack();
		return value.mExp + value.mSig.ActiveBits - 1;
	}

	/// The reciprocal, when it is exact and neither it nor this number is denormal.
	public bool GetExactInverse(out APFloat inverse)
	{
		inverse = default;
		if (!IsFinite || IsZero || !Unpack().mSig.IsPowerOf2)
			return false;
		let reciprocal = One(mKind).Div(this);
		if (!reciprocal.IsNormal)
			return false;
		inverse = reciprocal;
		return true;
	}

	/// Splits into a fraction in [0.5, 1) and a power of two.
	public APFloat Frexp(out int exponent, RoundingMode mode = .NearestTiesToEven)
	{
		exponent = 0;
		if (!IsFinite || IsZero)
			return MakeQuiet();
		exponent = Ilogb() + 1;
		return Scalbn(-exponent, mode);
	}

	/// The logarithm if the absolute value is a power of two, or int32.MinValue.
	public int ExactLog2Abs()
	{
		if (!IsFinite || IsZero)
			return int32.MinValue;
		if (mKind.IsPair && !Low.IsZero)
			return int32.MinValue;
		return Unpack().mSig.IsPowerOf2 ? Ilogb() : int32.MinValue;
	}

	/// Multiplies with a power of two.
	public APFloat Scalbn(int exponent, RoundingMode mode = .NearestTiesToEven)
	{
		if (!IsFinite || IsZero)
			return MakeQuiet();
		let value = Unpack();
		// Beyond these limits the result is the same: zero or infinity.
		let limit = 4 * (mKind.MaxExponent + mKind.Precision);
		return Pack(mKind, value.mSign, value.mSig, value.mExp + Math.Clamp(exponent, -limit, limit), false, mode);
	}

	public static APFloat operator+(APFloat a, APFloat b) => a.Add(b);
	public static APFloat operator-(APFloat a, APFloat b) => a.Sub(b);
	public static APFloat operator*(APFloat a, APFloat b) => a.Mul(b);
	public static APFloat operator/(APFloat a, APFloat b) => a.Div(b);
	// Ordered comparisons, false for NaN.
	public static bool operator<(APFloat a, APFloat b) => a.Compare(b) == .Less;
	public static bool operator>(APFloat a, APFloat b) => a.Compare(b) == .Greater;
	public static bool operator<=(APFloat a, APFloat b) => (a.Compare(b) == .Less) || (a.Compare(b) == .Equal);
	public static bool operator>=(APFloat a, APFloat b) => (a.Compare(b) == .Greater) || (a.Compare(b) == .Equal);
	/// IEEE equality, where zeros of both signs are the same.
	public bool IsEqual(APFloat other) => Compare(other) == .Equal;

	// Minimum and maximum as in the intrinsics of the same names.

	public static APFloat MinNum(APFloat a, APFloat b)
	{
		if (a.IsSignaling)
			return a.MakeQuiet();
		if (b.IsSignaling)
			return b.MakeQuiet();
		return MinimumNum(a, b);
	}

	public static APFloat MaxNum(APFloat a, APFloat b)
	{
		if (a.IsSignaling)
			return a.MakeQuiet();
		if (b.IsSignaling)
			return b.MakeQuiet();
		return MaximumNum(a, b);
	}

	public static APFloat Minimum(APFloat a, APFloat b)
	{
		if (a.IsNaN)
			return a.MakeQuiet();
		if (b.IsNaN)
			return b.MakeQuiet();
		return MinimumNum(a, b);
	}

	public static APFloat Maximum(APFloat a, APFloat b)
	{
		if (a.IsNaN)
			return a.MakeQuiet();
		if (b.IsNaN)
			return b.MakeQuiet();
		return MaximumNum(a, b);
	}

	public static APFloat MinimumNum(APFloat a, APFloat b)
	{
		// Of two quiet NaNs the second one wins, as in upstream.
		if (a.IsNaN)
			return b.MakeQuiet();
		if (b.IsNaN)
			return a;
		if (a.IsZero && b.IsZero && (a.IsNegative != b.IsNegative))
			return a.IsNegative ? a : b;
		return (b < a) ? b : a;
	}

	public static APFloat MaximumNum(APFloat a, APFloat b)
	{
		if (a.IsNaN)
			return b.MakeQuiet();
		if (b.IsNaN)
			return a;
		if (a.IsZero && b.IsZero && (a.IsNegative != b.IsNegative))
			return a.IsNegative ? b : a;
		return (a < b) ? b : a;
	}

	/// The exponent has to be one of a normal number.
	public static APFloat PowerOfTwo(FloatKind kind, int exponent)
	{
		if (kind.IsPair)
			return Pair(PowerOfTwo(.Double, exponent));
		Runtime.Assert((exponent >= kind.MinExponent) && (exponent <= kind.MaxExponent), "power of two out of range");
		var bits = APInt(kind.SizeInBits, (uint64)(exponent + kind.MaxExponent)).Shl(kind.MantissaBits);
		if (kind.HasExplicitIntegerBit)
			bits = bits.WithBit(kind.MantissaBits - 1, true);
		return .(kind, bits);
	}
}
