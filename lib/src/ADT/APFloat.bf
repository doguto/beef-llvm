// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/APFloat.h and llvm/lib/Support/APFloat.cpp
using System;
using System.Diagnostics;
using BeefLLVM.Support;

namespace BeefLLVM.ADT;

/// The floating-point formats IR has types for.
enum FloatKind
{
	case Half;
	case BFloat;
	case Single;
	case Double;
	case X87Extended;
	case Quad;
	/// Only stored and printed; arithmetic on it is not implemented.
	case PPCDoubleDouble;

	public int SizeInBits
	{
		get
		{
			switch (this)
			{
			case .Half, .BFloat: return 16;
			case .Single: return 32;
			case .Double: return 64;
			case .X87Extended: return 80;
			case .Quad, .PPCDoubleDouble: return 128;
			}
		}
	}

	/// Significand bits, counting the integer bit.
	public int Precision
	{
		get
		{
			switch (this)
			{
			case .Half: return 11;
			case .BFloat: return 8;
			case .Single: return 24;
			case .Double: return 53;
			case .X87Extended: return 64;
			case .Quad: return 113;
			// Two doubles whose sum is the value. Upstream limits what they hold to twice the precision of double.
			case .PPCDoubleDouble: return 106;
			}
		}
	}

	public bool IsPair => this == .PPCDoubleDouble;
	/// The formats of IEEE 754 and those that differ only in their widths.
	public bool IsIEEELike => (this != .X87Extended) && !IsPair;
	public bool HasExplicitIntegerBit => this == .X87Extended;
	public int ExponentBits => IsPair ? 11 : SizeInBits - Precision - (HasExplicitIntegerBit ? 1 : 0);
	/// Stored significand bits.
	public int MantissaBits => HasExplicitIntegerBit ? Precision : Precision - 1;
	public int MaxExponent => (1 << (ExponentBits - 1)) - 1;
	/// The second double of a pair must not be denormal either.
	public int MinExponent => IsPair ? -969 : 1 - MaxExponent;
}

enum RoundingMode
{
	NearestTiesToEven,
	TowardZero,
	TowardPositive,
	TowardNegative,
	NearestTiesToAway,
	/// Whatever the environment says; not a mode to compute with.
	Dynamic
}

enum FloatCompare
{
	Less,
	Equal,
	Greater,
	Unordered
}

/// A floating-point value of a given format, held as its bit pattern.
///
/// Operations unpack to an exact integer significand and exponent, compute exactly, and round once in Pack.
/// Exception flags are not tracked. Bits wider than 64 follow APInt's arena lifetime.
struct APFloat
{
	public readonly FloatKind mKind;
	public readonly APInt mBits;

	/// sign * mSig * 2^mExp.
	struct Unpacked
	{
		public bool mSign;
		public APInt mSig;
		public int mExp;
	}

	public this(FloatKind kind, APInt bits)
	{
		Debug.Assert(bits.Width == kind.SizeInBits);
		mKind = kind;
		mBits = (kind == .X87Extended) ? CanonicalX87(bits) : bits;
	}

	/// Numbers whose integer bit does not go with the exponent are not valid. As upstream, those that lack it are NaNs, and
	/// denormals that have it are normal.
	static APInt CanonicalX87(APInt bits)
	{
		let exponent = bits.Extract(15, 64).ZExtValue;
		if ((exponent == 0) == !bits[63])
			return bits;
		if (exponent == 0)
			return bits.WithBit(64, true);
		return bits | APInt(80, 0x7FFF).Shl(64);
	}

	public static APFloat FromFloat(float value) => .(.Single, .(32, (uint64)BitConverter.Convert<float, uint32>(value)));
	public static APFloat FromDouble(double value) => .(.Double, .(64, BitConverter.Convert<double, uint64>(value)));

	static APFloat Assemble(FloatKind kind, bool sign, int biasedExp, APInt mantissa)
	{
		int size = kind.SizeInBits;
		APInt bits = mantissa.ZExt(size) | APInt(size, (uint64)biasedExp).Shl(kind.MantissaBits);
		return .(kind, sign ? bits.WithBit(size - 1, true) : bits);
	}

	public static APFloat Zero(FloatKind kind, bool sign = false) => kind.IsPair ? Pair(Zero(.Double, sign)) : .(kind, sign ? .SignedMin(kind.SizeInBits) : .Zero(kind.SizeInBits));

	static APInt IntegerBit(FloatKind kind) => kind.HasExplicitIntegerBit ? .SignedMin(kind.MantissaBits) : .Zero(kind.MantissaBits);

	public static APFloat Infinity(FloatKind kind, bool sign = false) => kind.IsPair ? Pair(Infinity(.Double, sign)) :
		Assemble(kind, sign, (1 << kind.ExponentBits) - 1, IntegerBit(kind));

	public static APFloat QuietNaN(FloatKind kind, bool sign = false) => kind.IsPair ? Pair(QuietNaN(.Double, sign)) :
		Assemble(kind, sign, (1 << kind.ExponentBits) - 1, IntegerBit(kind).WithBit(kind.Precision - 2, true));

	public static APFloat Largest(FloatKind kind, bool sign = false) => kind.IsPair ? LargestPair(sign) :
		Assemble(kind, sign, (1 << kind.ExponentBits) - 2, .AllOnes(kind.MantissaBits));

	// ---- Inspection ----

	public bool IsNegative => mKind.IsPair ? mBits[63] : mBits.IsNegative;
	int BiasedExponent => mKind.IsPair ? High.BiasedExponent : (int)mBits.Extract(mKind.ExponentBits, mKind.MantissaBits).ZExtValue;
	APInt Mantissa => mBits.Trunc(mKind.MantissaBits);
	/// The mantissa without x87's integer bit.
	APInt Fraction => mKind.IsPair ? High.Fraction : mBits.Trunc(mKind.Precision - 1);
	bool HasMaxExponent => BiasedExponent == (1 << mKind.ExponentBits) - 1;

	public bool IsInfinity => HasMaxExponent && Fraction.IsZero;
	public bool IsNaN => HasMaxExponent && !Fraction.IsZero;
	public bool IsSignaling => mKind.IsPair ? High.IsSignaling : IsNaN && !mBits[mKind.Precision - 2];
	public bool IsFinite => !HasMaxExponent;
	public bool IsZero => mKind.IsPair ? High.IsZero : mBits.Shl(1).IsZero;
	public bool IsDenormal => mKind.IsPair ? IsDenormalPair : (BiasedExponent == 0) && !IsZero;

	public static APFloat operator-(APFloat a) => a.mKind.IsPair ? Pair(-a.High, -a.Low) : .(a.mKind, a.mBits ^ .SignedMin(a.mBits.Width));
	public APFloat Abs() => IsNegative ? -this : this;
	public APFloat CopySign(APFloat sign) => (IsNegative != sign.IsNegative) ? -this : this;
	public APFloat Quieted() => mKind.IsPair ? Pair(High.Quieted(), Low) : .(mKind, mBits.WithBit(mKind.Precision - 2, true));

	/// Bit equality, unlike Compare: tells zeros apart and equates identical NaNs.
	public static bool operator==(APFloat a, APFloat b) => (a.mKind == b.mKind) && (a.mBits == b.mBits);
	public static bool operator!=(APFloat a, APFloat b) => !(a == b);

	Unpacked Unpack()
	{
		Debug.Assert(IsFinite);
		if (mKind.IsPair)
			return UnpackPair();
		int biased = BiasedExponent;
		APInt sig = Mantissa.ZExt(mKind.Precision);
		if ((biased != 0) && !mKind.HasExplicitIntegerBit)
			sig = sig.WithBit(mKind.Precision - 1, true);
		return .() { mSign = IsNegative, mSig = sig, mExp = Math.Max(biased, 1) - mKind.MaxExponent - (mKind.Precision - 1) };
	}

	// ---- Rounding ----

	/// Rounds sig * 2^exp, plus a positive amount smaller than one unit of sig when sticky.
	static APFloat Pack(FloatKind kind, bool sign, APInt sig, int exp, bool sticky = false, RoundingMode mode = .NearestTiesToEven)
	{
		if (sig.IsZero && !sticky)
			return Zero(kind, sign);
		let rounded = Round(kind, sign, sig, exp, sticky, mode, let unbiased);
		if (unbiased > kind.MaxExponent)
		{
			bool toInfinity = (mode == .NearestTiesToEven) || (mode == .NearestTiesToAway) ||
				(mode == (sign ? .TowardNegative : .TowardPositive));
			return toInfinity ? Infinity(kind, sign) : Largest(kind, sign);
		}
		if (kind.IsPair)
			return Split(sign, rounded, unbiased - (kind.Precision - 1));
		bool normal = rounded[kind.Precision - 1];
		return Assemble(kind, sign, normal ? unbiased + kind.MaxExponent : 0, rounded.ZExtOrTrunc(kind.MantissaBits));
	}

	/// The significand for the precision of kind. The weight of its leading bit is 2^unbiased.
	static APInt Round(FloatKind kind, bool sign, APInt sig, int exp, bool sticky, RoundingMode mode, out int unbiased)
	{
		int precision = kind.Precision;
		APInt value = sig;
		int lsb = exp;
		if (value.IsZero)
		{
			// Any value below every rounding boundary of the format will do.
			value = .(precision + 4, 1);
			lsb = kind.MinExponent - 2 * precision;
		}
		int msb = lsb + value.ActiveBits - 1;
		int targetLsb = Math.Max(msb, kind.MinExponent) - (precision - 1);
		int drop = targetLsb - lsb;
		APInt rounded;
		if (drop <= 0)
		{
			rounded = value.ZExtOrTrunc(Math.Max(value.Width, precision + 1)).Shl(-drop);
			if (sticky)
			{
				// Upscaling is only exact when nothing was lost; callers keep enough guard bits.
				Runtime.FatalError("APFloat.Pack needs guard bits below a sticky bit");
			}
		}
		else
		{
			int lost = Math.Min(drop, value.Width + 1);
			bool half = (lost <= value.Width) && value[lost - 1];
			bool below = sticky || (value.CountTrailingZeros() < lost - 1);
			rounded = value.ZExtOrTrunc(Math.Max(value.Width, precision + 2)).LShr(lost);
			bool up = false;
			switch (mode)
			{
			case .NearestTiesToEven: up = half && (below || rounded[0]);
			case .NearestTiesToAway: up = half;
			case .TowardZero:
			case .TowardPositive: up = !sign && (half || below);
			case .TowardNegative: up = sign && (half || below);
			case .Dynamic: Runtime.FatalError("APFloat cannot round in an unknown mode");
			}
			if (up)
				rounded = rounded + .One(rounded.Width);
			if (rounded.ActiveBits > precision)
			{
				rounded = rounded.LShr(1);
				targetLsb++;
			}
		}
		rounded = rounded.Trunc(precision);
		unbiased = targetLsb + precision - 1;
		return rounded;
	}

	/// Exact sum of two unpacked values, rounded.
	static APFloat AddUnpacked(FloatKind kind, Unpacked a, Unpacked b, RoundingMode mode)
	{
		Unpacked hi = a, lo = b;
		if (hi.mExp < lo.mExp)
			Swap!(hi, lo);
		if (lo.mSig.IsZero && hi.mSig.IsZero)
			return Zero(kind, (a.mSign == b.mSign) ? a.mSign : (mode == .TowardNegative));
		if (hi.mSig.IsZero)
			return Pack(kind, lo.mSign, lo.mSig, lo.mExp, false, mode);
		if (lo.mSig.IsZero)
			return Pack(kind, hi.mSign, hi.mSig, hi.mExp, false, mode);
		int guardBits = kind.Precision + 4;
		int gap = hi.mExp - lo.mExp;
		if (gap > lo.mSig.ActiveBits + guardBits)
		{
			// lo lies strictly inside the guard bits, so any nonzero value there rounds the same way.
			lo.mSig = .One(lo.mSig.Width);
			lo.mExp = hi.mExp - guardBits;
			gap = guardBits;
		}
		int width = Math.Max(hi.mSig.ActiveBits + gap, lo.mSig.ActiveBits) + 1;
		APInt hiSig = hi.mSig.ZExtOrTrunc(Math.Max(width, hi.mSig.Width)).Shl(gap).ZExtOrTrunc(width);
		APInt loSig = lo.mSig.ZExtOrTrunc(width);
		if (hi.mSign == lo.mSign)
			return Pack(kind, hi.mSign, hiSig + loSig, lo.mExp, false, mode);
		int order = hiSig.UCompare(loSig);
		if (order == 0)
			return Zero(kind, mode == .TowardNegative);
		return (order > 0) ? Pack(kind, hi.mSign, hiSig - loSig, lo.mExp, false, mode) :
			Pack(kind, lo.mSign, loSig - hiSig, lo.mExp, false, mode);
	}

	static bool PropagateNaN(APFloat a, APFloat b, out APFloat result)
	{
		result = a.IsNaN ? a.Quieted() : b.IsNaN ? b.Quieted() : a;
		return a.IsNaN || b.IsNaN;
	}

	// ---- Arithmetic ----

	public APFloat Add(APFloat rhs, RoundingMode mode = .NearestTiesToEven)
	{
		Debug.Assert(mKind == rhs.mKind);
		if (PropagateNaN(this, rhs, let nan))
			return nan;
		if (IsInfinity)
			return (rhs.IsInfinity && (IsNegative != rhs.IsNegative)) ? QuietNaN(mKind) : this;
		if (rhs.IsInfinity)
			return rhs;
		if (mKind.IsPair)
			return AddPairs(this, rhs, mode);
		return AddUnpacked(mKind, Unpack(), rhs.Unpack(), mode);
	}

	public APFloat Sub(APFloat rhs, RoundingMode mode = .NearestTiesToEven) => rhs.IsNaN ? Add(rhs, mode) : Add(-rhs, mode);

	static Unpacked MulExact(Unpacked a, Unpacked b)
	{
		int width = a.mSig.Width + b.mSig.Width;
		return .() { mSign = a.mSign != b.mSign, mSig = a.mSig.ZExt(width) * b.mSig.ZExt(width), mExp = a.mExp + b.mExp };
	}

	public APFloat Mul(APFloat rhs, RoundingMode mode = .NearestTiesToEven)
	{
		Debug.Assert(mKind == rhs.mKind);
		if (PropagateNaN(this, rhs, let nan))
			return nan;
		if (IsInfinity || rhs.IsInfinity)
			return (IsZero || rhs.IsZero) ? QuietNaN(mKind) : Infinity(mKind, IsNegative != rhs.IsNegative);
		if (mKind.IsPair)
			return MulPairs(this, rhs, mode);
		let product = MulExact(Unpack(), rhs.Unpack());
		return Pack(mKind, product.mSign, product.mSig, product.mExp, false, mode);
	}

	public APFloat Div(APFloat rhs, RoundingMode mode = .NearestTiesToEven)
	{
		Debug.Assert(mKind == rhs.mKind);
		if (PropagateNaN(this, rhs, let nan))
			return nan;
		bool sign = IsNegative != rhs.IsNegative;
		if (IsInfinity)
			return rhs.IsInfinity ? QuietNaN(mKind) : Infinity(mKind, sign);
		if (rhs.IsInfinity)
			return Zero(mKind, sign);
		if (rhs.IsZero)
			return IsZero ? QuietNaN(mKind) : Infinity(mKind, sign);
		let a = Unpack();
		let b = rhs.Unpack();
		if (a.mSig.IsZero)
			return Zero(mKind, sign);
		// A quotient of at least precision + 3 bits leaves room for the sticky bit.
		int shift = Math.Max(mKind.Precision + 3 + b.mSig.ActiveBits - a.mSig.ActiveBits, 0);
		int width = Math.Max(a.mSig.ActiveBits + shift, b.mSig.ActiveBits);
		width = Math.Max(width, mKind.Precision);
		APInt.UDivRem(a.mSig.ZExt(width).Shl(shift), b.mSig.ZExt(width), let quotient, let remainder);
		return Pack(mKind, sign, quotient, a.mExp - b.mExp - shift, !remainder.IsZero, mode);
	}

	/// C fmod: truncating division, sign of the dividend.
	public APFloat Rem(APFloat rhs)
	{
		Debug.Assert(mKind == rhs.mKind);
		if (PropagateNaN(this, rhs, let nan))
			return nan;
		if (IsInfinity || rhs.IsZero)
			return QuietNaN(mKind);
		if (rhs.IsInfinity || IsZero)
			return this;
		let a = Unpack();
		let b = rhs.Unpack();
		int exp = Math.Min(a.mExp, b.mExp);
		int width = Math.Max(a.mSig.Width + a.mExp - exp, b.mSig.Width + b.mExp - exp);
		let remainder = a.mSig.ZExt(width).Shl(a.mExp - exp).URem(b.mSig.ZExt(width).Shl(b.mExp - exp));
		return Pack(mKind, a.mSign, remainder, exp);
	}

	/// this * factor + addend with one rounding.
	public APFloat FusedMulAdd(APFloat factor, APFloat addend, RoundingMode mode = .NearestTiesToEven)
	{
		if (PropagateNaN(this, factor, var nan) || PropagateNaN(addend, addend, out nan))
			return nan;
		if (!IsFinite || !factor.IsFinite)
			return Mul(factor, mode).Add(addend, mode);
		if (!addend.IsFinite)
			return addend;
		return AddUnpacked(mKind, MulExact(Unpack(), factor.Unpack()), addend.Unpack(), mode);
	}

	public APFloat Sqrt()
	{
		if (IsNaN)
			return Quieted();
		if (IsZero || (IsInfinity && !IsNegative))
			return this;
		if (IsNegative)
			return QuietNaN(mKind);
		let a = Unpack();
		int shift = 2 * mKind.Precision + 6;
		if (((a.mExp - shift) & 1) != 0)
			shift++;
		let value = a.mSig.ZExt(a.mSig.Width + shift).Shl(shift);
		let root = value.SqrtFloor();
		return Pack(mKind, false, root, (a.mExp - shift) / 2, root * root != value);
	}

	public FloatCompare Compare(APFloat rhs)
	{
		Debug.Assert(mKind == rhs.mKind);
		if (IsNaN || rhs.IsNaN)
			return .Unordered;
		if (IsZero && rhs.IsZero)
			return .Equal;
		if (mKind.IsPair)
		{
			let order = High.Compare(rhs.High);
			return (order == .Equal) ? Low.Compare(rhs.Low) : order;
		}
		if (IsNegative != rhs.IsNegative)
			return IsNegative ? .Less : .Greater;
		int order = IsNegative ? rhs.mBits.UCompare(mBits) : mBits.UCompare(rhs.mBits);
		return (order < 0) ? .Less : (order > 0) ? .Greater : .Equal;
	}

	// ---- Conversion ----

	public APFloat Convert(FloatKind kind, RoundingMode mode = .NearestTiesToEven)
	{
		if (kind == mKind)
			return this;
		if (IsNaN)
		{
			if (mKind.IsPair)
				return High.Convert(kind);
			if (kind.IsPair)
				return Pair(Convert(.Double));
			// Keep the payload's most significant bits, and quiet the result.
			let fraction = Fraction;
			int width = Math.Max(fraction.Width, kind.Precision - 1);
			let moved = fraction.ZExt(width).Shl(width - fraction.Width).LShr(width - (kind.Precision - 1)).Trunc(kind.Precision - 1);
			let mantissa = moved.ZExt(kind.MantissaBits) | IntegerBit(kind);
			return Assemble(kind, IsNegative, (1 << kind.ExponentBits) - 1, mantissa).Quieted();
		}
		if (IsInfinity)
			return Infinity(kind, IsNegative);
		let value = Unpack();
		return Pack(kind, value.mSign, value.mSig, value.mExp, false, mode);
	}

	public static APFloat FromInt(FloatKind kind, APInt value, bool isSigned, RoundingMode mode = .NearestTiesToEven)
	{
		bool negative = isSigned && value.IsNegative;
		return Pack(kind, negative, negative ? -value : value, 0, false, mode);
	}

	/// Truncates toward zero. Fails when the result does not fit or the value is not finite.
	public Result<APInt> ToInt(int width, bool isSigned)
	{
		if (!IsFinite)
			return .Err;
		let value = Unpack();
		int msb = value.mExp + value.mSig.ActiveBits;
		if (value.mSig.IsZero || (msb <= 0))
			return APInt.Zero(width);
		if (msb > width)
			return .Err;
		int wide = Math.Max(value.mSig.Width, width) + 1;
		APInt magnitude = value.mSig.ZExt(wide);
		magnitude = (value.mExp >= 0) ? magnitude.Shl(value.mExp) : magnitude.LShr(-value.mExp);
		let result = value.mSign ? -magnitude : magnitude;
		if (isSigned ? !result.IsSignedIntN(width) : (value.mSign && !magnitude.IsZero))
			return .Err;
		return result.Trunc(width);
	}

	public APFloat RoundToIntegral(RoundingMode mode)
	{
		if (IsNaN)
			return Quieted();
		if (IsInfinity || IsZero)
			return this;
		let value = Unpack();
		if (value.mExp >= 0)
			return this;
		int drop = Math.Min(-value.mExp, value.mSig.Width + 1);
		bool half = (drop <= value.mSig.Width) && value.mSig[drop - 1];
		bool below = value.mSig.CountTrailingZeros() < drop - 1;
		APInt whole = value.mSig.LShr(drop).ZExt(value.mSig.Width + 1);
		bool up = false;
		switch (mode)
		{
		case .NearestTiesToEven: up = half && (below || whole[0]);
		case .NearestTiesToAway: up = half;
		case .TowardZero:
		case .TowardPositive: up = !value.mSign && (half || below);
		case .TowardNegative: up = value.mSign && (half || below);
		case .Dynamic: Runtime.FatalError("APFloat cannot round in an unknown mode");
		}
		if (up)
			whole = whole + .One(whole.Width);
		return Pack(mKind, value.mSign, whole, 0);
	}

	static APInt IntPower(int width, uint64 powerBase, int exponent)
	{
		APInt result = .One(width);
		APInt square = .(width, powerBase);
		for (int n = exponent; n > 0; n >>= 1)
		{
			if ((n & 1) != 0)
				result = result * square;
			if (n > 1)
				square = square * square;
		}
		return result;
	}

	/// Parses digits[.digits](p|P)[+-]digits, where the digits before the exponent are hexadecimal.
	static Result<APFloat> ParseHex(FloatKind kind, bool sign, StringView str, RoundingMode mode)
	{
		int exponentPos = str.IndexOf('p');
		if (exponentPos < 0)
			exponentPos = str.IndexOf('P');
		if (exponentPos < 0)
			return .Err;
		let digits = scope String();
		int exponent = 0;
		bool sawPoint = false;
		for (let c in str.Substring(0, exponentPos).RawChars)
		{
			if ((c == '.') && !sawPoint)
				sawPoint = true;
			else if ((StringExtras.DigitValue(c) >= 0) && (StringExtras.DigitValue(c) < 16))
			{
				digits.Append(c);
				if (sawPoint)
					exponent -= 4;
			}
			else
				return .Err;
		}
		if (digits.IsEmpty)
			return .Err;
		let power = Try!(int32.Parse(str.Substring(exponentPos + 1)));
		let significand = Try!(APInt.Parse(digits.Length * 4, digits, 16));
		return significand.IsZero ? Zero(kind, sign) : Pack(kind, sign, significand, exponent + power, false, mode);
	}

	/// Parses [+-]digits[.digits][(e|E)[+-]digits], correctly rounded, or a number with the prefix 0x as ParseHex.
	public static Result<APFloat> Parse(FloatKind kind, StringView str, RoundingMode mode = .NearestTiesToEven)
	{
		int pos = 0;
		bool sign = false;
		if ((pos < str.Length) && ((str[pos] == '-') || (str[pos] == '+')))
			sign = str[pos++] == '-';
		if (str.Substring(pos).StartsWith("0x", .OrdinalIgnoreCase))
			return ParseHex(kind, sign, str.Substring(pos + 2), mode);
		let digits = scope String();
		int scale = 0;
		bool sawDigit = false, sawPoint = false;
		for (; pos < str.Length; pos++)
		{
			if ((str[pos] == '.') && !sawPoint)
				sawPoint = true;
			else if (str[pos].IsDigit)
			{
				sawDigit = true;
				if (sawPoint)
					scale--;
				if ((str[pos] != '0') || !digits.IsEmpty)
					digits.Append(str[pos]);
			}
			else
				break;
		}
		if (!sawDigit)
			return .Err;
		if ((pos < str.Length) && ((str[pos] == 'e') || (str[pos] == 'E')))
		{
			pos++;
			bool negative = false;
			if ((pos < str.Length) && ((str[pos] == '-') || (str[pos] == '+')))
				negative = str[pos++] == '-';
			if ((pos == str.Length) || !str[pos].IsDigit)
				return .Err;
			int exponent = 0;
			for (; (pos < str.Length) && str[pos].IsDigit; pos++)
				exponent = Math.Min(exponent * 10 + (str[pos] - '0'), 1000000);
			scale += negative ? -exponent : exponent;
		}
		if (pos != str.Length)
			return .Err;
		while (digits.EndsWith('0'))
		{
			digits.RemoveFromEnd(1);
			scale++;
		}
		if (digits.IsEmpty)
			return Zero(kind, sign);

		// The value is between 10^(digits + scale - 1) and 10^(digits + scale).
		int magnitude = digits.Length + scale;
		if (magnitude > kind.MaxExponent * 4 / 13 + 10)
			return Pack(kind, sign, .One(1), kind.MaxExponent + 1, false, mode);
		if (magnitude < (kind.MinExponent - kind.Precision) * 4 / 13 - 10)
			return Pack(kind, sign, .Zero(1), 0, true, mode);
		int digitBits = digits.Length * 10 / 3 + 4;
		int scaleBits = Math.Abs(scale) * 10 / 3 + 4;
		if (scale >= 0)
		{
			int width = digitBits + scaleBits;
			return Pack(kind, sign, APInt.Parse(width, digits).Value * IntPower(width, 10, scale), 0, false, mode);
		}
		int shift = scaleBits + kind.Precision + 4;
		int width = digitBits + shift;
		APInt.UDivRem(APInt.Parse(width, digits).Value.Shl(shift), IntPower(width, 10, -scale), let quotient, let remainder);
		return Pack(kind, sign, quotient, -shift, !remainder.IsZero, mode);
	}

	/// d.dddddde[+-]xx, rounded to significantDigits (halves away from zero) and zero-padded to 6 decimals.
	/// Fails on infinities and NaNs.
	public Result<void> ToScientific(String strBuffer, int significantDigits)
	{
		if (!IsFinite)
			return .Err;
		let value = Unpack();
		if (value.mSign)
			strBuffer.Append('-');
		let digits = scope String();
		int exponent = 0;
		if (value.mSig.IsZero)
			digits.Append('0');
		else
		{
			int zeros = value.mSig.CountTrailingZeros();
			APInt scaled = value.mSig.LShr(zeros);
			int binaryExp = value.mExp + zeros;
			if (binaryExp >= 0)
				scaled = scaled.ZExt(scaled.Width + binaryExp).Shl(binaryExp);
			else
			{
				// N * 2^-n == N * 5^n * 10^-n
				int width = scaled.Width + -binaryExp * 7 / 3 + 4;
				scaled = scaled.ZExt(width) * IntPower(width, 5, -binaryExp);
				exponent = binaryExp;
			}
			// Upstream first truncates to about the requested precision, which can make the rounding below see a
			// wrong digit. Printed IR has to match, so this does the same.
			int bitsRequired = (significantDigits * 196 + 58) / 59;
			int removable = Math.Max(scaled.ActiveBits - bitsRequired, 0) * 59 / 196;
			if (removable > 0)
			{
				scaled = scaled.UDiv(IntPower(scaled.Width, 10, removable));
				exponent += removable;
			}
			scaled.ToString(digits, 10, false);
			exponent += digits.Length - 1;
			if (digits.Length > significantDigits)
			{
				bool up = digits[significantDigits] >= '5';
				digits.RemoveToEnd(significantDigits);
				int i = significantDigits - 1;
				while (up && (i >= 0))
				{
					if (digits[i] == '9')
						digits[i--] = '0';
					else
					{
						digits[i]++;
						up = false;
					}
				}
				if (up)
				{
					digits.Insert(0, '1');
					digits.RemoveFromEnd(1);
					exponent++;
				}
			}
		}
		strBuffer.Append(digits[0], 1);
		strBuffer.Append('.');
		strBuffer.Append(digits, 1);
		strBuffer.Append('0', 7 - digits.Length);
		strBuffer.Append((exponent < 0) ? "e-" : "e+");
		if (Math.Abs(exponent) < 10)
			strBuffer.Append('0');
		Math.Abs(exponent).ToString(strBuffer);
		return .Ok;
	}

	/// The shortest way that upstream has to write a number for people, with enough digits to tell it from others. (APFloat::toString)
	/// maxPadding is how many zeros there may be in place of an exponent. With 0 there is always an exponent.
	public void ToDecimalString(String text, int maxPadding = 3)
	{
		if (IsNaN)
		{
			text.Append("NaN");
			return;
		}
		if (!IsFinite)
		{
			text.Append(IsNegative ? "-Inf" : "+Inf");
			return;
		}
		let value = Unpack();
		if (value.mSign)
			text.Append('-');
		if (value.mSig.IsZero)
		{
			text.Append((maxPadding == 0) ? "0.0E+0" : "0");
			return;
		}
		// We use enough digits so the number can be round-tripped back to an APFloat. The formula comes from "How to Print Floating-Point Numbers
		// Accurately" by Steele and White.
		let precision = 2 + mKind.Precision * 59 / 196;
		// Change the exponent from 2^e to 10^e.
		let zeros = value.mSig.CountTrailingZeros();
		var scaled = value.mSig.LShr(zeros);
		var exponent = value.mExp + zeros;
		if (exponent >= 0)
		{
			scaled = scaled.ZExt(scaled.Width + exponent).Shl(exponent);
			exponent = 0;
		}
		else
		{
			let width = scaled.Width + (137 * -exponent + 136) / 59;
			scaled = scaled.ZExt(width) * IntPower(width, 5, -exponent);
		}
		let removable = Math.Max(scaled.ActiveBits - (precision * 196 + 58) / 59, 0) * 59 / 196;
		if (removable > 0)
		{
			scaled = scaled.UDiv(IntPower(scaled.Width, 10, removable));
			exponent += removable;
		}
		let digits = scope String();
		scaled.ToString(digits, 10, false);
		if (digits.Length > precision)
		{
			let isUp = digits[(int)precision] >= '5';
			exponent += digits.Length - precision;
			digits.RemoveToEnd(precision);
			if (isUp)
			{
				while (!digits.IsEmpty && (digits[digits.Length - 1] == '9'))
				{
					digits.RemoveFromEnd(1);
					exponent++;
				}
				if (digits.IsEmpty)
					digits.Append('1');
				else
					digits[digits.Length - 1]++;
			}
		}
		while (digits.EndsWith('0'))
		{
			digits.RemoveFromEnd(1);
			exponent++;
		}
		let count = digits.Length;
		// Power of the most significant digit.
		let first = exponent + count - 1;
		if ((maxPadding == 0) || ((exponent >= 0) ? ((exponent > maxPadding) || (count + exponent > precision)) : (-first > maxPadding)))
		{
			text..Append(digits[0])..Append('.').Append((count == 1) ? "0" : digits.Substring(1));
			text.AppendF($"E{(first >= 0) ? "+" : "-"}{Math.Abs(first)}");
		}
		else if (exponent >= 0)
			text..Append(digits)..Append('0', exponent);
		else if (first >= 0)
			text..Append(digits.Substring(0, first + 1))..Append('.').Append(digits.Substring(first + 1));
		else
			text..Append("0.")..Append('0', -first - 1)..Append(digits);
	}

	static void AppendHex(String strBuffer, uint64 value, int digits)
	{
		for (int i = digits - 1; i >= 0; i--)
			strBuffer.Append("0123456789ABCDEF"[(int)((value >> (i * 4)) & 15)]);
	}

	/// Appends the spelling the IR printer uses.
	public void ToIRString(String strBuffer)
	{
		if ((mKind == .Single) || (mKind == .Double))
		{
			let asDouble = Convert(.Double);
			if (IsFinite)
			{
				let text = scope String();
				ToScientific(text, 6);
				if (Parse(.Double, text).Value == asDouble)
				{
					strBuffer.Append(text);
					return;
				}
			}
			// Floats are spelled as the double of equal value; converting must not quiet a signaling NaN.
			APInt bits = asDouble.mBits;
			if (IsSignaling)
				bits = bits.WithBit(51, false);
			strBuffer.Append("0x");
			// Upstream prints as many digits as needed.
			int digits = Math.Max((bits.ActiveBits + 3) / 4, 1);
			AppendHex(strBuffer, bits.ZExtValue, digits);
			return;
		}
		let low = mBits.GetWord(0);
		let high = mBits.GetWord(1);
		switch (mKind)
		{
		case .Half:
			strBuffer.Append("0xH");
			AppendHex(strBuffer, low, 4);
		case .BFloat:
			strBuffer.Append("0xR");
			AppendHex(strBuffer, low, 4);
		case .X87Extended:
			strBuffer.Append("0xK");
			AppendHex(strBuffer, high, 4);
			AppendHex(strBuffer, low, 16);
		case .Quad:
			strBuffer.Append("0xL");
			AppendHex(strBuffer, low, 16);
			AppendHex(strBuffer, high, 16);
		case .PPCDoubleDouble:
			strBuffer.Append("0xM");
			AppendHex(strBuffer, low, 16);
			AppendHex(strBuffer, high, 16);
		default:
		}
	}

	public override void ToString(String strBuffer) => ToIRString(strBuffer);
}
