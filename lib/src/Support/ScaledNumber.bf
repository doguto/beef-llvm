// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Support/ScaledNumber.h and llvm/lib/Support/ScaledNumber.cpp
using System;

namespace BeefLLVM.Support;

/// A positive number mDigits * 2^mScale. The result of an operation is the same on all machines.
struct ScaledNumber
{
	public const int cMaxScale = 16383;
	public const int cMinScale = -16382;

	public uint64 mDigits;
	public int16 mScale;

	public this(uint64 digits, int scale)
	{
		mDigits = digits;
		mScale = (.)scale;
	}

	public static Self Zero => .(0, 0);
	public static Self One => .(1, 0);
	public static Self Largest => .(uint64.MaxValue, cMaxScale);
	public bool IsZero => mDigits == 0;

	static int LeadingZeros(uint64 value) => (value == 0) ? 64 : 63 - Log2(value);
	static int Log2(uint64 value)
	{
		var value;
		int result = 0;
		for (int step = 32; step > 0; step /= 2)
		{
			if ((value >> step) != 0)
			{
				value >>= step;
				result += step;
			}
		}
		return result;
	}

	static Self Round(uint64 digits, int scale, bool up)
	{
		if (!up)
			return .(digits, scale);
		return (digits == uint64.MaxValue) ? .((uint64)1 << 63, scale + 1) : .(digits + 1, scale);
	}

	static Self Multiply(uint64 a, uint64 b)
	{
		uint64 lowMask = uint32.MaxValue;
		let cross1 = (a >> 32) * (b & lowMask), cross2 = (a & lowMask) * (b >> 32);
		uint64 upper = (a >> 32) * (b >> 32), lower = (a & lowMask) * (b & lowMask);
		for (let part in uint64[2](cross1, cross2))
		{
			let sum = lower &+ (part << 32);
			upper += (part >> 32) + ((sum < lower) ? 1 : 0);
			lower = sum;
		}
		if (upper == 0)
			return .(lower, 0);
		// Keep as many digits as possible.
		let zeros = LeadingZeros(upper);
		let shift = 64 - zeros;
		if (zeros != 0)
			upper = (upper << zeros) | (lower >> shift);
		return Round(upper, shift, (lower & ((uint64)1 << (shift - 1))) != 0);
	}

	static Self Divide(uint64 dividend, uint64 divisor)
	{
		var dividend, divisor;
		int shift = 0;
		while ((divisor & 1) == 0)
		{
			divisor >>= 1;
			shift--;
		}
		if (divisor == 1)
			return .(dividend, shift);
		let zeros = LeadingZeros(dividend);
		shift -= zeros;
		dividend <<= zeros;
		uint64 quotient = dividend / divisor;
		dividend %= divisor;
		// Go on until there are 64 digits.
		while (((quotient >> 63) == 0) && (dividend != 0))
		{
			let overflows = (dividend >> 63) != 0;
			dividend <<= 1;
			shift--;
			quotient <<= 1;
			if (overflows || (divisor <= dividend))
			{
				quotient |= 1;
				dividend = dividend &- divisor;
			}
		}
		return Round(quotient, shift, dividend >= (divisor >> 1) + (divisor & 1));
	}

	Self Shift(int shift)
	{
		if ((shift == 0) || IsZero)
			return this;
		let scale = mScale + shift;
		if (scale > cMaxScale)
		{
			let rest = scale - cMaxScale;
			return (rest > LeadingZeros(mDigits)) ? Largest : .(mDigits << rest, cMaxScale);
		}
		if (scale < cMinScale)
		{
			let rest = cMinScale - scale;
			return (rest >= 64) ? Zero : .(mDigits >> rest, cMinScale);
		}
		return .(mDigits, scale);
	}

	public static Self operator*(Self a, Self b)
	{
		if (a.IsZero || b.IsZero)
			return Zero;
		return Multiply(a.mDigits, b.mDigits).Shift((int)a.mScale + b.mScale);
	}

	/// Division by zero gives the largest number.
	public static Self operator/(Self a, Self b)
	{
		if (a.IsZero)
			return a;
		if (b.IsZero)
			return Largest;
		return Divide(a.mDigits, b.mDigits).Shift((int)a.mScale - b.mScale);
	}

	public Self Inverse => One / this;

	/// Gives both numbers the same scale, if that leaves something of the smaller one. The result is the scale of what is added.
	static int MatchScales(ref Self a, ref Self b)
	{
		if (a.mScale < b.mScale)
			return MatchScales(ref b, ref a);
		if (a.IsZero)
			return b.mScale;
		if (b.IsZero || (a.mScale == b.mScale))
			return a.mScale;
		int difference = (int)a.mScale - b.mScale;
		// Shift the larger one left as much as possible, then the smaller one right.
		int left = Math.Min(LeadingZeros(a.mDigits), difference);
		int right = difference - left;
		if ((difference >= 128) || (right >= 64))
		{
			b.mDigits = 0;
			return a.mScale;
		}
		a = .(a.mDigits << left, a.mScale - left);
		b = .(b.mDigits >> right, b.mScale + right);
		return a.mScale;
	}

	public static Self operator+(Self a, Self b)
	{
		var a, b;
		let scale = MatchScales(ref a, ref b);
		let sum = a.mDigits &+ b.mDigits;
		if (sum >= b.mDigits)
			return .(sum, scale);
		return (scale + 1 > cMaxScale) ? Largest : .(((uint64)1 << 63) | (sum >> 1), scale + 1);
	}

	/// Zero if b is larger.
	public static Self operator-(Self a, Self b)
	{
		var a, b;
		let subtrahend = b;
		MatchScales(ref a, ref b);
		if (a.mDigits <= b.mDigits)
			return Zero;
		if (!b.IsZero || subtrahend.IsZero)
			return .(a.mDigits - b.mDigits, a.mScale);
		// It may just barely have lost its last bit.
		let floor = subtrahend.mScale + Log2(subtrahend.mDigits);
		return ((a <=> Self(1, floor + 64)) == 0) ? .(uint64.MaxValue, floor) : a;
	}

	public static int operator<=>(Self a, Self b)
	{
		if (a.IsZero || b.IsZero)
			return a.mDigits <=> b.mDigits;
		let floorA = a.mScale + Log2(a.mDigits), floorB = b.mScale + Log2(b.mDigits);
		if (floorA != floorB)
			return floorA <=> floorB;
		// Both have the highest digit at the same place.
		let alignedA = a.mDigits << LeadingZeros(a.mDigits), alignedB = b.mDigits << LeadingZeros(b.mDigits);
		return alignedA <=> alignedB;
	}

	/// Rounds down, and to the range of the type.
	public uint64 ToInt()
	{
		if (this < One)
			return 0;
		if (this >= Self(uint64.MaxValue, 0))
			return uint64.MaxValue;
		return (mScale > 0) ? mDigits << mScale : mDigits >> -mScale;
	}

	/// Appends a decimal number with some significant digits.
	public void ToString(String strBuffer, int precision)
	{
		if (IsZero)
		{
			strBuffer.Append("0.0");
			return;
		}
		var digits = mDigits;
		int scale = mScale;
		// The digits in front of the point, those behind it, and those that are behind them.
		uint64 above = 0, below = 0, extra = 0;
		int extraShift = 0;
		if (scale >= 0)
		{
			let shift = Math.Min(LeadingZeros(digits), scale);
			if (shift == scale)
				above = digits << shift;
		}
		else if (scale > -64)
		{
			above = digits >> -scale;
			below = digits << (64 + scale);
		}
		else if (scale == -64)
			below = digits;
		else if (scale > -120)
		{
			below = digits >> (-scale - 64);
			extra = digits << (128 + scale);
			extraShift = -64 - scale;
		}
		if ((above == 0) && (below == 0))
			Runtime.FatalError("printing very large and very small scaled numbers is not supported yet");
		let text = scope String();
		above.ToString(text);
		int digitsOut = (above != 0) ? text.Length : 0;
		if (below == 0)
		{
			strBuffer.Append(text, ".0");
			return;
		}
		text.Append('.');
		let afterDot = text.Length;
		// How far the digits printed so far can be from the number.
		uint64 error = 1;
		// Leave place for multiplying by ten.
		extra = ((below & 0xf) << 56) | (extra >> 8);
		below >>= 4;
		int sinceDot = 0;
		repeat
		{
			if (extraShift != 0)
			{
				extraShift--;
				error *= 5;
			}
			else
				error *= 10;
			below *= 10;
			extra *= 10;
			below += extra >> 60;
			extra &= uint64.MaxValue >> 4;
			let digit = (char8)((uint64)'0' + (below >> 60));
			text.Append(digit);
			below &= uint64.MaxValue >> 4;
			if ((digitsOut != 0) || (digit != '0'))
				digitsOut++;
			sinceDot++;
		}
		while ((error != 0) && (((below << 4) | (extra >> 60)) >= error / 2) && ((digitsOut <= precision) || (sinceDot < 2)));

		bool carry = false;
		let truncate = Math.Max(text.Length - (digitsOut - precision), afterDot + 1);
		if ((digitsOut > precision) && (truncate < text.Length))
		{
			carry = text[truncate] >= '5';
			text.RemoveToEnd(truncate);
			for (int i = truncate - 1; carry && (i >= 0); i--)
			{
				if (text[i] == '.')
					continue;
				carry = text[i] == '9';
				text[i] = carry ? '0' : text[i] + 1;
			}
		}
		if (carry)
			text.Insert(0, "1");
		while (text.EndsWith('0') && (text[text.Length - 2] != '.'))
			text.RemoveFromEnd(1);
		strBuffer.Append(text);
	}
}
