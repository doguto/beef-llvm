// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/include/llvm/ADT/{APInt,APFloat}.h that change values in place or that only analyses use
using System;

namespace BeefLLVM.ADT;

enum RoundingWay
{
	Down,
	TowardZero,
	Up
}

extension APInt
{
	public static APInt operator|(APInt a, int b) => a | APInt(a.Width, (uint64)b);

	public void operator++() mut { this += APInt.One(Width); }

	/// Remainder of a division by a number that fits 64 bits.
	public uint64 URem(uint64 divisor)
	{
		if (Width <= 64)
			return ZExtValue % divisor;
		return URem(APInt(Width, divisor)).ZExtValue;
	}

	/// A number of the width of the other operand.
	public static Self operator-(int a, Self b) => APInt(b.Width, (uint64)a) - b;
	/// Without this, Beef takes the operands of APInt - uint64 the wrong way round.
	public static Self operator-(uint64 a, Self b) => APInt(b.Width, a) - b;

	public void SetBit(int bit) mut { this = WithBit(bit, true); }
	public void ClearBit(int bit) mut { this = WithBit(bit, false); }
	public void SetBitVal(int bit, bool value) mut { this = WithBit(bit, value); }
	public void FlipBit(int bit) mut { this = WithBit(bit, !this[bit]); }
	/// Sets the bits from lo up to but not including hi.
	public void SetBits(int lo, int hi) mut { this |= BitsSet(Width, lo, hi); }
	/// As SetBits, but a range with lo >= hi goes around the top.
	public void SetBitsWithWrap(int lo, int hi) mut
	{
		if (lo < hi)
			SetBits(lo, hi);
		else
			this |= BitsSet(Width, lo, Width) | BitsSet(Width, 0, hi);
	}
	public void SetBitsFrom(int lo) mut { this |= BitsSet(Width, lo, Width); }
	public void SetLowBits(int count) mut { this |= LowBitsSet(Width, count); }
	public void SetHighBits(int count) mut { this |= HighBitsSet(Width, count); }
	public void ClearLowBits(int count) mut { this &= ~LowBitsSet(Width, count); }
	public void ClearHighBits(int count) mut { this &= ~HighBitsSet(Width, count); }
	public void ClearBits(int lo, int hi) mut { this &= ~BitsSet(Width, lo, hi); }
	public void ClearAllBits() mut { this = Zero(Width); }
	public void SetAllBits() mut { this = AllOnes(Width); }
	public void FlipAllBits() mut { this = ~this; }
	public void SetSignBit() mut { SetBit(Width - 1); }
	public void ClearSignBit() mut { ClearBit(Width - 1); }
	public void Negate() mut { this = -this; }
	public void LshrInPlace(int amount) mut { this = LShr(amount); }
	public void AshrInPlace(int amount) mut { this = AShr(amount); }
	public void InsertBits(APInt part, int lo) mut { this = Insert(part, lo); }

	public bool IsValue(uint64 value) => (ActiveBits <= 64) && (GetWord(0) == value);
	public bool IsSubsetOf(APInt other) => (this & ~other).IsZero;
	public bool Intersects(APInt other) => !(this & other).IsZero;
	public bool IsNegatedPowerOf2 => IsNegative && ((CountLeadingOnes() + CountTrailingZeros()) == Width);
	/// Exactly the low count bits are set.
	public bool IsMaskOf(int count) => (CountTrailingOnes() == count) && (ActiveBits == count);
	public bool IsOneBitSet(int bit) => this[bit] && (PopCount() == 1);
	public bool ULt(uint64 value) => (ActiveBits <= 64) && (GetWord(0) < value);
	public bool ULe(uint64 value) => (ActiveBits <= 64) && (GetWord(0) <= value);
	public bool UGt(uint64 value) => (ActiveBits > 64) || (GetWord(0) > value);
	public bool UGe(uint64 value) => (ActiveBits > 64) || (GetWord(0) >= value);

	/// The place and length of a single run of ones.
	public bool GetShiftedMask(out int start, out int length)
	{
		start = 0;
		length = 0;
		if (!IsShiftedMask)
			return false;
		start = CountTrailingZeros();
		length = PopCount();
		return true;
	}

	/// The value consists of repetitions of its low count bits.
	public bool IsSplat(int count) => this == RotL(count);

	public int ExactLogBase2() => IsPowerOf2 ? LogBase2 : -1;
	public int CeilLogBase2() => (this - One(Width)).ActiveBits;

	public APInt GetLoBits(int count) => this & LowBitsSet(Width, count);
	public APInt GetHiBits(int count) => LShr(Width - count);

	public static bool IsSameValue(APInt a, APInt b)
	{
		if (a.Width == b.Width)
			return a == b;
		return (a.Width > b.Width) ? (a == b.ZExt(a.Width)) : (a.ZExt(b.Width) == b);
	}

	/// The nearest signed value that a narrower number holds.
	public APInt TruncSSat(int width)
	{
		if (NumSignBits > Width - width)
			return Trunc(width);
		return IsNegative ? SignedMin(width) : SignedMax(width);
	}

	public APInt UMulSat(APInt rhs)
	{
		let result = UMulOv(rhs, let overflow);
		return overflow ? AllOnes(Width) : result;
	}

	public APInt SMulSat(APInt rhs)
	{
		let result = SMulOv(rhs, let overflow);
		if (!overflow)
			return result;
		return (IsNegative != rhs.IsNegative) ? SignedMin(Width) : SignedMax(Width);
	}

	public APInt SDivOv(APInt rhs, out bool overflow)
	{
		overflow = IsSignedMin && rhs.IsAllOnes;
		return SDiv(rhs);
	}

	public static void SDivRem(APInt a, APInt b, out APInt quotient, out APInt remainder)
	{
		quotient = a.SDiv(b);
		remainder = a - quotient * b;
	}

	public static APInt RoundingUDiv(APInt a, APInt b, RoundingWay way)
	{
		UDivRem(a, b, let quotient, let remainder);
		return ((way == .Up) && !remainder.IsZero) ? quotient + One(a.Width) : quotient;
	}

	public static APInt RoundingSDiv(APInt a, APInt b, RoundingWay way)
	{
		SDivRem(a, b, let quotient, let remainder);
		if ((way == .TowardZero) || remainder.IsZero)
			return quotient;
		// The remainder has the sign of a, so it tells on which side of the exact result the quotient lies.
		let isNegative = remainder.IsNegative != b.IsNegative;
		if (way == .Down)
			return isNegative ? quotient - One(a.Width) : quotient;
		return isNegative ? quotient : quotient + One(a.Width);
	}

	/// The inverse of an odd number modulo 2^Width.
	public APInt MultiplicativeInverse()
	{
		// Newton's method doubles the number of right bits with every step.
		var factor = this;
		while (true)
		{
			let product = this * factor;
			if (product.IsOne)
				return factor;
			factor = factor * (APInt(Width, 2) - product);
		}
	}

	public static APInt GreatestCommonDivisor(APInt a, APInt b)
	{
		var x = a, y = b;
		while (!y.IsZero)
		{
			let rest = x.URem(y);
			x = y;
			y = rest;
		}
		return x;
	}

	/// Each bit of the result stands for a group of bits: set when any (or all) of the group are set.
	public static APInt ScaleBitMask(APInt mask, int width, bool matchAll = false)
	{
		let oldWidth = mask.Width;
		if (oldWidth == width)
			return mask;
		var result = Zero(width);
		if (width > oldWidth)
		{
			let scale = width / oldWidth;
			for (int i < oldWidth)
			{
				if (mask[i])
					result.SetBits(i * scale, (i + 1) * scale);
			}
			return result;
		}
		let scale = oldWidth / width;
		for (int i < width)
		{
			let part = mask.Extract(scale, i * scale);
			if (matchAll ? part.IsAllOnes : !part.IsZero)
				result.SetBit(i);
		}
		return result;
	}

	/// The highest bit where the two differ, or null.
	public static int? GetMostSignificantDifferentBit(APInt a, APInt b)
	{
		let difference = a ^ b;
		if (difference.IsZero)
			return null;
		return difference.LogBase2;
	}
}

extension APInt
{
	/// Never set to a number, as after a failed match.
	public bool IsNone => Width == 0;

	// Comparisons with small numbers

	APInt Number(int64 value) => .(Width, (uint64)value, true);
	public bool SLt(int64 value) => SLt(Number(value));
	public bool SLe(int64 value) => SLe(Number(value));
	public bool SGt(int64 value) => SGt(Number(value));
	public bool SGe(int64 value) => SGe(Number(value));
}

extension APInt
{
	public APInt UShlOv(int amount, out bool overflow) => UShlOv(APInt(64, (uint64)amount), out overflow);
	public APInt SShlOv(int amount, out bool overflow) => SShlOv(APInt(64, (uint64)amount), out overflow);
}

extension FloatKind
{
	/// Every normal number and denormal of the source is a normal number of the destination.
	public static bool IsRepresentableAsNormalIn(FloatKind from, FloatKind to) =>
		(from.MaxExponent < to.MaxExponent) && (from.MinExponent > to.MinExponent) && (to.Precision >= from.Precision);
}
