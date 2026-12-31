// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Support/MathExtras.h
using System;

namespace BeefLLVM.Support;

static class MathExtras
{
	public static bool IsPowerOf2(uint64 value) => (value != 0) && ((value & (value - 1)) == 0);

	/// The alignment known at an offset from something aligned.
	public static uint64 CommonAlignment(uint64 align, uint64 offset)
	{
		let bits = align | offset;
		return bits & (0 - bits);
	}

	/// Rounds value up to a multiple of align, which need not be a power of two.
	public static uint64 AlignTo(uint64 value, uint64 align)
	{
		Runtime.Assert(align != 0);
		return (value + align - 1) / align * align;
	}

	/// Floor of the binary logarithm; -1 for zero.
	public static int Log2(uint64 value) => 63 - LeadingZeros(value);
	/// The bits needed to represent value.
	public static int BitWidth(uint64 value) => 64 - LeadingZeros(value);
	public static int BitWidth(int value) => 64 - LeadingZeros((uint64)value);
	/// Whether the set bits are next to each other, where they start, and how many they are.
	public static bool IsShiftedMask(uint64 value, ref int index, ref int length)
	{
		if (value == 0)
			return false;
		let start = CountTrailingZeros(value);
		let count = CountTrailingZeros(~(value >> start));
		if ((start + count < 64) && ((value >> (start + count)) != 0))
			return false;
		index = start;
		length = count;
		return true;
	}

	/// Whether the set bits are the lowest ones and there is at least one.
	public static bool IsMask(uint64 value) => (value != 0) && ((value & (value + 1)) == 0);
	/// The smallest power of two that is not smaller. 0 for 0.
	public static int PowerOf2Ceil(int value) => (value <= 1) ? value : (1 << BitWidth((uint64)(value - 1)));
	/// The smallest power of two that is larger.
	public static uint64 NextPowerOf2(uint64 value) => 1UL << BitWidth(value);
	public static int AlignDown(int value, int alignment) => value / alignment * alignment;
	/// 64 for 0.
	public static int CountLeadingZeros(uint64 value) => LeadingZeros(value);
	public static int CountTrailingOnes(uint64 value) => CountTrailingZeros(~value);
	public static int CountLeadingOnes(uint64 value) => LeadingZeros(~value);
	public static uint64 MaskTrailingOnes(int count) => (count == 0) ? 0 : (uint64.MaxValue >> (64 - count));
	public static uint64 MaskLeadingOnes(int count) => ~MaskTrailingOnes(64 - count);
	/// 64 for 0.
	public static int CountTrailingZeros(uint64 value) => (value == 0) ? 64 : Log2(value & (0 - value));
	/// The number of bits that are set.
	public static int PopCount(uint64 value)
	{
		int count = 0;
		for (var rest = value; rest != 0; rest &= rest - 1)
			count++;
		return count;
	}

	/// The largest power of two that divides both.
	public static uint64 MinAlign(uint64 a, uint64 b) => (a | b) & (0 - (a | b));
	/// The smallest power of two that is not less, 0 for 0.
	public static uint64 PowerOf2Ceil(uint64 value) => (value == 0) ? 0 : 1uL << Log2Ceil(value);
	public static int Log2Ceil(uint64 value) => 64 - LeadingZeros(value - 1);
	static int LeadingZeros(uint64 value)
	{
		var value;
		int count = 64;
		for (int step = 32; step > 0; step /= 2)
		{
			if ((value >> step) != 0)
			{
				count -= step;
				value >>= step;
			}
		}
		return count - (int)value;
	}

	public static bool IsIntN(int bits, int64 value)
	{
		if (bits >= 64)
			return true;
		if (bits == 0)
			return value == 0;
		let limit = (int64)1 << (bits - 1);
		return (value >= -limit) && (value < limit);
	}

	public static bool IsUIntN(int bits, uint64 value) => (bits >= 64) || (value < ((uint64)1 << bits));

	[Test]
	static void TestCountTrailingZeros()
	{
		Test.Assert(CountTrailingZeros(0) == 64);
		for (int i < 64)
			Test.Assert(CountTrailingZeros(((uint64)5 << i) | ((uint64)1 << i)) == i);
		Test.Assert(CountTrailingZeros((uint64)1 << 63) == 63);
	}

	[Test]
	static void TestPowersAndAlignment()
	{
		Test.Assert(!IsPowerOf2(0));
		Test.Assert(IsPowerOf2(1));
		Test.Assert(IsPowerOf2((uint64)1 << 63));
		Test.Assert(!IsPowerOf2(12));
		Test.Assert(AlignTo(0, 8) == 0);
		Test.Assert(AlignTo(17, 8) == 24);
		Test.Assert(AlignTo(321, 255) == 510);
	}

	[Test]
	static void TestIntRanges()
	{
		Test.Assert(IsIntN(8, 127) && !IsIntN(8, 128));
		Test.Assert(IsIntN(8, -128) && !IsIntN(8, -129));
		Test.Assert(IsIntN(64, int64.MinValue) && !IsIntN(0, 1));
		Test.Assert(IsUIntN(8, 255) && !IsUIntN(8, 256));
		Test.Assert(IsUIntN(64, uint64.MaxValue));
	}

	public static uint64 GreatestCommonDivisor(uint64 a, uint64 b)
	{
		var a;
		var b;
		while (b != 0)
			(a, b) = (b, a % b);
		return a;
	}
}
