// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Support/BlockFrequency.h
using System;

namespace BeefLLVM.Support;

/// How often a block is executed, relative to others. Sums and products stay at the largest number instead of overflowing.
struct BlockFrequency
{
	public uint64 mValue;

	public this(uint64 value)
	{
		mValue = value;
	}

	public static Self Max => .(uint64.MaxValue);

	public static Self operator+(Self a, Self b) => .((a.mValue &+ b.mValue < a.mValue) ? uint64.MaxValue : a.mValue + b.mValue);
	public static Self operator-(Self a, Self b) => .((a.mValue <= b.mValue) ? 0 : a.mValue - b.mValue);
	public static Self operator*(Self a, BranchProbability b) => .(b.Scale(a.mValue));
	public static Self operator/(Self a, BranchProbability b) => .(b.ScaleByInverse(a.mValue));
	/// At least 1.
	public static Self operator>>(Self a, int shift) => .(Math.Max(a.mValue >> shift, 1));
	public static int operator<=>(Self a, Self b) => a.mValue <=> b.mValue;

	/// Returns an error if the product is too large.
	public Result<Self> Multiply(uint64 factor)
	{
		if ((factor != 0) && (mValue > uint64.MaxValue / factor))
			return .Err;
		return Self(mValue * factor);
	}

	/// Appends the frequency relative to that of the entry.
	public void ToString(String strBuffer, Self entry)
	{
		if (mValue == 0)
			strBuffer.Append("0");
		else if (entry.mValue == 0)
			strBuffer.Append("<invalid BFI>");
		else
			(ScaledNumber(mValue, 0) / ScaledNumber(entry.mValue, 0)).ToString(strBuffer, 10);
	}
}
