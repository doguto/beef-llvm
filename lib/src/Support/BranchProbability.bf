// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Support/BranchProbability.h and llvm/lib/Support/BranchProbability.cpp
using System;

namespace BeefLLVM.Support;

/// A probability as a fraction of 2^31, or unknown.
struct BranchProbability
{
	const uint32 cDenominator = 1u << 31;
	const uint32 cUnknown = uint32.MaxValue;

	uint32 mNumerator;

	this(uint32 numerator)
	{
		mNumerator = numerator;
	}

	public static Self One => .(cDenominator);
	public static Self Unknown => .(cUnknown);

	public static Self Get(uint64 numerator, uint64 denominator)
	{
		int shift = 0;
		while ((denominator >> shift) > uint32.MaxValue)
			shift++;
		let scaled = denominator >> shift;
		return .((uint32)(((numerator >> shift) * cDenominator + scaled / 2) / scaled));
	}

	/// From a number between 0 and 1.
	public static Self FromDouble(double value) => .((uint32)Math.Floor(value * cDenominator + 0.5));

	public uint32 Numerator => mNumerator;
	public bool IsUnknown => mNumerator == cUnknown;
	public bool IsZero => mNumerator == 0;
	public bool IsOne => mNumerator == cDenominator;
	public double ToDouble() => (double)mNumerator / cDenominator;
	/// The probability of the opposite.
	public Self Complement => .((uint32)(cDenominator - mNumerator));

	public Self Pow(int exponent)
	{
		var result = One;
		for (int i < exponent)
			result = result * this;
		return result;
	}

	public static Self operator -(Self a, Self b) => .((a.mNumerator < b.mNumerator) ? 0 : (a.mNumerator - b.mNumerator));
	public static Self operator *(Self a, Self b) => .((uint32)(((uint64)a.mNumerator * b.mNumerator + cDenominator / 2) / cDenominator));
	public static Self operator /(Self a, Self b) => .((uint32)(((uint64)a.mNumerator * cDenominator + b.mNumerator / 2) / b.mNumerator));
}
