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

	public static Self Zero => .(0);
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

	/// The fraction of 2^31 itself.
	public static Self Raw(uint32 numerator) => .(numerator);

	/// Scales the probabilities so that their sum is 1. Unknown ones share what is left.
	public static void Normalize(System.Collections.List<Self> probabilities)
	{
		if (probabilities.IsEmpty)
			return;
		int unknownCount = 0;
		uint64 sum = 0;
		for (let probability in probabilities)
		{
			if (probability.IsUnknown)
				unknownCount++;
			else
				sum += probability.mNumerator;
		}
		if (unknownCount > 0)
		{
			Self share = Zero;
			if (sum < cDenominator)
				share = .((uint32)((cDenominator - sum) / (uint64)unknownCount));
			for (var probability in ref probabilities)
			{
				if (probability.IsUnknown)
					probability = share;
			}
			if (sum <= cDenominator)
				return;
		}
		if (sum == 0)
		{
			let share = Get(1, (.)probabilities.Count);
			for (var probability in ref probabilities)
				probability = share;
			return;
		}
		for (var probability in ref probabilities)
			probability = .((uint32)(((uint64)probability.mNumerator * cDenominator + sum / 2) / sum));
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

	/// value * numerator / denominator, or the largest number if that is too large.
	static uint64 Scale(uint64 value, uint32 numerator, uint32 denominator)
	{
		if ((value == 0) || (numerator == denominator))
			return value;
		// The product has 96 bits.
		let high = (value >> 32) * numerator, low = (value & uint32.MaxValue) * numerator;
		var rest = high + (low >> 32);
		let upper = rest / denominator;
		if (upper > uint32.MaxValue)
			return uint64.MaxValue;
		rest = ((rest % denominator) << 32) | (low & uint32.MaxValue);
		let lower = rest / denominator;
		let quotient = (upper << 32) &+ lower;
		return (quotient < lower) ? uint64.MaxValue : quotient;
	}
	public uint64 Scale(uint64 value) => Scale(value, mNumerator, (uint32)cDenominator);
	public uint64 ScaleByInverse(uint64 value) => Scale(value, (uint32)cDenominator, mNumerator);

	/// At most 1.
	public static Self operator +(Self a, Self b) => .((uint32)Math.Min((uint64)a.mNumerator + b.mNumerator, cDenominator));
	public static Self operator -(Self a, Self b) => .((a.mNumerator < b.mNumerator) ? 0 : (a.mNumerator - b.mNumerator));
	public static Self operator *(Self a, Self b) => .((uint32)(((uint64)a.mNumerator * b.mNumerator + cDenominator / 2) / cDenominator));
	public static Self operator /(Self a, int b) => .(a.mNumerator / (uint32)b);
	public static bool operator==(Self a, Self b) => a.mNumerator == b.mNumerator;
	public static int operator<=>(Self a, Self b) => a.mNumerator <=> b.mNumerator;
	public static Self operator /(Self a, Self b) => .((uint32)(((uint64)a.mNumerator * cDenominator + b.mNumerator / 2) / b.mNumerator));
}
