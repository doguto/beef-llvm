// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/DivisionByConstantInfo.cpp and llvm/include/llvm/Support/DivisionByConstantInfo.h
using System;
using BeefLLVM.ADT;

namespace BeefLLVM.Support;

/// Magic data for optimising signed division by a constant.
struct SignedDivisionByConstantInfo
{
	/// Magic number.
	public APInt mMagic;
	/// Shift amount.
	public int mShiftAmount;

	/// Calculate the magic numbers required to implement a signed integer division by a constant as a sequence of multiplies, adds and shifts.
	/// Requires that the divisor not be 0, 1, or -1. Taken from "Hacker's Delight", Henry S. Warren, Jr., Chapter 10.
	public static Self Get(APInt divisor)
	{
		Runtime.Assert(!divisor.IsZero);
		// We'd be endlessly stuck in the loop.
		Runtime.Assert(divisor.Width >= 3, "Does not work at smaller bitwidths.");
		let width = divisor.Width;
		let one = APInt(width, 1);
		let signedMin = APInt.SignedMin(width);
		let absolute = divisor.Abs();
		let t = signedMin + divisor.LShr(width - 1);
		// absolute value of NC
		let anc = t - one - t.URem(absolute);
		int p = width - 1;
		// initialize Q1 = 2P/abs(NC); R1 = rem(2P,abs(NC))
		APInt.UDivRem(signedMin, anc, var q1, var r1);
		// initialize Q2 = 2P/abs(D); R2 = rem(2P,abs(D))
		APInt.UDivRem(signedMin, absolute, var q2, var r2);
		APInt delta;
		repeat
		{
			p++;
			q1 = q1.Shl(1);
			r1 = r1.Shl(1);
			// must be unsigned comparison
			if (r1.UGe(anc))
			{
				q1 += one;
				r1 -= anc;
			}
			q2 = q2.Shl(1);
			r2 = r2.Shl(1);
			// must be unsigned comparison
			if (r2.UGe(absolute))
			{
				q2 += one;
				r2 -= absolute;
			}
			delta = absolute - r2;
		}
		while (q1.ULt(delta) || ((q1 == delta) && r1.IsZero));

		Self result;
		result.mMagic = q2 + one;
		if (divisor.IsNegative)
			result.mMagic = -result.mMagic;
		result.mShiftAmount = p - width;
		return result;
	}
}

/// Magic data for optimising unsigned division by a constant.
struct UnsignedDivisionByConstantInfo
{
	/// Magic number.
	public APInt mMagic;
	/// Add indicator.
	public bool mIsAdd;
	/// Post-shift amount.
	public int mPostShift;
	/// Pre-shift amount.
	public int mPreShift;

	/// Calculate the magic numbers required to implement an unsigned integer division by a constant as a sequence of multiplies, adds and shifts.
	/// Requires that the divisor not be 0. Taken from "Hacker's Delight", Henry S. Warren, Jr., chapter 10.
	/// LeadingZeros can be used to simplify the calculation if the upper bits of the divided value are known zero.
	public static Self Get(APInt divisor, int leadingZeros = 0, bool allowEvenDivisorOptimization = true)
	{
		Runtime.Assert(!divisor.IsZero && !divisor.IsOne);
		Runtime.Assert(divisor.Width > 1, "Does not work at smaller bitwidths.");
		let width = divisor.Width;
		let one = APInt(width, 1);
		let allOnes = APInt.LowBitsSet(width, width - leadingZeros);
		let signedMin = APInt.SignedMin(width);
		let signedMax = APInt.SignedMax(width);
		var result = Self();

		// Calculate NC, the largest dividend such that NC.urem(D) == D-1.
		let nc = allOnes - (allOnes + one - divisor).URem(divisor);
		int p = width - 1;
		// initialize Q1 = 2P/NC; R1 = rem(2P,NC)
		APInt.UDivRem(signedMin, nc, var q1, var r1);
		// initialize Q2 = (2P-1)/D; R2 = rem((2P-1),D)
		APInt.UDivRem(signedMax, divisor, var q2, var r2);
		APInt delta;
		repeat
		{
			p++;
			let isLarge1 = r1.UGe(nc - r1);
			q1 = q1.Shl(1);
			r1 = r1.Shl(1);
			if (isLarge1)
			{
				q1 += one;
				r1 -= nc;
			}
			if ((r2 + one).UGe(divisor - r2))
			{
				if (q2.UGe(signedMax))
					result.mIsAdd = true;
				q2 = q2.Shl(1) + one;
				r2 = r2.Shl(1) + one - divisor;
			}
			else
			{
				if (q2.UGe(signedMin))
					result.mIsAdd = true;
				q2 = q2.Shl(1);
				r2 = r2.Shl(1) + one;
			}
			delta = divisor - one - r2;
		}
		while ((p < width * 2) && (q1.ULt(delta) || ((q1 == delta) && r1.IsZero)));

		if (result.mIsAdd && !divisor[0] && allowEvenDivisorOptimization)
		{
			let preShift = divisor.CountTrailingZeros();
			result = Get(divisor.LShr(preShift), leadingZeros + preShift);
			Runtime.Assert(!result.mIsAdd && (result.mPreShift == 0));
			result.mPreShift = preShift;
			return result;
		}
		result.mMagic = q2 + one;
		result.mPostShift = p - width;
		// Reduce shift amount for IsAdd.
		if (result.mIsAdd)
		{
			Runtime.Assert(result.mPostShift > 0, "Unexpected shift");
			result.mPostShift--;
		}
		return result;
	}
}
