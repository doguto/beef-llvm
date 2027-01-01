// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Support/InstructionCost.h
using System;

namespace BeefLLVM.Support;

/// A cost, or the statement that something cannot be done at any cost. Invalid is above every valid cost, and every sum
/// or product with it is invalid.
struct InstructionCost : IHashable
{
	public int mValue;
	bool mInvalid;

	public this(int value)
	{
		mValue = value;
		mInvalid = false;
	}

	public static Self Invalid
	{
		get
		{
			Self result = .(0);
			result.mInvalid = true;
			return result;
		}
	}

	public bool IsValid => !mInvalid;
	public int GetHashCode() => mInvalid ? -1 : mValue;

	Self With(Self other, int value)
	{
		Self result = .(value);
		result.mInvalid = mInvalid || other.mInvalid;
		return result;
	}

	public static implicit operator Self(int value) => .(value);
	// These stop at the limits instead of wrapping around.

	public static Self operator+(Self a, Self b)
	{
		int result = a.mValue &+ b.mValue;
		if (((a.mValue ^ result) & (b.mValue ^ result)) < 0)
			result = (b.mValue > 0) ? int.MaxValue : int.MinValue;
		return a.With(b, result);
	}

	public static Self operator-(Self a, Self b)
	{
		int result = a.mValue &- b.mValue;
		if (((a.mValue ^ b.mValue) & (a.mValue ^ result)) < 0)
			result = (b.mValue > 0) ? int.MinValue : int.MaxValue;
		return a.With(b, result);
	}

	public static Self operator*(Self a, Self b)
	{
		int result = a.mValue &* b.mValue;
		if ((a.mValue == -1) ? (b.mValue == int.MinValue) : ((a.mValue != 0) && (result / a.mValue != b.mValue)))
			result = ((a.mValue > 0) == (b.mValue > 0)) ? int.MaxValue : int.MinValue;
		return a.With(b, result);
	}

	public static Self operator/(Self a, Self b) => a.With(b, a.mValue / b.mValue);
	public static bool operator==(Self a, Self b) => (a <=> b) == 0;
	public static int operator<=>(Self a, Self b) => (a.mInvalid != b.mInvalid) ? (a.mInvalid <=> b.mInvalid) : (a.mValue <=> b.mValue);
	public static Self Highest => .(int.MaxValue);
	public static Self Max(Self a, Self b) => (a > b) ? a : b;
	public static Self Min(Self a, Self b) => (b < a) ? b : a;

	public override void ToString(String strBuffer)
	{
		if (mInvalid)
			strBuffer.Append("Invalid");
		else
			mValue.ToString(strBuffer);
	}
}
