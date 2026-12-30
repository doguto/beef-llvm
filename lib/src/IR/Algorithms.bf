// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the range functions of llvm/include/llvm/ADT/STLExtras.h that analyses and transformations use
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.IR;

/// The instructions of a block from one on, up to but without another; null stands for the end of the block.
struct InstRange : IEnumerator<Instruction>, IEnumerable<Instruction>
{
	Instruction mNext, mEnd;

	public this(Instruction begin, Instruction end)
	{
		mNext = begin;
		mEnd = end;
	}

	public Self GetEnumerator() => this;

	/// The instruction returned last may be erased.
	public Result<Instruction> GetNext() mut
	{
		if (mNext == mEnd)
			return .Err;
		let inst = mNext;
		mNext = inst.mNext;
		return inst;
	}
}

static class Algorithms
{
	/// Sorts without changing the order of equal items.
	public static void StableSort<T>(List<T> items, delegate bool(T a, T b) isLess)
	{
		// Merges sorted runs of twice the length each time.
		let source = scope List<T>();
		for (int width = 1; width < items.Count; width *= 2)
		{
			source.Clear();
			source.AddRange(items);
			for (int start = 0; start < items.Count; start += width * 2)
			{
				int a = start, b = Math.Min(start + width, items.Count);
				let endA = b, endB = Math.Min(start + width * 2, items.Count);
				for (int i = start; i < endB; i++)
				{
					bool takeB = (a == endA) || ((b < endB) && isLess(source[b], source[a]));
					items[i] = takeB ? source[b++] : source[a++];
				}
			}
		}
	}

	public static bool AnyOf(OperandEnumerator values, delegate bool(Value) condition)
	{
		for (let value in values)
		{
			if (condition(value))
				return true;
		}
		return false;
	}

	public static bool AnyOf(PhiValueEnumerator values, delegate bool(Value) condition)
	{
		for (let value in values)
		{
			if (condition(value))
				return true;
		}
		return false;
	}

	public static bool AnyOf(UserEnumerator values, delegate bool(User) condition)
	{
		for (let value in values)
		{
			if (condition(value))
				return true;
		}
		return false;
	}

	public static bool AnyOf<T>(Span<T> values, delegate bool(T) condition)
	{
		for (let value in values)
		{
			if (condition(value))
				return true;
		}
		return false;
	}

	public static bool AnyOf(OperandUseEnumerator uses, delegate bool(Use*) condition)
	{
		for (let use in uses)
		{
			if (condition(use))
				return true;
		}
		return false;
	}

	public static bool AllOf(OperandUseEnumerator uses, delegate bool(Use*) condition)
	{
		for (let use in uses)
		{
			if (!condition(use))
				return false;
		}
		return true;
	}

	public static bool AnyOf(PhiUseEnumerator uses, delegate bool(Use*) condition)
	{
		for (let use in uses)
		{
			if (condition(use))
				return true;
		}
		return false;
	}

	public static bool AllOf(PhiUseEnumerator uses, delegate bool(Use*) condition)
	{
		for (let use in uses)
		{
			if (!condition(use))
				return false;
		}
		return true;
	}

	public static bool AllOf(OperandEnumerator values, delegate bool(Value) condition)
	{
		for (let value in values)
		{
			if (!condition(value))
				return false;
		}
		return true;
	}

	public static bool AllOf(PhiValueEnumerator values, delegate bool(Value) condition)
	{
		for (let value in values)
		{
			if (!condition(value))
				return false;
		}
		return true;
	}

	public static bool AllOf(UserEnumerator values, delegate bool(User) condition)
	{
		for (let value in values)
		{
			if (!condition(value))
				return false;
		}
		return true;
	}

	public static bool AllOf<T>(Span<T> values, delegate bool(T) condition)
	{
		for (let value in values)
		{
			if (!condition(value))
				return false;
		}
		return true;
	}

	public static bool NoneOf(OperandUseEnumerator uses, delegate bool(Use*) condition) => !AnyOf(uses, condition);
	public static bool NoneOf(OperandEnumerator values, delegate bool(Value) condition) => !AnyOf(values, condition);
	public static bool NoneOf(PhiValueEnumerator values, delegate bool(Value) condition) => !AnyOf(values, condition);
	public static bool NoneOf(UserEnumerator values, delegate bool(User) condition) => !AnyOf(values, condition);
	public static bool NoneOf<T>(Span<T> values, delegate bool(T) condition) => !AnyOf(values, condition);

	public static bool IsContained(OperandEnumerator values, Value wanted)
	{
		for (let value in values)
		{
			if (value == wanted)
				return true;
		}
		return false;
	}

	public static bool IsContained<T>(Span<T> values, T wanted) where bool : operator T == T
	{
		for (let value in values)
		{
			if (value == wanted)
				return true;
		}
		return false;
	}

	public static bool AllEqual(OperandEnumerator values)
	{
		Value first = null;
		for (let value in values)
		{
			if (first == null)
				first = value;
			else if (value != first)
				return false;
		}
		return true;
	}

	public static bool AllEqual(PhiValueEnumerator values)
	{
		Value first = null;
		for (let value in values)
		{
			if (first == null)
				first = value;
			else if (value != first)
				return false;
		}
		return true;
	}

	public static bool AllEqual<T>(Span<T> values) where bool : operator T == T
	{
		for (let value in values)
		{
			if (value != values[0])
				return false;
		}
		return true;
	}

	public static bool Equal<T>(Span<T> a, Span<T> b) where bool : operator T == T
	{
		if (a.Length != b.Length)
			return false;
		for (int i < a.Length)
		{
			if (a[i] != b[i])
				return false;
		}
		return true;
	}

	public static int Count<T>(Span<T> values, T wanted) where bool : operator T == T
	{
		int result = 0;
		for (let value in values)
		{
			if (value == wanted)
				result++;
		}
		return result;
	}

	public static int CountIf<T>(Span<T> values, delegate bool(T) condition)
	{
		int result = 0;
		for (let value in values)
		{
			if (condition(value))
				result++;
		}
		return result;
	}

	public static bool AnyOf<T>(List<T> values, delegate bool(T) condition) => AnyOf((Span<T>)values, condition);
	public static bool AllOf<T>(List<T> values, delegate bool(T) condition) => AllOf((Span<T>)values, condition);
	public static bool NoneOf<T>(List<T> values, delegate bool(T) condition) => !AnyOf((Span<T>)values, condition);
	public static bool IsContained<T>(List<T> values, T wanted) where bool : operator T == T => IsContained((Span<T>)values, wanted);
	public static bool AllEqual<T>(List<T> values) where bool : operator T == T => AllEqual((Span<T>)values);
}
