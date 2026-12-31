// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (functions of LLVM's and C++'s libraries that work on masks)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	const int32 cSentinelUndef = X86ShuffleDecode.cSentinelUndef;
	const int32 cSentinelZero = X86ShuffleDecode.cSentinelZero;

	static bool AllOf(Span<int32> values, delegate bool(int) condition)
	{
		for (let value in values)
		{
			if (!condition(value))
				return false;
		}
		return true;
	}

	static bool AllOf(Span<SDValue> values, delegate bool(SDValue) condition)
	{
		for (let value in values)
		{
			if (!condition(value))
				return false;
		}
		return true;
	}

	static bool AllOf(SDUserEnumerator values, delegate bool(SDNode) condition)
	{
		for (let value in values)
		{
			if (!condition(value))
				return false;
		}
		return true;
	}

	static bool AnyOf(SDUserEnumerator values, delegate bool(SDNode) condition) => !AllOf(values, scope (value) => !condition(value));
	static bool NoneOf(SDUserEnumerator values, delegate bool(SDNode) condition) => !AnyOf(values, condition);

	static bool AllOf(SDOperandEnumerator values, delegate bool(SDValue) condition)
	{
		for (let value in values)
		{
			if (!condition(value))
				return false;
		}
		return true;
	}

	static bool AnyOf(SDOperandEnumerator values, delegate bool(SDValue) condition) => !AllOf(values, scope (value) => !condition(value));
	static bool NoneOf(SDOperandEnumerator values, delegate bool(SDValue) condition) => !AnyOf(values, condition);

	static bool AllOf(SDUseEnumerator values, delegate bool(SDUse*) condition)
	{
		for (let value in values)
		{
			if (!condition(value))
				return false;
		}
		return true;
	}

	static bool AnyOf(SDUseEnumerator values, delegate bool(SDUse*) condition) => !AllOf(values, scope (value) => !condition(value));
	static bool NoneOf(SDUseEnumerator values, delegate bool(SDUse*) condition) => !AnyOf(values, condition);

	static bool AllOf(Span<SDNode> values, delegate bool(SDNode) condition)
	{
		for (let value in values)
		{
			if (!condition(value))
				return false;
		}
		return true;
	}

	static bool AnyOf(Span<SDNode> values, delegate bool(SDNode) condition) => !AllOf(values, scope (value) => !condition(value));
	static bool NoneOf(Span<SDNode> values, delegate bool(SDNode) condition) => !AnyOf(values, condition);

	static bool AllOf(Span<APInt> values, delegate bool(APInt) condition)
	{
		for (let value in values)
		{
			if (!condition(value))
				return false;
		}
		return true;
	}

	static bool AnyOf(Span<APInt> values, delegate bool(APInt) condition) => !AllOf(values, scope (value) => !condition(value));
	static bool NoneOf(Span<APInt> values, delegate bool(APInt) condition) => !AnyOf(values, condition);

	static int CountIf(Span<SDNode> values, delegate bool(SDNode) condition)
	{
		int count = 0;
		for (let value in values)
			count += condition(value) ? 1 : 0;
		return count;
	}

	/// Fills a part of a mask with increasing numbers.
	static void Iota(Span<int32> values, int begin, int end, int first)
	{
		for (int i = begin; i < end; ++i)
			values[i] = (int32)(first + i - begin);
	}

	static bool AnyOf(Span<int32> values, delegate bool(int) condition) => FindIf(values, condition) != values.Length;
	static bool NoneOf(Span<int32> values, delegate bool(int) condition) => FindIf(values, condition) == values.Length;
	static bool AnyOf(Span<SDValue> values, delegate bool(SDValue) condition)
	{
		for (let value in values)
		{
			if (condition(value))
				return true;
		}
		return false;
	}

	static bool NoneOf(Span<SDValue> values, delegate bool(SDValue) condition) => !AnyOf(values, condition);

	/// The largest power of two that is not above the value.
	static int BitFloor(int value)
	{
		int result = 0;
		for (int bit = 1; bit <= value; bit <<= 1)
			result = bit;
		return result;
	}

	static int CountIf(Span<int32> values, delegate bool(int) condition)
	{
		int count = 0;
		for (let value in values)
		{
			if (condition(value))
				count++;
		}
		return count;
	}

	static int Count(Span<int32> values, int wanted)
	{
		int count = 0;
		for (let value in values)
		{
			if (value == wanted)
				count++;
		}
		return count;
	}

	/// The index of the first value that satisfies the condition, or the length.
	static int FindIf(Span<int32> values, delegate bool(int) condition)
	{
		for (int i < values.Length)
		{
			if (condition(values[i]))
				return i;
		}
		return values.Length;
	}

	static void CopyIf(Span<int32> values, List<int32> result, delegate bool(int) condition)
	{
		for (let value in values)
		{
			if (condition(value))
				result.Add(value);
		}
	}

	static void Replace(Span<int32> values, int from, int to)
	{
		for (var value in ref values)
		{
			if (value == from)
				value = (.)to;
		}
	}

	static int Sum(Span<int32> values)
	{
		int sum = 0;
		for (let value in values)
			sum += value;
		return sum;
	}

	/// Removes repeated values of a sorted list.
	static void Unique(List<int32> values)
	{
		int count = 0;
		for (int i < values.Count)
		{
			if ((count == 0) || (values[count - 1] != values[i]))
				values[count++] = values[i];
		}
		values.Resize(count);
	}

	/// Sets the values to start, start + 1 ...
	static void Iota(Span<int32> values, int start)
	{
		for (int i < values.Length)
			values[i] = (.)(start + i);
	}

	/// A part of the operands of a node, which lives as long as the nodes.
	static Span<SDValue> OperandSlice(SelectionDAG dag, SDNode node, int start, int count = -1)
	{
		let length = (count < 0) ? (node.NumOperands - start) : count;
		let values = new:(dag.Alloc) SDValue[length]*;
		for (int i < length)
			values[i] = node[start + i];
		return .(values, length);
	}

	static int CountDefinedOperands(SDNode node)
	{
		int count = 0;
		for (int i < node.NumOperands)
		{
			if (!node[i].IsUndef)
				count++;
		}
		return count;
	}

	static void AddRepeated<T>(List<T> list, int count, T value)
	{
		for (int i < count)
			list.Add(value);
	}

	/// Makes a list of equal values.
	static void AssignRepeated<T>(List<T> list, int count, T value)
	{
		list.Clear();
		AddRepeated(list, count, value);
	}

	static bool AreEqual(Span<int32> a, Span<int32> b)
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

	static bool Contains(Span<int32> values, int wanted) => Count(values, wanted) > 0;

	/// The bit as a number, to build immediates.
	static int BitIf(bool condition, int bit) => condition ? (1 << bit) : 0;

	/// A part of a memory access that was already described.
	static MachineMemOperand GetPartOfAccess(SelectionDAG dag, MachineMemOperand memory, int offset, int size) =>
		dag.mMF.CreateMemOperand(memory, offset, LLT.Scalar(size * 8));
}
