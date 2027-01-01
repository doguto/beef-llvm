// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/LoopAccessAnalysis.cpp: getPointersDiff, sortPtrAccesses, isConsecutiveAccess
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

static class PointerDistance
{
	/// How many elements of the type the second pointer is behind the first, if that is a constant. With a strict check, null as well
	/// if the distance is no multiple of the size.
	public static int? GetPointersDiff(IRType typeA, Value a, IRType typeB, Value b, DataLayout layout, ScalarEvolution evolution,
		bool strictCheck = false, bool checkType = true)
	{
		if (a == b)
			return 0;
		if (checkType && (typeA != typeB))
			return null;
		let space = a.mType.AddressSpace;
		if (space != b.mType.AddressSpace)
			return null;
		let width = layout.IndexBits(space);
		var offsetA = APInt(width, 0), offsetB = APInt(width, 0);
		let baseA = a.StripAndAccumulateConstantOffsets(layout, ref offsetA, true);
		let baseB = b.StripAndAccumulateConstantOffsets(layout, ref offsetB, true);
		APInt distance;
		if (baseA == baseB)
		{
			// Stripping looks through address space casts.
			let baseWidth = layout.IndexBits(baseA.mType.AddressSpace);
			distance = offsetB.SExtOrTrunc(baseWidth) - offsetA.SExtOrTrunc(baseWidth);
		}
		else
		{
			let difference = evolution.ComputeConstantDifference(evolution.GetSCEV(b), evolution.GetSCEV(a));
			if (difference == null)
				return null;
			distance = difference.Value;
		}
		if (!distance.IsSignedIntN(64))
			return null;
		let bytes = distance.SExtOrTrunc(64).SExtValue;
		let size = (int64)layout.StoreSize(typeA);
		let result = bytes / size;
		if (strictCheck && (result * size != bytes))
			return null;
		return (int)result;
	}

	/// Sorts pointers by their distance from the first. False if one of them is unknown or occurs twice. The order stays empty if the
	/// pointers are sorted already.
	public static bool SortPtrAccesses(Span<Value> pointers, IRType type, DataLayout layout, ScalarEvolution evolution, List<int32> sortedIndices)
	{
		let offsets = scope List<(int offset, int32 index)>();
		offsets.Add((0, 0));
		bool isConsecutive = true;
		for (int i = 1; i < pointers.Length; i++)
		{
			let difference = GetPointersDiff(type, pointers[0], type, pointers[i], layout, evolution, true);
			if (difference == null)
				return false;
			let offset = difference.Value;
			int low = 0, high = offsets.Count;
			while (low < high)
			{
				let middle = (low + high) / 2;
				if (offsets[middle].offset < offset)
					low = middle + 1;
				else
					high = middle;
			}
			if ((low < offsets.Count) && (offsets[low].offset == offset))
				return false;
			isConsecutive &= low == offsets.Count;
			offsets.Insert(low, (offset, (int32)i));
		}
		sortedIndices.Clear();
		if (!isConsecutive)
		{
			for (let entry in offsets)
				sortedIndices.Add(entry.index);
		}
		return true;
	}
}
