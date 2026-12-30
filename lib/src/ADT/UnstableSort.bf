// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/STLExtras.h (llvm::sort)
using System;
using System.Collections;

namespace BeefLLVM.ADT;

/// Sorts in the way of upstream's builds with GCC's library. Needed where the order of equal items can be seen in the output.
static class UnstableSort
{
	/// Shorter ranges are left to the insertion sort at the end.
	const int cMinPartition = 16;

	public static void Sort<T>(List<T> list, delegate int(T a, T b) compare)
	{
		int depth = 0;
		for (int size = list.Count; size > 1; size /= 2)
			depth += 2;
		Partition(list, 0, list.Count, depth, compare);
		for (int i = 1; i < list.Count; i++)
		{
			let item = list[i];
			int position = i;
			while ((position > 0) && (compare(item, list[position - 1]) < 0))
			{
				list[position] = list[position - 1];
				position--;
			}
			list[position] = item;
		}
	}

	/// Moves small items before large ones until all unordered ranges are short.
	static void Partition<T>(List<T> list, int start, int end, int maxDepth, delegate int(T a, T b) compare)
	{
		int last = end;
		for (int depth = maxDepth; (last - start > cMinPartition) && (depth > 0); depth--)
		{
			let middle = start + (last - start) / 2;
			Swap(list, start, GetMedian(list, start + 1, middle, last - 1, compare));
			let pivot = list[start];
			int low = start + 1, high = last;
			while (true)
			{
				while (compare(list[low], pivot) < 0)
					low++;
				high--;
				while (compare(pivot, list[high]) < 0)
					high--;
				if (low >= high)
					break;
				Swap(list, low, high);
				low++;
			}
			Partition(list, low, last, depth - 1, compare);
			last = low;
		}
	}

	static void Swap<T>(List<T> list, int a, int b)
	{
		let item = list[a];
		list[a] = list[b];
		list[b] = item;
	}

	static int GetMedian<T>(List<T> list, int a, int b, int c, delegate int(T a, T b) compare)
	{
		bool IsLess(int x, int y) => compare(list[x], list[y]) < 0;
		if (IsLess(a, b))
			return IsLess(b, c) ? b : IsLess(a, c) ? c : a;
		return IsLess(a, c) ? a : IsLess(b, c) ? c : b;
	}
}
