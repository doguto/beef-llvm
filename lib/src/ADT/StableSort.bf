// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using System.Collections;

namespace BeefLLVM.ADT;

static class StableSort
{
	/// Sorts a list and keeps the order of items that compare equal, as std::stable_sort does. A merge sort.
	public static void Sort<T>(List<T> list, delegate int(T a, T b) compare)
	{
		let count = list.Count;
		let other = scope List<T>();
		other.Count = count;
		var from = list.Ptr, to = other.Ptr;
		for (int width = 1; width < count; width *= 2)
		{
			for (int start = 0; start < count; start += 2 * width)
			{
				int a = start, b = Math.Min(start + width, count);
				let middle = b, end = Math.Min(start + 2 * width, count);
				for (int i = start; i < end; i++)
					to[i] = ((a < middle) && ((b >= end) || (compare(from[a], from[b]) <= 0))) ? from[a++] : from[b++];
			}
			Swap!(from, to);
		}
		if (from != list.Ptr)
			Internal.MemCpy(list.Ptr, from, count * strideof(T));
	}
}
