// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using System.Collections;

namespace BeefLLVM.ADT;

/// Sorts lists and keeps the order of items that compare equal.
/// Upstream sorts some lists with functions that don't define an order: a may come before b and b before c, but not a before c.
/// What comes out then depends on which items are compared. So this makes the same comparisons as the std::stable_sort of
/// libstdc++, with which upstream's programs are built: runs of 7 items are sorted by insertion, then merged in each half,
/// then the halves are merged.
static class StableSort
{
	const int cRunLength = 7;

	public static void Sort<T>(List<T> list, delegate int(T a, T b) compare)
	{
		let count = list.Count;
		if (count < 2)
			return;
		let buffer = scope List<T>();
		buffer.Count = count;
		let half = (count + 1) / 2;
		SortHalf(list.Ptr, half, buffer.Ptr, compare);
		SortHalf(list.Ptr + half, count - half, buffer.Ptr, compare);
		if (count % 2 == 0)
		{
			Internal.MemCpy(buffer.Ptr, list.Ptr, half * strideof(T));
			Merge(buffer.Ptr, half, list.Ptr + half, count - half, list.Ptr, compare);
		}
		else
			MergeBackward(list.Ptr, half, count - half, buffer.Ptr, compare);
	}

	static void SortHalf<T>(T* items, int count, T* buffer, delegate int(T a, T b) compare)
	{
		for (int start = 0; start < count; start += cRunLength)
			InsertionSort(items + start, Math.Min(cRunLength, count - start), compare);
		var from = items, to = buffer;
		for (int width = cRunLength; width < count; width *= 2)
		{
			for (int start = 0; start < count; start += 2 * width)
			{
				let first = Math.Min(width, count - start);
				Merge(from + start, first, from + start + first, Math.Min(width, count - start - first), to + start, compare);
			}
			Swap!(from, to);
		}
		if (from != items)
			Internal.MemCpy(items, from, count * strideof(T));
	}

	static void InsertionSort<T>(T* items, int count, delegate int(T a, T b) compare)
	{
		for (int i = 1; i < count; i++)
		{
			let item = items[i];
			var place = i;
			// The first item is tried before the neighbours.
			if (compare(item, items[0]) < 0)
				place = 0;
			else
			{
				while (compare(item, items[place - 1]) < 0)
					place--;
			}
			Internal.MemMove(items + place + 1, items + place, (i - place) * strideof(T));
			items[place] = item;
		}
	}

	/// Merges two sorted lists. The second one may be the end of the result.
	static void Merge<T>(T* a, int aCount, T* b, int bCount, T* result, delegate int(T a, T b) compare)
	{
		int i = 0, j = 0;
		while ((i < aCount) && (j < bCount))
		{
			let takesSecond = compare(b[j], a[i]) < 0;
			result[i + j] = takesSecond ? b[j] : a[i];
			if (takesSecond)
				j++;
			else
				i++;
		}
		let end = result + i + j;
		if (i < aCount)
			Internal.MemCpy(end, a + i, (aCount - i) * strideof(T));
		else if (end != b + j)
			Internal.MemCpy(end, b + j, (bCount - j) * strideof(T));
	}

	/// Merges two neighbouring sorted lists in place from their ends.
	static void MergeBackward<T>(T* items, int aCount, int bCount, T* buffer, delegate int(T a, T b) compare)
	{
		Internal.MemCpy(buffer, items + aCount, bCount * strideof(T));
		int i = aCount, j = bCount;
		while ((i > 0) && (j > 0))
		{
			let end = items + i + j - 1;
			if (compare(buffer[j - 1], items[i - 1]) < 0)
				*end = items[--i];
			else
				*end = buffer[--j];
		}
		Internal.MemCpy(items, buffer, j * strideof(T));
	}
}
