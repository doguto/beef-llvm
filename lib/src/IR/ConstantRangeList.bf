// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/ConstantRangeList.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

/// Signed 64-bit ranges in ascending order that neither overlap nor touch.
class ConstantRangeList
{
	public List<(int64 mStart, int64 mEnd)> mRanges = new .() ~ delete _;

	public bool IsEmpty => mRanges.IsEmpty;
	public void Clear() => mRanges.Clear();

	public void Set(ConstantRangeList other)
	{
		mRanges.Clear();
		mRanges.AddRange(other.mRanges);
	}

	/// From the bounds of an initializes attribute.
	public void Set(IRAttribute attr)
	{
		mRanges.Clear();
		for (int i = 0; i < attr.mBounds.Count; i += 2)
			mRanges.Add((attr.mBounds[i].SExtValue, attr.mBounds[i + 1].SExtValue));
	}

	public IRAttribute ToAttribute()
	{
		let attr = new IRAttribute(.Initializes);
		if (attr.mBounds == null)
			attr.mBounds = new .();
		for (let (start, end) in mRanges)
		{
			attr.mBounds.Add(APInt(64, (uint64)start));
			attr.mBounds.Add(APInt(64, (uint64)end));
		}
		return attr;
	}

	public bool Equals(ConstantRangeList other)
	{
		if (mRanges.Count != other.mRanges.Count)
			return false;
		for (int i < mRanges.Count)
		{
			if ((mRanges[i].mStart != other.mRanges[i].mStart) || (mRanges[i].mEnd != other.mRanges[i].mEnd))
				return false;
		}
		return true;
	}

	/// Unites with a range.
	public void Insert(int64 start, int64 end)
	{
		if (start >= end)
			return;
		var start, end;
		int index = 0;
		while ((index < mRanges.Count) && (mRanges[index].mEnd < start))
			index++;
		int last = index;
		while ((last < mRanges.Count) && (mRanges[last].mStart <= end))
		{
			start = Math.Min(start, mRanges[last].mStart);
			end = Math.Max(end, mRanges[last].mEnd);
			last++;
		}
		mRanges.RemoveRange(index, last - index);
		mRanges.Insert(index, (start, end));
	}

	public void Subtract(int64 start, int64 end)
	{
		if (start >= end)
			return;
		let result = scope List<(int64 mStart, int64 mEnd)>();
		for (let range in mRanges)
		{
			if ((end <= range.mStart) || (range.mEnd <= start))
			{
				result.Add(range);
				continue;
			}
			if (range.mStart < start)
				result.Add((range.mStart, start));
			if (end < range.mEnd)
				result.Add((end, range.mEnd));
		}
		mRanges.Clear();
		mRanges.AddRange(result);
	}

	public void UniteWith(ConstantRangeList other)
	{
		for (let (start, end) in other.mRanges)
			Insert(start, end);
	}

	public void IntersectWith(ConstantRangeList other)
	{
		let result = scope List<(int64 mStart, int64 mEnd)>();
		int i = 0, j = 0;
		while ((i < mRanges.Count) && (j < other.mRanges.Count))
		{
			let a = mRanges[i], b = other.mRanges[j];
			let start = Math.Max(a.mStart, b.mStart), end = Math.Min(a.mEnd, b.mEnd);
			if (start < end)
				result.Add((start, end));
			if (a.mEnd < b.mEnd)
				i++;
			else
				j++;
		}
		mRanges.Clear();
		mRanges.AddRange(result);
	}
}
