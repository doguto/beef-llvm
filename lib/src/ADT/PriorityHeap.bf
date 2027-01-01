// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Stands in for std::priority_queue of libstdc++ where its order of equal items shows
using System;
using System.Collections;

namespace BeefLLVM.ADT;

/// Hands out the greatest item first.
class PriorityHeap<T>
{
	List<T> mItems = new .() ~ delete _;
	delegate bool(in T a, in T b) mIsLess ~ delete _;

	/// The heap owns the delegate.
	public this(delegate bool(in T a, in T b) isLess)
	{
		mIsLess = isLess;
	}

	public bool IsEmpty => mItems.IsEmpty;

	void SiftUp(int from, T item)
	{
		int hole = from;
		while (hole > 0)
		{
			let parent = (hole - 1) / 2;
			if (!mIsLess(mItems[parent], item))
				break;
			mItems[hole] = mItems[parent];
			hole = parent;
		}
		mItems[hole] = item;
	}

	public void Push(T item)
	{
		mItems.Add(item);
		SiftUp(mItems.Count - 1, item);
	}

	public T Pop()
	{
		let top = mItems[0];
		let last = mItems.PopBack();
		let count = mItems.Count;
		if (count == 0)
			return top;
		// The hole goes down to a leaf first, and only then does the last item go up from there.
		int hole = 0;
		while (hole < (count - 1) / 2)
		{
			int child = 2 * (hole + 1);
			if (mIsLess(mItems[child], mItems[child - 1]))
				child--;
			mItems[hole] = mItems[child];
			hole = child;
		}
		if ((count % 2 == 0) && (hole == (count - 2) / 2))
		{
			mItems[hole] = mItems[2 * hole + 1];
			hole = 2 * hole + 1;
		}
		SiftUp(hole, last);
		return top;
	}
}
