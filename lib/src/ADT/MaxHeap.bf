// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Stands in for std::priority_queue
using System;
using System.Collections;

namespace BeefLLVM.ADT;

/// Hands out items by falling key.
class MaxHeap<T>
{
	List<(int64 mKey, T mItem)> mItems = new .() ~ delete _;

	public bool IsEmpty => mItems.IsEmpty;
	public int Count => mItems.Count;
	public int64 TopKey => mItems[0].mKey;

	public void Push(int64 key, T item)
	{
		mItems.Add((key, item));
		int at = mItems.Count - 1;
		while (at > 0)
		{
			let parent = (at - 1) / 2;
			if (mItems[parent].mKey >= key)
				break;
			mItems[at] = mItems[parent];
			at = parent;
		}
		mItems[at] = (key, item);
	}

	public T Pop()
	{
		let top = mItems[0].mItem;
		let last = mItems.PopBack();
		if (mItems.IsEmpty)
			return top;
		int at = 0;
		while (true)
		{
			int child = at * 2 + 1;
			if (child >= mItems.Count)
				break;
			if ((child + 1 < mItems.Count) && (mItems[child + 1].mKey > mItems[child].mKey))
				child++;
			if (mItems[child].mKey <= last.mKey)
				break;
			mItems[at] = mItems[child];
			at = child;
		}
		mItems[at] = last;
		return top;
	}
}
