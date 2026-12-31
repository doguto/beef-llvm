// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/PriorityWorklist.h
using System;
using System.Collections;

namespace BeefLLVM.ADT;

/// A stack where adding something that is already in it moves it to the top.
class PriorityWorklist<T> where T : class, IHashable
{
	/// Null where something was moved away from.
	List<T> mItems = new .() ~ delete _;
	Dictionary<T, int> mIndices = new .() ~ delete _;

	public bool IsEmpty => mIndices.Count == 0;

	public bool Contains(T item) => mIndices.ContainsKey(item);

	public void Add(T item)
	{
		if (mIndices.TryGetValue(item, let index))
		{
			if (index == mItems.Count - 1)
				return;
			mItems[index] = null;
		}
		mIndices[item] = mItems.Count;
		mItems.Add(item);
	}

	public T PopBack()
	{
		let item = mItems.PopBack();
		mIndices.Remove(item);
		while (!mItems.IsEmpty && (mItems.Back == null))
			mItems.PopBack();
		return item;
	}
}
