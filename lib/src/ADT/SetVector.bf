// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/SetVector.h
using System;
using System.Collections;

namespace BeefLLVM.ADT;

/// A set that remembers the order of insertion.
class SetVector<T> where T : IHashable
{
	public List<T> mItems = new .() ~ delete _;
	HashSet<T> mSet = new .() ~ delete _;

	public int Count => mItems.Count;
	public bool IsEmpty => mItems.IsEmpty;
	public T Back => mItems.Back;
	public T this[int index] => mItems[index];
	public bool Contains(T item) => mSet.Contains(item);
	public List<T>.Enumerator GetEnumerator() => mItems.GetEnumerator();

	/// Returns whether the item is new.
	public bool Add(T item)
	{
		if (!mSet.Add(item))
			return false;
		mItems.Add(item);
		return true;
	}

	public T PopBack()
	{
		let item = mItems.PopBack();
		mSet.Remove(item);
		return item;
	}

	/// Takes linear time.
	public bool Remove(T item)
	{
		if (!mSet.Remove(item))
			return false;
		mItems.Remove(item);
		return true;
	}

	public void Clear()
	{
		mItems.Clear();
		mSet.Clear();
	}
}
