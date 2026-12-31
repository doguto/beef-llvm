// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/SparseMultiSet.h, for schedulers
using System;
using System.Collections;

namespace BeefLLVM.CodeGen;

/// Lists of operands of units by the number of a register. The lists keep the order in which their items were added.
class SUnitMultiMap
{
	public struct Entry
	{
		public SUnit mUnit;
		/// Less than 0 if it is not an operand.
		public int32 mOperand;
		public int32 mKey;
		/// The entries around it with the same key, or -1.
		public int32 mPrev;
		public int32 mNext;
	}

	List<Entry> mEntries = new .() ~ delete _;
	/// By key: the first and the last entry, plus 1.
	(int32 mFirst, int32 mLast)[] mLists = new .[0] ~ delete _;

	/// Empties the lists, and makes room for keys below count.
	public void Init(int count)
	{
		Clear();
		if (mLists.Count >= count)
			return;
		delete mLists;
		mLists = new .[count + count / 4];
	}

	public void Clear()
	{
		for (let entry in ref mEntries)
			mLists[entry.mKey] = default;
		mEntries.Clear();
	}

	public void Add(int key, SUnit unit, int operand)
	{
		let index = (int32)mEntries.Count;
		var list = ref mLists[key];
		mEntries.Add(.() { mUnit = unit, mOperand = (.)operand, mKey = (.)key, mPrev = list.mLast - 1, mNext = -1 });
		if (list.mLast != 0)
			mEntries[list.mLast - 1].mNext = index;
		else
			list.mFirst = index + 1;
		list.mLast = index + 1;
	}

	public void RemoveAll(int key) => mLists[key] = default;

	/// Returns the number of the entry before it.
	public int RemoveLast(int key)
	{
		var list = ref mLists[key];
		let previous = mEntries[list.mLast - 1].mPrev;
		list.mLast = previous + 1;
		if (previous >= 0)
			mEntries[previous].mNext = -1;
		else
			list.mFirst = 0;
		return previous;
	}

	public bool Contains(int key) => mLists[key].mFirst != 0;
	/// The number of the first entry with the key, or -1.
	public int First(int key) => mLists[key].mFirst - 1;
	public int Last(int key) => mLists[key].mLast - 1;
	public Entry this[int index] => mEntries[index];
}
