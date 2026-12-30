// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/ScopedHashTable.h
using System;
using System.Collections;

namespace BeefLLVM.ADT;

/// Maps keys to values within nested scopes. Leaving a scope brings back what was visible before it.
class ScopedHashTable<K, V> where K : IHashable where bool : operator K == K
{
	struct Entry
	{
		public K mKey;
		public V mValue;
		public int32 mHash;
		/// The next older entry of the bucket, or -1.
		public int32 mNext;
	}

	/// All entries by age, so a scope is a tail of the list.
	List<Entry> mEntries = new .() ~ delete _;
	/// Index of the newest entry for each value of the hash's low bits, or -1.
	List<int32> mBuckets = new .() ~ delete _;

	/// To be passed to Leave.
	public int Enter() => mEntries.Count;

	public void Leave(int mark)
	{
		for (int i = mEntries.Count - 1; i >= mark; i--)
			mBuckets[mEntries[i].mHash & (mBuckets.Count - 1)] = mEntries[i].mNext;
		mEntries.RemoveRange(mark, mEntries.Count - mark);
	}

	void Link(int index)
	{
		ref Entry entry = ref mEntries[index];
		ref int32 bucket = ref mBuckets[entry.mHash & (mBuckets.Count - 1)];
		entry.mNext = bucket;
		bucket = (.)index;
	}

	/// Hides an earlier entry with the same key until the scope ends.
	public void Insert(K key, V value)
	{
		mEntries.Add(.() { mKey = key, mValue = value, mHash = (.)key.GetHashCode(), mNext = -1 });
		if (mEntries.Count <= mBuckets.Count)
		{
			Link(mEntries.Count - 1);
			return;
		}
		let count = Math.Max(mBuckets.Count * 2, 32);
		mBuckets.Clear();
		for (int i < count)
			mBuckets.Add(-1);
		for (int i < mEntries.Count)
			Link(i);
	}

	public bool TryGet(K key, out V value)
	{
		if (!mBuckets.IsEmpty)
		{
			let hash = (int32)key.GetHashCode();
			for (int32 i = mBuckets[hash & (mBuckets.Count - 1)]; i != -1; i = mEntries[i].mNext)
			{
				if ((mEntries[i].mHash == hash) && (mEntries[i].mKey == key))
				{
					value = mEntries[i].mValue;
					return true;
				}
			}
		}
		value = default;
		return false;
	}
}
