// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/ScopedHashTable.h
using System;
using System.Collections;

namespace BeefLLVM.ADT;

/// A hash table where leaving a scope drops what was added since it was entered. Newer entries hide older ones with an equal key.
class ScopedHashTable<K, V> where K : IHashable where bool : operator K == K
{
	struct Entry
	{
		public int mHash;
		/// The next older entry in the same bucket, or -1.
		public int mNext;
		public K mKey;
		public V mValue;
	}

	/// In the order they were added, so that leaving a scope only cuts off the end.
	List<Entry> mEntries = new .() ~ delete _;
	List<int> mScopes = new .() ~ delete _;
	int[] mBuckets = new int[64] ~ delete _;

	public this()
	{
		for (var bucket in ref mBuckets)
			bucket = -1;
	}

	public void EnterScope() => mScopes.Add(mEntries.Count);

	public void LeaveScope()
	{
		let count = mScopes.PopBack();
		while (mEntries.Count > count)
		{
			let entry = ref mEntries.Back;
			mBuckets[entry.mHash & (mBuckets.Count - 1)] = entry.mNext;
			mEntries.PopBack();
		}
	}

	public void Add(K key, V value)
	{
		if (mEntries.Count >= mBuckets.Count)
			Grow();
		Entry entry;
		entry.mHash = key.GetHashCode();
		let bucket = entry.mHash & (mBuckets.Count - 1);
		entry.mNext = mBuckets[bucket];
		entry.mKey = key;
		entry.mValue = value;
		mBuckets[bucket] = mEntries.Count;
		mEntries.Add(entry);
	}

	void Grow()
	{
		let count = mBuckets.Count * 2;
		delete mBuckets;
		mBuckets = new int[count];
		for (var bucket in ref mBuckets)
			bucket = -1;
		for (int i < mEntries.Count)
		{
			var entry = ref mEntries[i];
			let bucket = entry.mHash & (count - 1);
			entry.mNext = mBuckets[bucket];
			mBuckets[bucket] = i;
		}
	}

	public bool TryGet(K key, out V value)
	{
		let hash = key.GetHashCode();
		for (int i = mBuckets[hash & (mBuckets.Count - 1)]; i >= 0; i = mEntries[i].mNext)
		{
			if ((mEntries[i].mHash == hash) && (mEntries[i].mKey == key))
			{
				value = mEntries[i].mValue;
				return true;
			}
		}
		value = default;
		return false;
	}
}
