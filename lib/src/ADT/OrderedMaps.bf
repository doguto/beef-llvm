// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Stand-ins for std::map and for std::unordered_map of libstdc++, which upstream uses for profiles
using System;
using System.Collections;

namespace BeefLLVM.ADT;

/// A map in the order of its keys. Cheapest if they are added in that order. Values are not deleted.
class SortedMap<K, V> : IEnumerable<(K key, V value)> where int : operator K <=> K
{
	List<(K key, V value)> mItems = new .() ~ delete _;

	public int Count => mItems.Count;
	public bool IsEmpty => mItems.IsEmpty;
	public (K key, V value) this[int index] => mItems[index];
	public List<(K key, V value)>.Enumerator GetEnumerator() => mItems.GetEnumerator();

	/// The position of the first key that is not less.
	public int LowerBound(K key)
	{
		int first = 0, last = mItems.Count;
		if ((last != 0) && ((mItems[last - 1].key <=> key) < 0))
			return last;
		while (first < last)
		{
			let middle = (first + last) / 2;
			if ((mItems[middle].key <=> key) < 0)
				first = middle + 1;
			else
				last = middle;
		}
		return first;
	}

	public bool TryGet(K key, out V value)
	{
		let index = LowerBound(key);
		if ((index < mItems.Count) && ((mItems[index].key <=> key) == 0))
		{
			value = mItems[index].value;
			return true;
		}
		value = default;
		return false;
	}

	public V Get(K key)
	{
		TryGet(key, let value);
		return value;
	}

	public bool Contains(K key) => TryGet(key, ?);

	/// Returns true if the key is new. Its value is the default one then. The pointer is valid until the next change.
	public bool TryAdd(K key, out V* value)
	{
		let index = LowerBound(key);
		let isNew = (index == mItems.Count) || ((mItems[index].key <=> key) != 0);
		if (isNew)
			mItems.Insert(index, (key, default(V)));
		value = &mItems[index].value;
		return isNew;
	}

	public V* GetPtr(int index) => &mItems[index].value;

	public bool Remove(K key)
	{
		let index = LowerBound(key);
		if ((index == mItems.Count) || ((mItems[index].key <=> key) != 0))
			return false;
		mItems.RemoveAt(index);
		return true;
	}

	public void Clear() { mItems.Clear(); }
}

/// A map from hash codes to values that is iterated over in the same order as std::unordered_map of libstdc++ with the identity as hash function.
/// Values are not deleted.
class UnorderedMap<V> : IEnumerable<(uint64 key, V value)>
{
	const int32 cNone = -1;
	/// Stands for the node in front of the first one.
	const int32 cBeforeFirst = -2;

	struct Node
	{
		public uint64 mKey;
		public V mValue;
		public int32 mNext;
	}

	static readonly int[?] cPrimes = .(1, 13, 29, 59, 127, 257, 541, 1109, 2357, 5087, 10273, 20753, 42043, 85229, 172933, 351061, 712697, 1447153, 2938679,
		5967347, 12117689, 24607243, 49969847, 101473717, 206062531, 418453669);

	List<Node> mNodes = new .() ~ delete _;
	List<int32> mFree = new .() ~ delete _;
	/// For each bucket the node in front of its first one.
	List<int32> mBuckets = new .() ~ delete _;
	int mSizeIndex;
	int32 mFirst = cNone;
	public int Count { get; private set; }
	public bool IsEmpty => Count == 0;

	public this()
	{
		mBuckets.Add(cNone);
	}

	int BucketOf(uint64 key) => (int)(key % (uint64)mBuckets.Count);
	int32* NextOf(int32 node) => (node == cBeforeFirst) ? &mFirst : &mNodes[node].mNext;

	/// The node in front of the one with the key, or cNone.
	int32 FindBefore(uint64 key)
	{
		let bucket = BucketOf(key);
		var before = mBuckets[bucket];
		if (before == cNone)
			return cNone;
		for (;;)
		{
			let node = *NextOf(before);
			if ((node == cNone) || (BucketOf(mNodes[node].mKey) != bucket))
				return cNone;
			if (mNodes[node].mKey == key)
				return before;
			before = node;
		}
	}

	void Link(int32 node, ref int firstBucket)
	{
		let bucket = BucketOf(mNodes[node].mKey);
		if (mBuckets[bucket] != cNone)
		{
			let next = NextOf(mBuckets[bucket]);
			mNodes[node].mNext = *next;
			*next = node;
			return;
		}
		mNodes[node].mNext = mFirst;
		mFirst = node;
		if (mNodes[node].mNext != cNone)
			mBuckets[(firstBucket >= 0) ? firstBucket : BucketOf(mNodes[mNodes[node].mNext].mKey)] = node;
		mBuckets[bucket] = cBeforeFirst;
		firstBucket = bucket;
	}

	void Grow()
	{
		mSizeIndex++;
		mBuckets.Clear();
		for (int i < cPrimes[mSizeIndex])
			mBuckets.Add(cNone);
		var node = mFirst;
		mFirst = cNone;
		int firstBucket = -1;
		while (node != cNone)
		{
			let next = mNodes[node].mNext;
			Link(node, ref firstBucket);
			node = next;
		}
	}

	public bool TryGet(uint64 key, out V value)
	{
		let before = FindBefore(key);
		value = (before != cNone) ? mNodes[*NextOf(before)].mValue : default(V);
		return before != cNone;
	}

	public V Get(uint64 key)
	{
		TryGet(key, let value);
		return value;
	}

	public bool Contains(uint64 key) => FindBefore(key) != cNone;

	/// Returns true if the key is new. Its value is the default one then. The pointer is valid until the next change.
	public bool TryAdd(uint64 key, out V* value)
	{
		let before = FindBefore(key);
		if (before != cNone)
		{
			value = &mNodes[*NextOf(before)].mValue;
			return false;
		}
		if ((mBuckets.Count == 1) || (Count + 1 > mBuckets.Count))
			Grow();
		int32 node;
		if (mFree.IsEmpty)
		{
			node = (.)mNodes.Count;
			mNodes.Add(default);
		}
		else
			node = mFree.PopBack();
		mNodes[node] = .() { mKey = key };
		int firstBucket = -1;
		Link(node, ref firstBucket);
		Count++;
		value = &mNodes[node].mValue;
		return true;
	}

	public bool Remove(uint64 key)
	{
		let before = FindBefore(key);
		if (before == cNone)
			return false;
		let node = *NextOf(before);
		let bucket = BucketOf(key);
		let next = mNodes[node].mNext;
		let nextBucket = (next != cNone) ? BucketOf(mNodes[next].mKey) : -1;
		if (nextBucket != bucket)
		{
			if (nextBucket >= 0)
				mBuckets[nextBucket] = before;
			if (mBuckets[bucket] == before)
				mBuckets[bucket] = cNone;
		}
		*NextOf(before) = next;
		mFree.Add(node);
		Count--;
		return true;
	}

	public void Clear()
	{
		mNodes.Clear();
		mFree.Clear();
		mFirst = cNone;
		for (var bucket in ref mBuckets)
			bucket = cNone;
		Count = 0;
	}

	public Enumerator GetEnumerator() => .(this);

	/// The current element may be removed.
	public struct Enumerator : IEnumerator<(uint64 key, V value)>
	{
		UnorderedMap<V> mMap;
		int32 mNext;

		public this(UnorderedMap<V> map)
		{
			mMap = map;
			mNext = map.mFirst;
		}

		public Result<(uint64 key, V value)> GetNext() mut
		{
			if (mNext == cNone)
				return .Err;
			let node = mMap.mNodes[mNext];
			mNext = node.mNext;
			return (node.mKey, node.mValue);
		}
	}
}

/// A map in the order in which its keys were added. Values are not deleted.
class InsertionMap<K, V> : IEnumerable<(K key, V value)> where K : IHashable
{
	List<(K key, V value)> mItems = new .() ~ delete _;
	Dictionary<K, int> mIndices = new .() ~ delete _;

	public int Count => mItems.Count;
	public bool IsEmpty => mItems.IsEmpty;
	public (K key, V value) this[int index] => mItems[index];
	public List<(K key, V value)>.Enumerator GetEnumerator() => mItems.GetEnumerator();

	/// Returns false if the key is there already. Its value stays.
	public bool TryAdd(K key, V value)
	{
		if (!mIndices.TryAdd(key, mItems.Count))
			return false;
		mItems.Add((key, value));
		return true;
	}

	public bool TryGet(K key, out V value)
	{
		value = default;
		if (!mIndices.TryGetValue(key, let index))
			return false;
		value = mItems[index].value;
		return true;
	}

	public bool Contains(K key) => mIndices.ContainsKey(key);
}
