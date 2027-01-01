// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/DenseMap.h, only what decides about the order of the elements of a DenseMap<unsigned, T>
using System;
using System.Collections;

namespace BeefLLVM.ADT;

/// A map whose elements have the same order as upstream, for algorithms whose results depend on it. Nothing can be removed.
class DenseUIntMap<T>
{
	/// Not possible as keys, just as the number before it.
	const uint32 cEmpty = uint32.MaxValue;

	(uint32 mKey, T mValue)[] mBuckets ~ delete _;
	public int Count { get; private set; }

	/// The bucket with the key, or the one where it belongs.
	int Find(uint32 key)
	{
		let mask = (uint32)mBuckets.Count - 1;
		var bucket = (key &* 37) & mask;
		for (uint32 step = 1; (mBuckets[bucket].mKey != key) && (mBuckets[bucket].mKey != cEmpty); step++)
			bucket = (bucket &+ step) & mask;
		return bucket;
	}

	void Grow(int size)
	{
		let old = mBuckets;
		mBuckets = new .[size];
		for (var bucket in ref mBuckets)
			bucket.mKey = cEmpty;
		if (old == null)
			return;
		for (let bucket in old)
		{
			if (bucket.mKey != cEmpty)
				mBuckets[Find(bucket.mKey)] = bucket;
		}
		delete old;
	}

	public bool TryGetValue(uint32 key, out T value)
	{
		value = default;
		if (mBuckets == null)
			return false;
		let bucket = mBuckets[Find(key)];
		value = bucket.mValue;
		return bucket.mKey == key;
	}

	/// Adds an element or changes its value.
	public void Set(uint32 key, T value)
	{
		if (mBuckets == null)
			Grow(64);
		var bucket = Find(key);
		if (mBuckets[bucket].mKey == cEmpty)
		{
			if ((Count + 1) * 4 >= mBuckets.Count * 3)
			{
				Grow(mBuckets.Count * 2);
				bucket = Find(key);
			}
			Count++;
		}
		mBuckets[bucket] = (key, value);
	}

	/// Adds the values in their order to a list.
	public void GetValues(List<T> values)
	{
		if (mBuckets == null)
			return;
		for (let bucket in mBuckets)
		{
			if (bucket.mKey != cEmpty)
				values.Add(bucket.mValue);
		}
	}
}
