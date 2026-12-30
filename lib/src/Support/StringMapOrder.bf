// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the bucket layout of llvm/lib/Support/StringMap.cpp
using System;
using System.Collections;

namespace BeefLLVM.Support;

/// Reproduces the order in which upstream iterates over a string map that had these keys inserted.
class StringMapOrder
{
	struct Bucket
	{
		/// Index of the key plus one.
		public int mKey;
		public uint32 mHash;
	}

	List<Bucket> mBuckets = new .() ~ delete _;
	int mCount;

	public this()
	{
		mBuckets.Resize(16);
	}

	static void Place(List<Bucket> buckets, Bucket bucket)
	{
		let mask = buckets.Count - 1;
		var index = (int)bucket.mHash & mask;
		for (int step = 1; buckets[index].mKey != 0; step++)
			index = (index + step) & mask;
		buckets[index] = bucket;
	}

	/// Keys have to be different from each other.
	public void Add(StringView key)
	{
		Place(mBuckets, .() { mKey = ++mCount, mHash = (uint32)XXHash.XXH3(key) });
		if (mCount * 4 <= mBuckets.Count * 3)
			return;
		let grown = new List<Bucket>();
		grown.Resize(mBuckets.Count * 2);
		for (let bucket in mBuckets)
		{
			if (bucket.mKey != 0)
				Place(grown, bucket);
		}
		delete mBuckets;
		mBuckets = grown;
	}

	/// Appends the indices of the keys, in the order they were added, by iteration order.
	public void GetOrder(List<int> order)
	{
		for (let bucket in mBuckets)
		{
			if (bucket.mKey != 0)
				order.Add(bucket.mKey - 1);
		}
	}
}
