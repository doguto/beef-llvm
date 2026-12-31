// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/SparseBitVector.h, with a sorted array in place of a linked list
using System;
using System.Collections;

namespace BeefLLVM.ADT;

/// A set of numbers that needs little space when few of its ranges are in use.
class SparseBitVector : IEnumerable<int>
{
	List<(int32 mWord, uint64 mBits)> mItems = new .() ~ delete _;

	public bool IsEmpty => mItems.IsEmpty;

	/// The place of a word in the list, or the one to insert it at as a negative number minus 1.
	int Find(int word)
	{
		int low = 0, high = mItems.Count - 1;
		// Mostly the last one is asked for.
		if ((high >= 0) && (mItems[high].mWord < word))
			return -high - 2;
		while (low <= high)
		{
			let middle = (low + high) / 2;
			let found = mItems[middle].mWord;
			if (found == word)
				return middle;
			if (found < word)
				low = middle + 1;
			else
				high = middle - 1;
		}
		return -low - 1;
	}

	public bool Contains(int index)
	{
		let place = Find(index >> 6);
		return (place >= 0) && (((mItems[place].mBits >> (index & 63)) & 1) != 0);
	}

	public void Add(int index)
	{
		let bit = (uint64)1 << (index & 63);
		let place = Find(index >> 6);
		if (place >= 0)
			mItems[place].mBits |= bit;
		else
			mItems.Insert(-place - 1, ((.)(index >> 6), bit));
	}

	public void Remove(int index)
	{
		let place = Find(index >> 6);
		if (place < 0)
			return;
		mItems[place].mBits &= ~((uint64)1 << (index & 63));
		if (mItems[place].mBits == 0)
			mItems.RemoveAt(place);
	}

	public void Clear() => mItems.Clear();

	/// Takes over the contents of another set, which is empty after that.
	public void Take(SparseBitVector other)
	{
		Swap!(mItems, other.mItems);
		other.mItems.Clear();
	}

	public Enumerator GetEnumerator() => .(this);

	/// The numbers in ascending order.
	public struct Enumerator : IEnumerator<int>
	{
		SparseBitVector mSet;
		int mPlace = -1;
		uint64 mBits;

		public this(SparseBitVector set)
		{
			mSet = set;
			mBits = 0;
		}

		public Result<int> GetNext() mut
		{
			while (mBits == 0)
			{
				if (++mPlace >= mSet.mItems.Count)
					return .Err;
				mBits = mSet.mItems[mPlace].mBits;
			}
			let bit = BeefLLVM.Support.MathExtras.CountTrailingZeros(mBits);
			mBits &= mBits - 1;
			return ((int)mSet.mItems[mPlace].mWord << 6) + bit;
		}
	}
}
