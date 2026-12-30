// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/BitVector.h
using System;
using System.Collections;

namespace BeefLLVM.ADT;

/// A set of small numbers. It grows as needed when bits are set.
class BitVector
{
	List<uint64> mWords = new .() ~ delete _;
	public int mCount;
	/// All words outside of these positions are zero. Sets of neighbouring numbers are common.
	int mFirstWord, mEndWord;

	public this(int count = 0)
	{
		Resize(count);
	}

	/// The number of bits, set or not.
	public int Count => mCount;

	/// Makes room for a number of bits, never fewer than before.
	public void Resize(int count)
	{
		mCount = Math.Max(mCount, count);
		while (mWords.Count * 64 < mCount)
			mWords.Add(0);
	}

	public bool this[int index]
	{
		get => (index < mCount) && (((mWords[index >> 6] >> (index & 63)) & 1) != 0);
		set
		{
			if (value)
				Add(index);
			else
				Remove(index);
		}
	}

	/// Makes room in the range of words that may have bits.
	void Extend(int firstWord, int endWord)
	{
		if (firstWord >= endWord)
			return;
		mFirstWord = (mFirstWord == mEndWord) ? firstWord : Math.Min(mFirstWord, firstWord);
		mEndWord = Math.Max(mEndWord, endWord);
	}

	public void Add(int index)
	{
		if (index >= mCount)
			Resize(index + 1);
		Extend(index >> 6, (index >> 6) + 1);
		mWords[index >> 6] |= (uint64)1 << (index & 63);
	}

	public void Remove(int index)
	{
		if (index < mCount)
			mWords[index >> 6] &= ~((uint64)1 << (index & 63));
	}

	/// Adds the bits of another set. True if that changed this one.
	public bool Add(BitVector other)
	{
		Resize(other.mCount);
		Extend(other.mFirstWord, other.mEndWord);
		uint64 added = 0;
		for (int i = other.mFirstWord; i < other.mEndWord; i++)
		{
			added |= other.mWords[i] & ~mWords[i];
			mWords[i] |= other.mWords[i];
		}
		return added != 0;
	}

	/// Keeps the bits that are also in another set.
	public void Intersect(BitVector other)
	{
		for (int i = mFirstWord; i < mEndWord; i++)
			mWords[i] &= (i < other.mWords.Count) ? other.mWords[i] : 0;
	}

	public void Clear()
	{
		for (int i = mFirstWord; i < mEndWord; i++)
			mWords[i] = 0;
		mFirstWord = mEndWord = 0;
	}

	public void Set(BitVector other)
	{
		mWords.Clear();
		mWords.AddRange(other.mWords);
		mCount = other.mCount;
		mFirstWord = other.mFirstWord;
		mEndWord = other.mEndWord;
	}

	public void AddAll()
	{
		for (int i < mCount)
			Add(i);
	}

	public bool IsEmpty => First < 0;
	public bool IsFull => SetCount == mCount;

	/// The number of bits that are set.
	public int SetCount
	{
		get
		{
			int count = 0;
			for (int i = mFirstWord; i < mEndWord; i++)
			{
				for (var word = mWords[i]; word != 0; word &= word - 1)
					count++;
			}
			return count;
		}
	}

	public bool Intersects(BitVector other)
	{
		for (int i = Math.Max(mFirstWord, other.mFirstWord); i < Math.Min(mEndWord, other.mEndWord); i++)
		{
			if ((mWords[i] & other.mWords[i]) != 0)
				return true;
		}
		return false;
	}

	public bool Contains(BitVector other)
	{
		for (int i = other.mFirstWord; i < other.mEndWord; i++)
		{
			if ((other.mWords[i] & ~((i < mWords.Count) ? mWords[i] : 0)) != 0)
				return false;
		}
		return true;
	}

	public bool HasSameBits(BitVector other) => Contains(other) && other.Contains(this);

	/// The first bit from a position on that is set, or -1.
	public int Next(int from)
	{
		int index = from >> 6;
		var mask = ~(uint64)0 << (from & 63);
		if (index < mFirstWord)
		{
			index = mFirstWord;
			mask = ~(uint64)0;
		}
		if (index >= mEndWord)
			return -1;
		var word = mWords[index] & mask;
		while (word == 0)
		{
			if (++index == mEndWord)
				return -1;
			word = mWords[index];
		}
		return index * 64 + BeefLLVM.Support.MathExtras.CountTrailingZeros(word);
	}

	public int First => Next(0);

	/// The same for equal sets.
	public int BitsHash
	{
		get
		{
			uint64 hash = 0;
			for (int i = mFirstWord; i < mEndWord; i++)
			{
				// Words without bits do not count, as sets may differ in their size.
				if (mWords[i] == 0)
					continue;
				hash = (hash ^ mWords[i] ^ ((uint64)i << 32)) &* 0x9E3779B97F4A7C15;
				hash ^= hash >> 29;
			}
			return (.)hash;
		}
	}

	public Enumerator GetEnumerator() => .(this);

	/// Goes over the bits that are set, in ascending order.
	public struct Enumerator : IEnumerator<int>
	{
		BitVector mBits;
		int mNext;

		public this(BitVector bits)
		{
			mBits = bits;
			mNext = 0;
		}

		public Result<int> GetNext() mut
		{
			let bit = mBits.Next(mNext);
			if (bit < 0)
				return .Err;
			mNext = bit + 1;
			return bit;
		}
	}
}
