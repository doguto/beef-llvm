// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/IntervalMap.h
using System;
using System.Collections;
using System.Diagnostics;

namespace BeefLLVM.ADT;

/// Maps intervals, which include their start but not their end, to values. Intervals do not overlap; adjacent ones with the same value become one.
/// They are kept in order in chunks of limited size, in place of upstream's tree.
class IntervalMap<TKey, T> where TKey : struct where bool : operator TKey == TKey where bool : operator TKey < TKey where bool : operator TKey <= TKey where bool : operator T == T
{
	const int cChunkSize = 64;

	struct Entry
	{
		public TKey mStart;
		public TKey mStop;
		public T mValue;
	}

	class Chunk
	{
		public int mCount;
		public Entry[cChunkSize] mEntries;

		public void Insert(int at, Entry entry)
		{
			Internal.MemMove(&mEntries[at + 1], &mEntries[at], (mCount - at) * strideof(Entry));
			mEntries[at] = entry;
			mCount++;
		}

		public void Remove(int at)
		{
			mCount--;
			Internal.MemMove(&mEntries[at], &mEntries[at + 1], (mCount - at) * strideof(Entry));
		}
	}

	/// None is empty.
	List<Chunk> mChunks = new .() ~ DeleteContainerAndItems!(_);

	public bool IsEmpty => mChunks.IsEmpty;
	public void Clear() => ClearAndDeleteItems!(mChunks);

	/// The first interval.
	public Iterator First => .(this);
	/// The first interval that ends after a key.
	public Iterator Find(TKey key) => .(this)..Find(key);
	/// The value at a key, or the default one.
	public T Lookup(TKey key)
	{
		let place = Find(key);
		return (place.IsValid && (place.Start <= key)) ? place.Value : default;
	}
	public void Insert(TKey start, TKey stop, T value) => Find(start).Insert(start, stop, value);

	/// The place of an interval, or the end. Only the iterator through which the map changes stays right.
	public struct Iterator
	{
		IntervalMap<TKey, T> mMap;
		int mChunk;
		int mIndex;

		public this(IntervalMap<TKey, T> map)
		{
			mMap = map;
			mChunk = 0;
			mIndex = 0;
		}

		ref Entry Current => ref mMap.mChunks[mChunk].mEntries[mIndex];

		public bool IsValid => (mMap != null) && (mChunk < mMap.mChunks.Count);
		public TKey Start => Current.mStart;
		public TKey Stop
		{
			get => Current.mStop;
			set => Current.mStop = value;
		}
		public T Value => Current.mValue;

		public void MoveNext() mut
		{
			if (++mIndex == mMap.mChunks[mChunk].mCount)
			{
				mChunk++;
				mIndex = 0;
			}
		}

		/// This can start at the end.
		public void MovePrev() mut
		{
			if (mIndex == 0)
				mIndex = mMap.mChunks[--mChunk].mCount;
			mIndex--;
		}

		/// Goes to the first interval that ends after a key.
		public void Find(TKey key) mut
		{
			mChunk = 0;
			FindFrom(key);
		}

		/// The same for a key that is not before the current interval.
		public void AdvanceTo(TKey key) mut
		{
			if (!IsValid)
				return;
			let chunk = mMap.mChunks[mChunk];
			if (chunk.mEntries[chunk.mCount - 1].mStop <= key)
			{
				mChunk++;
				FindFrom(key);
				return;
			}
			while (chunk.mEntries[mIndex].mStop <= key)
				mIndex++;
		}

		void FindFrom(TKey key) mut
		{
			var end = mMap.mChunks.Count;
			while (mChunk < end)
			{
				let middle = (mChunk + end) / 2;
				let chunk = mMap.mChunks[middle];
				if (chunk.mEntries[chunk.mCount - 1].mStop <= key)
					mChunk = middle + 1;
				else
					end = middle;
			}
			mIndex = 0;
			if (!IsValid)
				return;
			let chunk = mMap.mChunks[mChunk];
			end = chunk.mCount;
			while (mIndex < end)
			{
				let middle = (mIndex + end) / 2;
				if (chunk.mEntries[middle].mStop <= key)
					mIndex = middle + 1;
				else
					end = middle;
			}
		}

		/// Inserts an interval before the current one, which is the place that Find gives for its start, and goes to it.
		public void Insert(TKey start, TKey stop, T value) mut
		{
			Debug.Assert(!IsValid || (stop <= Start));
			let joinsNext = IsValid && (stop == Start) && (value == Value);
			if ((mChunk > 0) || (mIndex > 0))
			{
				var previous = this;
				previous.MovePrev();
				if ((previous.Stop == start) && (previous.Value == value))
				{
					previous.Stop = joinsNext ? Stop : stop;
					if (joinsNext)
						Erase();
					this = previous;
					return;
				}
			}
			if (joinsNext)
			{
				Current.mStart = start;
				return;
			}
			let chunks = mMap.mChunks;
			if (!IsValid)
			{
				if (chunks.IsEmpty)
					chunks.Add(new .());
				mChunk = chunks.Count - 1;
				mIndex = chunks[mChunk].mCount;
			}
			var chunk = chunks[mChunk];
			if (chunk.mCount == cChunkSize)
			{
				// Intervals that come in order fill the chunks.
				let half = (mIndex == cChunkSize) ? cChunkSize : cChunkSize / 2;
				let next = new Chunk();
				next.mCount = cChunkSize - half;
				Internal.MemCpy(&next.mEntries, &chunk.mEntries[half & (cChunkSize - 1)], next.mCount * strideof(Entry));
				chunk.mCount = half;
				chunks.Insert(mChunk + 1, next);
				if (mIndex >= half)
				{
					mIndex -= half;
					mChunk++;
					chunk = next;
				}
			}
			chunk.Insert(mIndex, .() { mStart = start, mStop = stop, mValue = value });
		}

		/// Removes the current interval and goes to the next one.
		public void Erase() mut
		{
			let chunk = mMap.mChunks[mChunk];
			chunk.Remove(mIndex);
			if (chunk.mCount == 0)
			{
				delete chunk;
				mMap.mChunks.RemoveAt(mChunk);
			}
			else if (mIndex < chunk.mCount)
				return;
			else
				mChunk++;
			mIndex = 0;
		}
	}
}
