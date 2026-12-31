// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LiveIntervalUnion.cpp and llvm/include/llvm/CodeGen/LiveIntervalUnion.h
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.CodeGen;

/// The live segments of all virtual registers that are assigned to a register unit.
class LiveIntervalUnion
{
	/// Changes with the contents.
	public int32 mTag;
	public IntervalMap<SlotIndex, LiveInterval> mSegments = new .() ~ delete _;

	public bool IsEmpty => mSegments.IsEmpty;
	/// The first interval, or null.
	public LiveInterval First => IsEmpty ? null : mSegments.First.Value;

	/// Adds a range of a virtual register.
	public void Unify(LiveInterval interval, LiveRange range)
	{
		if (range.IsEmpty)
			return;
		mTag++;
		var place = mSegments.Find(range.Start);
		for (let segment in range.mSegments)
		{
			place.AdvanceTo(segment.mStart);
			place.Insert(segment.mStart, segment.mEnd, interval);
		}
	}

	/// Removes a range that was added.
	public void Extract(LiveInterval interval, LiveRange range)
	{
		if (range.IsEmpty)
			return;
		mTag++;
		var place = mSegments.Find(range.Start);
		int i = 0;
		while (true)
		{
			// Several segments of the range can be one here.
			place.Erase();
			if (!place.IsValid)
				return;
			i = range.AdvanceTo(i, place.Start);
			if (i == range.mSegments.Count)
				return;
			place.AdvanceTo(range.mSegments[i].mStart);
		}
	}

	/// Finds the virtual registers in a union that interfere with a range, and keeps them until one of the two changes.
	public class Query
	{
		LiveIntervalUnion mUnion;
		LiveRange mRange;
		int mPlace;
		IntervalMap<SlotIndex, LiveInterval>.Iterator mUnionPlace;
		List<LiveInterval> mInterfering = new .() ~ delete _;
		bool mHasStarted;
		bool mIsDone;
		int32 mTag;
		int32 mUserTag;

		/// The user tag changes when ranges do.
		public void Set(int32 userTag, LiveRange range, LiveIntervalUnion inUnion)
		{
			if ((mUserTag == userTag) && (mRange == range) && (mUnion == inUnion) && (inUnion.mTag == mTag))
				return;
			mUnion = inUnion;
			mRange = range;
			mInterfering.Clear();
			mHasStarted = false;
			mIsDone = false;
			mTag = inUnion.mTag;
			mUserTag = userTag;
		}

		public bool Interferes => !GetInterfering(1).IsEmpty;

		/// The interfering intervals, or the first ones. There can be more than asked for if they are known already.
		public Span<LiveInterval> GetInterfering(int max = int.MaxValue)
		{
			if (!mIsDone && (mInterfering.Count < max))
				mIsDone = Collect(max);
			return mInterfering;
		}

		/// Returns whether these are all.
		bool Collect(int max)
		{
			if (!mHasStarted)
			{
				mHasStarted = true;
				if (mRange.IsEmpty || mUnion.IsEmpty)
					return true;
				mPlace = 0;
				mUnionPlace = mUnion.mSegments.Find(mRange.Start);
			}
			let segments = mRange.mSegments;
			LiveInterval recent = null;
			while (mUnionPlace.IsValid)
			{
				while ((segments[mPlace].mStart < mUnionPlace.Stop) && (segments[mPlace].mEnd > mUnionPlace.Start))
				{
					let interval = mUnionPlace.Value;
					if ((interval != recent) && !mInterfering.Contains(interval))
					{
						recent = interval;
						mInterfering.Add(interval);
						if (mInterfering.Count >= max)
							return false;
					}
					mUnionPlace.MoveNext();
					if (!mUnionPlace.IsValid)
						return true;
				}
				mPlace = mRange.AdvanceTo(mPlace, mUnionPlace.Start);
				if (mPlace == segments.Count)
					return true;
				if (segments[mPlace].mStart < mUnionPlace.Stop)
					continue;
				mUnionPlace.AdvanceTo(segments[mPlace].mStart);
			}
			return true;
		}
	}
}
