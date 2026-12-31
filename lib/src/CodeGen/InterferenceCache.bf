// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/InterferenceCache.cpp and llvm/lib/CodeGen/InterferenceCache.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Remembers for some physical registers where in each block they are first and last in use.
class InterferenceCache
{
	/// At most this many cursors can be at different registers.
	public const int cCount = 32;

	struct Block
	{
		public int32 mTag;
		/// Invalid if the register is free in the block.
		public SlotIndex mFirst;
		public SlotIndex mLast;
	}

	/// How far the search has come in the ranges of one register unit.
	struct Unit
	{
		public LiveIntervalUnion mUnion;
		public IntervalMap<SlotIndex, LiveInterval>.Iterator mPlace;
		public int32 mTag;
		/// Where the code uses the unit itself.
		public LiveRange mFixed;
		public int mFixedPlace;
	}

	class Entry
	{
		public MCRegister mPhysical;
		public int mReferences;
		/// The blocks with this tag are up to date.
		int32 mTag;
		MachineFunction mFunc;
		LiveIntervals mIntervals;
		/// Where the iterators of the units are, or invalid.
		SlotIndex mPlace;
		List<Unit> mUnits = new .() ~ delete _;
		List<Block> mBlocks = new .() ~ delete _;

		public this(MachineFunction func, LiveIntervals intervals)
		{
			mFunc = func;
			mIntervals = intervals;
		}

		public bool IsRight
		{
			get
			{
				for (let unit in ref mUnits)
				{
					if (unit.mTag != unit.mUnion.mTag)
						return false;
				}
				return true;
			}
		}

		public void Revalidate()
		{
			mTag++;
			mPlace = .();
			for (var unit in ref mUnits)
				unit.mTag = unit.mUnion.mTag;
		}

		public void Set(MCRegister physical, LiveRegMatrix matrix)
		{
			mTag++;
			mPhysical = physical;
			mBlocks.Resize(mFunc.NumBlockIDs);
			mPlace = .();
			mUnits.Clear();
			for (let unit in mFunc.mRegisterInfo.GetUnits(physical))
			{
				let inUnion = matrix.GetUnion(unit.mUnit);
				mUnits.Add(.() { mUnion = inUnion, mTag = inUnion.mTag, mFixed = mIntervals.GetUnit(unit.mUnit) });
			}
		}

		public Block Get(int block)
		{
			if (mBlocks[block].mTag != mTag)
				Update(block);
			return mBlocks[block];
		}

		void Update(int number)
		{
			var (start, stop) = mIntervals.mIndexes.GetRange(number);
			if (mPlace != start)
			{
				if (!mPlace.IsValid || (start < mPlace))
				{
					for (var unit in ref mUnits)
					{
						unit.mPlace = unit.mUnion.mSegments.Find(start);
						unit.mFixedPlace = unit.mFixed.Find(start);
					}
				}
				else
				{
					for (var unit in ref mUnits)
					{
						unit.mPlace.AdvanceTo(start);
						if (unit.mFixedPlace < unit.mFixed.mSegments.Count)
							unit.mFixedPlace = unit.mFixed.AdvanceTo(unit.mFixedPlace, start);
					}
				}
			}
			var block = mFunc.GetBlock(number);
			var info = &mBlocks[number];
			Span<SlotIndex> slots;
			Span<uint8*> masks;
			// Blocks up to the first one with interference are known after this.
			while (true)
			{
				*info = .() { mTag = mTag };
				for (let unit in ref mUnits)
				{
					if (unit.mPlace.IsValid)
						AddFirst(ref *info, unit.mPlace.Start, stop);
					if (unit.mFixedPlace < unit.mFixed.mSegments.Count)
						AddFirst(ref *info, unit.mFixed.mSegments[unit.mFixedPlace].mStart, stop);
				}
				slots = mIntervals.GetMaskSlots(block);
				masks = mIntervals.GetMasks(block);
				let limit = info.mFirst.IsValid ? info.mFirst : stop;
				for (int i = 0; (i < slots.Length) && (slots[i] < limit); i++)
				{
					if (MachineOperand.Clobbers(masks[i], mPhysical))
					{
						info.mFirst = slots[i];
						break;
					}
				}
				mPlace = stop;
				if (info.mFirst.IsValid)
					break;
				block = block.mNext;
				if (block == null)
					return;
				info = &mBlocks[block.mNumber];
				if (info.mTag == mTag)
					return;
				(start, stop) = mIntervals.mIndexes.GetRange(block);
			}
			for (var unit in ref mUnits)
			{
				if (!unit.mPlace.IsValid || (unit.mPlace.Start >= stop))
					continue;
				unit.mPlace.AdvanceTo(stop);
				var last = unit.mPlace;
				if (!last.IsValid || (last.Start >= stop))
					last.MovePrev();
				AddLast(ref *info, last.Stop);
			}
			for (var unit in ref mUnits)
			{
				let segments = unit.mFixed.mSegments;
				if ((unit.mFixedPlace == segments.Count) || (segments[unit.mFixedPlace].mStart >= stop))
					continue;
				unit.mFixedPlace = unit.mFixed.AdvanceTo(unit.mFixedPlace, stop);
				var last = unit.mFixedPlace;
				if ((last == segments.Count) || (segments[last].mStart >= stop))
					last--;
				AddLast(ref *info, segments[last].mEnd);
			}
			let limit = info.mLast.IsValid ? info.mLast : start;
			for (int i = slots.Length - 1; (i >= 0) && (slots[i].DeadSlot > limit); i--)
			{
				if (MachineOperand.Clobbers(masks[i], mPhysical))
				{
					info.mLast = slots[i].DeadSlot;
					break;
				}
			}
		}

		static void AddFirst(ref Block info, SlotIndex start, SlotIndex stop)
		{
			if ((start < stop) && (!info.mFirst.IsValid || (start < info.mFirst)))
				info.mFirst = start;
		}

		static void AddLast(ref Block info, SlotIndex stop)
		{
			if (!info.mLast.IsValid || (stop > info.mLast))
				info.mLast = stop;
		}
	}

	LiveRegMatrix mMatrix;
	Entry[cCount] mEntries ~ { for (let entry in _) delete entry; };
	/// The entry that was made last for each register.
	uint8[] mPlaces ~ delete _;
	/// Where to look for a free entry.
	int mNext;

	public this(MachineFunction func, LiveIntervals intervals, LiveRegMatrix matrix)
	{
		mMatrix = matrix;
		for (var entry in ref mEntries)
			entry = new .(func, intervals);
		mPlaces = new .[func.mRegisterInfo.NumRegisters];
	}

	Entry Get(MCRegister physical)
	{
		var place = (int)mPlaces[physical];
		if (mEntries[place].mPhysical == physical)
		{
			if (!mEntries[place].IsRight)
				mEntries[place].Revalidate();
			return mEntries[place];
		}
		place = mNext;
		mNext = (mNext + 1) % cCount;
		for (int i < cCount)
		{
			let entry = mEntries[place];
			if (entry.mReferences == 0)
			{
				entry.Set(physical, mMatrix);
				mPlaces[physical] = (.)place;
				return entry;
			}
			place = (place + 1) % cCount;
		}
		Runtime.FatalError("ran out of interference cache entries");
	}

	/// Shows where one register is in use. The register stays in the cache while a cursor is at it.
	public class Cursor
	{
		Entry mEntry;
		Block mBlock;

		/// Without a register nothing is in use.
		public void SetRegister(InterferenceCache cache, MCRegister physical)
		{
			if (mEntry != null)
				mEntry.mReferences--;
			mBlock = default;
			mEntry = (physical != 0) ? cache.Get(physical) : null;
			if (mEntry != null)
				mEntry.mReferences++;
		}

		public void MoveTo(int block) => mBlock = (mEntry != null) ? mEntry.Get(block) : default;
		public bool HasInterference => mBlock.mFirst.IsValid;
		public SlotIndex First => mBlock.mFirst;
		public SlotIndex Last => mBlock.mLast;
	}
}
