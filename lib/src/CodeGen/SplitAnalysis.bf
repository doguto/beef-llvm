// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the analyses in llvm/lib/CodeGen/SplitKit.cpp and llvm/lib/CodeGen/SplitKit.h
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.CodeGen;

/// Finds where code can be put into blocks. At the end this is before the terminators, or before the call that can go to a landing pad where the
/// register is live.
class InsertPointAnalysis
{
	struct Point
	{
		/// Before the terminators, or invalid if not known yet.
		public SlotIndex mTerminator;
		/// The last instruction from which control can leave for a landing pad, if there is one.
		public SlotIndex mCall;
	}

	LiveIntervals mIntervals;
	Point[] mPoints ~ delete _;

	public this(LiveIntervals intervals)
	{
		mIntervals = intervals;
		mPoints = new .[intervals.mFunc.NumBlockIDs];
	}

	static bool IsExceptional(MachineBasicBlock block) => block.mIsEHPad || block.mIsInlineAsmBrIndirectTarget;

	/// The last index in a block at which a copy of the register can be put.
	public SlotIndex GetLast(LiveInterval interval, MachineBasicBlock block)
	{
		var point = ref mPoints[block.mNumber];
		let end = mIntervals.mIndexes.GetEnd(block);
		if (!point.mTerminator.IsValid)
		{
			let terminator = block.FirstTerminator;
			point.mTerminator = (terminator == null) ? end : mIntervals.mIndexes[terminator];
			bool hasPad = false, hasExceptional = false;
			for (let successor in block.mSuccessors)
			{
				hasPad |= successor.mIsEHPad;
				hasExceptional |= IsExceptional(successor);
			}
			if (hasExceptional)
			{
				for (var inst = block.LastBundle; inst != null; inst = inst.PrevBundle)
				{
					if ((hasPad && inst.IsCall) || (inst.Opcode == TargetOpcode.INLINEASM_BR))
					{
						point.mCall = mIntervals.mIndexes[inst];
						break;
					}
				}
			}
		}
		if (!point.mCall.IsValid)
			return point.mTerminator;
		bool isLiveIntoPad = false;
		for (let successor in block.mSuccessors)
			isLiveIntoPad |= IsExceptional(successor) && mIntervals.IsLiveInto(interval, successor);
		if (!isLiveIntoPad)
			return point.mTerminator;
		let value = interval.GetValueBefore(end);
		if (value == null)
			return point.mTerminator;
		// The def of statepoint instruction is a gc relocation and it should be alive in landing pad. So we cannot split interval after statepoint instruction.
		if (SlotIndex.IsSameInstr(value.mDef, point.mCall) && (mIntervals.mIndexes.GetInstr(point.mCall)?.Opcode == TargetOpcode.STATEPOINT))
			return point.mCall;
		// The value that is live out may only be defined by the call or after it, so that the pad cannot use it.
		if (!SlotIndex.IsEarlierInstr(value.mDef, point.mCall) && (value.mDef < end))
			return point.mTerminator;
		return point.mCall;
	}

	/// The instruction there, or null for the end of the block.
	public MachineInstr GetLastInstr(LiveInterval interval, MachineBasicBlock block)
	{
		let last = GetLast(interval, block);
		return (last == mIntervals.mIndexes.GetEnd(block)) ? null : mIntervals.mIndexes.GetInstr(last);
	}

	/// The first index in a block at which code can be put.
	public SlotIndex GetFirst(MachineBasicBlock block)
	{
		let first = block.SkipPHIsLabelsAndDebug(block.mFirst);
		return (first == null) ? mIntervals.mIndexes.GetStart(block) : mIntervals.mIndexes[first];
	}
}

/// Finds out in which blocks an interval is used and through which it is only live.
class SplitAnalysis
{
	/// The uses in a block. A block has several of these if the register is dead in between.
	public struct BlockInfo
	{
		public MachineBasicBlock mBlock;
		public SlotIndex mFirst;
		public SlotIndex mLast;
		/// The first definition that is an instruction, or invalid.
		public SlotIndex mFirstDef;
		public bool mLiveIn;
		public bool mLiveOut;

		public bool IsOneInstr => SlotIndex.IsSameInstr(mFirst, mLast);
	}

	public MachineFunction mFunc;
	public LiveIntervals mIntervals;
	public MachineLoopInfo mLoops;
	VirtRegMap mMap;
	TargetInstrInfo mInstrInfo;
	/// The interval that was analyzed last.
	public LiveInterval mParent;
	InsertPointAnalysis mPoints ~ delete _;
	/// The instructions that use the register, in order.
	public List<SlotIndex> mUses = new .() ~ delete _;
	public List<BlockInfo> mUseBlocks = new .() ~ delete _;
	/// How many of these are in a block that was there already.
	int mGapBlocks;
	/// Blocks in which the register is live but not used.
	public BitVector mThroughBlocks = new .() ~ delete _;
	public int mNumThroughBlocks;
	public bool mLooksLikeInductionVariable;

	public this(MachineFunction func, VirtRegMap map, LiveIntervals intervals, MachineLoopInfo loops)
	{
		mFunc = func;
		mMap = map;
		mIntervals = intervals;
		mLoops = loops;
		mInstrInfo = func.mInstrInfo;
		mPoints = new .(intervals);
	}

	public void Analyze(LiveInterval interval)
	{
		mParent = interval;
		mUses.Clear();
		mUseBlocks.Clear();
		for (let value in interval.mValues)
		{
			if (!value.IsPHIDef && !value.IsUnused)
				mUses.Add(value.mDef);
		}
		for (let operand in mFunc.mRegInfo.UsesNoDebug(interval.mRegister))
		{
			if (!operand.IsUndef)
				mUses.Add(mIntervals.mIndexes[operand.mParent].GetRegSlot());
		}
		mUses.Sort(scope (a, b) => a <=> b);
		// Keep the smallest slot of each instruction.
		int count = 0;
		for (int i < mUses.Count)
		{
			if ((count == 0) || !SlotIndex.IsSameInstr(mUses[count - 1], mUses[i]))
				mUses[count++] = mUses[i];
		}
		mUses.Resize(count);
		FindBlocks();
	}

	void FindBlocks()
	{
		mThroughBlocks.Resize(mFunc.NumBlockIDs);
		mThroughBlocks.Clear();
		mNumThroughBlocks = 0;
		mGapBlocks = 0;
		mLooksLikeInductionVariable = false;
		if (mParent.IsEmpty)
			return;
		let segments = mParent.mSegments;
		let indexes = mIntervals.mIndexes;
		int i = 0, use = 0;
		var block = indexes.GetBlock(segments[0].mStart);
		while (true)
		{
			let (start, stop) = indexes.GetRange(block);
			if ((use == mUses.Count) || (mUses[use] >= stop))
			{
				mNumThroughBlocks++;
				mThroughBlocks.Add(block.mNumber);
			}
			else
			{
				BlockInfo info = .() { mBlock = block, mFirst = mUses[use] };
				while ((use < mUses.Count) && (mUses[use] < stop))
					use++;
				info.mLast = mUses[use - 1];
				info.mLiveIn = segments[i].mStart <= start;
				if (!info.mLiveIn)
					info.mFirstDef = info.mFirst;
				info.mLiveOut = true;
				while (segments[i].mEnd < stop)
				{
					let lastStop = segments[i].mEnd;
					if ((++i == segments.Count) || (segments[i].mStart >= stop))
					{
						info.mLiveOut = false;
						info.mLast = lastStop;
						break;
					}
					if (lastStop < segments[i].mStart)
					{
						// There is a gap in the block, so it gets another entry.
						mGapBlocks++;
						var before = info;
						before.mLiveOut = false;
						before.mLast = lastStop;
						mUseBlocks.Add(before);
						info.mLiveIn = false;
						info.mLiveOut = true;
						info.mFirst = info.mFirstDef = segments[i].mStart;
					}
					if (!info.mFirstDef.IsValid)
						info.mFirstDef = segments[i].mStart;
				}
				mUseBlocks.Add(info);
				if (i == segments.Count)
					break;
			}
			// A segment can end where the next one starts.
			if ((segments[i].mEnd == stop) && (++i == segments.Count))
				break;
			block = (segments[i].mStart < stop) ? block.mNext : indexes.GetBlock(segments[i].mStart);
		}
		if (mUseBlocks.Count == 2)
		{
			for (let info in ref mUseBlocks)
			{
				let loop = mLoops.GetLoop(info.mBlock);
				mLooksLikeInductionVariable |= info.mLiveIn && info.mLiveOut && info.mFirstDef.IsValid && (loop != null) && loop.IsLatch(info.mBlock);
			}
		}
	}

	public int NumLiveBlocks => mUseBlocks.Count - mGapBlocks + mNumThroughBlocks;

	/// The number of blocks in which an interval is live.
	public int CountLiveBlocks(LiveInterval interval)
	{
		if (interval.IsEmpty)
			return 0;
		let indexes = mIntervals.mIndexes;
		int place = 0, count = 0;
		var block = indexes.GetBlock(interval.Start);
		while (true)
		{
			count++;
			place = interval.AdvanceTo(place, indexes.GetEnd(block));
			if (place == interval.mSegments.Count)
				return count;
			repeat
				block = block.mNext;
			while (indexes.GetEnd(block) <= interval.mSegments[place].mStart);
		}
	}

	/// Whether a segment starts or ends there in the register from which this one was split.
	bool IsOriginalEndpoint(SlotIndex index)
	{
		let original = mIntervals[mMap.GetOriginal(mParent.mRegister)];
		let place = original.Find(index);
		if ((place < original.mSegments.Count) && (original.mSegments[place].mStart <= index))
			return original.mSegments[place].mStart == index;
		return (place > 0) && (original.mSegments[place - 1].mEnd == index);
	}

	/// Whether a new register for the uses in the block would be progress.
	public bool ShouldSplitBlock(BlockInfo info, bool includesSingleInstrs)
	{
		if (!info.IsOneInstr)
			return true;
		if (!includesSingleInstrs)
			return false;
		// Splitting a live-through range always makes progress.
		if (info.mLiveIn && info.mLiveOut)
			return true;
		// A copy already is what splitting would make.
		let inst = mIntervals.mIndexes.GetInstr(info.mFirst);
		if (mInstrInfo.IsCopyInstr(inst) || (inst.Opcode == TargetOpcode.SUBREG_TO_REG))
			return false;
		return IsOriginalEndpoint(info.mFirst);
	}

	public SlotIndex GetLastSplitPoint(MachineBasicBlock block) => mPoints.GetLast(mParent, block);
	public MachineInstr GetLastSplitInstr(MachineBasicBlock block) => mPoints.GetLastInstr(mParent, block);
	public SlotIndex GetFirstSplitPoint(MachineBasicBlock block) => mPoints.GetFirst(block);
}
