// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of live range splitting in llvm/lib/CodeGen/RegAllocGreedy.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension RegAllocGreedy
{
	/// Blocks in which an interval could have a certain register.
	class Region
	{
		/// Or 0 for a region without conflicts in which the interval gets a new chance.
		public MCRegister mPhysical;
		public InterferenceCache.Cursor mUses = new .() ~ delete _;
		/// The edge bundles in which it is in the register.
		public BitVector mBundles = new .() ~ delete _;
		/// The blocks without uses that were considered.
		public List<int> mBlocks = new .() ~ delete _;
		/// The number of the new interval.
		public int mInterval;

		public void Reset(InterferenceCache cache, MCRegister physical)
		{
			mPhysical = physical;
			mInterval = 0;
			mUses.SetRegister(cache, physical);
			mBundles.Clear();
			mBlocks.Clear();
		}

		/// Adds the bundles that belong to no region yet. Returns whether there are some.
		public bool TakeBundles(Region[] owners)
		{
			bool found = false;
			for (let bundle in mBundles)
			{
				if (owners[bundle] == null)
				{
					owners[bundle] = this;
					found = true;
				}
			}
			return found;
		}
	}

	/// A change in weight must be larger than this, so that rounding does not decide.
	const float cHysteresis = 2007 / 2048.0f;
	/// The number of blocks that growing a region can look at.
	const int cRegionBudget = 10000;

	SplitAnalysis mAnalysis ~ delete _;
	SplitEditor mEditor ~ delete _;
	EdgeBundles mBundles ~ delete _;
	SpillPlacement mPlacement ~ delete _;
	InterferenceCache mUses ~ delete _;
	/// The first ones are in use.
	List<Region> mRegions = new .() ~ DeleteContainerAndItems!(_);
	/// The region of each bundle, or null.
	Region[] mOwners ~ delete _;
	/// What the blocks with uses want in the last region.
	List<SpillPlacement.BlockConstraint> mConstraints = new .() ~ delete _;
	BitVector mTodoBlocks = new .() ~ delete _;

	void InitSplitting(MachinePassManager manager)
	{
		mAnalysis = new .(mFunc, mMap, mIntervals, mLoops);
		mEditor = new .(mAnalysis, mMap, manager.Dominators, mFrequencies, mWeights);
		mBundles = new .(mFunc);
		mPlacement = new .(mFunc, mBundles, mFrequencies);
		mUses = new .(mFunc, mIntervals, mMatrix);
		mOwners = new .[mBundles.Count];
	}

	/// Tries to replace an interval by smaller ones. The new registers are added to the list.
	void Split(LiveInterval interval, AllocationOrder order, List<Register> created)
	{
		let count = created.Count;
		mAnalysis.Analyze(interval);
		if (mIntervals.GetSingleBlock(interval) != null)
		{
			SplitLocal(interval, order, created);
			if (created.Count == count)
				SplitAroundInstrs(interval, created);
			return;
		}
		if (GetInfo(interval).mStage < .Split2)
			SplitRegion(interval, order, created);
		if (created.Count == count)
			SplitBlocks(interval, created);
	}

	// Regions

	/// Tells the network what the blocks with uses want for a register. Returns the cost, or null if the register can be in none of the bundles.
	BlockFrequency? AddUseConstraints(Region region)
	{
		let uses = region.mUses;
		let count = mAnalysis.mUseBlocks.Count;
		mConstraints.Resize(count);
		BlockFrequency cost = default;
		for (int i < count)
		{
			let info = ref mAnalysis.mUseBlocks[i];
			let number = info.mBlock.mNumber;
			var constraint = ref mConstraints[i];
			uses.MoveTo(number);
			constraint = .()
				{
					mNumber = number,
					mEntry = info.mLiveIn ? .PrefersRegister : .Any,
					mExit = (info.mLiveOut && !mIndexes.GetInstr(info.mLast).IsImplicitDef) ? .PrefersRegister : .Any
				};
			if (!uses.HasInterference)
				continue;
			// The number of copies that are needed anyway.
			int copies = 0;
			if (info.mLiveIn)
			{
				if (uses.First <= mIndexes.GetStart(number))
				{
					constraint.mEntry = .MustSpill;
					copies++;
				}
				else if (uses.First < info.mFirst)
				{
					constraint.mEntry = .PrefersSpill;
					copies++;
				}
				else if (uses.First < info.mLast)
					copies++;
				// The value must be reloaded before the first use, but there can be no code.
				if ((constraint.mEntry != .PrefersRegister) && SlotIndex.IsEarlierInstr(info.mFirst, mAnalysis.GetFirstSplitPoint(info.mBlock)))
					return null;
			}
			if (info.mLiveOut)
			{
				if (uses.Last >= mAnalysis.GetLastSplitPoint(info.mBlock))
				{
					constraint.mExit = .MustSpill;
					copies++;
				}
				else if (uses.Last > info.mLast)
				{
					constraint.mExit = .PrefersSpill;
					copies++;
				}
				else if (uses.Last > info.mFirst)
					copies++;
			}
			for (int j < copies)
				cost += mPlacement.GetFrequency(number);
		}
		mPlacement.AddConstraints(mConstraints);
		if (!mPlacement.ScanActive())
			return null;
		return cost;
	}

	/// The same for blocks without uses. Returns false if one of them makes the region impossible.
	bool AddThroughConstraints(Region region, Span<int> blocks)
	{
		// Groups of eight, since the order in which bundles are added makes a difference.
		const int cGroup = 8;
		let uses = region.mUses;
		let constraints = scope List<SpillPlacement.BlockConstraint>(cGroup);
		let free = scope List<int>(cGroup);
		for (let number in blocks)
		{
			uses.MoveTo(number);
			if (!uses.HasInterference)
			{
				free.Add(number);
				if (free.Count == cGroup)
				{
					mPlacement.AddLinks(free);
					free.Clear();
				}
				continue;
			}
			let block = mFunc.GetBlock(number);
			let first = block.FirstNonDebug;
			if ((first != null) && SlotIndex.IsEarlierInstr(mIndexes[first], mAnalysis.GetFirstSplitPoint(block)))
				return false;
			constraints.Add(.()
				{
					mNumber = number,
					mEntry = (uses.First <= mIndexes.GetStart(number)) ? .MustSpill : .PrefersSpill,
					mExit = (uses.Last >= mAnalysis.GetLastSplitPoint(block)) ? .MustSpill : .PrefersSpill
				});
			if (constraints.Count == cGroup)
			{
				mPlacement.AddConstraints(constraints);
				constraints.Clear();
			}
		}
		mPlacement.AddConstraints(constraints);
		mPlacement.AddLinks(free);
		return true;
	}

	/// Adds blocks without uses next to the bundles that want the register. Returns false if there are too many.
	bool Grow(Region region)
	{
		mTodoBlocks.Resize(mFunc.NumBlockIDs);
		mTodoBlocks.Clear();
		mTodoBlocks.Add(mAnalysis.mThroughBlocks);
		var budget = cRegionBudget;
		int added = 0;
		while (true)
		{
			for (let bundle in mPlacement.RecentPositive)
			{
				let blocks = mBundles.GetBlocks(bundle);
				if (blocks.Count >= budget)
					return false;
				budget -= blocks.Count;
				for (let block in blocks)
				{
					if (!mTodoBlocks[block])
						continue;
					mTodoBlocks.Remove(block);
					region.mBlocks.Add(block);
				}
			}
			if (region.mBlocks.Count == added)
				return true;
			let blocks = Span<int>(region.mBlocks.Ptr + added, region.mBlocks.Count - added);
			if (region.mPhysical != 0)
			{
				if (!AddThroughConstraints(region, blocks))
					return false;
			}
			else if (!IsWholeLoop(blocks))
				// Without a register there is no conflict. Large regions are bad all the same.
				mPlacement.AddPrefersSpill(blocks, true);
			added = region.mBlocks.Count;
			mPlacement.Iterate();
		}
	}

	/// Whether the interval looks like an induction variable, and the blocks are in the loop of the first one, which is its header.
	bool IsWholeLoop(Span<int> blocks)
	{
		if (!mAnalysis.mLooksLikeInductionVariable || (blocks.Length < 2))
			return false;
		let header = mFunc.GetBlock(blocks[0]);
		let loop = mLoops.GetLoop(header);
		if ((loop == null) || (loop.Header != header))
			return false;
		for (let block in blocks)
		{
			if (mLoops.GetLoop(mFunc.GetBlock(block)) != loop)
				return false;
		}
		return true;
	}

	/// Finds the region of bundles with a lot of uses, whatever the register. Returns whether there is one that is not the whole interval.
	bool FindCompactRegion(Region region)
	{
		if (mAnalysis.mNumThroughBlocks == 0)
			return false;
		region.Reset(mUses, 0);
		mPlacement.Prepare(region.mBundles);
		if ((AddUseConstraints(region) == null) || !Grow(region))
			return false;
		mPlacement.Finish();
		return !region.mBundles.IsEmpty;
	}

	/// How often memory is accessed if the interval is split around all blocks.
	BlockFrequency GetSpillCost()
	{
		BlockFrequency cost = default;
		for (let info in ref mAnalysis.mUseBlocks)
		{
			let frequency = mPlacement.GetFrequency(info.mBlock.mNumber);
			cost += frequency;
			// A reload and a store.
			if (info.mLiveIn && info.mLiveOut && info.mFirstDef.IsValid)
				cost += frequency;
		}
		return cost;
	}

	/// The cost of the copies at the border of a region.
	BlockFrequency GetSplitCost(Region region)
	{
		BlockFrequency cost = default;
		for (int i < mAnalysis.mUseBlocks.Count)
		{
			let info = ref mAnalysis.mUseBlocks[i];
			let constraint = mConstraints[i];
			let isIn = region.mBundles[mBundles.GetBundle(constraint.mNumber, false)];
			let isOut = region.mBundles[mBundles.GetBundle(constraint.mNumber, true)];
			if (info.mLiveIn && (isIn != (constraint.mEntry == .PrefersRegister)))
				cost += mPlacement.GetFrequency(constraint.mNumber);
			if (info.mLiveOut && (isOut != (constraint.mExit == .PrefersRegister)))
				cost += mPlacement.GetFrequency(constraint.mNumber);
		}
		for (let number in region.mBlocks)
		{
			let isIn = region.mBundles[mBundles.GetBundle(number, false)];
			let isOut = region.mBundles[mBundles.GetBundle(number, true)];
			let frequency = mPlacement.GetFrequency(number);
			if (isIn && isOut)
			{
				// In the register at both ends, but something else uses it in the block.
				region.mUses.MoveTo(number);
				if (region.mUses.HasInterference)
				{
					cost += frequency;
					cost += frequency;
				}
			}
			else if (isIn || isOut)
				cost += frequency;
		}
		return cost;
	}

	Region GetRegion(int index)
	{
		while (mRegions.Count <= index)
			mRegions.Add(new .());
		return mRegions[index];
	}

	/// Finds the region for a register. The number of the best one so far and its cost change if this one is better.
	void TryRegion(MCRegister physical, ref BlockFrequency bestCost, ref int count, ref int best)
	{
		// Each region holds an entry of the cache. Drop the one with the fewest bundles if there is no more.
		if (count == InterferenceCache.cCount)
		{
			int worst = 0, worstCount = int.MaxValue;
			for (int i < count)
			{
				if ((i == best) || (mRegions[i].mPhysical == 0))
					continue;
				let bundles = mRegions[i].mBundles.SetCount;
				if (bundles < worstCount)
				{
					worst = i;
					worstCount = bundles;
				}
			}
			count--;
			Swap!(mRegions[worst], mRegions[count]);
			if (best == count)
				best = worst;
		}
		let region = GetRegion(count);
		region.Reset(mUses, physical);
		mPlacement.Prepare(region.mBundles);
		let staticCost = AddUseConstraints(region);
		if ((staticCost == null) || (staticCost.Value >= bestCost) || !Grow(region))
			return;
		mPlacement.Finish();
		if (region.mBundles.IsEmpty)
			return;
		let cost = staticCost.Value + GetSplitCost(region);
		if (cost < bestCost)
		{
			best = count;
			bestCost = cost;
		}
		count++;
	}

	void SplitRegion(LiveInterval interval, AllocationOrder order, List<Register> created)
	{
		// Splitting takes long then, and computing the value again is cheap. (TargetRegisterInfo::shouldRegionSplitForVirtReg)
		let def = mRegInfo.GetUniqueDef(interval.mRegister);
		if ((def != null) && (interval.mSegments.Count > CodeGenTuning.sHugeSizeForSplit) && mFunc.mInstrInfo.IsTriviallyReMaterializable(def))
			return;
		let compact = GetRegion(0);
		let hasCompact = FindCompactRegion(compact);
		// Splitting off the compact region is progress, so a region with a register can cost anything then.
		var bestCost = hasCompact ? BlockFrequency.Max : GetSpillCost();
		int count = hasCompact ? 1 : 0;
		int best = -1;
		for (let physical in order)
			TryRegion(physical, ref bestCost, ref count, ref best);
		if (hasCompact || (best >= 0))
			SplitAroundRegions((best >= 0) ? mRegions[best] : null, hasCompact ? compact : null, interval, created);
	}

	/// Replaces the interval by one for each region, and one for the rest.
	void SplitAroundRegions(Region region, Region compact, LiveInterval interval, List<Register> created)
	{
		let edit = scope LiveRangeEdit(interval, created, mFunc, mIntervals, mMap, this, mDeadRemats);
		mEditor.Reset(edit, .Speed);
		mOwners.SetAll(null);
		Region[2] used = .(region, compact);
		for (var candidate in ref used)
		{
			if ((candidate != null) && candidate.TakeBundles(mOwners))
				candidate.mInterval = mEditor.Open();
			else
				candidate = null;
		}
		let numRegions = edit.Count;
		let includesSingleInstrs = mClasses.IsProperSubClass(mRegInfo.GetClass(interval.mRegister));
		for (let info in ref mAnalysis.mUseBlocks)
		{
			let number = info.mBlock.mNumber;
			var (comesIn, leaveBefore, goesOut, enterAfter) = GetBorders(number, info.mLiveIn, info.mLiveOut);
			if ((comesIn == 0) && (goesOut == 0))
			{
				if (mAnalysis.ShouldSplitBlock(info, includesSingleInstrs))
					mEditor.SplitBlock(info);
			}
			else if ((comesIn != 0) && (goesOut != 0))
				mEditor.SplitThroughBlock(number, comesIn, leaveBefore, goesOut, enterAfter);
			else if (comesIn != 0)
				mEditor.SplitInBlock(info, comesIn, leaveBefore);
			else
				mEditor.SplitOutBlock(info, goesOut, enterAfter);
		}
		mTodoBlocks.Resize(mFunc.NumBlockIDs);
		mTodoBlocks.Clear();
		mTodoBlocks.Add(mAnalysis.mThroughBlocks);
		for (let candidate in used)
		{
			if (candidate == null)
				continue;
			for (let number in candidate.mBlocks)
			{
				if (!mTodoBlocks[number])
					continue;
				mTodoBlocks.Remove(number);
				var (comesIn, leaveBefore, goesOut, enterAfter) = GetBorders(number, true, true);
				if ((comesIn != 0) || (goesOut != 0))
					mEditor.SplitThroughBlock(number, comesIn, leaveBefore, goesOut, enterAfter);
			}
		}
		let numbers = scope List<int>();
		mEditor.Finish(numbers);
		mDebugVariables.SplitRegister(interval.mRegister, edit.Registers);
		let oldBlocks = mAnalysis.NumLiveBlocks;
		for (int i < edit.Count)
		{
			var info = ref GetInfo(edit[i]);
			if (info.mStage != .New)
				continue;
			// The rest should be in memory.
			if (numbers[i] == 0)
				info.mStage = .Spill;
			// Do not split around regions again and again without getting smaller.
			else if ((numbers[i] < numRegions) && (mAnalysis.CountLiveBlocks(mIntervals[edit[i]]) >= oldBlocks))
				info.mStage = .Split2;
		}
	}

	/// The intervals at the ends of a block, or 0, and where something else uses their registers.
	(int comesIn, SlotIndex leaveBefore, int goesOut, SlotIndex enterAfter) GetBorders(int block, bool isLiveIn, bool isLiveOut)
	{
		(int comesIn, SlotIndex leaveBefore, int goesOut, SlotIndex enterAfter) result = default;
		if (isLiveIn)
		{
			let region = mOwners[mBundles.GetBundle(block, false)];
			if (region != null)
			{
				region.mUses.MoveTo(block);
				result.comesIn = region.mInterval;
				result.leaveBefore = region.mUses.First;
			}
		}
		if (isLiveOut)
		{
			let region = mOwners[mBundles.GetBundle(block, true)];
			if (region != null)
			{
				region.mUses.MoveTo(block);
				result.goesOut = region.mInterval;
				result.enterAfter = region.mUses.Last;
			}
		}
		return result;
	}

	/// Splits an interval so that one part can have the register of its hint, if that costs less than the copies. Returns whether it did.
	bool SplitAroundHint(MCRegister hint, LiveInterval interval, List<Register> created, AllocationOrder order)
	{
		if (mFunc.mSource.HasOptSize || (GetInfo(interval).mStage >= .Split2))
			return false;
		let register = interval.mRegister;
		BlockFrequency cost = default;
		for (let operand in mRegInfo.OperandsNoDebug(register))
		{
			let inst = operand.mParent;
			if (!inst.IsCopy || operand.IsImplicit)
				continue;
			let otherOperand = inst[operand.IsDef ? 1 : 0];
			let other = otherOperand.Reg;
			let subReg = operand.SubReg, otherSub = otherOperand.SubReg;
			if ((other == register) || ((subReg != 0) && (otherSub != 0) && (subReg != otherSub)))
				continue;
			// The copy is needed if the register is live after it.
			if (operand.ReadsReg && (subReg == 0) && interval.IsLiveAt(mIndexes[inst].GetRegSlot()))
				continue;
			let otherPhysical = other.IsPhysical ? other.Physical : mMap.GetPhysical(other);
			let wanted = (subReg != 0) ? mRegisterInfo.GetSubReg(hint, subReg) : hint;
			if (otherPhysical == wanted)
				cost += mFrequencies[inst.mParent];
		}
		// Prefer the hint less than other registers.
		cost = cost * BranchProbability.Get(75, 100);
		if (cost.mValue == 0)
			return false;
		int count = 0, best = -1;
		mAnalysis.Analyze(interval);
		TryRegion(hint, ref cost, ref count, ref best);
		if (best < 0)
			return false;
		SplitAroundRegions(mRegions[best], null, interval, created);
		return true;
	}

	// Blocks and instructions

	/// A new interval for each block with uses.
	void SplitBlocks(LiveInterval interval, List<Register> created)
	{
		let includesSingleInstrs = mClasses.IsProperSubClass(mRegInfo.GetClass(interval.mRegister));
		let edit = scope LiveRangeEdit(interval, created, mFunc, mIntervals, mMap, this, mDeadRemats);
		mEditor.Reset(edit, .Speed);
		for (let info in ref mAnalysis.mUseBlocks)
		{
			if (mAnalysis.ShouldSplitBlock(info, includesSingleInstrs))
				mEditor.SplitBlock(info);
		}
		if (edit.IsEmpty)
			return;
		let numbers = scope List<int>();
		mEditor.Finish(numbers);
		mDebugVariables.SplitRegister(interval.mRegister, edit.Registers);
		for (int i < edit.Count)
		{
			var info = ref GetInfo(edit[i]);
			if ((info.mStage == .New) && (numbers[i] == 0))
				info.mStage = .Spill;
		}
	}

	/// The number of registers that an instruction allows in place of a register.
	int GetNumAllowed(MachineInstr inst, Register register, TargetRegisterClass superClass)
	{
		let regClass = inst.GetClassConstraintEffect(register, superClass, mInstrInfo, mRegisterInfo, true);
		return (regClass != null) ? mClasses.GetNumAllocatable(regClass) : 0;
	}

	/// A new interval for each instruction that allows fewer registers than others, so that the rest can have a larger class.
	void SplitAroundInstrs(LiveInterval interval, List<Register> created)
	{
		let register = interval.mRegister;
		let regClass = mRegInfo.GetClass(register);
		if (!mClasses.IsProperSubClass(regClass) || (mAnalysis.mUses.Count <= 1))
			return;
		let edit = scope LiveRangeEdit(interval, created, mFunc, mIntervals, mMap, this, mDeadRemats);
		// The instructions should be in the new intervals even if that makes more copies.
		mEditor.Reset(edit, .Size);
		let superClass = mRegisterInfo.GetLargestLegalSuperClass(regClass, mFunc);
		let count = mClasses.GetNumAllocatable(superClass);
		for (let use in mAnalysis.mUses)
		{
			let inst = mIndexes.GetInstr(use);
			if ((inst != null) && ((mInstrInfo.IsCopyInstr(inst) && inst.IsFullCopy) || (count == GetNumAllowed(inst, register, superClass))))
				continue;
			mEditor.Open();
			let start = mEditor.EnterBefore(use);
			mEditor.Use(start, mEditor.LeaveAfter(use));
		}
		if (edit.IsEmpty)
			return;
		mEditor.Finish(scope .());
		mDebugVariables.SplitRegister(interval.mRegister, edit.Registers);
		// These are as small as possible.
		SetNewStage(edit.Registers, .Spill);
	}

	/// Finds the largest weight of what uses a register between each two uses of the interval in its block.
	void GetGapWeights(MCRegister physical, List<float> weights)
	{
		let info = ref mAnalysis.mUseBlocks[0];
		let uses = mAnalysis.mUses;
		let count = uses.Count - 1;
		let start = info.mLiveIn ? info.mFirst.BaseIndex : info.mFirst;
		let stop = info.mLiveOut ? info.mLast.BoundaryIndex : info.mLast;
		weights.Clear();
		for (int i < count)
			weights.Add(0);

		// Adds a segment, and returns the gap from which the next one can start.
		int AddSegment(int first, SlotIndex segmentStart, SlotIndex segmentEnd, float weight)
		{
			var gap = first;
			while ((gap < count) && (uses[gap + 1].BoundaryIndex < segmentStart))
				gap++;
			while (gap < count)
			{
				weights[gap] = Math.Max(weights[gap], weight);
				if (uses[gap + 1].BaseIndex >= segmentEnd)
					break;
				gap++;
			}
			return gap;
		}

		for (let unit in mRegisterInfo.GetUnits(physical))
		{
			if (!mMatrix.GetQuery(mAnalysis.mParent, unit.mUnit).Interferes)
				continue;
			int gap = 0;
			for (var place = mMatrix.GetUnion(unit.mUnit).mSegments.Find(start); place.IsValid && (place.Start < stop) && (gap < count); place.MoveNext())
				gap = AddSegment(gap, place.Start, place.Stop, place.Value.mWeight);
		}
		for (let unit in mRegisterInfo.GetUnits(physical))
		{
			let range = mIntervals.GetUnit(unit.mUnit);
			int gap = 0;
			for (int i = range.Find(start); (i < range.mSegments.Count) && (range.mSegments[i].mStart < stop) && (gap < count); i++)
				gap = AddSegment(gap, range.mSegments[i].mStart, range.mSegments[i].mEnd, LiveInterval.cNotSpillable);
		}
	}

	/// The gaps between uses in which a call clobbers registers.
	void GetMaskGaps(MachineBasicBlock block, List<int> gaps)
	{
		let uses = mAnalysis.mUses;
		let count = uses.Count - 1;
		let slots = mIntervals.GetMaskSlots(block);
		int place = 0;
		while ((place < slots.Length) && (slots[place] < uses[0].GetRegSlot()))
			place++;
		for (int i = 0; (i < count) && (place < slots.Length); i++)
		{
			if (SlotIndex.IsEarlierInstr(uses[i + 1], slots[place]))
				continue;
			// A call as the last use does not clobber the interval.
			if (SlotIndex.IsSameInstr(uses[i + 1], slots[place]) && (i + 1 == count))
				break;
			gaps.Add(i);
			while ((place < slots.Length) && SlotIndex.IsEarlierInstr(slots[place], uses[i + 1]))
				place++;
		}
	}

	/// Splits an interval in one block so that the part between two uses can take a register from others.
	void SplitLocal(LiveInterval interval, AllocationOrder order, List<Register> created)
	{
		if (mAnalysis.mUseBlocks.Count != 1)
			return;
		let info = mAnalysis.mUseBlocks[0];
		let uses = mAnalysis.mUses;
		if (uses.Count <= 2)
			return;
		let count = uses.Count - 1;
		let maskGaps = scope List<int>();
		if (mMatrix.CrossesMask(interval))
			GetMaskGaps(info.mBlock, maskGaps);
		// The new interval must have fewer gaps than the old one if that did not become smaller before.
		let needsProgress = GetInfo(interval).mStage >= .Split2;
		int bestStart = count, bestEnd = 0;
		float bestDifference = 0;
		let frequency = mFrequencies.GetRelative(info.mBlock);
		let weights = scope List<float>();
		for (let physical in order)
		{
			GetGapWeights(physical, weights);
			if (mMatrix.CrossesMask(interval, physical))
			{
				for (let gap in maskGaps)
					weights[gap] = LiveInterval.cNotSpillable;
			}
			// Move a window over the gaps, and keep the largest weight in it.
			int start = 0, end = 1;
			float max = weights[0];
			while (true)
			{
				let isLiveBefore = (start != 0) || info.mLiveIn, isLiveAfter = (end != count) || info.mLiveOut;
				// This would be the whole interval.
				if (!isLiveBefore && !isLiveAfter)
					break;
				let copies = (isLiveBefore ? 1 : 0) + (isLiveAfter ? 1 : 0);
				let newGaps = end - start + copies;
				bool shrinks = true;
				if ((!needsProgress || (newGaps < count)) && (max < LiveInterval.cNotSpillable))
				{
					// Estimate the weight of the new interval.
					let weight = VirtRegAuxInfo.Normalize(frequency * (newGaps + 1), uses[start].Distance(uses[end]) + copies * SlotIndex.cInstrDistance);
					if (weight * cHysteresis >= max)
					{
						shrinks = false;
						let difference = weight - max;
						if (difference > bestDifference)
						{
							bestDifference = cHysteresis * difference;
							bestStart = start;
							bestEnd = end;
						}
					}
				}
				if (shrinks)
				{
					if (++start < end)
					{
						if (weights[start - 1] >= max)
						{
							max = weights[start];
							for (int i = start + 1; i < end; i++)
								max = Math.Max(max, weights[i]);
						}
						continue;
					}
					max = 0;
				}
				if (end >= count)
					break;
				max = Math.Max(max, weights[end++]);
			}
		}
		if (bestStart == count)
			return;
		let edit = scope LiveRangeEdit(interval, created, mFunc, mIntervals, mMap, this, mDeadRemats);
		mEditor.Reset(edit);
		mEditor.Open();
		let start = mEditor.EnterBefore(uses[bestStart]);
		mEditor.Use(start, mEditor.LeaveAfter(uses[bestEnd]));
		let numbers = scope List<int>();
		mEditor.Finish(numbers);
		mDebugVariables.SplitRegister(interval.mRegister, edit.Registers);
		// If the new interval has as many instructions as the old one, the next split must make progress.
		let newGaps = (((bestStart != 0) || info.mLiveIn) ? 1 : 0) + bestEnd - bestStart + (((bestEnd != count) || info.mLiveOut) ? 1 : 0);
		if (newGaps >= count)
		{
			for (int i < numbers.Count)
			{
				if (numbers[i] == 1)
					GetInfo(edit[i]).mStage = .Split2;
			}
		}
	}
}
