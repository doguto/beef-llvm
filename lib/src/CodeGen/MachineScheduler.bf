// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineScheduler.cpp, as far as targets need it that only schedule from the bottom, which is the default
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Puts the instructions of a region into a new order that needs fewer registers, before they are allocated.
class ScheduleDAGMILive : ScheduleDAGInstrs
{
	public readonly LiveIntervals mIntervals;
	readonly RegisterClassInfo mClassInfo;
	/// The instructions that are left lie between these.
	MachineInstr mTop, mBottom;

	// Pressure
	bool mTracksPressure;
	/// Of all of the region, with the instruction behind it.
	RegPressureTracker mRegion = new .() ~ delete _;
	/// Of the part that is scheduled.
	RegPressureTracker mScheduled = new .() ~ delete _;
	/// By unit, for scheduling it in the current state.
	List<PressureDiff> mDiffs = new .() ~ delete _;
	/// The sets that exceed their limit somewhere in the region, with the highest pressure in the scheduled part.
	List<PressureChange> mCritical = new .() ~ delete _;
	/// Units that read a virtual register.
	SUnitMultiMap mReaders = new .() ~ delete _;

	// Choice
	SchedBoundary mBoundary = new .() ~ delete _;
	/// Whether the region is a loop that has so much latency that its iterations do not fit into the buffer of the processor.
	bool mIsLatencyLimited;

	struct Candidate
	{
		public SUnit mUnit;
		public RegPressureDelta mDelta = .();
	}

	public this(MachineFunction func, RegisterClassInfo classInfo, LiveIntervals intervals) : base(func)
	{
		mClassInfo = classInfo;
		mIntervals = intervals;
	}

	/// The instruction in front of one that is not for debugging, but not beyond the first one.
	public MachineInstr GetPreviousReal(MachineInstr inst, MachineInstr first)
	{
		var result = mBlock.GetPrevious(inst);
		while ((result != first) && result.IsDebugOrPseudoInstr)
			result = result.PrevBundle;
		return result;
	}

	public void Schedule()
	{
		// Small regions do not run out of registers.
		let largest = mMF.mSubtarget.LargestIntClass;
		mTracksPressure = (largest == null) || (mNumRegionInstrs > mClassInfo.GetNumAllocatable(largest) / 2);
		mCritical.Clear();
		if (mTracksPressure)
			BuildWithPressure();
		else
			Build();
		CopyConstrain.Apply(this);
		MacroFusion.Apply(this);

		mBoundary.Init(mSchedModel);
		for (let unit in mUnits)
			unit.BiasCriticalPath();
		mExit.BiasCriticalPath();
		for (int i = mUnits.Count - 1; i >= 0; i--)
		{
			if (mUnits[i].mNumSuccsLeft == 0)
				mBoundary.Release(mUnits[i]);
		}
		ReleasePredecessors(mExit);
		mIsLatencyLimited = IsLatencyLimited();

		mTop = mRegionBegin;
		while ((mTop != mRegionEnd) && mTop.IsDebugOrPseudoInstr)
			mTop = mTop.NextBundle;
		mBottom = mRegionEnd;
		while (mTop != mBottom)
		{
			let unit = PickUnit();
			mBoundary.Remove(unit);
			Schedule(unit);
			unit.mBotReadyCycle = Math.Max(unit.mBotReadyCycle, mBoundary.mCycle);
			mBoundary.Bump(unit);
			if (unit.mHasPhysRegDefs)
				MoveCopiesTo(unit);
			ReleasePredecessors(unit);
			unit.mIsScheduled = true;
		}
		PlaceDebugValues();
	}

	void ReleasePredecessors(SUnit unit)
	{
		for (let edge in unit.mPreds)
		{
			let pred = edge.mUnit;
			if (edge.IsWeak)
			{
				pred.mWeakSuccsLeft--;
				continue;
			}
			pred.mBotReadyCycle = Math.Max(pred.mBotReadyCycle, unit.mBotReadyCycle + edge.mLatency);
			if ((--pred.mNumSuccsLeft == 0) && (pred != mEntry))
				mBoundary.Release(pred);
		}
	}

	// Moves

	void Move(MachineInstr inst, MachineInstr before)
	{
		if (mRegionBegin == inst)
			mRegionBegin = inst.NextBundle;
		mBlock.Splice(before, mBlock, inst, inst.NextBundle);
		mIntervals.HandleMove(inst, true);
		if (mRegionBegin == before)
			mRegionBegin = inst;
	}

	void Schedule(SUnit unit)
	{
		let inst = unit.mInstr;
		let previous = GetPreviousReal(mBottom, mTop);
		if (previous == inst)
			mBottom = inst;
		else
		{
			if (mTop == inst)
			{
				mTop = inst.NextBundle;
				while ((mTop != previous) && mTop.IsDebugOrPseudoInstr)
					mTop = mTop.NextBundle;
			}
			Move(inst, mBottom);
			mBottom = inst;
			mScheduled.mPos = inst;
		}
		if (!mTracksPressure)
			return;
		let operands = scope RegisterOperands();
		operands.Collect(inst, mRegInfo);
		operands.DetectDeadDefs(inst, mIntervals);
		if (mScheduled.mPos != inst)
			mScheduled.RecedeSkipDebugValues();
		let uses = scope List<Register>();
		mScheduled.Recede(operands, uses);
		UpdateCritical(unit);
		for (let use in uses)
			UpdateDiffs(use);
	}

	/// Puts copies to or from physical registers next to the unit that uses them.
	void MoveCopiesTo(SUnit unit)
	{
		let next = unit.mInstr.NextBundle;
		for (let succ in unit.mSuccs)
		{
			if ((succ.mKind != .Data) || !succ.Register.IsPhysical || (succ.mUnit.mPreds.Count > 1))
				continue;
			let copy = succ.mUnit.mInstr;
			if (copy.IsCopy || copy.IsMoveImmediate)
				Move(copy, next);
		}
	}

	void PlaceDebugValues()
	{
		if (mFirstDebugValue != null)
		{
			mBlock.Splice(mRegionBegin, mBlock, mFirstDebugValue, mFirstDebugValue.NextBundle);
			mRegionBegin = mFirstDebugValue;
		}
		for (int i = mDebugValues.Count - 1; i >= 0; i--)
		{
			let (value, previous) = mDebugValues[i];
			mBlock.Splice(previous.NextBundle, mBlock, value, value.NextBundle);
		}
	}

	// Pressure

	void BuildWithPressure()
	{
		// The values that the instruction behind the region needs have to be live in it.
		let end = mRegionEnd?.NextBundle;
		mRegion.Init(mMF, mClassInfo, mIntervals, mBlock, end, true);
		if (mRegionEnd != null)
			mRegion.Recede();
		Build(mRegion, mDiffs);

		mReaders.Init(mRegInfo.NumVirtual);
		for (let unit in mUnits)
			AddReads(unit);
		mScheduled.Init(mMF, mClassInfo, mIntervals, mBlock, end, false);
		mRegion.CloseRegion();
		mScheduled.AddLive(mRegion.mPressure.mLiveOuts);
		mScheduled.CloseBottom();
		mScheduled.InitLiveThrough(mRegion);
		for (let register in mRegion.mPressure.mLiveOuts)
			UpdateDiffs(register);
		if (mRegionEnd != null)
		{
			let uses = scope List<Register>();
			mScheduled.Recede(uses);
			for (let use in uses)
				UpdateDiffs(use);
		}
		for (int i < mRegion.mPressure.mMax.Count)
		{
			if (mRegion.mPressure.mMax[i] > mClassInfo.GetPressureSetLimit(i))
				mCritical.Add(.(i));
		}
	}

	void AddReads(SUnit unit)
	{
		for (int i < unit.mInstr.mOperands.Count)
		{
			let operand = ref unit.mInstr.mOperands[i];
			if (!operand.IsReg || !operand.ReadsReg || !operand.Reg.IsVirtual)
				continue;
			let key = operand.Reg.VirtualIndex;
			// Entries of the same unit are next to each other.
			let last = mReaders.Last(key);
			if ((last < 0) || (mReaders[last].mUnit != unit))
				mReaders.Add(key, unit, i);
		}
	}

	/// Takes the highest pressure after scheduling a unit into account.
	void UpdateCritical(SUnit unit)
	{
		let diff = ref mDiffs[unit.mNodeNum];
		int next = 0;
		for (int i < diff.Count)
		{
			let set = diff[i].Set;
			while ((next < mCritical.Count) && (mCritical[next].Set < set))
				next++;
			let max = mScheduled.mPressure.mMax[set];
			if ((next < mCritical.Count) && (mCritical[next].Set == set) && (max > mCritical[next].mIncrease) && (max <= int16.MaxValue))
				mCritical[next].mIncrease = (.)max;
		}
	}

	/// The value of the register is live at the bottom from now on, so that other units that read it do not need a register for it.
	void UpdateDiffs(Register register)
	{
		if (!register.IsVirtual)
			return;
		let interval = mIntervals[register];
		let next = MachineBasicBlock.SkipDebugForward(mScheduled.mPos);
		let value = (next == null) ? interval.GetValueBefore(mIntervals.mIndexes.GetEnd(mBlock)) : interval.Query(mIntervals.mIndexes[next]).ValueIn;
		for (var place = mReaders.First(register.VirtualIndex); place >= 0; place = mReaders[place].mNext)
		{
			let unit = mReaders[place].mUnit;
			if (!unit.mIsScheduled && (interval.Query(mIntervals.mIndexes[unit.mInstr]).ValueIn == value))
				mDiffs[unit.mNodeNum].Add(register, true, mRegInfo);
		}
	}

	// Loops

	/// The latency of the longest path that goes once around a loop of a single block.
	int32 GetCyclicCriticalPath()
	{
		int32 result = 0;
		if (!mBlock.IsSuccessor(mBlock))
			return result;
		for (let register in mRegion.mPressure.mLiveOuts)
		{
			if (!register.IsVirtual)
				continue;
			let interval = mIntervals[register];
			let value = interval.GetValueBefore(mIntervals.mIndexes.GetEnd(mBlock));
			if (value == null)
				continue;
			let inst = mIntervals.mIndexes.GetInstr(value.mDef);
			let def = (inst != null) ? GetUnit(inst) : null;
			if (def == null)
				continue;
			let height = def.Height;
			let depth = def.Depth + def.mLatency;
			for (var place = mReaders.First(register.VirtualIndex); place >= 0; place = mReaders[place].mNext)
			{
				let unit = mReaders[place].mUnit;
				if (!interval.Query(mIntervals.mIndexes[unit.mInstr]).ValueIn.IsPHIDef)
					continue;
				let cyclic = Math.Min(depth - unit.Depth, unit.Height + def.mLatency - height);
				result = Math.Max(result, cyclic);
			}
		}
		return result;
	}

	bool IsLatencyLimited()
	{
		if (!mTracksPressure || (mSchedModel.mModel.mMicroOpBufferSize == 0))
			return false;
		let cyclic = (uint32)GetCyclicCriticalPath();
		var critical = (uint32)mExit.Depth;
		for (let unit in mBoundary.mAvailable)
			critical = Math.Max(critical, (uint32)unit.Depth);
		if ((cyclic == 0) || (cyclic >= critical))
			return false;
		uint32 microOps = 0;
		if (mSchedModel.mModel.HasClasses)
		{
			for (let unit in mUnits)
				microOps += (.)(mSchedModel.GetNumMicroOps(unit.mInstr, unit.mSchedClass) * mSchedModel.mMicroOpFactor);
		}
		let factor = (uint32)mSchedModel.mLatencyFactor;
		// How many micro operations are on their way at the same time.
		let iteration = Math.Max(cyclic * factor, microOps);
		let inFlight = (critical * factor &* microOps &+ iteration &- 1) / iteration;
		return inFlight > (uint32)(mSchedModel.mModel.mMicroOpBufferSize * mSchedModel.mMicroOpFactor);
	}

	// Choice

	SUnit PickUnit()
	{
		if (let only = mBoundary.PickOnlyChoice())
			return only;
		var best = Candidate();
		for (let unit in mBoundary.mAvailable)
		{
			var candidate = Candidate();
			candidate.mUnit = unit;
			if (mTracksPressure)
				mScheduled.GetUpwardDelta(mDiffs[unit.mNodeNum], ref candidate.mDelta, mCritical, mRegion.mPressure.mMax);
			if ((best.mUnit == null) || (Compare(candidate, best) > 0))
				best = candidate;
		}
		return best.mUnit;
	}

	/// 1 if a should come next rather than b, and otherwise -1.
	int Compare(Candidate a, Candidate b)
	{
		// Copies of physical registers belong next to what they are for.
		var result = GetPhysicalBias(a.mUnit) <=> GetPhysicalBias(b.mUnit);
		if (result != 0)
			return result;
		if (mTracksPressure)
		{
			result = ComparePressure(a.mDelta.mExcess, b.mDelta.mExcess);
			if (result != 0)
				return result;
			result = ComparePressure(a.mDelta.mCriticalMax, b.mDelta.mCriticalMax);
			if (result != 0)
				return result;
		}
		// For loops with a lot of latency, schedule for latency whenever a cycle starts.
		if (mIsLatencyLimited && (mBoundary.mMicroOps == 0))
		{
			result = CompareLatency(a.mUnit, b.mUnit);
			if (result != 0)
				return result;
		}
		result = mBoundary.GetStallCycles(b.mUnit) <=> mBoundary.GetStallCycles(a.mUnit);
		if (result != 0)
			return result;
		result = b.mUnit.mWeakSuccsLeft <=> a.mUnit.mWeakSuccsLeft;
		if (result != 0)
			return result;
		if (mTracksPressure)
		{
			result = ComparePressure(a.mDelta.mCurrentMax, b.mDelta.mCurrentMax);
			if (result != 0)
				return result;
		}
		return a.mUnit.mNodeNum <=> b.mUnit.mNodeNum;
	}

	static int ComparePressure(PressureChange a, PressureChange b)
	{
		if ((a.mIncrease < 0) != (b.mIncrease < 0))
			return (a.mIncrease < 0) ? 1 : -1;
		if (a.SetOrMax == b.SetOrMax)
			return b.mIncrease <=> a.mIncrease;
		// It is best to relieve the set with the lowest number, and to burden the one with the highest.
		let rank = a.SetOrMax <=> b.SetOrMax;
		return (a.mIncrease < 0) ? -rank : rank;
	}

	int CompareLatency(SUnit a, SUnit b)
	{
		if (Math.Max(a.Height, b.Height) > mBoundary.ScheduledLatency)
		{
			let result = b.Height <=> a.Height;
			if (result != 0)
				return result;
		}
		return a.Depth <=> b.Depth;
	}

	static int GetPhysicalBias(SUnit unit)
	{
		let inst = unit.mInstr;
		if (inst.IsCopy)
		{
			if (inst[0].Reg.IsPhysical)
				return 1;
			// A copy from a physical register should go to the top, if there is nothing left before it.
			if (inst[1].Reg.IsPhysical)
				return (unit.mNumPredsLeft == 0) ? -1 : 1;
		}
		if (!inst.IsMoveImmediate)
			return 0;
		for (int i < inst.NumExplicitDefs)
		{
			if (inst[i].IsReg && !inst[i].Reg.IsPhysical)
				return 0;
		}
		return 1;
	}
}

/// Schedules all blocks before the registers are allocated.
static class MachineScheduler
{
	struct Region
	{
		public MachineInstr mBegin;
		/// Null at the end of the block.
		public MachineInstr mEnd;
		public int mCount;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations)
			return;
		let intervals = manager.Intervals;
		let classInfo = scope RegisterClassInfo(func);
		let graph = scope ScheduleDAGMILive(func, classInfo, intervals);
		let regions = scope List<Region>();
		for (let block in func.Blocks)
		{
			regions.Clear();
			FindRegions(func, block, regions);
			for (let region in regions)
			{
				// There is nothing to do for a single instruction.
				if (region.mBegin == block.GetPrevious(region.mEnd))
					continue;
				graph.SetRegion(block, region.mBegin, region.mEnd, region.mCount);
				graph.Schedule();
			}
		}
	}

	/// Whether nothing can move over the instruction.
	static bool IsBoundary(MachineFunction func, MachineInstr inst, MachineBasicBlock block) =>
		inst.IsCall || func.mInstrInfo.IsSchedulingBoundary(inst, block) || inst.IsFakeUse;

	/// From the last to the first.
	static void FindRegions(MachineFunction func, MachineBasicBlock block, List<Region> regions)
	{
		if (block.mFirst == null)
			return;
		var region = Region();
		var first = block.LastBundle;
		if (IsBoundary(func, first, block))
		{
			region.mEnd = first;
			first = first.PrevBundle;
		}
		while (true)
		{
			region.mBegin = region.mEnd;
			region.mCount = 0;
			while ((first != null) && !IsBoundary(func, first, block))
			{
				region.mBegin = first;
				if (!first.IsDebugOrPseudoInstr)
					region.mCount++;
				first = first.PrevBundle;
			}
			if (region.mCount != 0)
				regions.Add(region);
			if (first == null)
				return;
			region.mEnd = first;
			first = first.PrevBundle;
		}
	}
}
