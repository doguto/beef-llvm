// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineScheduler.cpp without the clusters of memory operations, windows and hazard recognizers, which no supported target
// has here. The choices are in GenericScheduler.bf and ILPScheduler.bf.
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Puts the instructions of a region into the order that a strategy chooses.
class ScheduleDAGMI : ScheduleDAGInstrs
{
	/// Null after register allocation.
	public readonly LiveIntervals mIntervals;
	protected readonly RegisterClassInfo mClassInfo;
	protected readonly MachineSchedStrategy mStrategy;
	/// The instructions that are left lie between these.
	public MachineInstr mTop, mBottom;

	public this(MachineFunction func, RegisterClassInfo classInfo, LiveIntervals intervals, MachineSchedStrategy strategy, bool removesKills = true)
		: base(func, removesKills)
	{
		mClassInfo = classInfo;
		mIntervals = intervals;
		mStrategy = strategy;
	}

	/// Whether the strategy knows the pressure on registers.
	public virtual bool TracksPressure => false;

	/// The instruction in front of one that is not for debugging, but not beyond the first one.
	public MachineInstr GetPreviousReal(MachineInstr inst, MachineInstr first)
	{
		var result = mBlock.GetPrevious(inst);
		while ((result != first) && result.IsDebugOrPseudoInstr)
			result = result.PrevBundle;
		return result;
	}

	/// The first instruction from one on that is not for debugging, but not beyond the end.
	static MachineInstr GetNextReal(MachineInstr inst, MachineInstr end)
	{
		var result = inst;
		while ((result != end) && result.IsDebugOrPseudoInstr)
			result = result.NextBundle;
		return result;
	}

	protected virtual void BuildGraph() => Build();

	protected virtual void ChangeGraph() => MacroFusion.Apply(this);

	public void Schedule()
	{
		mStrategy.InitPolicy(this);
		BuildGraph();
		ChangeGraph();
		for (let unit in mUnits)
			unit.BiasCriticalPath();
		mExit.BiasCriticalPath();
		mStrategy.Initialize(this);
		if (mStrategy.StartsAtTop)
		{
			for (let unit in mUnits)
			{
				if (unit.mNumPredsLeft == 0)
					mStrategy.ReleaseTop(unit);
			}
		}
		if (mStrategy.StartsAtBottom)
		{
			for (int i = mUnits.Count - 1; i >= 0; i--)
			{
				if (mUnits[i].mNumSuccsLeft == 0)
					mStrategy.ReleaseBottom(mUnits[i]);
			}
		}
		ReleaseSuccessors(mEntry);
		ReleasePredecessors(mExit);
		mStrategy.RegisterRoots();

		mTop = GetNextReal(mRegionBegin, mRegionEnd);
		mBottom = mRegionEnd;
		while (mTop != mBottom)
		{
			let unit = mStrategy.PickUnit(let isAtTop);
			Move(unit, isAtTop);
			mStrategy.Scheduled(unit, isAtTop);
			if (isAtTop)
				ReleaseSuccessors(unit);
			else
				ReleasePredecessors(unit);
			unit.mIsScheduled = true;
		}
		PlaceDebugValues();
	}

	void ReleaseSuccessors(SUnit unit)
	{
		for (let edge in unit.mSuccs)
		{
			let succ = edge.mUnit;
			if (edge.IsWeak)
			{
				succ.mWeakPredsLeft--;
				continue;
			}
			succ.mTopReadyCycle = Math.Max(succ.mTopReadyCycle, unit.mTopReadyCycle + edge.mLatency);
			if ((--succ.mNumPredsLeft == 0) && (succ != mExit) && mStrategy.StartsAtTop)
				mStrategy.ReleaseTop(succ);
		}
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
			if ((--pred.mNumSuccsLeft == 0) && (pred != mEntry) && mStrategy.StartsAtBottom)
				mStrategy.ReleaseBottom(pred);
		}
	}

	// Moves

	public void Move(MachineInstr inst, MachineInstr before)
	{
		if (mRegionBegin == inst)
			mRegionBegin = inst.NextBundle;
		mBlock.Splice(before, mBlock, inst, inst.NextBundle);
		mIntervals?.HandleMove(inst, true);
		if (mRegionBegin == before)
			mRegionBegin = inst;
	}

	/// Moves the instruction of a unit to an end of what is left. Returns false if it is there already.
	protected bool MoveTo(MachineInstr inst, bool isAtTop)
	{
		if (isAtTop)
		{
			if (mTop == inst)
			{
				mTop = GetNextReal(mTop.NextBundle, mBottom);
				return false;
			}
			Move(inst, mTop);
			return true;
		}
		let previous = GetPreviousReal(mBottom, mTop);
		if (previous == inst)
		{
			mBottom = inst;
			return false;
		}
		if (mTop == inst)
			mTop = GetNextReal(mTop.NextBundle, previous);
		Move(inst, mBottom);
		mBottom = inst;
		return true;
	}

	protected virtual void Move(SUnit unit, bool isAtTop) => MoveTo(unit.mInstr, isAtTop);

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
}

/// Schedules before registers are allocated, and keeps track of how many are needed.
class ScheduleDAGMILive : ScheduleDAGMI
{
	bool mTracksPressure;
	/// Of all of the region, with the instruction behind it.
	public RegPressureTracker mRegion = new .() ~ delete _;
	/// Of the parts that are scheduled.
	public RegPressureTracker mAbove = new .() ~ delete _;
	public RegPressureTracker mBelow = new .() ~ delete _;
	/// By unit, for scheduling it at the bottom in the current state.
	public List<PressureDiff> mDiffs = new .() ~ delete _;
	/// The sets that exceed their limit somewhere in the region, with the highest pressure in the scheduled part.
	public List<PressureChange> mCritical = new .() ~ delete _;
	/// Units that read a virtual register.
	SUnitMultiMap mReaders = new .() ~ delete _;

	public this(MachineFunction func, RegisterClassInfo classInfo, LiveIntervals intervals, MachineSchedStrategy strategy)
		: base(func, classInfo, intervals, strategy, false)
	{
	}

	public override bool TracksPressure => mTracksPressure;

	protected override void BuildGraph()
	{
		mTracksPressure = mStrategy.NeedsPressure;
		mCritical.Clear();
		if (mTracksPressure)
			BuildWithPressure();
		else
			Build();
	}

	protected override void ChangeGraph()
	{
		// Strategies from the command line work with the plain graph.
		if (!mStrategy.WantsChangedGraph)
			return;
		CopyConstrain.Apply(this);
		MacroFusion.Apply(this);
	}

	protected override void Move(SUnit unit, bool isAtTop)
	{
		let inst = unit.mInstr;
		let tracker = isAtTop ? mAbove : mBelow;
		if (MoveTo(inst, isAtTop))
			tracker.mPos = inst;
		if (!mTracksPressure)
			return;
		let operands = scope RegisterOperands();
		operands.Collect(inst, mRegInfo);
		operands.DetectDeadDefs(inst, mIntervals);
		if (isAtTop)
		{
			mAbove.Advance(operands);
			UpdateCritical(unit, mAbove);
			return;
		}
		if (mBelow.mPos != inst)
			mBelow.RecedeSkipDebugValues();
		let uses = scope List<Register>();
		mBelow.Recede(operands, uses);
		UpdateCritical(unit, mBelow);
		for (let use in uses)
			UpdateDiffs(use);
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
		mBelow.Init(mMF, mClassInfo, mIntervals, mBlock, end, false);
		if (mStrategy.StartsAtTop)
			mAbove.Init(mMF, mClassInfo, mIntervals, mBlock, mRegionBegin, false);
		mRegion.CloseRegion();
		mBelow.AddLive(mRegion.mPressure.mLiveOuts);
		mBelow.CloseBottom();
		mBelow.InitLiveThrough(mRegion);
		if (mStrategy.StartsAtTop)
		{
			mAbove.AddLive(mRegion.mPressure.mLiveIns);
			mAbove.CloseTop();
			mAbove.InitLiveThrough(mBelow.mLiveThrough);
		}
		for (let register in mRegion.mPressure.mLiveOuts)
			UpdateDiffs(register);
		if (mRegionEnd != null)
		{
			let uses = scope List<Register>();
			mBelow.Recede(uses);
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
	void UpdateCritical(SUnit unit, RegPressureTracker tracker)
	{
		let diff = ref mDiffs[unit.mNodeNum];
		int next = 0;
		for (int i < diff.Count)
		{
			let set = diff[i].Set;
			while ((next < mCritical.Count) && (mCritical[next].Set < set))
				next++;
			let max = tracker.mPressure.mMax[set];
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
		let next = MachineBasicBlock.SkipDebugForward(mBelow.mPos);
		let value = (next == null) ? interval.GetValueBefore(mIntervals.mIndexes.GetEnd(mBlock)) : interval.Query(mIntervals.mIndexes[next]).ValueIn;
		for (var place = mReaders.First(register.VirtualIndex); place >= 0; place = mReaders[place].mNext)
		{
			let unit = mReaders[place].mUnit;
			if (!unit.mIsScheduled && (interval.Query(mIntervals.mIndexes[unit.mInstr]).ValueIn == value))
				mDiffs[unit.mNodeNum].Add(register, true, mRegInfo);
		}
	}

	/// The latency of the longest path that goes once around a loop of a single block.
	public int32 GetCyclicCriticalPath()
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
}

/// Schedules all blocks before the registers are allocated, and maybe again after that.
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
		let strategy = CreateStrategy();
		defer delete strategy;
		let graph = scope ScheduleDAGMILive(func, scope RegisterClassInfo(func), manager.Intervals, strategy);
		if (CodeGenTuning.sUsesAliasesForScheduling)
			graph.UseAliases(manager.Aliases);
		ScheduleRegions(func, graph);
	}

	/// The PostMachineScheduler, which takes the place of the PostRAScheduler if that is asked for.
	public static void RunPostRA(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations || !(CodeGenTuning.sEnablePostMachineScheduler ?? func.mSubtarget.SchedModel.mPostRAScheduler))
			return;
		for (let block in func.Blocks)
		{
			for (let inst in block.AllInstructions)
			{
				if (inst.IsBundled)
					CodeGenError.Fatal("postmisched: bundles are not supported yet");
			}
		}
		let graph = scope ScheduleDAGMI(func, scope RegisterClassInfo(func), null, scope PostGenericScheduler());
		if (CodeGenTuning.sUsesAliasesForScheduling)
			graph.UseAliases(manager.Aliases);
		ScheduleRegions(func, graph);
		let live = scope LiveRegUnits(func.mRegisterInfo);
		for (let block in func.Blocks)
			graph.FixKills(block, live);
	}

	static MachineSchedStrategy CreateStrategy()
	{
		switch (CodeGenTuning.sMachineScheduler)
		{
		case .Default: return new GenericScheduler();
		case .ILPMax: return new ILPScheduler(true);
		case .ILPMin: return new ILPScheduler(false);
		}
	}

	static void ScheduleRegions(MachineFunction func, ScheduleDAGMI graph)
	{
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
