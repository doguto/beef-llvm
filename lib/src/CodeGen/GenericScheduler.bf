// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the generic strategies in llvm/lib/CodeGen/MachineScheduler.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Where scheduling starts.
enum MISchedDirection : uint8
{
	/// The choice of the target.
	case Unspecified, TopDown, BottomUp, Bidirectional;
}

enum MISchedChoice : uint8
{
	case Default, ILPMax, ILPMin;
}

/// Chooses the unit that comes next.
abstract class MachineSchedStrategy
{
	/// For the region of the graph, which has no units yet.
	public virtual void InitPolicy(ScheduleDAGMI graph) { }
	public virtual bool NeedsPressure => false;
	public virtual bool WantsChangedGraph => true;
	/// Whether it takes units from there at all.
	public virtual bool StartsAtTop => false;
	public virtual bool StartsAtBottom => true;
	/// For a new graph.
	public abstract void Initialize(ScheduleDAGMI graph);
	/// Everything that is ready from the start has been released.
	public virtual void RegisterRoots() { }
	public abstract SUnit PickUnit(out bool isAtTop);
	/// The unit is in its place.
	public abstract void Scheduled(SUnit unit, bool isAtTop);
	public virtual void ReleaseTop(SUnit unit) { }
	public virtual void ReleaseBottom(SUnit unit) { }
}

/// What both generic strategies share.
abstract class GenericSchedulerBase : MachineSchedStrategy
{
	/// What a zone needs most.
	protected struct Policy
	{
		public bool mReducesLatency;
		/// Resources, or 0.
		public int32 mReduced, mDemanded;

		public static bool operator==(Self a, Self b) =>
			(a.mReducesLatency == b.mReducesLatency) && (a.mReduced == b.mReduced) && (a.mDemanded == b.mDemanded);
	}

	protected struct Candidate
	{
		public SUnit mUnit;
		public bool mIsAtTop;
		public Policy mPolicy;
		public RegPressureDelta mDelta;
		/// How long it uses the resources of the policy.
		public int32 mReducedCycles, mDemandedCycles;

		public this(SUnit unit, bool isAtTop, Policy policy)
		{
			mUnit = unit;
			mIsAtTop = isAtTop;
			mPolicy = policy;
			mDelta = .();
			mReducedCycles = 0;
			mDemandedCycles = 0;
			if (((policy.mReduced == 0) && (policy.mDemanded == 0)) || (unit?.mSchedClass == null))
				return;
			for (let write in unit.mSchedClass.mWrites)
			{
				if (write.mResource == policy.mReduced)
					mReducedCycles += write.mRelease;
				if (write.mResource == policy.mDemanded)
					mDemandedCycles += write.mRelease;
			}
		}
	}

	protected SchedRemainder mRemainder = new .() ~ delete _;
	protected SchedBoundary mTop = new .(true) ~ delete _;
	protected SchedBoundary mBottom = new .(false) ~ delete _;
	/// The best ones of the last choice, or default.
	protected Candidate mTopCandidate, mBottomCandidate;
	protected MISchedDirection mDirection;

	public override bool StartsAtTop => mDirection != .BottomUp;
	public override bool StartsAtBottom => mDirection != .TopDown;

	protected void InitZones(ScheduleDAGMI graph, bool tracksResources)
	{
		mRemainder.Init(graph, tracksResources);
		mTop.Init(graph.mSchedModel, tracksResources ? mRemainder : null);
		mBottom.Init(graph.mSchedModel, tracksResources ? mRemainder : null);
		mTopCandidate = default;
		mBottomCandidate = default;
	}

	protected void FindCriticalPath(ScheduleDAGMI graph)
	{
		mRemainder.mCriticalPath = graph.mExit.Depth;
		for (let unit in mBottom.mAvailable)
			mRemainder.mCriticalPath = Math.Max(mRemainder.mCriticalPath, unit.Depth);
	}

	public override void ReleaseTop(SUnit unit)
	{
		if (unit.mIsScheduled)
			return;
		mTop.Release(unit);
		mTopCandidate.mUnit = null;
	}

	public override void ReleaseBottom(SUnit unit)
	{
		if (unit.mIsScheduled)
			return;
		mBottom.Release(unit);
		mBottomCandidate.mUnit = null;
	}

	/// Looks at what limits the zone and the other one, which may be null.
	protected Policy GetPolicy(SchedBoundary zone, SchedBoundary other, bool isPostRA)
	{
		var result = Policy();
		int32 otherCritical = 0;
		let otherCount = other?.GetOtherResourceCount(out otherCritical) ?? 0;
		bool isOtherLimited = false;
		if (zone.HasModel && (otherCount != 0))
			isOtherLimited = SchedBoundary.IsResourceLimit(zone.LatencyFactor, otherCount, zone.GetRemainingLatency(), false);
		if (!isOtherLimited && (isPostRA || ShouldReduceLatency(zone)))
			result.mReducesLatency = true;
		// The same resource limits both.
		if (zone.CriticalResource == otherCritical)
			return result;
		if (zone.IsResourceLimited)
			result.mReduced = zone.CriticalResource;
		if (isOtherLimited)
			result.mDemanded = otherCritical;
		return result;
	}

	bool ShouldReduceLatency(SchedBoundary zone)
	{
		if (zone.mCycle > mRemainder.mCriticalPath)
			return true;
		// Nothing is scheduled yet.
		return (zone.mCycle != 0) && (zone.GetRemainingLatency() + zone.mCycle > mRemainder.mCriticalPath);
	}

	/// Above 0 if a should come next rather than b, below 0 for the opposite.
	protected static int CompareLatency(SUnit a, SUnit b, SchedBoundary zone)
	{
		if (zone.mIsTop)
		{
			if (Math.Max(a.Depth, b.Depth) > zone.ScheduledLatency)
			{
				let result = b.Depth <=> a.Depth;
				if (result != 0)
					return result;
			}
			return a.Height <=> b.Height;
		}
		if (Math.Max(a.Height, b.Height) > zone.ScheduledLatency)
		{
			let result = b.Height <=> a.Height;
			if (result != 0)
				return result;
		}
		return a.Depth <=> b.Depth;
	}

	protected static int CompareResources(Candidate a, Candidate b)
	{
		let result = b.mReducedCycles <=> a.mReducedCycles;
		return (result != 0) ? result : a.mDemandedCycles <=> b.mDemandedCycles;
	}

	/// Goes over the available units of a zone. The result may start with the best unit so far.
	protected abstract void PickFrom(SchedBoundary zone, Policy policy, ref Candidate best);
	/// Compares candidates of different zones.
	protected abstract int CompareAcross(Candidate a, Candidate b);
	protected abstract bool IsPostRA { get; }

	public override SUnit PickUnit(out bool isAtTop)
	{
		SUnit unit;
		switch (mDirection)
		{
		case .TopDown:
			isAtTop = true;
			unit = mTop.PickOnlyChoice() ?? PickBest(mTop, ref mTopCandidate, IsPostRA ? GetPolicy(mTop, null, true) : Policy());
		case .Bidirectional: unit = PickBidirectional(out isAtTop);
		default:
			isAtTop = false;
			unit = mBottom.PickOnlyChoice() ?? PickBest(mBottom, ref mBottomCandidate, IsPostRA ? GetPolicy(mBottom, null, true) : Policy());
		}
		if (StartsAtTop && (unit.mNumPredsLeft == 0))
			mTop.Remove(unit);
		if (StartsAtBottom && (unit.mNumSuccsLeft == 0))
			mBottom.Remove(unit);
		return unit;
	}

	SUnit PickBest(SchedBoundary zone, ref Candidate best, Policy policy)
	{
		best = .(null, false, policy);
		PickFrom(zone, policy, ref best);
		return best.mUnit;
	}

	SUnit PickBidirectional(out bool isAtTop)
	{
		// Schedule as far as possible in the direction of no choice.
		isAtTop = false;
		if (let only = mBottom.PickOnlyChoice())
			return only;
		isAtTop = true;
		if (let only = mTop.PickOnlyChoice())
			return only;
		let bottomPolicy = GetPolicy(mBottom, mTop, IsPostRA);
		let topPolicy = GetPolicy(mTop, mBottom, IsPostRA);
		Update(mBottom, bottomPolicy, ref mBottomCandidate);
		Update(mTop, topPolicy, ref mTopCandidate);
		isAtTop = CompareAcross(mTopCandidate, mBottomCandidate) > 0;
		return isAtTop ? mTopCandidate.mUnit : mBottomCandidate.mUnit;
	}

	/// Chooses the best unit of a zone again if something has changed there.
	void Update(SchedBoundary zone, Policy policy, ref Candidate candidate)
	{
		if ((candidate.mUnit != null) && !candidate.mUnit.mIsScheduled && (candidate.mPolicy == policy))
			return;
		candidate = default;
		// After register allocation, the policy only counts for whether to look again.
		PickFrom(zone, IsPostRA ? Policy() : policy, ref candidate);
	}

	public override void Scheduled(SUnit unit, bool isAtTop)
	{
		if (isAtTop)
		{
			unit.mTopReadyCycle = Math.Max(unit.mTopReadyCycle, mTop.mCycle);
			mTop.Bump(unit);
		}
		else
		{
			unit.mBotReadyCycle = Math.Max(unit.mBotReadyCycle, mBottom.mCycle);
			mBottom.Bump(unit);
		}
	}
}

/// Balances the pressure on registers, latency and resources before registers are allocated.
class GenericScheduler : GenericSchedulerBase
{
	ScheduleDAGMILive mGraph;
	bool mNeedsPressure;

	public override bool NeedsPressure => mNeedsPressure;
	protected override bool IsPostRA => false;

	public override void InitPolicy(ScheduleDAGMI graph)
	{
		mGraph = (.)graph;
		// Small regions do not run out of registers.
		let largest = graph.mMF.mSubtarget.LargestIntClass;
		mNeedsPressure = CodeGenTuning.sSchedulesForPressure
			&& ((largest == null) || (graph.mNumRegionInstrs > mGraph.[Friend]mClassInfo.GetNumAllocatable(largest) / 2));
		mDirection = (CodeGenTuning.sPreRADirection != .Unspecified) ? CodeGenTuning.sPreRADirection : .BottomUp;
	}

	public override void Initialize(ScheduleDAGMI graph) => InitZones(graph, mDirection == .Bidirectional);

	public override void RegisterRoots()
	{
		FindCriticalPath(mGraph);
		if (!CodeGenTuning.sAnalyzesCyclicPath || (mGraph.mSchedModel.mModel.mMicroOpBufferSize == 0) || !mNeedsPressure)
			return;
		mRemainder.CheckAcyclicLatency(mGraph, mGraph.GetCyclicCriticalPath());
	}

	Candidate MakeCandidate(SUnit unit, bool isAtTop, Policy policy)
	{
		var result = Candidate(unit, isAtTop, policy);
		if (!mNeedsPressure)
			return result;
		let limits = mGraph.mRegion.mPressure.mMax;
		if (isAtTop)
			mGraph.mAbove.GetDownwardDelta(unit.mInstr, ref result.mDelta, mGraph.mCritical, limits);
		else
			mGraph.mBelow.GetUpwardDelta(mGraph.mDiffs[unit.mNodeNum], ref result.mDelta, mGraph.mCritical, limits);
		return result;
	}

	protected override void PickFrom(SchedBoundary zone, Policy policy, ref Candidate best)
	{
		for (let unit in zone.mAvailable)
		{
			let candidate = MakeCandidate(unit, zone.mIsTop, policy);
			if ((best.mUnit == null) || (Compare(candidate, best, zone) > 0))
				best = candidate;
		}
	}

	protected override int CompareAcross(Candidate a, Candidate b) => Compare(a, b, null);

	/// Above 0 if a should come next rather than b. The zone is null if they are not in the same one.
	int Compare(Candidate a, Candidate b, SchedBoundary zone)
	{
		// Copies of physical registers belong next to what they are for.
		var result = GetPhysicalBias(a.mUnit, a.mIsAtTop) <=> GetPhysicalBias(b.mUnit, b.mIsAtTop);
		if (result != 0)
			return result;
		let isSameZone = zone != null;
		if (mNeedsPressure)
		{
			result = ComparePressure(a.mDelta.mExcess, b.mDelta.mExcess, isSameZone);
			if (result != 0)
				return result;
			result = ComparePressure(a.mDelta.mCriticalMax, b.mDelta.mCriticalMax, isSameZone);
			if (result != 0)
				return result;
		}
		if (isSameZone)
		{
			// For loops with a lot of latency, schedule for latency whenever a cycle starts.
			if (mRemainder.mIsAcyclicLatencyLimited && (zone.mMicroOps == 0))
			{
				result = CompareLatency(a.mUnit, b.mUnit, zone);
				if (result != 0)
					return result;
			}
			result = zone.GetStallCycles(b.mUnit) <=> zone.GetStallCycles(a.mUnit);
			if (result != 0)
				return result;
			result = GetWeakLeft(b.mUnit, zone) <=> GetWeakLeft(a.mUnit, zone);
			if (result != 0)
				return result;
		}
		if (mNeedsPressure)
		{
			result = ComparePressure(a.mDelta.mCurrentMax, b.mDelta.mCurrentMax, isSameZone);
			if (result != 0)
				return result;
		}
		if (!isSameZone)
			return 0;
		result = CompareResources(a, b);
		if (result != 0)
			return result;
		if (a.mPolicy.mReducesLatency && !mRemainder.mIsAcyclicLatencyLimited)
		{
			result = CompareLatency(a.mUnit, b.mUnit, zone);
			if (result != 0)
				return result;
		}
		result = a.mUnit.mNodeNum <=> b.mUnit.mNodeNum;
		return zone.mIsTop ? -result : result;
	}

	static int32 GetWeakLeft(SUnit unit, SchedBoundary zone) => zone.mIsTop ? unit.mWeakPredsLeft : unit.mWeakSuccsLeft;

	static int ComparePressure(PressureChange a, PressureChange b, bool isSameZone)
	{
		if ((a.mIncrease < 0) != (b.mIncrease < 0))
			return (a.mIncrease < 0) ? 1 : -1;
		// The numbers of the two directions say different things.
		if (!isSameZone)
			return 0;
		if (a.SetOrMax == b.SetOrMax)
			return b.mIncrease <=> a.mIncrease;
		// It is best to relieve the set with the lowest number, and to burden the one with the highest.
		let rank = a.SetOrMax <=> b.SetOrMax;
		return (a.mIncrease < 0) ? -rank : rank;
	}

	static int GetPhysicalBias(SUnit unit, bool isAtTop)
	{
		let inst = unit.mInstr;
		if (inst.IsCopy)
		{
			if (inst[isAtTop ? 1 : 0].Reg.IsPhysical)
				return 1;
			// A copy from a physical register should go to the top, if there is nothing left before it.
			if (inst[isAtTop ? 0 : 1].Reg.IsPhysical)
				return ((isAtTop ? unit.mNumSuccsLeft : unit.mNumPredsLeft) == 0) ? -1 : 1;
		}
		if (!inst.IsMoveImmediate)
			return 0;
		for (int i < inst.NumExplicitDefs)
		{
			if (inst[i].IsReg && !inst[i].Reg.IsPhysical)
				return 0;
		}
		return isAtTop ? -1 : 1;
	}

	public override void Scheduled(SUnit unit, bool isAtTop)
	{
		base.Scheduled(unit, isAtTop);
		if (isAtTop ? unit.mHasPhysRegUses : unit.mHasPhysRegDefs)
			MoveCopiesTo(unit, isAtTop);
	}

	/// Puts copies to or from physical registers next to the unit that they are for.
	void MoveCopiesTo(SUnit unit, bool isAtTop)
	{
		let place = isAtTop ? unit.mInstr : unit.mInstr.NextBundle;
		for (let edge in isAtTop ? unit.mPreds : unit.mSuccs)
		{
			if ((edge.mKind != .Data) || !edge.Register.IsPhysical || ((isAtTop ? edge.mUnit.mSuccs.Count : edge.mUnit.mPreds.Count) > 1))
				continue;
			let copy = edge.mUnit.mInstr;
			if (copy.IsCopy || copy.IsMoveImmediate)
				mGraph.Move(copy, place);
		}
	}
}

/// Balances latency and resources after registers are allocated.
class PostGenericScheduler : GenericSchedulerBase
{
	ScheduleDAGMI mGraph;

	protected override bool IsPostRA => true;

	public override void InitPolicy(ScheduleDAGMI graph) =>
		mDirection = (CodeGenTuning.sPostRADirection != .Unspecified) ? CodeGenTuning.sPostRADirection : .TopDown;

	public override void Initialize(ScheduleDAGMI graph)
	{
		mGraph = graph;
		InitZones(graph, true);
	}

	public override void RegisterRoots() => FindCriticalPath(mGraph);

	protected override void PickFrom(SchedBoundary zone, Policy policy, ref Candidate best)
	{
		for (let unit in zone.mAvailable)
		{
			let candidate = Candidate(unit, zone.mIsTop, policy);
			if ((best.mUnit == null) || (CompareAcross(candidate, best) > 0))
				best = candidate;
		}
	}

	protected override int CompareAcross(Candidate a, Candidate b)
	{
		// Upstream asks the zone at the top for both.
		var result = mTop.GetStallCycles(b.mUnit) <=> mTop.GetStallCycles(a.mUnit);
		if (result != 0)
			return result;
		result = CompareResources(a, b);
		if (result != 0)
			return result;
		if ((a.mIsAtTop == b.mIsAtTop) && b.mPolicy.mReducesLatency)
		{
			result = CompareLatency(a.mUnit, b.mUnit, b.mIsAtTop ? mTop : mBottom);
			if (result != 0)
				return result;
		}
		// Fall back to the order in the source.
		return b.mUnit.mNodeNum <=> a.mUnit.mNodeNum;
	}
}
