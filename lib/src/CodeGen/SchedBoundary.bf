// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of ReadyQueue, SchedBoundary and SchedRemainder in llvm/lib/CodeGen/MachineScheduler.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// What the units of a region need that are not scheduled yet.
class SchedRemainder
{
	/// The latency of the longest path.
	public int32 mCriticalPath;
	/// Scaled micro operations.
	public int32 mIssueCount;
	/// Scaled cycles by resource.
	public List<int32> mCounts = new .() ~ delete _;
	/// Whether the region is a loop that has so much latency that its iterations do not fit into the buffer of the processor.
	public bool mIsAcyclicLatencyLimited;

	public void Init(ScheduleDAGMI graph, bool tracksResources)
	{
		mCriticalPath = 0;
		mIssueCount = 0;
		mCounts.Clear();
		mIsAcyclicLatencyLimited = false;
		let model = graph.mSchedModel;
		if (!tracksResources || !model.HasClasses)
			return;
		mIssueCount = GetMicroOps(graph);
		mCounts.Resize(model.mResourceFactors.Count);
		for (let unit in graph.mUnits)
		{
			if (unit.mSchedClass == null)
				continue;
			for (let write in unit.mSchedClass.mWrites)
				mCounts[write.mResource] += model.mResourceFactors[write.mResource] * (write.mRelease - write.mAcquire);
		}
	}

	/// Scaled.
	static int32 GetMicroOps(ScheduleDAGMI graph)
	{
		let model = graph.mSchedModel;
		int32 result = 0;
		if (model.HasClasses)
		{
			for (let unit in graph.mUnits)
				result += model.GetNumMicroOps(unit.mInstr, unit.mSchedClass) * model.mMicroOpFactor;
		}
		return result;
	}

	/// The path is that around the loop.
	public void CheckAcyclicLatency(ScheduleDAGMI graph, int32 cyclicPath)
	{
		if ((cyclicPath == 0) || (cyclicPath >= mCriticalPath))
			return;
		let model = graph.mSchedModel;
		let factor = (uint32)model.mLatencyFactor;
		let microOps = (uint32)GetMicroOps(graph);
		// How many micro operations are on their way at the same time.
		let iteration = Math.Max((uint32)cyclicPath * factor, microOps);
		let inFlight = ((uint32)mCriticalPath * factor &* microOps &+ iteration &- 1) / iteration;
		mIsAcyclicLatencyLimited = inFlight > (uint32)(model.mModel.mMicroOpBufferSize * model.mMicroOpFactor);
	}
}

/// An end of what is not scheduled yet: the units that can come next, and the state of the processor, counting the cycles from the end of the region
/// that is on this side.
class SchedBoundary
{
	public readonly bool mIsTop;
	TargetSchedModel mModel;
	public List<SUnit> mAvailable = new .() ~ delete _;
	/// Units that would have to wait for something in the current cycle.
	public List<SUnit> mPending = new .() ~ delete _;
	/// Whether some pending units may be available now.
	bool mChecksPending;
	public int32 mCycle;
	/// How many micro operations are in the current cycle.
	public int32 mMicroOps;
	int32 mMinReadyCycle;
	/// Of the longest path from a scheduled unit to the end on this side.
	int32 mLatency;
	/// Of the longest path from a scheduled unit to the other end, less the cycles since then.
	int32 mDependentLatency;
	/// By unit of a resource: the cycle in which it starts to be reserved at the bottom, or in which it is free again at the top, or -1.
	List<int32> mReservedCycles = new .() ~ delete _;
	/// By resource: the first of its units in the list above.
	List<int32> mFirstUnits = new .() ~ delete _;

	// Use of resources, if anyone asks

	/// Shared with the other end. Null if resources are not counted.
	SchedRemainder mRemainder;
	/// Micro operations so far.
	int32 mRetired;
	/// Scaled cycles by resource.
	List<int32> mExecuted = new .() ~ delete _;
	/// The resource that takes the longest, or 0 for the micro operations.
	int32 mCriticalResource;
	bool mIsResourceLimited;

	public this(bool isTop)
	{
		mIsTop = isTop;
	}

	public void Init(TargetSchedModel model, SchedRemainder remainder)
	{
		mModel = model;
		mRemainder = remainder;
		mRetired = 0;
		mCriticalResource = 0;
		mIsResourceLimited = false;
		mExecuted.Clear();
		mExecuted.Resize(model.mResourceFactors.Count);
		mDependentLatency = 0;
		mAvailable.Clear();
		mPending.Clear();
		mChecksPending = false;
		mCycle = 0;
		mMicroOps = 0;
		mMinReadyCycle = int32.MaxValue;
		mLatency = 0;
		mReservedCycles.Clear();
		mFirstUnits.Clear();
		for (let resource in model.mModel.mResources)
		{
			mFirstUnits.Add((.)mReservedCycles.Count);
			for (int i < resource?.mNumUnits ?? 0)
				mReservedCycles.Add(-1);
		}
	}

	public int32 ScheduledLatency => Math.Max(mLatency, mCycle);

	int32 GetReadyCycle(SUnit unit) => mIsTop ? unit.mTopReadyCycle : unit.mBotReadyCycle;

	/// How long the unit would block instructions behind it because its resource has no buffer.
	public int32 GetStallCycles(SUnit unit) => unit.mIsUnbuffered ? Math.Max(GetReadyCycle(unit) - mCycle, 0) : 0;

	// Resources

	public bool HasModel => mModel.HasClasses;
	public int32 LatencyFactor => mModel.mLatencyFactor;
	public int32 CriticalResource => mCriticalResource;
	public bool IsResourceLimited => mIsResourceLimited;
	int32 CriticalCount => (mCriticalResource == 0) ? mRetired * mModel.mMicroOpFactor : mExecuted[mCriticalResource];

	/// Whether the resource and not the latency limits how fast it goes.
	public static bool IsResourceLimit(int32 factor, int32 count, int32 latency, bool isAfterUnit)
	{
		let excess = count - latency * factor;
		return isAfterUnit ? excess >= factor : excess > factor;
	}

	/// Of the longest path that is left, with what is on its way.
	public int32 GetRemainingLatency()
	{
		var result = mDependentLatency;
		for (let unit in mAvailable)
			result = Math.Max(result, mIsTop ? unit.Height : unit.Depth);
		for (let unit in mPending)
			result = Math.Max(result, mIsTop ? unit.Height : unit.Depth);
		return result;
	}

	/// What the most critical resource, or 0 for the micro operations, has to do for this end and everything that is left.
	public int32 GetOtherResourceCount(out int32 critical)
	{
		critical = 0;
		if (!HasModel)
			return 0;
		var result = mRemainder.mIssueCount + mRetired * mModel.mMicroOpFactor;
		for (int32 i = 1; i < mExecuted.Count; i++)
		{
			let count = mExecuted[i] + mRemainder.mCounts[i];
			if (count > result)
			{
				result = count;
				critical = i;
			}
		}
		return result;
	}

	void UpdateLimit() => mIsResourceLimited = IsResourceLimit(mModel.mLatencyFactor, CriticalCount, ScheduledLatency, true);

	void CountMicroOps(int32 count)
	{
		mRetired += count;
		if (!HasModel)
			return;
		mRemainder.mIssueCount -= count * mModel.mMicroOpFactor;
		// The micro operations can become critical again.
		if ((mCriticalResource != 0) && (mRetired * mModel.mMicroOpFactor - mExecuted[mCriticalResource] >= mModel.mLatencyFactor))
			mCriticalResource = 0;
	}

	void CountResource(MCSchedClass.Write write)
	{
		let resource = write.mResource;
		let count = mModel.mResourceFactors[resource] * (write.mRelease - write.mAcquire);
		mExecuted[resource] += count;
		mRemainder.mCounts[resource] -= count;
		if ((mCriticalResource != resource) && (mExecuted[resource] > CriticalCount))
			mCriticalResource = resource;
	}

	/// Returns the first cycle in which a unit of the resource is free, and that unit.
	(int32 mCycle, int32 mUnit) GetFreeUnit(MCSchedClass schedClass, int32 number, int32 releaseCycle)
	{
		let resource = mModel.mModel.mResources[number];
		var result = (mCycle: int32.MaxValue, mUnit: (int32)0);
		if (resource.IsReservedGroup)
		{
			// If the instruction also names a part of the group, that part does the work.
			for (let write in schedClass.mWrites)
			{
				if (resource.mSubUnits.Contains(write.mResource))
					return (GetFreeCycle(mFirstUnits[number], releaseCycle), mFirstUnits[number]);
			}
			for (let part in resource.mSubUnits)
			{
				let candidate = GetFreeUnit(schedClass, part, releaseCycle);
				if (candidate.mCycle < result.mCycle)
					result = candidate;
			}
			return result;
		}
		for (int32 i = mFirstUnits[number]; i < mFirstUnits[number] + resource.mNumUnits; i++)
		{
			let cycle = GetFreeCycle(i, releaseCycle);
			if (cycle < result.mCycle)
				result = (cycle, i);
		}
		return result;
	}

	int32 GetFreeCycle(int32 unit, int32 releaseCycle)
	{
		let reserved = mReservedCycles[unit];
		if (reserved < 0)
			return mCycle;
		return mIsTop ? reserved : Math.Max(mCycle, reserved + releaseCycle);
	}

	bool HasHazard(SUnit unit)
	{
		if (mMicroOps > 0)
		{
			if (mMicroOps + mModel.GetNumMicroOps(unit.mInstr, unit.mSchedClass) > mModel.mModel.mIssueWidth)
				return true;
			if ((mIsTop ? unit.mSchedClass?.mBeginsGroup : unit.mSchedClass?.mEndsGroup) ?? false)
				return true;
		}
		if (!unit.mHasReservedResource)
			return false;
		for (let write in unit.mSchedClass.mWrites)
		{
			if (GetFreeUnit(unit.mSchedClass, write.mResource, write.mRelease).mCycle > mCycle)
				return true;
		}
		return false;
	}

	/// Returns whether a unit that does not wait for others is available. If not, it has to be pending.
	bool MakeAvailable(SUnit unit)
	{
		let ready = GetReadyCycle(unit);
		mMinReadyCycle = Math.Min(mMinReadyCycle, ready);
		let isInOrder = mModel.mModel.mMicroOpBufferSize == 0;
		if ((isInOrder && (ready > mCycle)) || HasHazard(unit) || (mAvailable.Count >= CodeGenTuning.sReadyListLimit))
			return false;
		mAvailable.Add(unit);
		return true;
	}

	public void Release(SUnit unit)
	{
		if (!MakeAvailable(unit))
			mPending.Add(unit);
	}

	void ReleasePending()
	{
		if (mAvailable.IsEmpty)
			mMinReadyCycle = int32.MaxValue;
		for (int i = 0; i < mPending.Count;)
		{
			let unit = mPending[i];
			mMinReadyCycle = Math.Min(mMinReadyCycle, GetReadyCycle(unit));
			if (mAvailable.Count >= CodeGenTuning.sReadyListLimit)
				break;
			if (MakeAvailable(unit))
				mPending.RemoveAtFast(i);
			else
				i++;
		}
		mChecksPending = false;
	}

	public void Remove(SUnit unit)
	{
		let place = mAvailable.IndexOf(unit);
		if (place >= 0)
			mAvailable.RemoveAtFast(place);
		else
			mPending.RemoveAtFast(mPending.IndexOf(unit));
	}

	/// Goes on until some units are available. Returns the unit if there is only one.
	public SUnit PickOnlyChoice()
	{
		if (mChecksPending)
			ReleasePending();
		for (int i = 0; i < mAvailable.Count;)
		{
			if (!HasHazard(mAvailable[i]))
			{
				i++;
				continue;
			}
			mPending.Add(mAvailable[i]);
			mAvailable.RemoveAtFast(i);
		}
		while (mAvailable.IsEmpty)
		{
			GoTo(mCycle + 1);
			ReleasePending();
		}
		return (mAvailable.Count == 1) ? mAvailable[0] : null;
	}

	void GoTo(int32 cycle)
	{
		var cycle;
		if (mModel.mModel.mMicroOpBufferSize == 0)
			cycle = Math.Max(cycle, mMinReadyCycle);
		mMicroOps = Math.Max(mMicroOps - mModel.mModel.mIssueWidth * (cycle - mCycle), 0);
		mDependentLatency = Math.Max(mDependentLatency - (cycle - mCycle), 0);
		mCycle = cycle;
		mChecksPending = true;
		if (mRemainder != null)
			UpdateLimit();
	}

	/// Goes on after the unit has been scheduled.
	public void Bump(SUnit unit)
	{
		let schedClass = unit.mSchedClass;
		var cycle = mCycle;
		if ((mModel.mModel.mMicroOpBufferSize == 1) || ((mModel.mModel.mMicroOpBufferSize > 1) && unit.mIsUnbuffered))
			cycle = Math.Max(cycle, GetReadyCycle(unit));
		let microOps = mModel.GetNumMicroOps(unit.mInstr, schedClass);
		if (mRemainder != null)
			CountMicroOps(microOps);
		if (schedClass != null)
		{
			for (let write in schedClass.mWrites)
			{
				if (mRemainder != null)
					CountResource(write);
				cycle = Math.Max(cycle, GetFreeUnit(schedClass, write.mResource, write.mRelease).mCycle);
			}
			if (unit.mHasReservedResource)
			{
				for (let write in schedClass.mWrites)
				{
					if (mModel.mModel.mResources[write.mResource].mBufferSize == 0)
					{
						let free = GetFreeUnit(schedClass, write.mResource, write.mRelease);
						mReservedCycles[free.mUnit] = mIsTop ? Math.Max(free.mCycle, cycle + write.mRelease) : cycle;
					}
				}
			}
		}
		mLatency = Math.Max(mLatency, mIsTop ? unit.Depth : unit.Height);
		if (mRemainder != null)
			mDependentLatency = Math.Max(mDependentLatency, mIsTop ? unit.Height : unit.Depth);
		if (cycle > mCycle)
			GoTo(cycle);
		else if (mRemainder != null)
			UpdateLimit();
		mMicroOps += microOps;
		if ((mIsTop ? schedClass?.mEndsGroup : schedClass?.mBeginsGroup) ?? false)
			GoTo(++cycle);
		while (mMicroOps >= mModel.mModel.mIssueWidth)
			GoTo(++cycle);
	}
}
