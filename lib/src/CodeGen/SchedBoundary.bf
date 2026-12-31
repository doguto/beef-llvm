// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of ReadyQueue and SchedBoundary in llvm/lib/CodeGen/MachineScheduler.cpp, for the bottom of a region
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// The lower end of what is not scheduled yet: the units that can come next, and the state of the processor, counting the cycles from the end of
/// the region.
class SchedBoundary
{
	/// More available units take too long to compare.
	const int cReadyListLimit = 256;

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
	/// Of the longest path from a scheduled unit to the exit.
	int32 mLatency;
	/// By unit of a resource: the cycle in which it starts to be reserved, or -1.
	List<int32> mReservedCycles = new .() ~ delete _;
	/// By resource: the first of its units in the list above.
	List<int32> mFirstUnits = new .() ~ delete _;

	public void Init(TargetSchedModel model)
	{
		mModel = model;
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

	/// How long the unit would block instructions behind it because its resource has no buffer.
	public int32 GetStallCycles(SUnit unit) => unit.mIsUnbuffered ? Math.Max(unit.mBotReadyCycle - mCycle, 0) : 0;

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
		return (reserved < 0) ? mCycle : Math.Max(mCycle, reserved + releaseCycle);
	}

	bool HasHazard(SUnit unit)
	{
		if (mMicroOps > 0)
		{
			if (mMicroOps + mModel.GetNumMicroOps(unit.mInstr, unit.mSchedClass) > mModel.mModel.mIssueWidth)
				return true;
			if (unit.mSchedClass?.mEndsGroup ?? false)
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

	/// Returns whether a unit whose successors are all scheduled is available. If not, it has to be pending.
	bool MakeAvailable(SUnit unit)
	{
		mMinReadyCycle = Math.Min(mMinReadyCycle, unit.mBotReadyCycle);
		let isInOrder = mModel.mModel.mMicroOpBufferSize == 0;
		if ((isInOrder && (unit.mBotReadyCycle > mCycle)) || HasHazard(unit) || (mAvailable.Count >= cReadyListLimit))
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
			mMinReadyCycle = Math.Min(mMinReadyCycle, unit.mBotReadyCycle);
			if (mAvailable.Count >= cReadyListLimit)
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
		mCycle = cycle;
		mChecksPending = true;
	}

	/// Goes on after the unit has been scheduled.
	public void Bump(SUnit unit)
	{
		let schedClass = unit.mSchedClass;
		var cycle = mCycle;
		if ((mModel.mModel.mMicroOpBufferSize == 1) || ((mModel.mModel.mMicroOpBufferSize > 1) && unit.mIsUnbuffered))
			cycle = Math.Max(cycle, unit.mBotReadyCycle);
		if (schedClass != null)
		{
			for (let write in schedClass.mWrites)
				cycle = Math.Max(cycle, GetFreeUnit(schedClass, write.mResource, write.mRelease).mCycle);
			if (unit.mHasReservedResource)
			{
				for (let write in schedClass.mWrites)
				{
					if (mModel.mModel.mResources[write.mResource].mBufferSize == 0)
						mReservedCycles[GetFreeUnit(schedClass, write.mResource, write.mRelease).mUnit] = cycle;
				}
			}
		}
		mLatency = Math.Max(mLatency, unit.Height);
		if (cycle > mCycle)
			GoTo(cycle);
		mMicroOps += mModel.GetNumMicroOps(unit.mInstr, schedClass);
		if (schedClass?.mBeginsGroup ?? false)
			GoTo(++cycle);
		while (mMicroOps >= mModel.mModel.mIssueWidth)
			GoTo(++cycle);
	}
}
