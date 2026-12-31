// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LiveRegMatrix.cpp and llvm/include/llvm/CodeGen/LiveRegMatrix.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// The virtual registers that live in each register unit, to find out whether a register is free where another one lives.
class LiveRegMatrix
{
	/// From the least to the greatest obstacle.
	public enum Interference
	{
		case None, VirtualRegister, RegisterUnit, RegisterMask;
	}

	TargetRegisterInfo mRegisterInfo;
	LiveIntervals mIntervals;
	VirtRegMap mMap;
	LiveIntervalUnion[] mUnions ~ DeleteContainerAndItems!(_);
	LiveIntervalUnion.Query[] mQueries ~ DeleteContainerAndItems!(_);
	/// Changes when live ranges may have.
	int32 mUserTag;
	/// The register for which the usable registers are known, and the tag at that time.
	Register mMaskRegister;
	int32 mMaskTag;
	/// Whether calls destroy registers where it lives, and which ones they do not destroy.
	bool mCrossesMasks;
	BitVector mUsable = new .() ~ delete _;
	CoalescerPair mPair ~ delete _;

	public this(MachineFunction func, LiveIntervals intervals, VirtRegMap map)
	{
		mRegisterInfo = func.mRegisterInfo;
		mIntervals = intervals;
		mMap = map;
		mUnions = new .[mRegisterInfo.NumRegUnits];
		mQueries = new .[mRegisterInfo.NumRegUnits];
		for (int i < mUnions.Count)
		{
			mUnions[i] = new .();
			mQueries[i] = new .();
		}
		mPair = new .(mRegisterInfo);
		InvalidateRanges();
	}

	/// This must be called after live ranges of virtual registers have changed.
	public void InvalidateRanges() => mUserTag++;

	/// A virtual register that is assigned to a physical one, or none.
	public Register GetOneVirtual(MCRegister physical)
	{
		for (let unit in mRegisterInfo.GetUnits(physical))
		{
			let interval = mUnions[unit.mUnit].First;
			if (interval != null)
				return interval.mRegister;
		}
		return .None;
	}

	public LiveIntervalUnion GetUnion(MCRegUnit unit) => mUnions[unit];

	public void Assign(LiveInterval interval, MCRegister physical)
	{
		mMap.Assign(interval.mRegister, physical);
		for (let unit in mRegisterInfo.GetUnits(physical))
			mUnions[unit.mUnit].Unify(interval, interval);
	}

	public void Unassign(LiveInterval interval)
	{
		let physical = mMap.GetPhysical(interval.mRegister);
		mMap.Unassign(interval.mRegister);
		for (let unit in mRegisterInfo.GetUnits(physical))
			mUnions[unit.mUnit].Extract(interval, interval);
	}

	/// Whether virtual registers have been assigned to a part of the register.
	public bool IsUsed(MCRegister physical)
	{
		for (let unit in mRegisterInfo.GetUnits(physical))
		{
			if (!mUnions[unit.mUnit].IsEmpty)
				return true;
		}
		return false;
	}

	/// Whether calls destroy the register where the interval lives, or any register if none is given.
	public bool CrossesMask(LiveInterval interval, MCRegister physical = 0)
	{
		if ((mMaskRegister != interval.mRegister) || (mMaskTag != mUserTag))
		{
			mMaskRegister = interval.mRegister;
			mMaskTag = mUserTag;
			mCrossesMasks = mIntervals.CheckMaskInterference(interval, mUsable);
		}
		return mCrossesMasks && ((physical == 0) || !mUsable[physical]);
	}

	/// Whether the code uses the register itself where the interval lives, other than in copies between the two.
	bool InterferesWithUnits(LiveInterval interval, MCRegister physical)
	{
		mPair.mDest = physical;
		mPair.mSource = interval.mRegister;
		for (let unit in mRegisterInfo.GetUnits(physical))
		{
			if (interval.Overlaps(mIntervals.GetUnit(unit.mUnit), mPair, mIntervals.mIndexes))
				return true;
		}
		return false;
	}

	public LiveIntervalUnion.Query GetQuery(LiveRange range, MCRegUnit unit) => mQueries[unit]..Set(mUserTag, range, mUnions[unit]);

	public Interference Check(LiveInterval interval, MCRegister physical)
	{
		if (interval.IsEmpty)
			return .None;
		if (CrossesMask(interval, physical))
			return .RegisterMask;
		if (InterferesWithUnits(interval, physical))
			return .RegisterUnit;
		return IsFree(interval, physical) ? .None : .VirtualRegister;
	}

	/// Whether no virtual register is in the way. This does not look at uses of the register itself.
	public bool IsFree(LiveInterval interval, MCRegister physical)
	{
		for (let unit in mRegisterInfo.GetUnits(physical))
		{
			if (GetQuery(interval, unit.mUnit).Interferes)
				return false;
		}
		return true;
	}

	/// Whether virtual registers use the register between two indices.
	public bool Check(SlotIndex start, SlotIndex end, MCRegister physical)
	{
		for (let unit in mRegisterInfo.GetUnits(physical))
		{
			let place = mUnions[unit.mUnit].mSegments.Find(start);
			if (place.IsValid && (place.Start < end))
				return true;
		}
		return false;
	}
}
