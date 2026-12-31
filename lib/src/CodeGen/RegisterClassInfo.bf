// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/RegisterClassInfo.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// The registers of each class that can be allocated in a function, in the order in which to try them.
class RegisterClassInfo
{
	struct ClassInfo
	{
		public MCRegister[] mOrder;
		public int32 mCount;
		public int32 mMinCost;
		public int32 mLastCostChange;
		/// Whether there is a larger class to which registers can be moved.
		public bool mIsProperSubClass;
	}

	MachineFunction mFunc;
	TargetRegisterInfo mRegisterInfo;
	ClassInfo[] mClasses ~ { for (let info in _) delete info.mOrder; delete _; };
	/// For each unit a callee-saved register with it, or 0.
	MCRegister[] mCalleeSavedAliases ~ delete _;
	int32[] mPressureLimits ~ delete _;

	/// Whether to prefer registers that the allocator avoids.
	readonly bool mIsReversed;

	public this(MachineFunction func, bool isReversed = false)
	{
		mIsReversed = isReversed;
		mFunc = func;
		mRegisterInfo = func.mRegisterInfo;
		mClasses = new .[mRegisterInfo.NumRegClasses];
		mCalleeSavedAliases = new .[mRegisterInfo.NumRegUnits];
		for (let register in func.mRegInfo.CalleeSavedRegs)
		{
			for (let unit in mRegisterInfo.GetUnits(register))
				mCalleeSavedAliases[unit.mUnit] = register;
		}
		mPressureLimits = new .[mRegisterInfo.NumPressureSets];
	}

	ref ClassInfo Get(TargetRegisterClass regClass)
	{
		var info = ref mClasses[regClass.mID];
		if (info.mOrder == null)
			Compute(regClass, ref info);
		return ref info;
	}

	void Compute(TargetRegisterClass regClass, ref ClassInfo info)
	{
		info.mOrder = new .[regClass.Count];
		int32 count = 0, lastCost = 255;
		info.mMinCost = 255;
		// Registers that must be saved come last.
		let saved = scope List<MCRegister>();
		let rawOrder = regClass.GetRawAllocationOrder(mIsReversed);
		for (int i < rawOrder.Length)
		{
			let register = rawOrder[mIsReversed ? rawOrder.Length - 1 - i : i];
			if (mFunc.mRegInfo.IsReserved(register))
				continue;
			info.mMinCost = Math.Min(info.mMinCost, (int32)mRegisterInfo.GetCostPerUse(register));
			if (GetLastCalleeSavedAlias(register) != 0)
				saved.Add(register);
			else
				Append(ref info, register, ref count, ref lastCost);
		}
		for (let register in saved)
			Append(ref info, register, ref count, ref lastCost);
		info.mCount = ((CodeGenTuning.sMaxRegistersPerClass > 0) && (count > CodeGenTuning.sMaxRegistersPerClass)) ? (.)CodeGenTuning.sMaxRegistersPerClass : count;
		let larger = mRegisterInfo.GetLargestLegalSuperClass(regClass, mFunc);
		info.mIsProperSubClass = (larger != null) && (larger != regClass) && (GetNumAllocatable(larger) > info.mCount);
	}

	void Append(ref ClassInfo info, MCRegister register, ref int32 count, ref int32 lastCost)
	{
		let cost = (int32)mRegisterInfo.GetCostPerUse(register);
		if (cost != lastCost)
			info.mLastCostChange = count;
		info.mOrder[count++] = register;
		lastCost = cost;
	}

	public int GetNumAllocatable(TargetRegisterClass regClass) => Get(regClass).mCount;
	public Span<MCRegister> GetOrder(TargetRegisterClass regClass)
	{
		let info = ref Get(regClass);
		return .(info.mOrder, 0, info.mCount);
	}
	/// Whether a larger legal class has more registers to allocate.
	public bool IsProperSubClass(TargetRegisterClass regClass) => Get(regClass).mIsProperSubClass;
	/// A callee-saved register that overlaps, or 0.
	public MCRegister GetLastCalleeSavedAlias(MCRegister register)
	{
		for (let unit in mRegisterInfo.GetUnits(register))
		{
			if (mCalleeSavedAliases[unit.mUnit] != 0)
				return mCalleeSavedAliases[unit.mUnit];
		}
		return 0;
	}
	public int GetMinCost(TargetRegisterClass regClass) => Get(regClass).mMinCost;
	/// The place in the order after which all registers cost the same.
	public int GetLastCostChange(TargetRegisterClass regClass) => Get(regClass).mLastCostChange;

	/// How much pressure a set can take without the reserved registers.
	public int GetPressureSetLimit(int number)
	{
		if (mPressureLimits[number] == 0)
			mPressureLimits[number] = (.)ComputePressureSetLimit(number);
		return mPressureLimits[number];
	}

	int ComputePressureSetLimit(int number)
	{
		// The class with the most units in the set.
		TargetRegisterClass largest = null;
		for (int i < mRegisterInfo.NumRegClasses)
		{
			let regClass = (TargetRegisterClass)mRegisterInfo.GetRegClass(i);
			if ((regClass.mPressureSets.IndexOf((.)number) >= 0) && ((largest == null) || (regClass.mPressureLimit > largest.mPressureLimit)))
				largest = regClass;
		}
		Runtime.Assert(largest != null, "failed to find register class");
		let allocatable = GetNumAllocatable(largest);
		let limit = mRegisterInfo.GetPressureSetLimit(number);
		// All registers of the class can be reserved.
		return (allocatable == 0) ? limit : limit - largest.mPressureWeight * (largest.Count - allocatable);
	}
}
