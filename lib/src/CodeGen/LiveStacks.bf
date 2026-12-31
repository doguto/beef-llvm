// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LiveStacks.cpp and llvm/include/llvm/CodeGen/LiveStacks.h
using System;
using System.Collections;

namespace BeefLLVM.CodeGen;

/// Where spill slots are in use.
class LiveStacks
{
	TargetRegisterInfo mRegisterInfo;
	Dictionary<int, LiveInterval> mIntervals = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<int, TargetRegisterClass> mClasses = new .() ~ delete _;
	public BumpAllocator mAlloc = new .(.Ignore) ~ delete _;

	public this(MachineFunction func)
	{
		mRegisterInfo = func.mRegisterInfo;
	}

	/// The interval of a slot. It has no register.
	public LiveInterval this[int slot] => mIntervals[slot];
	public bool Has(int slot) => mIntervals.ContainsKey(slot);
	/// The class of all registers in the slot.
	public TargetRegisterClass GetClass(int slot) => mClasses[slot];
	public Dictionary<int, LiveInterval> Intervals => mIntervals;

	/// Says that registers of a class are in the slot.
	public LiveInterval GetOrCreate(int slot, TargetRegisterClass regClass)
	{
		if (mIntervals.TryGetValue(slot, let known))
		{
			mClasses[slot] = mRegisterInfo.GetCommonSubClass(mClasses[slot], regClass);
			return known;
		}
		let interval = new LiveInterval(.None);
		mIntervals[slot] = interval;
		mClasses[slot] = regClass;
		return interval;
	}
}
