// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/RegisterPressure.cpp and of PSetIterator in llvm/include/llvm/CodeGen/MachineRegisterInfo.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// A set of virtual registers, and of units of physical ones, which are given as the register with the number of the unit.
/// Parts of virtual registers are not told apart, as no supported target asks for that.
class RegUnitSet
{
	int mNumUnits;
	/// By register: the place in mEntries, if that has the register there.
	int32[] mPlaces ~ delete _;
	List<(Register mRegister, bool mIsIn)> mEntries = new .() ~ delete _;

	public void Init(MachineRegisterInfo regInfo)
	{
		mEntries.Clear();
		mNumUnits = regInfo.mRegisterInfo.NumRegUnits;
		let count = mNumUnits + regInfo.NumVirtual;
		if (mPlaces?.Count >= count)
			return;
		delete mPlaces;
		mPlaces = new int32[count + count / 4];
	}

	public void Clear() => mEntries.Clear();
	public bool IsEmpty => mEntries.IsEmpty;

	int Index(Register register) => register.IsVirtual ? mNumUnits + register.VirtualIndex : register.mID;

	int Find(Register register)
	{
		let place = mPlaces[Index(register)];
		return ((place < mEntries.Count) && (mEntries[place].mRegister == register)) ? place : -1;
	}

	public bool Contains(Register register)
	{
		let place = Find(register);
		return (place >= 0) && mEntries[place].mIsIn;
	}

	/// Returns whether the register was in the set before.
	public bool Add(Register register)
	{
		let place = Find(register);
		if (place < 0)
		{
			mPlaces[Index(register)] = (.)mEntries.Count;
			mEntries.Add((register, true));
			return false;
		}
		let old = mEntries[place].mIsIn;
		mEntries[place].mIsIn = true;
		return old;
	}

	/// Returns whether the register was in the set before. It keeps its place in the order.
	public bool Remove(Register register)
	{
		let place = Find(register);
		if (place < 0)
			return false;
		let old = mEntries[place].mIsIn;
		mEntries[place].mIsIn = false;
		return old;
	}

	public Enumerator GetEnumerator() => .(mEntries);

	/// In the order in which the registers came first.
	public struct Enumerator : IEnumerator<Register>
	{
		List<(Register mRegister, bool mIsIn)> mEntries;
		int mNext;

		public this(List<(Register mRegister, bool mIsIn)> entries)
		{
			mEntries = entries;
			mNext = 0;
		}

		public Result<Register> GetNext() mut
		{
			while (mNext < mEntries.Count)
			{
				let (register, isIn) = mEntries[mNext++];
				if (isIn)
					return register;
			}
			return .Err;
		}
	}
}

extension MachineRegisterInfo
{
	/// What a virtual register or a unit adds to the pressure of which sets.
	public Span<uint16> GetPressureSets(Register register, out int32 weight)
	{
		if (register.IsVirtual)
		{
			let regClass = GetClass(register);
			weight = regClass.mPressureWeight;
			return regClass.mPressureSets;
		}
		// Units of all supported targets have this weight.
		weight = 1;
		return mRegisterInfo.GetUnitPressureSets((.)register.mID);
	}
}

/// How many registers of each pressure set some code needs at once.
class RegisterPressure
{
	public List<int32> mMax = new .() ~ delete _;
	public RegUnitSet mLiveIns = new .() ~ delete _;
	public RegUnitSet mLiveOuts = new .() ~ delete _;
	// The ends of the code. Those with live intervals use the indices.
	public MachineInstr mTop, mBottom;
	public SlotIndex mTopIndex, mBottomIndex;
	public bool mIsTopClosed, mIsBottomClosed;

	public void Reset(MachineRegisterInfo regInfo)
	{
		mIsTopClosed = false;
		mIsBottomClosed = false;
		mMax.Clear();
		mMax.Resize(regInfo.mRegisterInfo.NumPressureSets);
		mLiveIns.Init(regInfo);
		mLiveOuts.Init(regInfo);
	}
}

/// By how much the pressure of a set changes.
struct PressureChange
{
	/// The number of the set plus 1, or 0 for no change.
	uint16 mSetPlus1;
	public int16 mIncrease;

	public this()
	{
		mSetPlus1 = 0;
		mIncrease = 0;
	}

	public this(int set, int increase = 0)
	{
		mSetPlus1 = (.)(set + 1);
		mIncrease = (int16)increase;
	}

	public bool IsValid => mSetPlus1 != 0;
	public int Set => mSetPlus1 - 1;
	/// Larger than all sets if there is no change.
	public uint16 SetOrMax => mSetPlus1 &- 1;
	public static bool operator==(Self a, Self b) => (a.mSetPlus1 == b.mSetPlus1) && (a.mIncrease == b.mIncrease);
}

/// What an instruction does to the pressure if a scheduler goes up over it, sorted by set. Dead definitions are left out.
struct PressureDiff
{
	const int cMaxSets = 16;
	PressureChange[cMaxSets] mChanges;

	public int Count
	{
		get
		{
			int count = 0;
			while ((count < cMaxSets) && mChanges[count].IsValid)
				count++;
			return count;
		}
	}
	public PressureChange this[int index] => mChanges[index];

	public this()
	{
		mChanges = default;
	}

	public this(RegisterOperands operands, MachineRegisterInfo regInfo) : this()
	{
		for (let def in operands.mDefs)
			Add(def, true, regInfo);
		for (let use in operands.mUses)
			Add(use, false, regInfo);
	}

	/// Takes a definition or a use into account.
	public void Add(Register register, bool isDef, MachineRegisterInfo regInfo) mut
	{
		for (let set in regInfo.GetPressureSets(register, let weight))
		{
			int place = 0;
			while ((place < cMaxSets) && mChanges[place].IsValid && (mChanges[place].Set < set))
				place++;
			// The sets with the highest numbers get lost.
			if (place == cMaxSets)
				break;
			if (!mChanges[place].IsValid || (mChanges[place].Set != set))
			{
				var moved = PressureChange(set);
				for (int i = place; (i < cMaxSets) && moved.IsValid; i++)
					Swap!(mChanges[i], moved);
			}
			mChanges[place].mIncrease += (int16)(isDef ? -weight : weight);
			if (mChanges[place].mIncrease != 0)
				continue;
			for (; (place + 1 < cMaxSets) && mChanges[place + 1].IsValid; place++)
				mChanges[place] = mChanges[place + 1];
			mChanges[place] = .();
		}
	}
}

/// How scheduling an instruction next would change the pressure.
struct RegPressureDelta
{
	/// Of the first set that comes over its limit, or that gets closer to it from above.
	public PressureChange mExcess = .();
	/// Of the first set over the limit of the region that rises even more.
	public PressureChange mCriticalMax = .();
	/// Of the first set that rises over the highest pressure so far.
	public PressureChange mCurrentMax = .();

	public static bool operator==(Self a, Self b) => (a.mExcess == b.mExcess) && (a.mCriticalMax == b.mCriticalMax) && (a.mCurrentMax == b.mCurrentMax);
}

/// The virtual registers, and the units of allocatable ones, of an instruction or bundle.
class RegisterOperands
{
	public List<Register> mUses = new .() ~ delete _;
	public List<Register> mDefs = new .() ~ delete _;
	public List<Register> mDeadDefs = new .() ~ delete _;

	public void Clear()
	{
		mUses.Clear();
		mDefs.Clear();
		mDeadDefs.Clear();
	}

	public void Collect(MachineInstr inst, MachineRegisterInfo regInfo, bool ignoresDead = false)
	{
		for (var part = inst; part != null; part = part.IsBundledWithSucc ? part.mNext : null)
		{
			for (let operand in ref part.mOperands)
			{
				if (!operand.IsReg || !operand.Reg.IsValid)
					continue;
				if (operand.ReadsReg)
					Add(operand.Reg, regInfo, mUses);
				if (!operand.IsDef)
					continue;
				if (!operand.IsDead)
					Add(operand.Reg, regInfo, mDefs);
				else if (!ignoresDead)
					Add(operand.Reg, regInfo, mDeadDefs);
			}
		}
		for (let register in mDefs)
			mDeadDefs.Remove(register);
	}

	static void Add(Register register, MachineRegisterInfo regInfo, List<Register> list)
	{
		if (register.IsVirtual)
			AddOnce(register, list);
		else if (regInfo.IsAllocatable(register.Physical))
		{
			for (let part in regInfo.mRegisterInfo.GetUnits(register.Physical))
				AddOnce(.(part.mUnit), list);
		}
	}

	static void AddOnce(Register register, List<Register> list)
	{
		if (!list.Contains(register))
			list.Add(register);
	}

	/// Definitions can be dead without a flag.
	public void DetectDeadDefs(MachineInstr inst, LiveIntervals intervals)
	{
		let index = intervals.mIndexes[inst];
		for (int i = 0; i < mDefs.Count;)
		{
			let range = GetRange(intervals, mDefs[i]);
			if ((range != null) && range.Query(index).IsDeadDef)
			{
				mDeadDefs.Add(mDefs[i]);
				mDefs.RemoveAt(i);
			}
			else
				i++;
		}
	}

	/// Null for units that nobody has asked about.
	public static LiveRange GetRange(LiveIntervals intervals, Register register) =>
		register.IsVirtual ? intervals[register] : intervals.GetCachedUnit((.)register.mID);
}

/// Goes over instructions of a block, usually from the last to the first, and keeps track of the pressure.
class RegPressureTracker
{
	MachineRegisterInfo mRegInfo;
	RegisterClassInfo mClassInfo;
	/// Null if only flags say what is live.
	LiveIntervals mIntervals;
	MachineBasicBlock mBlock;
	bool mTracksUntiedDefs;

	/// The instruction behind the current place, or null at the end of the block.
	public MachineInstr mPos;
	public RegisterPressure mPressure ~ delete _;
	/// At the current place.
	public List<int32> mCurrent = new .() ~ delete _;
	RegUnitSet mLive = new .() ~ delete _;
	/// Virtual registers with a definition that does not read the register.
	RegUnitSet mUntiedDefs = new .() ~ delete _;
	/// What is live over all of a region with the subject of the region. Empty if there is nothing like that.
	public List<int32> mLiveThrough = new .() ~ delete _;

	public this()
	{
		mPressure = new .();
	}

	public void Init(MachineFunction func, RegisterClassInfo classInfo, LiveIntervals intervals, MachineBasicBlock block, MachineInstr position, bool tracksUntiedDefs)
	{
		mRegInfo = func.mRegInfo;
		mClassInfo = classInfo;
		mIntervals = intervals;
		mBlock = block;
		mTracksUntiedDefs = tracksUntiedDefs;
		mPos = position;
		mPressure.Reset(mRegInfo);
		mCurrent.Clear();
		mCurrent.Resize(mPressure.mMax.Count);
		mLive.Init(mRegInfo);
		mUntiedDefs.Init(mRegInfo);
		mLiveThrough.Clear();
	}

	public bool HasUntiedDef(Register register) => mUntiedDefs.Contains(register);

	// Pressure

	static void Change(List<int32> pressure, MachineRegisterInfo regInfo, Register register, bool isIncrease)
	{
		for (let set in regInfo.GetPressureSets(register, let weight))
			pressure[set] += isIncrease ? weight : -weight;
	}

	void Increase(Register register)
	{
		for (let set in mRegInfo.GetPressureSets(register, let weight))
		{
			mCurrent[set] += weight;
			mPressure.mMax[set] = Math.Max(mPressure.mMax[set], mCurrent[set]);
		}
	}

	void Decrease(Register register) => Change(mCurrent, mRegInfo, register, false);

	/// Dead definitions need a register all at the same time, but only for a moment.
	void BumpDeadDefs(List<Register> dead)
	{
		for (let register in dead)
		{
			if (!mLive.Contains(register))
				Increase(register);
		}
		for (let register in dead)
		{
			if (!mLive.Contains(register))
				Decrease(register);
		}
	}

	/// A register turns out to be live at an end of the region, so that it adds to all of the maximum.
	void Discover(Register register, RegUnitSet set)
	{
		if (!set.Add(register))
			Change(mPressure.mMax, mRegInfo, register, true);
	}

	public void AddLive(RegUnitSet registers)
	{
		for (let register in registers)
		{
			if (!mLive.Add(register))
				Increase(register);
		}
	}

	/// Gets the pressure of values that are live over the whole region and not redefined in it.
	public void InitLiveThrough(RegPressureTracker region)
	{
		mLiveThrough.Clear();
		mLiveThrough.Resize(mCurrent.Count);
		for (let register in mPressure.mLiveOuts)
		{
			if (register.IsVirtual && !region.HasUntiedDef(register))
				Change(mLiveThrough, mRegInfo, register, true);
		}
	}

	/// Takes over what another tracker of the same region has found out.
	public void InitLiveThrough(List<int32> pressure)
	{
		mLiveThrough.Clear();
		mLiveThrough.AddRange(pressure);
	}

	// Ends of the region

	SlotIndex CurrentSlot
	{
		get
		{
			let inst = MachineBasicBlock.SkipDebugForward(mPos);
			return (inst == null) ? mIntervals.mIndexes.GetEnd(mBlock) : mIntervals.mIndexes[inst].GetRegSlot();
		}
	}

	public void CloseTop()
	{
		mPressure.mIsTopClosed = true;
		mPressure.mTop = mPos;
		if (mIntervals != null)
			mPressure.mTopIndex = CurrentSlot;
		for (let register in mLive)
			mPressure.mLiveIns.Add(register);
	}

	public void CloseBottom()
	{
		mPressure.mIsBottomClosed = true;
		mPressure.mBottom = mPos;
		if (mIntervals != null)
			mPressure.mBottomIndex = CurrentSlot;
		for (let register in mLive)
			mPressure.mLiveOuts.Add(register);
	}

	/// Must come behind the last instruction. The end where tracking started is closed already.
	public void CloseRegion()
	{
		if (!mPressure.mIsTopClosed && !mPressure.mIsBottomClosed)
			return;
		if (!mPressure.mIsBottomClosed)
			CloseBottom();
		else if (!mPressure.mIsTopClosed)
			CloseTop();
	}

	// Steps

	/// Goes over an instruction to one further up. Registers whose last use this is go to liveUses.
	public void Recede(List<Register> liveUses = null)
	{
		RecedeSkipDebugValues();
		if (mPos.IsDebugOrPseudoInstr)
			// Nothing else is at the start of the block.
			return;
		let operands = scope RegisterOperands();
		operands.Collect(mPos, mRegInfo);
		if (mIntervals != null)
			operands.DetectDeadDefs(mPos, mIntervals);
		Recede(operands, liveUses);
	}

	public void RecedeSkipDebugValues()
	{
		if (!mPressure.mIsBottomClosed)
			CloseBottom();
		let previous = mPos;
		mPos = MachineBasicBlock.SkipDebugBackward(mBlock.GetPrevious(mPos));
		if (!mPressure.mIsTopClosed)
			return;
		// The region grows.
		if (mIntervals == null)
		{
			if (mPressure.mTop != previous)
				return;
		}
		else if (!mPos.IsDebugOrPseudoInstr && (mPressure.mTopIndex <= mIntervals.mIndexes[mPos].GetRegSlot()))
			return;
		mPressure.mIsTopClosed = false;
		mPressure.mLiveIns.Clear();
	}

	/// For the current instruction, after RecedeSkipDebugValues.
	public void Recede(RegisterOperands operands, List<Register> liveUses = null)
	{
		BumpDeadDefs(operands.mDeadDefs);
		for (let def in operands.mDefs)
		{
			if (!mLive.Remove(def))
			{
				Discover(def, mPressure.mLiveOuts);
				Change(mCurrent, mRegInfo, def, true);
			}
			Decrease(def);
		}
		let slot = (mIntervals != null) ? mIntervals.mIndexes[mPos].GetRegSlot() : SlotIndex();
		for (let use in operands.mUses)
		{
			if (mLive.Add(use))
				continue;
			if ((liveUses != null) && !liveUses.Contains(use))
				liveUses.Add(use);
			if ((mIntervals != null) && IsLiveThrough(use, slot))
				Discover(use, mPressure.mLiveOuts);
			Increase(use);
		}
		if (!mTracksUntiedDefs)
			return;
		for (let def in operands.mDefs)
		{
			if (def.IsVirtual && !mLive.Contains(def))
				mUntiedDefs.Add(def);
		}
	}

	/// Goes over the current instruction to the one behind it.
	public void Advance(RegisterOperands operands)
	{
		if (!mPressure.mIsTopClosed)
			CloseTop();
		let slot = CurrentSlot;
		// The region grows.
		if (mPressure.mIsBottomClosed && (mPressure.mBottomIndex <= slot))
		{
			mPressure.mIsBottomClosed = false;
			mPressure.mLiveOuts.Clear();
		}
		for (let use in operands.mUses)
		{
			let wasLive = mLive.Add(use);
			if (!wasLive)
			{
				Discover(use, mPressure.mLiveIns);
				Increase(use);
			}
			if (!IsLastUse(use, slot))
				continue;
			mLive.Remove(use);
			// Upstream looks at the time before the register was found to be live here.
			if (wasLive)
				Decrease(use);
		}
		for (let def in operands.mDefs)
		{
			if (!mLive.Add(def))
				Increase(def);
		}
		BumpDeadDefs(operands.mDeadDefs);
		mPos = MachineBasicBlock.SkipDebugForward(mPos.NextBundle);
	}

	bool IsLastUse(Register register, SlotIndex index)
	{
		let segment = RegisterOperands.GetRange(mIntervals, register)?.GetSegment(index.BaseIndex);
		return (segment != null) && (segment.mEnd == index.GetRegSlot());
	}

	/// Whether an instruction between the two places reads the register or a part of it.
	bool IsUsedBetween(Register register, SlotIndex start, SlotIndex end)
	{
		for (let operand in mRegInfo.UsesNoDebug(register))
		{
			if (operand.IsUndef)
				continue;
			let slot = mIntervals.mIndexes[operand.mParent].GetRegSlot();
			if ((slot >= start) && (slot < end))
				return true;
		}
		return false;
	}

	bool IsLiveThrough(Register register, SlotIndex index)
	{
		let segment = RegisterOperands.GetRange(mIntervals, register)?.GetSegment(index);
		return (segment != null) && (segment.mStart < index.GetRegSlot(true)) && (segment.mEnd != index.DeadSlot);
	}

	// What if

	/// The delta if an instruction is scheduled at the current place, below all others.
	public void GetDownwardDelta(MachineInstr inst, ref RegPressureDelta delta, Span<PressureChange> critical, Span<int32> limits)
	{
		let old = scope List<int32>(mCurrent.GetEnumerator()), oldMax = scope List<int32>(mPressure.mMax.GetEnumerator());
		let slot = mIntervals.mIndexes[inst].GetRegSlot();
		let operands = scope RegisterOperands();
		operands.Collect(inst, mRegInfo);
		for (let use in operands.mUses)
		{
			if (IsLastUse(use, slot) && mLive.Contains(use) && !IsUsedBetween(use, CurrentSlot, slot))
				Decrease(use);
		}
		for (let def in operands.mDefs)
		{
			if (!mLive.Contains(def))
				Increase(def);
		}
		BumpDeadDefs(operands.mDeadDefs);

		for (int set < old.Count)
		{
			let added = mCurrent[set];
			if (added == old[set])
				continue;
			var limit = mClassInfo.GetPressureSetLimit(set);
			if (!mLiveThrough.IsEmpty)
				limit += mLiveThrough[set];
			let excess = GetExcess(old[set], added, (.)limit);
			if (excess == 0)
				continue;
			delta.mExcess = .(set, excess);
			break;
		}
		int nextCritical = 0;
		for (int set < oldMax.Count)
		{
			if (mPressure.mMax[set] != oldMax[set])
				CompareMax(set, oldMax[set], mPressure.mMax[set], ref delta, critical, limits, ref nextCritical);
		}
		for (int set < old.Count)
		{
			mCurrent[set] = old[set];
			mPressure.mMax[set] = oldMax[set];
		}
	}

	/// How much a change is beyond the limit of a set.
	static int32 GetExcess(int32 old, int32 added, int32 limit) =>
		(added > limit) ? ((old > limit) ? added - old : added - limit) : (old > limit) ? limit - old : 0;

	/// Sees whether a new maximum is the first one of its kind.
	static void CompareMax(int set, int32 oldMax, int32 max, ref RegPressureDelta delta, Span<PressureChange> critical, Span<int32> limits, ref int nextCritical)
	{
		if (!delta.mCriticalMax.IsValid)
		{
			while ((nextCritical < critical.Length) && (critical[nextCritical].Set < set))
				nextCritical++;
			if ((nextCritical < critical.Length) && (critical[nextCritical].Set == set))
			{
				let increase = max - critical[nextCritical].mIncrease;
				if ((increase > 0) && (increase <= int16.MaxValue))
					delta.mCriticalMax = .(set, increase);
			}
		}
		if (!delta.mCurrentMax.IsValid && (max > limits[set]))
			delta.mCurrentMax = .(set, max - oldMax);
	}

	/// The delta if an instruction is scheduled above the current place. The diff belongs to it.
	public void GetUpwardDelta(PressureDiff diff, ref RegPressureDelta delta, Span<PressureChange> critical, Span<int32> limits)
	{
		int nextCritical = 0;
		for (int i < diff.Count)
		{
			let set = diff[i].Set;
			var limit = mClassInfo.GetPressureSetLimit(set);
			if (!mLiveThrough.IsEmpty)
				limit += mLiveThrough[set];
			let old = mCurrent[set], oldMax = mPressure.mMax[set];
			let added = old + diff[i].mIncrease;
			if (!delta.mExcess.IsValid)
			{
				let excess = GetExcess(old, added, (.)limit);
				if (excess != 0)
					delta.mExcess = .(set, excess);
			}
			let max = Math.Max(oldMax, added);
			if (max != oldMax)
				CompareMax(set, oldMax, max, ref delta, critical, limits, ref nextCritical);
		}
	}
}
