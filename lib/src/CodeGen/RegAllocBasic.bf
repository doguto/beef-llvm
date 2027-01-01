// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/RegAllocBasic.cpp and llvm/lib/CodeGen/RegAllocBase.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// A minimal implementation of the basic register allocation algorithm. It prioritizes live virtual registers by spill weight and spills whenever a register is
/// unavailable. This is not practical in production but provides a useful baseline both for measuring other allocators and comparing the speed of the basic
/// algorithm against other styles of allocators.
class RegAllocBasic : ILiveRangeEditOwner
{
	const MCRegister cFailed = MCRegister.MaxValue;

	readonly MachineFunction mFunc;
	readonly MachineRegisterInfo mRegInfo;
	readonly TargetRegisterInfo mRegisterInfo;
	readonly VirtRegMap mMap;
	readonly LiveRegMatrix mMatrix;
	readonly LiveIntervals mIntervals;
	readonly RegisterClassInfo mClasses ~ delete _;
	readonly VirtRegAuxInfo mWeights ~ delete _;
	readonly InlineSpiller mSpiller ~ delete _;
	/// A binary heap with the highest weight first. The order of equal weights is that of std::priority_queue in libstdc++.
	List<LiveInterval> mQueue = new .() ~ delete _;
	/// Definitions that are only kept so that they can be executed again elsewhere.
	HashSet<MachineInstr> mDeadRemats = new .() ~ delete _;

	this(MachineFunction func, MachinePassManager manager)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mRegisterInfo = func.mRegisterInfo;
		mIntervals = manager.Intervals;
		let allocation = manager.Allocation;
		mMap = allocation.mMap;
		if (allocation.mDebugVariables == null)
			allocation.mDebugVariables = new .(func, mIntervals);
		mMatrix = allocation.mMatrix;
		mClasses = new .(func);
		mWeights = new .(func, mIntervals, mMap, manager.Loops, manager.Frequencies, func.mSource.HasOptSize);
		mSpiller = new .(func, mIntervals, manager.Stacks, manager.Dominators, manager.Frequencies, mMap, mWeights, mMatrix);
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		RegAllocGreedy.CheckSupported(func);
		func.mProperties &= ~.IsSSA;
		func.mProperties |= .TracksDebugUserValues;
		func.mRegInfo.FreezeReservedRegs();
		scope RegAllocBasic(func, manager).Allocate(manager);
	}

	void Allocate(MachinePassManager manager)
	{
		mWeights.CalculateAll();
		if (!AllocateAll(manager.mError))
			return;
		mSpiller.PostOptimize();
		for (let inst in mDeadRemats)
		{
			manager.Indexes.Remove(inst);
			inst.Erase();
		}
	}

	bool AllocateAll(String error)
	{
		for (int i < mRegInfo.NumVirtual)
		{
			let register = Register.Virtual(i);
			if (!mRegInfo.IsUnusedNoDebug(register))
				Enqueue(mIntervals[register]);
		}
		let created = scope List<Register>();
		while (!mQueue.IsEmpty)
		{
			let interval = Dequeue();
			// Unused registers can appear when the spiller coalesces snippets.
			if (mRegInfo.IsUnusedNoDebug(interval.mRegister))
			{
				mIntervals.Remove(interval.mRegister);
				continue;
			}
			// Invalidate all interference queries, live ranges could have changed.
			mMatrix.InvalidateRanges();
			created.Clear();
			let physical = SelectOrSplit(interval, created);
			if (physical == cFailed)
			{
				RegAllocGreedy.ReportFailure(mFunc, interval, error);
				return false;
			}
			if (physical != 0)
				mMatrix.Assign(interval, physical);
			for (let register in created)
			{
				if (mRegInfo.IsUnusedNoDebug(register))
					mIntervals.Remove(register);
				else
					Enqueue(mIntervals[register]);
			}
		}
		return true;
	}

	/// Driver for the register assignment and splitting heuristics.
	/// Manages iteration over the LiveIntervalUnions.
	///
	/// This is a minimal implementation of register assignment and splitting that
	/// spills whenever we run out of registers.
	MCRegister SelectOrSplit(LiveInterval interval, List<Register> created)
	{
		// Populate a list of physical register spill candidates.
		let candidates = scope List<MCRegister>();
		for (let physical in scope AllocationOrder(interval.mRegister, mMap, mClasses, mMatrix))
		{
			switch (mMatrix.Check(interval, physical))
			{
			case .None: return physical;
			// Only virtual registers in the way, we may be able to spill them.
			case .VirtualRegister: candidates.Add(physical);
			default:
			}
		}
		// Try to spill another interfering reg with less spill weight.
		for (let physical in candidates)
		{
			if (SpillInterferences(interval, physical, created))
				return physical;
		}
		// No other spill candidates were found, so spill the current VirtReg.
		if (!interval.IsSpillable)
			return cFailed;
		Spill(interval, created);
		// The live virtual register requesting allocation was spilled, so tell the caller not to allocate anything during this round.
		return 0;
	}

	void Spill(LiveInterval interval, List<Register> created)
	{
		let edit = scope LiveRangeEdit(interval, created, mFunc, mIntervals, mMap, this, mDeadRemats);
		mSpiller.Spill(edit, null);
	}

	/// Spill or split all live virtual registers currently unified under PhysReg
	/// that interfere with VirtReg. The newly spilled or split live intervals are
	/// returned by appending them to SplitVRegs.
	bool SpillInterferences(LiveInterval interval, MCRegister physical, List<Register> created)
	{
		// Record each interference and determine if all are spillable before mutating either the union or live intervals.
		let others = scope List<LiveInterval>();
		for (let unit in mRegisterInfo.GetUnits(physical))
		{
			let interfering = mMatrix.GetQuery(interval, unit.mUnit).GetInterfering();
			for (int i = interfering.Length - 1; i >= 0; i--)
			{
				if (!interfering[i].IsSpillable || (interfering[i].mWeight > interval.mWeight))
					return false;
				others.Add(interfering[i]);
			}
		}
		for (let other in others)
		{
			// Skip duplicates.
			if (!mMap.HasPhysical(other.mRegister))
				continue;
			// Deallocate the interfering vreg by removing it from the union. A LiveInterval instance may not be in a union during modification!
			mMatrix.Unassign(other);
			Spill(other, created);
		}
		return true;
	}

	// The queue

	void Enqueue(LiveInterval interval)
	{
		if (mMap.HasPhysical(interval.mRegister))
			return;
		mQueue.Add(interval);
		Raise(mQueue.Count - 1, interval);
	}

	void Raise(int from, LiveInterval interval)
	{
		int hole = from;
		while (hole > 0)
		{
			let parent = (hole - 1) / 2;
			if (!(mQueue[parent].mWeight < interval.mWeight))
				break;
			mQueue[hole] = mQueue[parent];
			hole = parent;
		}
		mQueue[hole] = interval;
	}

	LiveInterval Dequeue()
	{
		let result = mQueue[0];
		let last = mQueue.PopBack();
		let count = mQueue.Count;
		if (count == 0)
			return result;
		// The hole goes down to a leaf first.
		int hole = 0;
		while (2 * hole + 2 < count)
		{
			var child = 2 * hole + 2;
			if (mQueue[child].mWeight < mQueue[child - 1].mWeight)
				child--;
			mQueue[hole] = mQueue[child];
			hole = child;
		}
		if (2 * hole + 2 == count)
		{
			mQueue[hole] = mQueue[count - 1];
			hole = count - 1;
		}
		Raise(hole, last);
		return result;
	}

	// Changes by the spiller

	void ILiveRangeEditOwner.WillErase(MachineInstr inst)
	{
	}

	bool ILiveRangeEditOwner.CanEraseRegister(Register register)
	{
		let interval = mIntervals[register];
		if (mMap.HasPhysical(register))
		{
			mMatrix.Unassign(interval);
			return true;
		}
		// The register is still in the queue. It is dropped when it is its turn.
		interval.Clear();
		return false;
	}

	void ILiveRangeEditOwner.WillShrink(Register register)
	{
		if (!mMap.HasPhysical(register))
			return;
		let interval = mIntervals[register];
		mMatrix.Unassign(interval);
		Enqueue(interval);
	}

	void ILiveRangeEditOwner.DidClone(Register register, Register original)
	{
	}
}
