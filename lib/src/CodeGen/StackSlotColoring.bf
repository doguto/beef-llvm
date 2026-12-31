// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/StackSlotColoring.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.CodeGen;

/// Lets spill slots that are not in use at the same time share one place in the frame.
class StackSlotColoring
{
	/// The spilled values in a slot.
	class Slot
	{
		public int mIndex;
		public LiveInterval mInterval;
		public float mWeight;
	}

	/// The slots of one kind of stack.
	class Stack
	{
		/// All slots by index, of which the first mNumUsed ones are in use.
		public List<int> mSlots = new .() ~ delete _;
		public int mNumUsed;
	}

	readonly MachineFunction mFunc;
	readonly TargetInstrInfo mInstrInfo;
	readonly MachineFrameInfo mFrame;
	readonly SlotIndexes mIndexes;
	List<Slot> mSlots = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<uint8, Stack> mStacks = new .() ~ DeleteDictionaryAndValues!(_);
	/// What each slot will contain.
	LiveIntervalUnion[] mUnions ~ DeleteContainerAndItems!(_);
	LiveIntervalUnion.Query mQuery = new .() ~ delete _;
	int32 mNumQueries;

	this(MachineFunction func, SlotIndexes indexes)
	{
		mFunc = func;
		mInstrInfo = func.mInstrInfo;
		mFrame = func.mFrame;
		mIndexes = indexes;
		mUnions = new .[func.mFrame.IndexEnd];
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (!func.SkipsOptimizations && !manager.Stacks.Intervals.IsEmpty && !func.mExposesReturnsTwice)
			scope StackSlotColoring(func, manager.Indexes).Run(manager.Stacks, manager.Frequencies);
	}

	void Run(LiveStacks stacks, MachineBlockFrequencyInfo frequencies)
	{
		// Slots that are used often are the first to get a place.
		let weights = scope float[mFrame.IndexEnd];
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.IsDebugInstr)
					continue;
				for (let operand in ref inst.mOperands)
				{
					if (operand.IsFrameIndex && (operand.Index >= 0))
						weights[operand.Index] += frequencies.GetRelative(block);
				}
			}
		}
		for (let (index, interval) in stacks.Intervals)
		{
			if (!mFrame[index].IsDead)
				mSlots.Add(new .() { mIndex = index, mInterval = interval, mWeight = interval.mWeight + weights[index] });
		}
		mSlots.Sort(scope (a, b) => a.mIndex <=> b.mIndex);
		for (let slot in mSlots)
		{
			let id = mFrame[slot.mIndex].mStackID;
			if (!mStacks.TryGetValue(id, var stack))
				mStacks[id] = stack = new .();
			stack.mSlots.Add(slot.mIndex);
		}
		StableSort.Sort(mSlots, scope (a, b) => b.mWeight <=> a.mWeight);

		let sizes = scope int64[mFrame.IndexEnd];
		let aligns = scope uint64[mFrame.IndexEnd];
		for (let slot in mSlots)
		{
			sizes[slot.mIndex] = mFrame[slot.mIndex].mSize;
			aligns[slot.mIndex] = mFrame[slot.mIndex].mAlign;
		}
		let places = scope int[mFrame.IndexEnd];
		for (int i < places.Count)
			places[i] = i;
		bool changed = false;
		for (let slot in mSlots)
		{
			let place = FindPlace(slot, let isShared);
			places[slot.mIndex] = place;
			changed |= place != slot.mIndex;
			var object = ref mFrame[place];
			if (!isShared || (aligns[slot.mIndex] > object.mAlign))
				mFrame.SetObjectAlign(place, aligns[slot.mIndex]);
			if (!isShared || (sizes[slot.mIndex] > object.mSize))
				object.mSize = sizes[slot.mIndex];
		}
		if (!changed)
			return;

		let renamed = scope HashSet<MachineMemOperand>();
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				for (var operand in ref inst.mOperands)
				{
					if (operand.IsFrameIndex && (operand.Index >= 0))
						operand.Index = places[operand.Index];
				}
				for (let memory in inst.MemOperands)
				{
					// Instructions can share it.
					let pseudo = memory.PseudoValue;
					if ((pseudo?.mKind == .FixedStack) && (pseudo.mFrameIndex >= 0) && (places[pseudo.mFrameIndex] != pseudo.mFrameIndex) && renamed.Add(memory))
						memory.mPointer.mPseudo = mFunc.mPseudoSourceValues.GetFixedStack(places[pseudo.mFrameIndex]);
				}
			}
			RemoveDeadStores(block);
		}
		for (let stack in mStacks.Values)
		{
			for (int i = stack.mNumUsed; i < stack.mSlots.Count; i++)
				mFrame.RemoveObject(stack.mSlots[i]);
		}
	}

	/// Finds a slot whose values are never needed at the same time, or a new one.
	int FindPlace(Slot slot, out bool isShared)
	{
		let stack = mStacks[mFrame[slot.mIndex].mStackID];
		int place = -1;
		for (int i < stack.mNumUsed)
		{
			mQuery.Set(++mNumQueries, slot.mInterval, mUnions[stack.mSlots[i]]);
			if (!mQuery.Interferes)
			{
				place = stack.mSlots[i];
				break;
			}
		}
		isShared = place >= 0;
		if (!isShared)
		{
			place = stack.mSlots[stack.mNumUsed++];
			mUnions[place] = new .();
		}
		mUnions[place].Unify(slot.mInterval, slot.mInterval);
		return place;
	}

	/// Removes stores of a value to the slot from which it was just loaded.
	void RemoveDeadStores(MachineBasicBlock block)
	{
		let dead = scope List<MachineInstr>();
		for (var inst = block.mFirst; inst != null; inst = inst.NextBundle)
		{
			let load = inst;
			let loaded = mInstrInfo.IsLoadFromStackSlot(load, let source, let loadSize);
			if (!loaded.IsValid)
				continue;
			var next = inst.NextBundle;
			while ((next != null) && next.IsDebugInstr)
			{
				inst = next;
				next = next.NextBundle;
			}
			if (next == null)
				break;
			let stored = mInstrInfo.IsStoreToStackSlot(next, let dest, let storeSize);
			if ((stored != loaded) || (source != dest) || (loadSize != storeSize) || (source < 0) || !mFrame[source].mIsSpillSlot)
				continue;
			if (next.KillsRegister(loaded, null))
				dead.Add(load);
			dead.Add(next);
			inst = next;
		}
		for (let inst in dead)
		{
			mIndexes.Remove(inst);
			inst.Erase();
		}
	}
}
