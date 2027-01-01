// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/StackColoring.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Puts variables into the same stack slot that are never alive at the same time. Markers say where their lives start and end.
class StackColoring
{
	/// What a block does with the slots.
	class BlockInfo
	{
		/// Slots whose last marker in the block is a start or an end.
		public BitVector mStarted ~ delete _;
		public BitVector mEnded ~ delete _;
		public BitVector mLiveIn ~ delete _;
		public BitVector mLiveOut ~ delete _;

		public this(int slots)
		{
			mStarted = new .(slots);
			mEnded = new .(slots);
			mLiveIn = new .(slots);
			mLiveOut = new .(slots);
		}
	}

	readonly MachineFunction mFunc;
	readonly MachineFrameInfo mFrame;
	readonly SlotIndexes mIndexes;
	readonly int mNumSlots;
	List<MachineInstr> mMarkers = new .() ~ delete _;
	/// Slots with markers.
	BitVector mInteresting ~ delete _;
	/// Slots that do not only live from their first use, because a use is outside of the markers or there are several of them.
	BitVector mConservative ~ delete _;
	/// Reachable blocks, depth first.
	List<MachineBasicBlock> mBlocks = new .() ~ delete _;
	/// By block. Null for those that cannot be reached.
	BlockInfo[] mInfos ~ DeleteContainerAndItems!(_);
	LiveInterval[] mIntervals ~ DeleteContainerAndItems!(_);
	/// Where the slots start to live, sorted.
	List<SlotIndex>[] mStarts ~ DeleteContainerAndItems!(_);
	BumpAllocator mAlloc = new .() ~ delete _;
	/// By slot: the slot that takes its place, or -1.
	int32[] mReplacements ~ delete _;

	this(MachineFunction func, SlotIndexes indexes)
	{
		mFunc = func;
		mFrame = func.mFrame;
		mIndexes = indexes;
		mNumSlots = mFrame.IndexEnd;
		mInteresting = new .(mNumSlots);
		mConservative = new .(mNumSlots);
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations || (func.mFrame.IndexEnd == 0))
			return;
		let coloring = scope StackColoring(func, manager.Indexes);
		coloring.Run();
		for (let marker in coloring.mMarkers)
			marker.Erase();
	}

	void Run()
	{
		FindBlocks();
		CollectMarkers();
		uint32 size = 0;
		for (int i < mNumSlots)
			size &+= (uint32)mFrame[i].mSize;
		if ((mMarkers.Count < 2) || (size < 16) || CodeGenTuning.sDisableStackColoring)
			return;
		SummarizeBlocks();
		ComputeLiveness();
		ComputeIntervals();
		if (MergeSlots())
			Remap();
	}

	// Liveness

	void FindBlocks()
	{
		let visited = scope HashSet<MachineBasicBlock>();
		let stack = scope List<MachineBasicBlock>();
		stack.Add(mFunc.FirstBlock);
		while (!stack.IsEmpty)
		{
			let block = stack.PopBack();
			if (!visited.Add(block))
				continue;
			mBlocks.Add(block);
			for (int i = block.mSuccessors.Count - 1; i >= 0; i--)
				stack.Add(block.mSuccessors[i]);
		}
	}

	static bool IsMarker(MachineInstr inst) => (inst.Opcode == TargetOpcode.LIFETIME_START) || (inst.Opcode == TargetOpcode.LIFETIME_END);

	void CollectMarkers()
	{
		/// By block: the slots between their markers at its end.
		let started = scope BitVector[mFunc.NumBlockIDs];
		defer { for (let slots in started) delete slots; }
		let starts = scope int32[mNumSlots];
		let ends = scope int32[mNumSlots];
		for (let block in mBlocks)
		{
			let between = new BitVector(mNumSlots);
			for (let pred in block.mPredecessors)
			{
				if (started[pred.mNumber] != null)
					between.Add(started[pred.mNumber]);
			}
			for (let inst in block.Instructions)
			{
				if (inst.IsDebugInstr)
					continue;
				if (IsMarker(inst))
				{
					let slot = inst[0].Index;
					if (slot < 0)
						continue;
					mInteresting.Add(slot);
					mMarkers.Add(inst);
					if (inst.Opcode == TargetOpcode.LIFETIME_START)
					{
						between.Add(slot);
						starts[slot]++;
					}
					else
					{
						between.Remove(slot);
						ends[slot]++;
					}
					continue;
				}
				for (let operand in ref inst.mOperands)
				{
					if (operand.IsFrameIndex && (operand.Index >= 0) && !between[operand.Index])
						mConservative.Add(operand.Index);
				}
			}
			started[block.mNumber] = between;
		}
		for (int i < mNumSlots)
		{
			if ((starts[i] > 1) || (ends[i] > 1))
				mConservative.Add(i);
		}
		// The write to the catch object by the personality function is not properly modeled in IR: It happens before any cleanuppads are executed, even if the
		// first mention of the catch object is in a catchpad.
		if (let info = mFunc.mWinEHInfo)
		{
			for (let entry in info.mTryBlockMap)
			{
				for (let handler in entry.mHandlers)
				{
					if ((handler.mCatchFrameIndex != WinEHFuncInfo.cNone) && (handler.mCatchFrameIndex >= 0))
						mConservative.Add(handler.mCatchFrameIndex);
				}
			}
		}
	}

	/// Finds the slots whose lives the instruction starts or ends. Returns whether there are any.
	bool GetSlots(MachineInstr inst, List<int> slots, out bool isStart)
	{
		slots.Clear();
		isStart = true;
		if (IsMarker(inst))
		{
			let slot = inst[0].Index;
			isStart = inst.Opcode == TargetOpcode.LIFETIME_START;
			if ((slot < 0) || !mInteresting[slot] || (isStart && CodeGenTuning.sStartLifetimeOnFirstUse && !mConservative[slot]))
				return false;
			slots.Add(slot);
			return true;
		}
		if (inst.IsDebugInstr || !CodeGenTuning.sStartLifetimeOnFirstUse)
			return false;
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsFrameIndex && (operand.Index >= 0) && mInteresting[operand.Index] && !mConservative[operand.Index])
				slots.Add(operand.Index);
		}
		return !slots.IsEmpty;
	}

	void SummarizeBlocks()
	{
		mInfos = new .[mFunc.NumBlockIDs];
		let slots = scope List<int>();
		for (let block in mBlocks)
		{
			let info = mInfos[block.mNumber] = new .(mNumSlots);
			for (let inst in block.Instructions)
			{
				if (!GetSlots(inst, slots, let isStart))
					continue;
				for (let slot in slots)
				{
					(isStart ? info.mStarted : info.mEnded).Add(slot);
					(isStart ? info.mEnded : info.mStarted).Remove(slot);
				}
			}
		}
	}

	void ComputeLiveness()
	{
		let liveOut = scope BitVector(mNumSlots);
		bool changed = true;
		while (changed)
		{
			changed = false;
			for (let block in mBlocks)
			{
				let info = mInfos[block.mNumber];
				for (let pred in block.mPredecessors)
				{
					if (let known = mInfos[pred.mNumber])
						info.mLiveIn.Add(known.mLiveOut);
				}
				liveOut.Set(info.mLiveIn);
				for (let slot in info.mEnded)
					liveOut.Remove(slot);
				liveOut.Add(info.mStarted);
				changed |= info.mLiveOut.Add(liveOut);
			}
		}
	}

	void ComputeIntervals()
	{
		mIntervals = new .[mNumSlots];
		mStarts = new .[mNumSlots];
		for (int i < mNumSlots)
		{
			mIntervals[i] = new .(.None);
			mIntervals[i].CreateValue(mIndexes.ZeroIndex, mAlloc);
			mStarts[i] = new .();
		}
		void AddSegment(int slot, SlotIndex start, SlotIndex end) => mIntervals[slot].AddSegment(.(start, end, mIntervals[slot].mValues[0]));

		// By slot: where the current life started, and whether there was a start in the block since the last end.
		let starts = scope SlotIndex[mNumSlots];
		let isInUse = scope bool[mNumSlots];
		let slots = scope List<int>();
		for (let block in mFunc.Blocks)
		{
			starts.SetAll(.());
			isInUse.SetAll(false);
			if (let info = mInfos[block.mNumber])
			{
				for (let slot in info.mLiveIn)
					starts[slot] = mIndexes.GetStart(block);
			}
			for (let inst in block.Instructions)
			{
				if (!GetSlots(inst, slots, let isStart))
					continue;
				let index = mIndexes[inst];
				for (let slot in slots)
				{
					if (isStart)
					{
						// The first definite start is used to find out whether slots overlap, as the lives themselves may be too long.
						if (!isInUse[slot])
							mStarts[slot].Add(index);
						isInUse[slot] = true;
						if (!starts[slot].IsValid)
							starts[slot] = index;
					}
					else if (starts[slot].IsValid)
					{
						AddSegment(slot, starts[slot], index);
						starts[slot] = .();
						isInUse[slot] = false;
					}
				}
			}
			for (int i < mNumSlots)
			{
				if (starts[i].IsValid)
					AddSegment(i, starts[i], mIndexes.GetEnd(block));
			}
		}
	}

	// Slots

	/// Returns whether there was something to merge.
	bool MergeSlots()
	{
		// Large slots first, so that small ones go into them.
		let sorted = scope List<int>();
		for (int i < mNumSlots)
		{
			if (!mIntervals[i].IsEmpty)
				sorted.Add(i);
			mStarts[i].Sort(scope (a, b) => a <=> b);
		}
		StableSort.Sort(sorted, scope (a, b) => mFrame[b].mSize <=> mFrame[a].mSize);
		mReplacements = new .[mNumSlots];
		mReplacements.SetAll(-1);
		bool hasMerged = false;
		bool changed = true;
		while (changed)
		{
			changed = false;
			for (int i = 0; i < sorted.Count; i++)
			{
				let first = sorted[i];
				int kept = i + 1;
				for (int k = i + 1; k < sorted.Count; k++)
				{
					let second = sorted[k];
					if ((mFrame[first].mStackID != mFrame[second].mStackID) || mIntervals[first].IsLiveAtIndexes(mStarts[second]) ||
						mIntervals[second].IsLiveAtIndexes(mStarts[first]))
					{
						sorted[kept++] = second;
						continue;
					}
					changed = true;
					mIntervals[first].MergeSegments(mIntervals[second], mIntervals[first].mValues[0]);
					mStarts[first].AddRange(mStarts[second]);
					mStarts[first].Sort(scope (a, b) => a <=> b);
					mReplacements[second] = (.)first;
					mFrame.SetObjectAlign(first, Math.Max(mFrame[first].mAlign, mFrame[second].mAlign));
					mFrame.RemoveObject(second);
				}
				sorted.Resize(kept);
			}
			hasMerged |= changed;
		}
		for (int i < mNumSlots)
		{
			var target = mReplacements[i];
			if (target < 0)
				continue;
			while (mReplacements[target] >= 0)
				target = mReplacements[target];
			mReplacements[i] = target;
		}
		return hasMerged;
	}

	void Remap()
	{
		for (var variable in ref mFunc.mVariables)
		{
			if ((variable.mVariable != null) && variable.mIsInStackSlot && (variable.mSlot >= 0) && (mReplacements[variable.mSlot] >= 0))
				variable.mSlot = mReplacements[variable.mSlot];
		}
		// The location of C++ catch objects for the MSVC personality routine.
		if (let info = mFunc.mWinEHInfo)
		{
			for (let entry in info.mTryBlockMap)
			{
				for (var handler in ref entry.mHandlers)
				{
					let index = handler.mCatchFrameIndex;
					if ((index != WinEHFuncInfo.cNone) && (index >= 0) && (mReplacements[index] >= 0))
						handler.mCatchFrameIndex = (.)mReplacements[index];
				}
			}
		}
		// IR has to agree, as alias analysis looks at it.
		let replacedAllocas = scope Dictionary<AllocaInst, AllocaInst>();
		let mergedAllocas = scope HashSet<Value>();
		for (int i < mNumSlots)
		{
			if (mReplacements[i] >= 0)
				MergeAllocas(ref mFrame[i], ref mFrame[mReplacements[i]], replacedAllocas, mergedAllocas);
		}
		let memory = scope List<MachineMemOperand>();
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (IsMarker(inst))
					continue;
				for (var operand in ref inst.mOperands)
				{
					if (operand.IsFrameIndex && (operand.Index >= 0) && (mReplacements[operand.Index] >= 0))
						operand.Index = mReplacements[operand.Index];
				}
				memory.Clear();
				bool isChanged = false;
				for (var access in inst.MemOperands)
				{
					if (let alloca = access.Value as AllocaInst)
					{
						if (replacedAllocas.TryGetValue(alloca, let target))
							access.mPointer.mValue = target;
					}
					if (let pseudo = access.PseudoValue)
					{
						if ((pseudo.mKind == .FixedStack) && (pseudo.mFrameIndex >= 0) && (mReplacements[pseudo.mFrameIndex] >= 0))
							access.mPointer.mPseudo = mFunc.mPseudoSourceValues.GetFixedStack(mReplacements[pseudo.mFrameIndex]);
					}
					if (MayConflict(access, mergedAllocas))
					{
						access = mFunc.CreateMemOperand(access.mPointer, access.mFlags, access.mType, access.mBaseAlign, default, access.mRanges, access.mSyncScope,
							access.mOrdering, access.mFailureOrdering);
						isChanged = true;
					}
					memory.Add(access);
				}
				if (isChanged)
					inst.SetMemOperands(memory, mFunc);
			}
		}
	}

	/// What metadata says about aliases is only true for the variable, and not for others in the same slot.
	static bool MayConflict(MachineMemOperand access, HashSet<Value> mergedAllocas)
	{
		if (access.mAAInfo.IsEmpty || (access.Value == null))
			return false;
		let objects = scope List<Value>();
		ValueTracking.GetUnderlyingObjectsForCodeGen(access.Value, objects);
		for (let object in objects)
		{
			if (mergedAllocas.Contains(object))
				return true;
		}
		return objects.IsEmpty;
	}

	static void MergeAllocas(ref FrameObject from, ref FrameObject to, Dictionary<AllocaInst, AllocaInst> replacedAllocas, HashSet<Value> mergedAllocas)
	{
		let old = from.mAlloca, target = to.mAlloca;
		if ((old == null) || (target == null))
			CodeGenError.Fatal("lifetimes of stack slots without a variable are not supported yet");
		if (old.mType != target.mType)
			CodeGenError.Fatal("stack slots for variables in different address spaces are not supported yet");
		replacedAllocas[old] = target;
		mergedAllocas.Add(old);
		mergedAllocas.Add(target);
		if (old.ComesBefore(target))
			target.MoveBefore(old);
		// The merged object needs the strictest protection of both.
		if ((from.mSSPLayout != .None) && ((to.mSSPLayout == .None) || ((to.mSSPLayout != .LargeArray) && (from.mSSPLayout != .AddrOf))))
			to.mSSPLayout = from.mSSPLayout;
		if (old.mHasMetadata)
			old.Context.ReplaceValueMetadata(old, old.Context.GetPoison(old.mType));
		old.ReplaceAllUsesWith(target);
	}
}
