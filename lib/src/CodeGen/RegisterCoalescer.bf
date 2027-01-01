// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/RegisterCoalescer.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Removes copies by making both registers one, where their live ranges allow it.
class RegisterCoalescer : ILiveRangeEditOwner
{
	/// Rematerialization shrinks the interval of a register that this many copies read only once, at the end.
	/// Intervals with this many values are only joined so many times with others.
	const int cLargeIntervalSize = 100;
	const int cLargeIntervalJoins = 256;

	MachineFunction mFunc;
	MachineRegisterInfo mRegInfo;
	TargetRegisterInfo mRegisterInfo;
	TargetInstrInfo mInstrInfo;
	LiveIntervals mIntervals;
	SlotIndexes mIndexes;
	MachineLoopInfo mLoops;
	RegisterClassInfo mClassInfo ~ delete _;

	/// The DBG_VALUE instructions with a register, and the instructions after which they stand.
	Dictionary<Register, List<(SlotIndex mIndex, MachineInstr mInst)>> mDebugValues = new .() ~ DeleteDictionaryAndValues!(_);
	/// The PHI instructions that the function had whose values are in a register, by their debug instruction numbers.
	Dictionary<Register, List<int32>> mRegisterDebugPHIs = new .() ~ DeleteDictionaryAndValues!(_);
	/// The lanes of the result of a join that may be live too long, and whether the whole register may be.
	LaneBitmask mShrinkMask;
	bool mShrinksMainRange;
	/// Copies to look at. They become null when they are gone or cannot be removed.
	List<MachineInstr> mWorkList = new .() ~ delete _;
	/// Copies with a register that is only used in one block. These come before others of the same loop depth.
	List<MachineInstr> mLocalWorkList = new .() ~ delete _;
	/// Instructions that are gone but may still be in a list.
	HashSet<MachineInstr> mErased = new .() ~ delete _;
	List<MachineInstr> mDead = new .() ~ delete _;
	/// Registers whose class may be larger than it has to be.
	List<Register> mInflated = new .() ~ delete _;
	/// Registers whose intervals are shrunk at the end.
	List<Register> mToBeUpdated = new .() ~ delete _;
	Dictionary<Register, int> mLargeIntervalJoins = new .() ~ delete _;

	this(MachineFunction func, LiveIntervals intervals, MachineLoopInfo loops)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mRegisterInfo = func.mRegisterInfo;
		mInstrInfo = func.mInstrInfo;
		mIntervals = intervals;
		mIndexes = intervals.mIndexes;
		mLoops = loops;
		mClassInfo = new .(func);
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let intervals = manager.Intervals;
		let loops = manager.Loops;
		func.mProperties &= ~.IsSSA;
		// Registers that a function reads after it returned a second time must not share a register with others.
		if (func.mExposesReturnsTwice)
			return;
		scope RegisterCoalescer(func, intervals, loops).Run();
	}

	void Run()
	{
		for (let (number, position) in mFunc.mDebugPHIPositions)
		{
			if (mRegisterDebugPHIs.TryAdd(position.mRegister, ?, let list))
				*list = new .();
			(*list).Add(number);
		}
		CollectDebugValues();
		JoinAll();
		// Registers may have a larger class now that some instructions are gone.
		mInflated.Sort(scope (a, b) => a.mID <=> b.mID);
		Register last = .None;
		for (let register in mInflated)
		{
			if ((register == last) || mRegInfo.IsUnusedNoDebug(register))
				continue;
			last = register;
			if (mRegInfo.RecomputeClass(register) && !mRegInfo.ShouldTrackSubRegLiveness(register))
				mIntervals[register].ClearSubRanges();
		}
	}

	// Lists of copies

	void JoinAll()
	{
		// Inner loops first, then blocks with many edges, because copies there are more likely to be in critical places.
		let blocks = scope List<(MachineBasicBlock mBlock, int mDepth)>();
		for (let block in mFunc.Blocks)
			blocks.Add((block, mLoops.GetDepth(block)));
		blocks.Sort(scope (a, b) =>
			{
				if (a.mDepth != b.mDepth)
					return b.mDepth <=> a.mDepth;
				let edgesA = a.mBlock.mPredecessors.Count + a.mBlock.mSuccessors.Count;
				let edgesB = b.mBlock.mPredecessors.Count + b.mBlock.mSuccessors.Count;
				return (edgesA != edgesB) ? edgesB <=> edgesA : a.mBlock.mNumber <=> b.mBlock.mNumber;
			});
		int depth = int.MaxValue;
		for (let (block, blockDepth) in blocks)
		{
			if (blockDepth < depth)
			{
				JoinLocals();
				depth = blockDepth;
			}
			JoinIn(block);
		}
		UpdateLateIntervals();
		// Joining makes it possible to join others.
		JoinLocals();
		while (JoinList(mWorkList))
		{
		}
		UpdateLateIntervals();
	}

	void UpdateLateIntervals()
	{
		for (let register in mToBeUpdated)
		{
			if (!mIntervals.Has(register))
				continue;
			ShrinkToUses(mIntervals[register], mDead);
			if (!mDead.IsEmpty)
				EliminateDeadDefs();
		}
		mToBeUpdated.Clear();
	}

	void JoinLocals()
	{
		JoinList(mLocalWorkList);
		for (let inst in mLocalWorkList)
		{
			if (inst != null)
				mWorkList.Add(inst);
		}
		mLocalWorkList.Clear();
	}

	/// Collects the copies of a block, and joins those that are not local.
	void JoinIn(MachineBasicBlock block)
	{
		let previous = mWorkList.Count;
		// Terminal registers come last, so that they do not prevent others from being joined.
		let localTerminals = scope List<MachineInstr>();
		let terminals = scope List<MachineInstr>();
		for (let inst in block.Instructions)
		{
			if (!inst.IsCopyLike)
				continue;
			let isTerminal = AppliesTerminalRule(inst);
			if (IsLocalCopy(inst))
				(isTerminal ? localTerminals : mLocalWorkList).Add(inst);
			else
				(isTerminal ? terminals : mWorkList).Add(inst);
		}
		mLocalWorkList.AddRange(localTerminals);
		mWorkList.AddRange(terminals);
		if (JoinList(mWorkList.GetRange(previous)))
		{
			int kept = previous;
			for (int i = previous; i < mWorkList.Count; i++)
			{
				if (mWorkList[i] != null)
					mWorkList[kept++] = mWorkList[i];
			}
			mWorkList.RemoveRange(kept, mWorkList.Count - kept);
		}
	}

	bool IsLocalCopy(MachineInstr copy)
	{
		if (!copy.IsCopy || copy[1].IsUndef || copy[0].Reg.IsPhysical || copy[1].Reg.IsPhysical)
			return false;
		return (mIntervals.GetSingleBlock(mIntervals[copy[1].Reg]) != null) || (mIntervals.GetSingleBlock(mIntervals[copy[0].Reg]) != null);
	}

	/// Tries to remove the copies in a list, and replaces those that need no other look by null.
	bool JoinList(Span<MachineInstr> list)
	{
		bool progress = false;
		// Instructions that joining removed from mErased.
		let erased = scope HashSet<MachineInstr>();
		for (var inst in ref list)
		{
			if (inst == null)
				continue;
			if (mErased.Contains(inst) || erased.Contains(inst))
			{
				inst = null;
				continue;
			}
			let success = JoinCopy(inst, let again, erased);
			progress |= success;
			if (success || !again)
				inst = null;
		}
		if (!erased.IsEmpty)
		{
			for (var inst in ref list)
			{
				if ((inst != null) && erased.Contains(inst))
					inst = null;
			}
			for (var inst in ref mWorkList)
			{
				if ((inst != null) && erased.Contains(inst))
					inst = null;
			}
		}
		return progress;
	}

	/// Whether the copy is the only one with its destination.
	bool IsTerminal(Register register, MachineInstr copy)
	{
		for (let inst in mRegInfo.InstructionsNoDebug(register))
		{
			if ((inst != copy) && inst.IsCopyLike)
				return false;
		}
		return true;
	}

	/// Whether another copy of the same register should be joined before this one:
	///   a = COPY b  <- its destination is in no other copy
	///   c = COPY b  <- c is in another copy and interferes with a
	bool AppliesTerminalRule(MachineInstr copy)
	{
		if (!CodeGenTuning.sUseTerminalRule)
			return false;
		if (!CoalescerPair.IsMove(copy, mRegisterInfo, let source, let dest, ?, ?) || dest.IsPhysical || source.IsPhysical || !IsTerminal(dest, copy))
			return false;
		let interval = mIntervals[dest];
		for (let inst in mRegInfo.InstructionsNoDebug(source))
		{
			if ((inst == copy) || !inst.IsCopyLike || (inst.mParent != copy.mParent))
				continue;
			CoalescerPair.IsMove(inst, mRegisterInfo, let otherSource, var other, ?, ?);
			if (other == source)
				other = otherSource;
			if (other.IsPhysical || IsTerminal(other, inst))
				continue;
			if (mIntervals[other].Overlaps(interval))
				return true;
		}
		return false;
	}

	// Dead code

	public void WillErase(MachineInstr inst) => mErased.Add(inst);
	public bool CanEraseRegister(Register register) => true;
	public void WillShrink(Register register) { }
	public void DidClone(Register register, Register original) { }

	void EliminateDeadDefs(LiveRangeEdit edit = null)
	{
		if (edit != null)
			edit.EliminateDeadDefs(mDead);
		else
			scope LiveRangeEdit(null, scope .(), mFunc, mIntervals, null, this).EliminateDeadDefs(mDead);
	}

	void ShrinkToUses(LiveInterval interval, List<MachineInstr> dead = null)
	{
		if (mIntervals.ShrinkToUses(interval, dead))
			mIntervals.SplitSeparateComponents(interval, scope .());
	}

	void Delete(MachineInstr inst)
	{
		mErased.Add(inst);
		mIndexes.Remove(inst);
		inst.Erase();
	}

	// Other ways to remove a copy

	/// Removes a copy back to a register that still has the value:
	///   A = COPY B
	///   ...            B is not used here
	///   B = COPY A     <- this copy
	bool AdjustCopiesBackFrom(CoalescerPair pair, MachineInstr copy)
	{
		let a = mIntervals[pair.mIsFlipped ? pair.mDest : pair.mSource];
		let b = mIntervals[pair.mIsFlipped ? pair.mSource : pair.mDest];
		let copyIndex = mIndexes[copy].GetRegSlot();
		let place = b.FindContaining(copyIndex);
		if (place == b.mSegments.Count)
			return false;
		// B may already have the value if it is copied more than once in the instruction.
		let valueB = b.mSegments[place].mValue;
		if (valueB.mDef != copyIndex)
			return false;
		let copyUse = copyIndex.GetRegSlot(true);
		let segmentA = a.GetSegment(copyUse);
		if (segmentA == null)
			return false;
		let valueA = segmentA.mValue;
		let endA = segmentA.mEnd;
		// The value of A must be a copy from B.
		let copyA = mIndexes.GetInstr(valueA.mDef);
		if (!pair.IsCoalescable(copyA) || !copyA.IsFullCopy)
			return false;
		// B must be live in front of that copy, and end in this block, without another value in between.
		let before = b.FindContaining(valueA.mDef.PrevSlot);
		if (before == b.mSegments.Count)
			return false;
		let lastUse = mIndexes.GetInstr(b.mSegments[before].mEnd.PrevSlot);
		if ((lastUse == null) || (lastUse.mParent != copy.mParent) || (before + 1 != place))
			return false;

		// Fill the hole in B.
		let fillerStart = b.mSegments[before].mEnd, fillerEnd = b.mSegments[place].mStart;
		let valueBefore = b.mSegments[before].mValue;
		valueB.mDef = fillerStart;
		b.AddSegment(.(fillerStart, fillerEnd, valueB));
		if (valueB != valueBefore)
			b.MergeValues(valueB, valueBefore);
		for (let range in b.SubRanges)
		{
			let part = range.FindContaining(copyIndex);
			if ((part != range.mSegments.Count) && SlotIndex.IsSameInstr(range.mSegments[part].mStart, range.mSegments[part].mEnd))
			{
				range.RemoveSegment(part, true);
				continue;
			}
			// The part may have ended before the whole register.
			if (range.GetValue(fillerStart) == null)
				range.ExtendInBlock(mIndexes.GetStart(mIndexes.GetBlock(fillerStart)), fillerStart);
			let partB = range.GetValue(copyIndex);
			range.AddSegment(.(fillerStart, fillerEnd, partB));
			let partBefore = range.GetValue(valueA.mDef.PrevSlot);
			if (partB != partBefore)
				range.MergeValues(partB, partBefore);
		}
		let use = lastUse.FindUse(b.mRegister, null, true);
		if (use >= 0)
			lastUse[use].IsKill = false;
		// The copy, which is deleted later, must not count as a use of A.
		copy.SubstituteRegister(a.mRegister, b.mRegister, 0, mRegisterInfo);
		bool ended = endA == copyIndex;
		for (let range in a.SubRanges)
		{
			let segment = range.GetSegment(copyUse);
			ended |= (segment != null) && (segment.mEnd == copyIndex);
		}
		if (ended)
			ShrinkToUses(a);
		return true;
	}

	/// Whether values of B other than one reach places where a value of A is live.
	bool HasOtherReachingDefs(LiveInterval a, LiveInterval b, VNInfo valueA, VNInfo valueB)
	{
		// The values that a PHI joins with this one could be different.
		if (mIntervals.HasPHIKill(a, valueA))
			return true;
		for (let segment in a.mSegments)
		{
			if (segment.mValue != valueA)
				continue;
			for (int i = Math.Max(b.UpperBound(segment.mStart) - 1, 0); (i < b.mSegments.Count) && (segment.mEnd >= b.mSegments[i].mStart); i++)
			{
				let other = b.mSegments[i];
				if (other.mValue == valueB)
					continue;
				if ((other.mStart <= segment.mStart) && (other.mEnd > segment.mStart))
					return true;
				if ((other.mStart > segment.mStart) && (other.mStart < segment.mEnd))
					return true;
			}
		}
		return false;
	}

	/// Adds the segments of a value of another range to a value. The second result is whether one of the merged segments ends in a dead slot.
	static (bool mChanged, bool mMergedDead) AddSegments(LiveRange dest, VNInfo destValue, LiveRange source, VNInfo sourceValue)
	{
		bool changed = false, mergedDead = false;
		for (let segment in source.mSegments)
		{
			if (segment.mValue != sourceValue)
				continue;
			let place = dest.AddSegment(.(segment.mStart, segment.mEnd, destValue));
			mergedDead |= dest.mSegments[place].mEnd.IsDead;
			changed = true;
		}
		return (changed, mergedDead);
	}

	/// Changes the order of the operands of an instruction so that it defines the destination of the copy:
	///   A = op A, killed B              B = op B, A
	///   ...                       ->    ...
	///   B = COPY A                      (uses of A read B)
	bool RemoveCopyByCommutingDef(CoalescerPair pair, MachineInstr copy, out bool shrinks)
	{
		shrinks = false;
		let a = mIntervals[pair.mIsFlipped ? pair.mDest : pair.mSource];
		let b = mIntervals[pair.mIsFlipped ? pair.mSource : pair.mDest];
		let registerA = a.mRegister, registerB = b.mRegister;
		let copyIndex = mIndexes[copy].GetRegSlot();
		var valueB = b.GetValue(copyIndex);
		let valueA = a.GetValue(copyIndex.GetRegSlot(true));
		if (valueA.IsPHIDef)
			return false;
		let def = mIndexes.GetInstr(valueA.mDef);
		if ((def == null) || !def.IsCommutable)
			return false;
		// The definition must be tied to a use, and define the whole register.
		let tiedUse = def.GetTiedUse(def.FindDef(registerA, null));
		if (tiedUse < 0)
			return false;
		bool definesAll = false;
		for (let operand in ref def.mOperands)
			definesAll |= operand.IsReg && operand.IsDef && (operand.Reg == registerA) && (operand.SubReg == 0);
		if (!definesAll)
			return false;
		// The other operand must be B, and end there.
		int use = tiedUse, newDest = TargetInstrInfo.cAnyOperand;
		if (!mInstrInfo.FindCommutedOperands(def, ref use, ref newDest))
			return false;
		if ((def[newDest].Reg != registerB) || !b.Query(valueA.mDef).IsKill)
			return false;
		if (HasOtherReachingDefs(a, b, valueA, valueB))
			return false;
		// Uses that are tied to definitions of A would have to be changed as well.
		for (let operand in mRegInfo.UsesNoDebug(registerA))
		{
			let inst = operand.mParent;
			let segment = a.GetSegment(mIndexes[inst]);
			if ((segment != null) && (segment.mValue == valueA) && inst.IsRegTiedToDef(inst.IndexOf(operand)))
				return false;
		}

		if (mInstrInfo.Commute(def, false, use, newDest) == null)
			return false;
		if (mRegInfo.ConstrainClass(registerB, mRegInfo.GetClass(registerA)) == null)
			return false;
		// Uses of the value now read B, and copies to B with it do nothing.
		let users = scope List<(MachineInstr mInst, int mOperand)>();
		for (let operand in mRegInfo.Uses(registerA))
			users.Add((operand.mParent, operand.mParent.IndexOf(operand)));
		for (let (inst, index) in users)
		{
			if (mErased.Contains(inst))
				continue;
			var operand = ref inst[index];
			if (operand.IsUndef)
				continue;
			if (inst.IsDebugInstr)
			{
				operand.Reg = registerB;
				continue;
			}
			let useIndex = mIndexes[inst].GetRegSlot(true);
			if (a.GetSegment(useIndex).mValue != valueA)
				continue;
			// Kill flags are no longer accurate.
			operand.IsKill = false;
			operand.Reg = registerB;
			if ((inst == copy) || !inst.IsCopy || (inst[0].Reg != registerB) || (inst[0].SubReg != 0))
				continue;
			let defIndex = useIndex.GetRegSlot();
			let defined = b.GetValue(defIndex);
			if (defined == null)
				continue;
			valueB = b.MergeValues(defined, valueB);
			for (let range in b.SubRanges)
			{
				let partDefined = range.GetValue(defIndex);
				if (partDefined != null)
					range.MergeValues(partDefined, range.GetValue(copyIndex));
			}
			Delete(inst);
		}

		// B takes the segments of the value of A.
		let alloc = mIntervals.mAlloc;
		if (a.HasSubRanges || b.HasSubRanges)
		{
			if (!a.HasSubRanges)
				a.CreateSubRange(mRegInfo.GetMaxLaneMask(registerA), a, alloc);
			else if (!b.HasSubRanges)
				b.CreateSubRange(mRegInfo.GetMaxLaneMask(registerB), b, alloc);
			LaneBitmask lanesA = 0;
			bool mergedDead = false;
			for (let rangeA in a.SubRanges)
			{
				let partA = rangeA.GetValue(copyIndex.GetRegSlot(true));
				// Even if A is undefined, some of its lanes can be live.
				if (partA == null)
					continue;
				lanesA |= rangeA.mLanes;
				b.RefineSubRanges(alloc, rangeA.mLanes, scope [&] (range) =>
					{
						let partB = range.IsEmpty ? range.CreateValue(copyIndex, alloc) : range.GetValue(copyIndex);
						let added = AddSegments(range, partB, rangeA, partA);
						mergedDead |= added.mMergedDead;
						if (added.mChanged)
							partB.mDef = partA.mDef;
					}, mIndexes, mRegisterInfo);
			}
			shrinks |= mergedDead;
			// Parts of B that A does not have no longer have a definition at the copy.
			for (let range in b.SubRanges)
			{
				if ((range.mLanes & lanesA) != 0)
					continue;
				let place = range.FindContaining(copyIndex);
				if ((place < range.mSegments.Count) && (range.mSegments[place].mStart.BaseIndex == copyIndex.BaseIndex))
					range.RemoveSegment(place, true);
			}
		}
		valueB.mDef = valueA.mDef;
		shrinks |= AddSegments(b, valueB, a, valueA).mMergedDead;
		mIntervals.RemoveVirtRegDefAt(a, valueA.mDef);
		return true;
	}

	/// Moves a copy that is only needed on one way into a block to the end of the predecessor there, or removes it if it is needed on none:
	///   bb.0: A = COPY B
	///   bb.1: A = op A
	///   bb.2: (from bb.0 and bb.1) B = COPY A   <- moves to bb.1
	bool RemovePartialRedundancy(CoalescerPair pair, MachineInstr copy)
	{
		if (!copy.IsFullCopy)
			return false;
		let block = copy.mParent;
		// A copy cannot be placed in front of these.
		if (block.mIsEHPad || block.mIsInlineAsmBrIndirectTarget || (block.mPredecessors.Count != 2))
			return false;
		let a = mIntervals[pair.mIsFlipped ? pair.mDest : pair.mSource];
		let b = mIntervals[pair.mIsFlipped ? pair.mSource : pair.mDest];
		// A must be a PHI of the block, and B not live before the copy.
		let copyIndex = mIndexes[copy].GetRegSlot(true);
		let valueA = a.GetValue(copyIndex);
		if (!valueA.IsPHIDef || b.Overlaps(mIndexes.GetStart(block), copyIndex))
			return false;

		// Find the predecessors with a copy in the other direction after which B does not change.
		bool foundReverseCopy = false;
		MachineBasicBlock target = null;
		for (let pred in block.mPredecessors)
		{
			let value = a.GetValueBefore(mIndexes.GetEnd(pred));
			let def = mIndexes.GetInstr(value.mDef);
			bool isReverse = (def != null) && def.IsFullCopy && (def[0].Reg == a.mRegister) && (def[1].Reg == b.mRegister) && (def.mParent == pred);
			if (isReverse)
			{
				for (let other in b.mValues)
				{
					if (!other.IsUnused && (value.mDef < other.mDef) && (other.mDef < mIndexes.GetEnd(pred)))
					{
						isReverse = false;
						break;
					}
				}
			}
			if (isReverse)
				foundReverseCopy = true;
			else
				target = pred;
		}
		// The copy must not be executed when it was not before.
		if (!foundReverseCopy || ((target != null) && (target.mSuccessors.Count > 1)))
			return false;

		let alloc = mIntervals.mAlloc;
		if (target != null)
		{
			let before = target.FirstTerminator;
			if ((before != null) && b.Overlaps(mIndexes[before].GetRegSlot(true), mIndexes.GetEnd(target)))
				return false;
			let moved = mFunc.Build(target, before, TargetOpcode.COPY, copy.mDebugLoc).Def(b.mRegister).Use(a.mRegister);
			let index = mIndexes.Insert(moved).GetRegSlot();
			b.CreateDeadDef(index, alloc);
			for (let range in b.SubRanges)
				range.CreateDeadDef(index, alloc);
		}
		let isUndef = copy[1].IsUndef;
		Delete(copy);

		// Remove the value of the copy, and extend the others to the places where it was live.
		let ends = scope List<SlotIndex>();
		let valueB = b.Query(copyIndex).ValueOutOrDead;
		mIntervals.PruneValue(b, copyIndex.GetRegSlot(), ends);
		valueB.MarkUnused();
		if (isUndef)
		{
			// Uses of the value read something undefined.
			for (let operand in mRegInfo.UsesNoDebug(b.mRegister))
			{
				if (!b.IsLiveAt(mIndexes[operand.mParent]))
					operand.IsUndef = true;
			}
		}
		mIntervals.ExtendToIndices(b, ends);
		for (let range in b.SubRanges)
		{
			ends.Clear();
			let value = range.Query(copyIndex).ValueOutOrDead;
			mIntervals.PruneValue(range, copyIndex.GetRegSlot(), ends);
			value.MarkUnused();
			// The part may only have been live at the copy itself.
			ends.RemoveAll(scope (end) => SlotIndex.IsSameInstr(end, copyIndex));
			let undefs = b.ComputeSubRangeUndefs(.. scope .(), range.mLanes, mRegInfo, mRegisterInfo, mIndexes);
			mIntervals.ExtendToIndices(range, ends, undefs);
		}
		ShrinkToUses(b);
		ShrinkToUses(a);
		return true;
	}

	/// Whether an instruction gives all parts of a virtual register a value.
	static bool DefinesFullRegister(MachineInstr inst, Register register)
	{
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.IsDef && (operand.Reg == register) && ((operand.SubReg == 0) || operand.IsUndef))
				return true;
		}
		return false;
	}

	/// Replaces a copy by the cheap instruction that defined its source. The last value is whether the source is defined by another copy.
	bool Rematerialize(CoalescerPair pair, MachineInstr copy, out bool isDefCopy)
	{
		isDefCopy = false;
		let source = pair.mIsFlipped ? pair.mDest : pair.mSource;
		let dest = pair.mIsFlipped ? pair.mSource : pair.mDest;
		let sourceIndex = pair.mIsFlipped ? pair.mDestIndex : pair.mSourceIndex;
		var destIndex = pair.mIsFlipped ? pair.mSourceIndex : pair.mDestIndex;
		if (source.IsPhysical)
			return false;
		let sourceInterval = mIntervals[source];
		let copyIndex = mIndexes[copy];
		let value = sourceInterval.Query(copyIndex).ValueIn;
		if ((value == null) || value.IsPHIDef || value.IsUnused)
			return false;
		let def = mIndexes.GetInstr(value.mDef);
		if (def == null)
			return false;
		if (def.IsCopyLike)
		{
			isDefCopy = true;
			return false;
		}
		if (!mInstrInfo.IsAsCheapAsAMove(def) || !mInstrInfo.IsReMaterializable(def) || !DefinesFullRegister(def, source))
			return false;
		bool sawStore = false;
		if (!def.IsSafeToMove(ref sawStore) || (def.mDesc.mNumDefs != 1) || ((sourceIndex != 0) && (destIndex != 0)))
			return false;
		let copyDest = copy[0].Reg;
		// The copy must not keep the other parts of its destination.
		if ((copy[0].SubReg != 0) && !copy[0].IsUndef)
			return false;
		// A definition of a larger physical register must not overwrite something that is live.
		if (copyDest.IsPhysical && pair.mIsPartial)
		{
			for (let unit in mRegisterInfo.GetUnits(dest.Physical))
			{
				if (!mRegisterInfo.HasUnit(copyDest.Physical, unit.mUnit) && mIntervals.GetUnit(unit.mUnit).IsLiveAt(copyIndex))
					return false;
			}
		}
		let defSub = def[0].SubReg;
		let defClass = mInstrInfo.GetRegClass(def.mDesc, 0);
		if (!def.IsImplicitDef && dest.IsPhysical)
		{
			let part = mRegisterInfo.ComposeSubRegIndices(pair.mSourceIndex, defSub);
			// Only if the class of the instruction has the register.
			if (!defClass.Contains((part != 0) ? mRegisterInfo.GetSubReg(dest.Physical, part) : dest.Physical))
				return false;
		}
		if (!VirtRegAuxInfo.AllUsesAvailableAt(def, copyIndex, mIntervals))
			return false;

		let block = copy.mParent;
		let edit = scope LiveRangeEdit(sourceInterval, scope .(), mFunc, mIntervals, null, this);
		edit.RematerializeAt(block, copy.NextBundle, dest, value, def, false, sourceIndex, copy);
		let inst = copy.NextBundle;
		inst.mDebugLoc = copy.mDebugLoc;
		// In a case like
		//   %0:gr32 = MOV32r0
		//   undef %1.sub_32bit:gr64 = COPY %0
		// where the class of %1 fits the instruction, the index can go away.
		var newClass = pair.mNewClass;
		if ((destIndex != 0) && (inst[0].SubReg == destIndex))
		{
			let common = mRegisterInfo.GetCommonSubClass(defClass, mRegInfo.GetClass(dest));
			if (common != null)
			{
				newClass = common;
				for (var operand in ref inst.mOperands)
				{
					if (operand.IsReg && (operand.Reg == dest) && (operand.SubReg == destIndex))
						operand.SubReg = 0;
				}
				destIndex = 0;
				inst[0].IsUndef = false;
			}
		}
		// Implicit operands of the copy move to the new instruction.
		let implicits = scope List<MachineOperand>();
		for (int i = copy.mDesc.mOperands.Length; i < copy.NumOperands; i++)
		{
			if (copy[i].IsReg)
			{
				var operand = copy[i];
				operand.Detach();
				implicits.Add(operand);
			}
		}
		copy.Erase();
		mErased.Add(copy);
		// Other physical registers that the instruction defines, for example EFLAGS.
		let implicitDefs = scope List<(int mOperand, MCRegister mRegister)>();
		for (int i = inst.mDesc.mOperands.Length; i < inst.NumOperands; i++)
		{
			if (inst[i].IsReg && inst[i].IsDef && inst[i].Reg.IsPhysical)
				implicitDefs.Add((i, inst[i].Reg.Physical));
		}

		if (dest.IsVirtual)
			UpdateRematerialized(inst, dest, destIndex, newClass, defClass);
		else if (inst[0].Reg != copyDest)
		{
			// The instruction defines a larger register than the copy did. Only the part of it is live:
			//   %0:gr32 = MOV32r1
			//   $cl = COPY %0.sub_8bit
			// becomes
			//   dead $ecx = MOV32r1, implicit-def $cl
			inst[0].IsDead = true;
			bool definesCopyDest = false;
			for (let (operand, register) in implicitDefs)
			{
				if (Register(register) != dest)
					continue;
				if (dest != copyDest)
					inst[operand].IsDead = true;
				else
					definesCopyDest = true;
			}
			if (!definesCopyDest)
				inst.ImplicitDef(copyDest);
			CreateUnitDefs(inst[0].Reg.Physical, inst);
		}
		inst.SetDefReadUndef(inst[0].Reg);
		for (let operand in implicits)
			inst.Add(operand);
		for (let (operand, register) in implicitDefs)
			CreateUnitDefs(register, inst);

		// If only debug instructions still use the source, they can use the new register.
		if (mRegInfo.HasNoUsesNoDebug(source))
		{
			for (let operand in mRegInfo.Uses(source))
			{
				let user = operand.mParent;
				if (!user.IsDebugInstr)
					continue;
				if (dest.IsPhysical)
					operand.SubstPhysical(dest.Physical, mRegisterInfo);
				else
					operand.Reg = dest;
				// The value is only known after the new instruction.
				user.MoveAfter(inst);
			}
		}

		// With many copies of the same register, shrinking its interval each time would be slow.
		if (mToBeUpdated.Contains(source))
			return true;
		int copies = 0;
		for (let operand in mRegInfo.UsesNoDebug(source))
		{
			if (operand.mParent.IsCopyLike)
				copies++;
		}
		if (copies < CodeGenTuning.sLateRematerializationThreshold)
		{
			// The definition may be dead now.
			ShrinkToUses(sourceInterval, mDead);
			if (!mDead.IsEmpty)
				EliminateDeadDefs(edit);
		}
		else
			mToBeUpdated.Add(source);
		return true;
	}

	/// Adds definitions at an instruction to the live ranges of the units of a register, as far as they are known.
	void CreateUnitDefs(MCRegister register, MachineInstr inst)
	{
		for (let unit in mRegisterInfo.GetUnits(register))
			mIntervals.GetCachedUnit(unit.mUnit)?.CreateDeadDef(mIndexes[inst].GetRegSlot(), mIntervals.mAlloc);
	}

	/// Adapts a virtual register to an instruction that now defines it in place of a copy.
	void UpdateRematerialized(MachineInstr inst, Register dest, int destIndex, TargetRegisterClass newClass, TargetRegisterClass defClass)
	{
		let index = inst[0].SubReg;
		var newClass;
		if (defClass != null)
			newClass = (index != 0) ? mRegisterInfo.GetMatchingSuperRegClass(newClass, defClass, index) : mRegisterInfo.GetCommonSubClass(newClass, defClass);
		let interval = mIntervals[dest];
		for (let range in interval.SubRanges)
			range.mLanes = mRegisterInfo.ComposeLaneMask(destIndex, range.mLanes);
		mRegInfo.SetClass(dest, newClass);
		// Adding the index to all operands changes the new instruction as well, which already has it.
		UpdateDefsAndUses(dest, dest, destIndex);
		inst[0].SubReg = index;
		if (index == 0)
			inst[0].IsUndef = false;

		let alloc = mIntervals.mAlloc;
		let def = mIndexes[inst].GetRegSlot(inst[0].IsEarlyClobber);
		if ((index != 0) && !interval.HasSubRanges && mRegInfo.ShouldTrackSubRegLiveness(dest))
		{
			let used = mRegisterInfo.GetLaneMask(index);
			interval.CreateSubRange(used, interval, alloc);
			interval.CreateSubRange(mRegInfo.GetMaxLaneMask(dest) & ~used, interval, alloc);
		}
		if (!interval.HasSubRanges)
			return;
		if (index == 0)
		{
			// The instruction defines all lanes, also those that the copy did not.
			var missing = mRegInfo.GetMaxLaneMask(dest);
			for (let range in interval.SubRanges)
			{
				if (!range.IsLiveAt(def))
					range.CreateDeadDef(def, alloc);
				missing &= ~range.mLanes;
			}
			if (missing != 0)
				interval.CreateSubRange(missing).CreateDeadDef(def, alloc);
		}
		else
		{
			// Parts that the instruction does not define have no value here.
			let lanes = mRegisterInfo.GetLaneMask(index);
			interval.RefineSubRanges(alloc, lanes, scope (range) =>
				{
					if (!range.IsLiveAt(def))
						range.CreateDeadDef(def, alloc);
				}, mIndexes, mRegisterInfo);
			bool removes = false;
			for (let range in interval.SubRanges)
			{
				if ((range.mLanes & lanes) != 0)
					continue;
				let value = range.GetValue(mIndexes[inst].GetRegSlot());
				if (value != null)
					range.RemoveValue(value);
				removes = true;
			}
			if (removes)
				interval.RemoveEmptySubRanges();
		}
	}

	/// Removes the value of a copy whose source is undefined. Returns the copy, which may have become an IMPLICIT_DEF, or null if the source has a value.
	bool EliminateUndefCopy(MachineInstr copy)
	{
		if (!CoalescerPair.IsMove(copy, mRegisterInfo, let source, let dest, let sourceSub, let destSub))
			return false;
		let index = mIndexes[copy];
		let sourceInterval = mIntervals[source];
		if ((sourceSub != 0) && sourceInterval.HasSubRanges)
		{
			let lanes = mRegisterInfo.GetLaneMask(sourceSub);
			for (let range in sourceInterval.SubRanges)
			{
				if (((range.mLanes & lanes) != 0) && range.IsLiveAt(index))
					return false;
			}
		}
		else if (sourceInterval.IsLiveAt(index))
			return false;

		// If the value reaches a PHI, or nothing else is live, something has to define the register.
		let interval = mIntervals[dest];
		let defIndex = index.GetRegSlot();
		let next = interval.GetValue(interval.GetSegment(defIndex).mEnd);
		if ((next != null) ? next.IsPHIDef : !interval.IsLiveAt(index))
		{
			for (int i = copy.NumOperands - 1; i >= 0; i--)
			{
				if (!copy[i].IsReg || copy[i].IsUse)
					copy.RemoveOperand(i);
			}
			copy.mDesc = mInstrInfo.Get(TargetOpcode.IMPLICIT_DEF);
			return true;
		}

		let previous = interval.GetValue(index);
		if (previous != null)
		{
			// The destination was partially defined, and the copy changed a part of it.
			interval.MergeValues(interval.GetValue(defIndex), previous);
			let lanes = mRegisterInfo.GetLaneMask(destSub);
			for (let range in interval.SubRanges)
			{
				if ((range.mLanes & lanes) != 0)
					range.RemoveValue(range.GetValue(defIndex));
			}
			interval.RemoveEmptySubRanges();
		}
		else
			mIntervals.RemoveVirtRegDefAt(interval, defIndex);
		// Uses of the value read something undefined.
		for (let operand in mRegInfo.UsesNoDebug(dest))
		{
			let useIndex = mIndexes[operand.mParent];
			let lanes = mRegisterInfo.GetLaneMask(operand.SubReg);
			bool isLive = false;
			if ((lanes != LaneBitmask.MaxValue) && interval.HasSubRanges)
			{
				for (let range in interval.SubRanges)
					isLive |= ((range.mLanes & lanes) != 0) && range.IsLiveAt(useIndex);
			}
			else
				isLive = interval.IsLiveAt(useIndex);
			if (!isLive)
				operand.IsUndef = true;
		}
		// The definition does not count any more.
		for (var operand in ref copy.mOperands)
		{
			if (operand.IsReg && operand.IsDef && (operand.Reg == dest))
				operand.IsUndef = true;
		}
		mIntervals.ShrinkToUses(interval);
		return true;
	}

	// Operands

	/// Marks an operand as undefined if none of the lanes that it reads is live.
	void AddUndefFlag(LiveInterval interval, SlotIndex index, MachineOperand* operand, int subIndex)
	{
		var lanes = mRegisterInfo.GetLaneMask(subIndex);
		// A partial definition reads the other lanes.
		if (operand.IsDef)
			lanes = ~lanes;
		for (let range in interval.SubRanges)
		{
			if (((range.mLanes & lanes) != 0) && range.IsLiveAt(index))
				return;
		}
		operand.IsUndef = true;
		// The whole register may be live up to here for no reason.
		if (interval.Query(index).ValueOut == null)
			mShrinksMainRange = true;
	}

	/// Replaces a register by a part of another one. Both can be the same, which adds an index.
	void UpdateDefsAndUses(Register source, Register dest, int subIndex)
	{
		let interval = dest.IsPhysical ? null : mIntervals[dest];
		if ((interval != null) && interval.HasSubRanges && (dest != source))
		{
			for (let operand in mRegInfo.Operands(dest))
			{
				if (operand.IsUndef || ((operand.SubReg == 0) && operand.IsDef) || operand.mParent.IsDebugInstr)
					continue;
				AddUndefFlag(interval, mIndexes[operand.mParent].GetRegSlot(true), operand, operand.SubReg);
			}
		}
		// Collect the instructions first, because each of them is only changed once when the register stays the same.
		let users = scope List<MachineInstr>();
		let visited = scope HashSet<MachineInstr>();
		for (let inst in mRegInfo.Instructions(source))
		{
			if (visited.Add(inst))
				users.Add(inst);
		}
		let operands = scope List<int>();
		for (let inst in users)
		{
			operands.Clear();
			var reads = inst.ReadsWritesVirtual(source, operands).reads;
			// A definition of the whole register that becomes one of a part must not hide that the other parts are live.
			if ((interval != null) && !reads && (subIndex != 0) && !inst.IsDebugInstr)
				reads = interval.IsLiveAt(mIndexes[inst]);
			for (let index in operands)
			{
				var operand = ref inst[index];
				if ((subIndex != 0) && operand.IsDef)
					operand.IsUndef = !reads;
				if (operand.IsUse && !operand.IsUndef && (interval != null))
				{
					let used = mRegisterInfo.ComposeSubRegIndices(subIndex, operand.SubReg);
					if ((used != 0) && mRegInfo.ShouldTrackSubRegLiveness(dest))
					{
						if (!interval.HasSubRanges)
						{
							let lanes = mRegisterInfo.GetLaneMask(subIndex);
							interval.CreateSubRange(lanes, interval, mIntervals.mAlloc);
							// The other lanes are undefined.
							interval.CreateSubRange(mRegInfo.GetMaxLaneMask(dest) & ~lanes);
						}
						let useIndex = inst.IsDebugInstr ? mIndexes.GetIndexBefore(inst) : mIndexes[inst];
						AddUndefFlag(interval, useIndex.GetRegSlot(true), &operand, used);
					}
				}
				if (interval == null)
					operand.SubstPhysical(dest.Physical, mRegisterInfo);
				else
					operand.SubstVirtual(dest, subIndex, mRegisterInfo);
			}
		}
	}

	/// Whether all predecessors of a block in which the range is live at the end have the value of a copy.
	bool IsValueUndefInPredecessors(LiveRange range, MachineBasicBlock block, LiveQueryResult query)
	{
		for (let pred in block.mPredecessors)
		{
			let value = range.GetValue(mIndexes.GetEnd(pred).PrevSlot);
			if ((value != null) && (value.mID != query.ValueOutOrDead.mID))
				return false;
		}
		return true;
	}

	/// Marks uses of lanes that lost their values as undefined.
	void SetUndefOnPrunedUses(LiveInterval interval, LaneBitmask pruned)
	{
		for (let operand in mRegInfo.UsesNoDebug(interval.mRegister))
		{
			if ((operand.SubReg == 0) || operand.IsUndef)
				continue;
			let lanes = mRegisterInfo.GetLaneMask(operand.SubReg);
			let index = mIndexes[operand.mParent];
			for (let range in interval.SubRanges)
			{
				if (!range.IsLiveAt(index) && ((pruned & lanes) != 0))
				{
					operand.IsUndef = true;
					break;
				}
			}
		}
		interval.RemoveEmptySubRanges();
		mIntervals.ShrinkToUses(interval);
	}

	// Joining

	/// Tries to remove a copy. If it cannot be removed, the second value is whether that may change.
	bool JoinCopy(MachineInstr copy, out bool again, HashSet<MachineInstr> erased)
	{
		again = false;
		let pair = scope CoalescerPair(mRegisterInfo);
		if (!pair.SetRegisters(copy))
			return false;
		// Without registers to allocate the result would be useless.
		if ((pair.mNewClass != null) && (mClassInfo.GetNumAllocatable(pair.mNewClass) == 0))
			return false;
		if (!pair.IsPhysical)
		{
			if (copy.AllDefsAreDead)
			{
				mDead.Add(copy);
				EliminateDeadDefs();
				return true;
			}
			if (EliminateUndefCopy(copy))
			{
				if (!copy.IsImplicitDef)
					Delete(copy);
				return false;
			}
		}
		if (pair.mSource == pair.mDest)
		{
			// Joining others has done it already.
			RemoveSelfCopy(copy, mIntervals[pair.mSource]);
			return true;
		}
		if (pair.IsPhysical)
		{
			// Only reserved registers, whose liveness does not matter, can be joined with virtual ones that have one value.
			if (!mRegInfo.IsReserved(pair.mDest) || !mIntervals[pair.mSource].HasOneValue)
			{
				if (Rematerialize(pair, copy, let isDefCopy))
					return true;
				again = isDefCopy;
				return false;
			}
		}
		else if (!pair.mIsPartial && (mIntervals[pair.mSource].mSegments.Count > mIntervals[pair.mDest].mSegments.Count))
			// Joining takes less time when the source is the smaller one.
			pair.Flip();

		mShrinkMask = 0;
		mShrinksMainRange = false;
		if (!(pair.IsPhysical ? JoinReserved(pair) : JoinVirtual(pair)))
		{
			if (Rematerialize(pair, copy, ?))
				return true;
			if (!pair.mIsPartial && !pair.IsPhysical)
			{
				bool shrinks = false;
				if (AdjustCopiesBackFrom(pair, copy) || RemoveCopyByCommutingDef(pair, copy, out shrinks))
				{
					Delete(copy);
					if (shrinks)
						ShrinkToUses(mIntervals[pair.mIsFlipped ? pair.mSource : pair.mDest]);
					return true;
				}
				if (RemovePartialRedundancy(pair, copy))
					return true;
			}
			again = true;
			return false;
		}

		if (pair.mIsCrossClass)
			mRegInfo.SetClass(pair.mDest, pair.mNewClass);
		if (!pair.IsPhysical && mClassInfo.IsProperSubClass(pair.mNewClass))
			mInflated.Add(pair.mDest);
		if (mErased.Remove(copy))
			erased.Add(copy);
		if (pair.mDestIndex != 0)
			UpdateDefsAndUses(pair.mDest, pair.mDest, pair.mDestIndex);
		UpdateDefsAndUses(pair.mSource, pair.mDest, pair.mSourceIndex);
		if (mShrinkMask != 0)
		{
			let interval = mIntervals[pair.mDest];
			for (let range in interval.SubRanges)
			{
				if ((range.mLanes & mShrinkMask) == 0)
					continue;
				mIntervals.ShrinkToUses(range, interval.mRegister);
				mShrinksMainRange = true;
			}
			interval.RemoveEmptySubRanges();
		}
		// The interval still had to be shrunk, and does not exist any more at the end.
		if (mToBeUpdated.Contains(pair.mSource))
			mShrinksMainRange = true;
		if (mShrinksMainRange)
			ShrinkToUses(mIntervals[pair.mDest]);
		mIntervals.Remove(pair.mSource);
		return true;
	}

	/// Removes a copy between the same parts of a register.
	void RemoveSelfCopy(MachineInstr copy, LiveInterval interval)
	{
		let index = mIndexes[copy];
		let query = interval.Query(index);
		let defined = query.ValueDefined;
		if (defined != null)
		{
			LaneBitmask pruned = 0;
			for (let range in interval.SubRanges)
			{
				let partQuery = range.Query(index);
				var partDefined = partQuery.ValueDefined;
				if (partDefined == null)
					continue;
				if (partQuery.ValueIn != null)
					partDefined = range.MergeValues(partDefined, partQuery.ValueIn);
				// If this copied an undefined value, the definition must go away.
				if (IsValueUndefInPredecessors(range, copy.mParent, partQuery))
				{
					pruned |= range.mLanes;
					range.RemoveValue(partDefined);
				}
			}
			interval.MergeValues(defined, query.ValueIn);
			if (pruned != 0)
				SetUndefOnPrunedUses(interval, pruned);
		}
		Delete(copy);
	}

	/// Joins a virtual register with a reserved physical one. Its live range is not computed, but nothing else may define it in between.
	bool JoinReserved(CoalescerPair pair)
	{
		let dest = pair.mDest.Physical;
		let source = pair.mSource;
		let interval = mIntervals[source];
		let isConstant = mRegInfo.IsConstantPhysReg(dest);
		if (!isConstant)
		{
			for (let unit in mRegisterInfo.GetUnits(dest))
			{
				// Definitions through registers that are not reserved would be missed.
				for (let root in mRegisterInfo.GetUnitRoots(unit.mUnit))
				{
					if (!mRegInfo.IsReserved(root))
						return false;
				}
				if (interval.Overlaps(mIntervals.GetUnit(unit.mUnit)))
					return false;
			}
			let usable = scope BitVector();
			if (mIntervals.CheckMaskInterference(interval, usable) && !usable[dest])
				return false;
		}
		if (pair.mIsFlipped)
			// The physical register is copied to the virtual one, which has no other definition.
			Delete(mRegInfo.GetVirtualDef(source));
		else
		{
			// The virtual register is copied to the physical one. Its definition moves up.
			if (!mRegInfo.HasOneUseNoDebug(source) || (mIntervals.GetSingleBlock(interval) == null))
				return false;
			let copy = mRegInfo.UseInstructionsNoDebug(source).First;
			let copyIndex = mIndexes[copy].GetRegSlot();
			let defIndex = mIndexes[mRegInfo.GetVirtualDef(source)].GetRegSlot();
			if (!isConstant)
			{
				// Nothing may read the old value in between.
				for (var inst = mRegInfo.GetVirtualDef(source).NextBundle; inst != copy; inst = inst.NextBundle)
				{
					if (!inst.IsDebugOrPseudoInstr && inst.ReadsRegister(pair.mDest, mRegisterInfo))
						return false;
				}
			}
			mIntervals.RemovePhysRegDefAt(dest, copyIndex);
			Delete(copy);
			for (let unit in mRegisterInfo.GetUnits(dest))
				mIntervals.GetUnit(unit.mUnit).CreateDeadDef(defIndex, mIntervals.mAlloc);
		}
		// The register is not killed where the virtual one was.
		mRegInfo.ClearKillFlags(source);
		return true;
	}

	/// Joins the ranges of a part of both registers. This always works, because the whole registers were checked.
	void JoinSubRanges(LiveRange range, LiveRange other, LaneBitmask lanes, CoalescerPair pair)
	{
		let newValues = scope List<VNInfo>();
		let sourceVals = scope JoinVals(other, pair.mSource, pair.mSourceIndex, lanes, newValues, pair, mIntervals, true, true);
		let destVals = scope JoinVals(range, pair.mDest, pair.mDestIndex, lanes, newValues, pair, mIntervals, true, true);
		if (!destVals.MapValues(sourceVals) || !sourceVals.MapValues(destVals) ||
			!destVals.ResolveConflicts(sourceVals) || !sourceVals.ResolveConflicts(destVals))
			Runtime.FatalError("couldn't join subrange");
		let ends = scope List<SlotIndex>();
		destVals.PruneValues(sourceVals, ends, false);
		sourceVals.PruneValues(destVals, ends, false);
		destVals.RemoveImplicitDefs();
		sourceVals.RemoveImplicitDefs();
		range.Join(other, destVals.Assignments, sourceVals.Assignments, newValues);
		if (!ends.IsEmpty)
			mIntervals.ExtendToIndices(range, ends);
	}

	/// Joins a range with the parts of an interval that have the given lanes.
	void MergeSubRange(LiveInterval interval, LiveRange added, LaneBitmask lanes, CoalescerPair pair, int composedIndex)
	{
		let alloc = mIntervals.mAlloc;
		interval.RefineSubRanges(alloc, lanes, scope (range) =>
			{
				if (range.IsEmpty)
				{
					range.Assign(added, alloc);
					return;
				}
				// Joining changes both ranges, but this one may be needed again.
				let copy = scope LiveRange();
				copy.Assign(added, alloc);
				JoinSubRanges(range, copy, range.mLanes, pair);
			}, mIndexes, mRegisterInfo, composedIndex);
	}

	/// Whether an interval is large and has been joined too often already.
	bool IsHighCost(LiveInterval interval)
	{
		if (interval.mValues.Count < cLargeIntervalSize)
			return false;
		if (mLargeIntervalJoins.TryAdd(interval.mRegister, ?, let count))
			*count = 0;
		if (*count < cLargeIntervalJoins)
		{
			(*count)++;
			return false;
		}
		return true;
	}

	bool JoinVirtual(CoalescerPair pair)
	{
		let source = mIntervals[pair.mSource];
		let dest = mIntervals[pair.mDest];
		let sourceIndex = pair.mSourceIndex, destIndex = pair.mDestIndex;
		let tracksSubRegs = mRegInfo.mTracksSubRegLiveness && pair.mNewClass.mHasDisjunctSubRegs;
		if (IsHighCost(dest) || IsHighCost(source))
			return false;
		let newValues = scope List<VNInfo>();
		let sourceVals = scope JoinVals(source, pair.mSource, sourceIndex, 0, newValues, pair, mIntervals, false, tracksSubRegs);
		let destVals = scope JoinVals(dest, pair.mDest, destIndex, 0, newValues, pair, mIntervals, false, tracksSubRegs);
		if (!destVals.MapValues(sourceVals) || !sourceVals.MapValues(destVals) ||
			!destVals.ResolveConflicts(sourceVals) || !sourceVals.ResolveConflicts(destVals))
			return false;

		// The registers can be joined. From here on everything must work.
		if (source.HasSubRanges || dest.HasSubRanges)
		{
			if (!dest.HasSubRanges)
				dest.CreateSubRange((destIndex == 0) ? pair.mNewClass.mLaneMask : mRegisterInfo.GetLaneMask(destIndex), dest, mIntervals.mAlloc);
			else if (destIndex != 0)
			{
				for (let range in dest.SubRanges)
					range.mLanes = mRegisterInfo.ComposeLaneMask(destIndex, range.mLanes);
			}
			if (!source.HasSubRanges)
				MergeSubRange(dest, source, (sourceIndex == 0) ? pair.mNewClass.mLaneMask : mRegisterInfo.GetLaneMask(sourceIndex), pair, destIndex);
			else
			{
				for (let range in source.SubRanges)
					MergeSubRange(dest, range, mRegisterInfo.ComposeLaneMask(sourceIndex, range.mLanes), pair, destIndex);
			}
			destVals.PruneMainSegments(dest, ref mShrinksMainRange);
			destVals.PruneSubRegValues(dest, ref mShrinkMask);
			sourceVals.PruneSubRegValues(dest, ref mShrinkMask);
		}
		else if (tracksSubRegs && (destIndex == 0) && (sourceIndex != 0))
		{
			dest.CreateSubRange(pair.mNewClass.mLaneMask, dest, mIntervals.mAlloc);
			MergeSubRange(dest, source, mRegisterInfo.GetLaneMask(sourceIndex), pair, destIndex);
			destVals.PruneMainSegments(dest, ref mShrinksMainRange);
			destVals.PruneSubRegValues(dest, ref mShrinkMask);
		}

		// Remove the ranges of values that are overwritten, and then the copies.
		let ends = scope List<SlotIndex>();
		destVals.PruneValues(sourceVals, ends, true);
		sourceVals.PruneValues(destVals, ends, true);
		let toShrink = scope List<Register>();
		destVals.EraseInstrs(mErased, toShrink, dest);
		sourceVals.EraseInstrs(mErased, toShrink);
		while (!toShrink.IsEmpty)
			ShrinkToUses(mIntervals[toShrink.PopBack()]);
		CheckDebugValues(pair.mSource, dest, source, sourceVals);
		CheckDebugValues(pair.mDest, source, dest, destVals);
		UpdateDebugPHIs(pair, source);
		dest.Join(source, destVals.Assignments, sourceVals.Assignments, newValues);
		// Kill flags may be wrong where the other register was live.
		mRegInfo.ClearKillFlags(pair.mDest);
		mRegInfo.ClearKillFlags(pair.mSource);
		if (!ends.IsEmpty)
			mIntervals.ExtendToIndices(dest, ends);
		return true;
	}

	// Debug values

	void CollectDebugValues()
	{
		let pending = scope List<MachineInstr>();
		void Close(SlotIndex index)
		{
			for (let inst in pending)
			{
				let (first, end) = inst.DebugOperandRange;
				for (int i = first; i < end; i++)
				{
					if (!inst[i].IsReg || !inst[i].Reg.IsVirtual)
						continue;
					if (mDebugValues.TryAdd(inst[i].Reg, ?, let list))
						*list = new .();
					(*list).Add((index, inst));
				}
			}
			pending.Clear();
		}
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.IsDebugValue)
					pending.Add(inst);
				else if (!inst.IsDebugOrPseudoInstr)
					// The place of a debug value is that of the next real instruction.
					Close(mIndexes[inst]);
			}
			Close(mIndexes.GetEnd(block));
		}
		for (let list in mDebugValues.Values)
			list.Sort(scope (a, b) => a.mIndex <=> b.mIndex);
	}

	/// Values of PHI instructions, which debug values refer to, move with the register that is joined into another one.
	void UpdateDebugPHIs(CoalescerPair pair, LiveRange source)
	{
		if (!(mRegisterDebugPHIs.GetAndRemove(pair.mSource) case .Ok(let entry)))
			return;
		for (let number in entry.value)
		{
			var position = ref mFunc.mDebugPHIPositions[number];
			if (!source.IsLiveAt(mIndexes.GetStart(position.mBlock)))
				continue;
			// If we're moving between different subregisters, ignore this join. The PHI will not get a location, dropping variable locations.
			if (((pair.mSourceIndex != 0) || (pair.mDestIndex != 0)) && (position.mSubReg != 0) && (position.mSubReg != pair.mSourceIndex))
				continue;
			position.mRegister = pair.mDest;
			if (pair.mSourceIndex != 0)
				position.mSubReg = pair.mSourceIndex;
		}
		if (mRegisterDebugPHIs.TryAdd(pair.mDest, ?, let list))
		{
			*list = entry.value;
			return;
		}
		(*list).AddRange(entry.value);
		delete entry.value;
	}

	/// Makes debug values undefined where the register would have the value of the other one after joining.
	void CheckDebugValues(Register register, LiveRange other, LiveRange range, JoinVals vals)
	{
		if (!mDebugValues.TryGetValue(register, let list))
			return;
		int place = 0;
		for (let (index, inst) in list)
		{
			while ((place < other.mSegments.Count) && (other.mSegments[place].mEnd <= index))
				place++;
			if (place == other.mSegments.Count)
				return;
			if ((index < other.mSegments[place].mStart) || !inst.HasDebugOperandForReg(register))
				continue;
			// Both were live. The value of this register must be the one that remains.
			let own = range.Find(index);
			if (own < range.mSegments.Count)
			{
				let resolution = vals.GetResolution(range.mSegments[own].mValue);
				if ((resolution == .Keep) || (resolution == .Erase))
					continue;
			}
			inst.SetDebugValueUndef();
		}
	}
}
