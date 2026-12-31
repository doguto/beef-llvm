// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LiveIntervals.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// The live ranges of all virtual registers and of the units of physical ones.
/// Not ported are the repair of intervals after arbitrary changes and moves into new bundles, which no pass for X86 needs.
class LiveIntervals
{
	public MachineFunction mFunc;
	public MachineDominatorTree mDominators;
	public SlotIndexes mIndexes;
	MachineRegisterInfo mRegInfo;
	TargetRegisterInfo mRegisterInfo;
	/// Owns the values.
	public BumpAllocator mAlloc = new .(.Ignore) ~ delete _;
	LiveIntervalCalc mCalc = new .() ~ delete _;
	/// By the index of the virtual register. Null if not computed.
	List<LiveInterval> mIntervals = new .() ~ DeleteContainerAndItems!(_);
	/// By unit. Null if not computed.
	List<LiveRange> mUnitRanges = new .() ~ DeleteContainerAndItems!(_);
	/// Where masks clobber registers, in order.
	List<SlotIndex> mMaskSlots = new .() ~ delete _;
	List<uint8*> mMasks = new .() ~ delete _;
	/// Which of the masks are in each block.
	List<(int mStart, int mCount)> mMaskBlocks = new .() ~ delete _;

	public this(MachineFunction func, SlotIndexes indexes, MachineDominatorTree dominators)
	{
		mFunc = func;
		mIndexes = indexes;
		mDominators = dominators;
		mRegInfo = func.mRegInfo;
		mRegisterInfo = func.mRegisterInfo;
		let count = mRegInfo.NumVirtual;
		mIntervals.Resize(count);
		for (int i < count)
		{
			let register = Register.Virtual(i);
			if (mRegInfo.IsUnusedNoDebug(register))
				continue;
			let interval = CreateEmpty(register);
			if (Compute(interval))
			{
				// Dead values have been removed, so that the rest may not be connected any more.
				let parts = scope List<LiveInterval>();
				SplitSeparateComponents(interval, parts);
			}
		}
		ComputeMasks();
		ComputeLiveInUnits();
	}

	void ComputeMasks()
	{
		mMaskBlocks.Resize(mFunc.NumBlockIDs);
		for (let block in mFunc.Blocks)
		{
			let start = mMaskSlots.Count;
			let none = mRegisterInfo.NoPreservedMask;
			// A funclet starts without any registers, and none are left after it. Only a return from one has successors.
			if (block.mIsEHFuncletEntry && (none != null))
			{
				mMaskSlots.Add(mIndexes.GetStart(block));
				mMasks.Add(none);
			}
			for (let inst in block.Instructions)
			{
				for (let operand in ref inst.mOperands)
				{
					if (!operand.IsRegMask)
						continue;
					mMaskSlots.Add(mIndexes.GetIndex(inst).GetRegSlot());
					mMasks.Add(operand.Mask);
				}
			}
			if (block.IsReturnBlock && !block.mSuccessors.IsEmpty && (none != null))
			{
				mMaskSlots.Add(mIndexes.GetIndex(block.LastBundle).GetRegSlot());
				mMasks.Add(none);
			}
			mMaskBlocks[block.mNumber] = (start, mMaskSlots.Count - start);
		}
	}

	/// Units that are live into the entry or into landing pads need a value there. Others are computed on demand.
	void ComputeLiveInUnits()
	{
		mUnitRanges.Resize(mRegisterInfo.NumRegUnits);
		let added = scope List<MCRegUnit>();
		for (let block in mFunc.Blocks)
		{
			// Only blocks of the calling convention may have live-ins before the allocation.
			if (!block.IsEntry && !block.mIsEHPad)
				continue;
			let start = mIndexes.GetStart(block);
			for (let liveIn in block.mLiveIns)
			{
				for (let part in mRegisterInfo.GetUnits(liveIn.mRegister))
				{
					var range = ref mUnitRanges[part.mUnit];
					if (range == null)
					{
						range = new .();
						added.Add(part.mUnit);
					}
					range.CreateDeadDef(start, mAlloc);
				}
			}
		}
		for (let unit in added)
			ComputeUnit(mUnitRanges[unit], unit);
	}

	void ComputeUnit(LiveRange range, MCRegUnit unit)
	{
		ResetCalc();
		// The registers of the unit are those around its roots.
		void ForEach(delegate void(MCRegister register) func)
		{
			for (let root in mRegisterInfo.GetUnitRoots(unit))
			{
				func(root);
				for (let register in mRegisterInfo.SuperRegs(root))
					func(register);
			}
		}
		ForEach(scope (register) => mCalc.CreateDeadDefs(range, register));
		// Of reserved registers only the definitions are known.
		if (!mRegInfo.IsReservedUnit(unit))
			ForEach(scope (register) => mCalc.ExtendToUses(range, register));
	}

	void ResetCalc() => mCalc.Reset(mFunc, mIndexes, mDominators, mAlloc);

	/// Computes an empty interval. Returns whether it may have separate components.
	bool Compute(LiveInterval interval)
	{
		ResetCalc();
		mCalc.Calculate(interval, mRegInfo.ShouldTrackSubRegLiveness(interval.mRegister));
		return ComputeDeadValues(interval, null);
	}

	// Intervals and ranges

	public bool Has(Register register) => (register.VirtualIndex < mIntervals.Count) && (mIntervals[register.VirtualIndex] != null);

	/// The interval of a virtual register, which is computed if that has not been done.
	public LiveInterval this[Register register]
	{
		get
		{
			if (Has(register))
				return mIntervals[register.VirtualIndex];
			let interval = CreateEmpty(register);
			Compute(interval);
			return interval;
		}
	}

	public LiveInterval CreateEmpty(Register register)
	{
		let index = register.VirtualIndex;
		if (index >= mIntervals.Count)
			mIntervals.Resize(Math.Max(index + 1, mRegInfo.NumVirtual));
		delete mIntervals[index];
		return mIntervals[index] = new .(register);
	}

	public LiveInterval GetOrCreateEmpty(Register register) => Has(register) ? mIntervals[register.VirtualIndex] : CreateEmpty(register);

	public void Remove(Register register)
	{
		if (Has(register))
			DeleteAndNullify!(mIntervals[register.VirtualIndex]);
	}

	/// The range of a unit, which is computed if that has not been done.
	public LiveRange GetUnit(MCRegUnit unit)
	{
		if (mUnitRanges[unit] == null)
			ComputeUnit(mUnitRanges[unit] = new .(), unit);
		return mUnitRanges[unit];
	}

	/// The range of a unit if it has been computed, or null.
	public LiveRange GetCachedUnit(MCRegUnit unit) => mUnitRanges[unit];

	public void RemoveUnit(MCRegUnit unit) => DeleteAndNullify!(mUnitRanges[unit]);

	public void RemoveUnits(MCRegister register)
	{
		for (let part in mRegisterInfo.GetUnits(register))
			RemoveUnit(part.mUnit);
	}

	/// Forgets the value that a physical register has at a point.
	public void RemovePhysRegDefAt(MCRegister register, SlotIndex index)
	{
		for (let part in mRegisterInfo.GetUnits(register))
		{
			let range = mUnitRanges[part.mUnit];
			let value = range?.GetValue(index);
			if (value != null)
				range.RemoveValue(value);
		}
	}

	/// Forgets the value that an instruction defines.
	public void RemoveVirtRegDefAt(LiveInterval interval, SlotIndex index)
	{
		let value = interval.GetValue(index);
		if (value != null)
			interval.RemoveValue(value);
		for (let range in interval.SubRanges)
		{
			let part = range.GetValue(index);
			if ((part != null) && (part.mDef.BaseIndex == index.BaseIndex))
				range.RemoveValue(part);
		}
		interval.RemoveEmptySubRanges();
	}

	public bool IsLiveInto(LiveRange range, MachineBasicBlock block) => range.IsLiveAt(mIndexes.GetStart(block));
	public bool IsLiveOutOf(LiveRange range, MachineBasicBlock block) => range.IsLiveAt(mIndexes.GetEnd(block).PrevSlot);

	/// Gives indices to instructions that were inserted between two others, and intervals to the registers they define if all uses are there already.
	/// Null stands for the ends of the block.
	public void InsertRange(MachineBasicBlock block, MachineInstr previous, MachineInstr next, bool computes = true)
	{
		let first = (previous == null) ? block.mFirst : previous.NextBundle;
		for (var inst = first; inst != next; inst = inst.NextBundle)
			mIndexes.Insert(inst);
		if (!computes)
			return;
		for (var inst = first; inst != next; inst = inst.NextBundle)
		{
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsReg && operand.IsDef && operand.Reg.IsVirtual)
					let interval = this[operand.Reg];
			}
		}
	}

	/// Adds a new block with the highest number.
	public void InsertBlock(MachineBasicBlock block)
	{
		mIndexes.InsertBlock(block);
		mMaskBlocks.Add((mMaskSlots.Count, 0));
	}

	/// Adds a value that an instruction defines, and that lives to the end of its block.
	public LiveRange.Segment AddSegmentToEndOfBlock(Register register, MachineInstr start)
	{
		let interval = GetOrCreateEmpty(register);
		let def = mIndexes.GetIndex(start).GetRegSlot();
		let segment = LiveRange.Segment(def, mIndexes.GetEnd(start.mParent), interval.CreateValue(def, mAlloc));
		interval.AddSegment(segment);
		return segment;
	}

	/// The block that contains the whole interval, or null if there is none.
	public MachineBasicBlock GetSingleBlock(LiveInterval interval)
	{
		// The value of a block that comes from the predecessors has the first slot, and so has the end of a block.
		if (interval.Start.IsBlock || interval.End.IsBlock)
			return null;
		let block = mIndexes.GetBlock(interval.Start);
		return (block == mIndexes.GetBlock(interval.End)) ? block : null;
	}

	/// Whether a value goes into one that comes from the predecessors of a block. For blocks with many predecessors this just says yes.
	public bool HasPHIKill(LiveInterval interval, VNInfo value)
	{
		for (let phi in interval.mValues)
		{
			if (phi.IsUnused || !phi.IsPHIDef)
				continue;
			let block = mIndexes.GetBlock(phi.mDef);
			if (block.mPredecessors.Count > 100)
				return true;
			for (let pred in block.mPredecessors)
			{
				if (interval.GetValueBefore(mIndexes.GetEnd(pred)) == value)
					return true;
			}
		}
		return false;
	}

	/// Gives each connected component but the first a new register.
	public void SplitSeparateComponents(LiveInterval interval, List<LiveInterval> parts)
	{
		let classes = scope ConnectedVNInfoEqClasses(this);
		let count = classes.Classify(interval);
		if (count <= 1)
			return;
		for (int i = 1; i < count; i++)
			parts.Add(CreateEmpty(mRegInfo.Clone(interval.mRegister)));
		classes.Distribute(interval, parts, mRegInfo);
	}

	/// Computes the empty range of the whole register from those of its parts.
	public void ConstructMainRange(LiveInterval interval)
	{
		ResetCalc();
		mCalc.ConstructMainRange(interval);
	}

	// Changes of ranges

	typealias WorkList = List<(SlotIndex mIndex, VNInfo mValue)>;

	static void AddDeadDefs(LiveRange range, List<VNInfo> values)
	{
		for (let value in values)
		{
			if (!value.IsUnused)
				range.AddSegment(.(value.mDef, value.mDef.DeadSlot, value));
		}
	}

	/// Makes segments reach the uses in the list with the values they had in the old range.
	void ExtendToUses(LiveRange segments, WorkList workList, LiveRange old)
	{
		let usedPHIs = scope HashSet<VNInfo>();
		let liveOut = scope HashSet<MachineBasicBlock>();
		while (!workList.IsEmpty)
		{
			let (index, value) = workList.PopBack();
			let block = mIndexes.GetBlock(index.PrevSlot);
			let start = mIndexes.GetStart(block);
			if (segments.ExtendInBlock(start, index) != null)
			{
				// The values that come into the block are needed as soon as that of the block is.
				if (!value.IsPHIDef || (value.mDef != start) || !usedPHIs.Add(value))
					continue;
				for (let pred in block.mPredecessors)
				{
					if (!liveOut.Add(pred))
						continue;
					let stop = mIndexes.GetEnd(pred);
					// A predecessor need not have a value.
					let incoming = old.GetValueBefore(stop);
					if (incoming != null)
						workList.Add((stop, incoming));
				}
				continue;
			}
			// The value is live in.
			segments.AddSegment(.(start, index, value));
			for (let pred in block.mPredecessors)
			{
				if (!liveOut.Add(pred))
					continue;
				let stop = mIndexes.GetEnd(pred);
				if (old.GetValueBefore(stop) != null)
					workList.Add((stop, value));
			}
		}
	}

	/// Makes an interval end where its register is not used any more. Instructions that only define dead registers after that go to a list if there is one.
	/// Returns whether the interval may have separate components.
	public bool ShrinkToUses(LiveInterval interval, List<MachineInstr> dead = null)
	{
		let register = interval.mRegister;
		bool hasEmpty = false;
		for (let range in interval.SubRanges)
		{
			ShrinkToUses(range, register);
			hasEmpty |= range.IsEmpty;
		}
		if (hasEmpty)
			interval.RemoveEmptySubRanges();
		let workList = scope WorkList();
		for (let inst in mRegInfo.Instructions(register))
		{
			if (inst.IsDebugInstr || !inst.ReadsVirtual(register))
				continue;
			let index = mIndexes.GetIndex(inst).GetRegSlot();
			let query = interval.Query(index);
			// An instruction that reads a value that does not exist lacks the undef flag.
			if (query.ValueIn == null)
				continue;
			// It may have an early clobber that is tied to the use.
			workList.Add(((query.ValueDefined != null) ? query.ValueDefined.mDef : index, query.ValueIn));
		}
		Shrink(interval, workList);
		return ComputeDeadValues(interval, dead);
	}

	void Shrink(LiveRange range, WorkList workList)
	{
		let shrunk = scope LiveRange();
		AddDeadDefs(shrunk, range.mValues);
		ExtendToUses(shrunk, workList, range);
		Swap!(range.mSegments, shrunk.mSegments);
	}

	public void ShrinkToUses(LiveInterval.SubRange range, Register register)
	{
		let workList = scope WorkList();
		var last = SlotIndex();
		for (let operand in mRegInfo.UsesNoDebug(register))
		{
			if (!operand.ReadsReg)
				continue;
			if ((operand.SubReg != 0) && ((mRegisterInfo.GetLaneMask(operand.SubReg) & range.mLanes) == 0))
				continue;
			let index = mIndexes.GetIndex(operand.mParent).GetRegSlot();
			if (index == last)
				continue;
			last = index;
			let query = range.Query(index);
			// The lanes need not have a value if only others do.
			if (query.ValueIn != null)
				workList.Add(((query.ValueDefined != null) ? query.ValueDefined.mDef : index, query.ValueIn));
		}
		Shrink(range, workList);
		// Values at the start of a block that nothing uses.
		for (let value in range.mValues)
		{
			if (value.IsUnused || !value.IsPHIDef)
				continue;
			let place = range.FindContaining(value.mDef);
			if (range.mSegments[place].mEnd != value.mDef.DeadSlot)
				continue;
			value.MarkUnused();
			range.RemoveSegment(place);
		}
	}

	/// Sets the flags of dead definitions, and removes dead values at the start of blocks. Returns whether there were any, so that the interval may have separate components.
	bool ComputeDeadValues(LiveInterval interval, List<MachineInstr> dead)
	{
		let register = interval.mRegister;
		let tracksSubRegs = mRegInfo.ShouldTrackSubRegLiveness(register);
		bool found = false;
		for (let value in interval.mValues)
		{
			if (value.IsUnused)
				continue;
			let def = value.mDef;
			let place = interval.FindContaining(def);
			// A definition of a part reads nothing if there is no value before it.
			if (tracksSubRegs && ((place == 0) || (interval.mSegments[place - 1].mEnd < def)) && !value.IsPHIDef)
				mIndexes.GetInstr(def).SetDefReadUndef(register);
			if (interval.mSegments[place].mEnd != def.DeadSlot)
				continue;
			if (value.IsPHIDef)
			{
				value.MarkUnused();
				interval.RemoveSegment(place);
			}
			else
			{
				let inst = mIndexes.GetInstr(def);
				inst.AddRegisterDead(register, mRegisterInfo);
				if ((dead != null) && inst.AllDefsAreDead)
					dead.Add(inst);
			}
			found = true;
		}
		return found;
	}

	/// Makes a range reach points, with new values where different ones meet. The register is undefined after some points.
	public void ExtendToIndices(LiveRange range, Span<SlotIndex> indices, Span<SlotIndex> undefs = default)
	{
		ResetCalc();
		for (let index in indices)
			mCalc.Extend(range, index, .None, undefs);
	}

	/// Removes the value at a point from there to all places that it reaches. The ends of what was removed go to a list, for use with ExtendToIndices.
	public void PruneValue(LiveRange range, SlotIndex kill, List<SlotIndex> ends)
	{
		let query = range.Query(kill);
		let value = query.ValueOutOrDead ?? query.ValueIn;
		if (value == null)
			return;
		let block = mIndexes.GetBlock(kill);
		let blockEnd = mIndexes.GetEnd(block);
		// Not live out.
		if (query.End < blockEnd)
		{
			range.RemoveSegment(kill, query.End);
			ends?.Add(query.End);
			return;
		}
		range.RemoveSegment(kill, blockEnd);
		ends?.Add(blockEnd);
		// Depth first through all blocks into which the value is live.
		let visited = scope HashSet<MachineBasicBlock>();
		let stack = scope List<(MachineBasicBlock mBlock, int mNext)>();
		stack.Add((block, 0));
		while (!stack.IsEmpty)
		{
			let (from, next) = stack.Back;
			if (next == from.mSuccessors.Count)
			{
				stack.PopBack();
				continue;
			}
			stack.Back.mNext++;
			let succ = from.mSuccessors[next];
			if (!visited.Add(succ))
				continue;
			let (start, end) = mIndexes.GetRange(succ);
			let atStart = range.Query(start);
			if (atStart.ValueIn != value)
				continue;
			let stop = SlotIndex.Min(atStart.End, end);
			range.RemoveSegment(start, stop);
			ends?.Add(stop);
			if (stop == end)
				stack.Add((succ, 0));
		}
	}

	// Masks of calls

	public Span<SlotIndex> MaskSlots => mMaskSlots;
	public Span<uint8*> Masks => mMasks;
	public Span<SlotIndex> GetMaskSlots(MachineBasicBlock block) => MaskSlots.Slice(mMaskBlocks[block.mNumber].mStart, mMaskBlocks[block.mNumber].mCount);
	public Span<uint8*> GetMasks(MachineBasicBlock block) => Masks.Slice(mMaskBlocks[block.mNumber].mStart, mMaskBlocks[block.mNumber].mCount);

	/// Finds the registers that no mask clobbers while the interval is live. Returns false if there are no masks, and leaves the registers alone then.
	public bool CheckMaskInterference(LiveInterval interval, BitVector usable)
	{
		if (interval.IsEmpty)
			return false;
		// Most intervals are in one block.
		let block = GetSingleBlock(interval);
		let slots = (block != null) ? GetMaskSlots(block) : MaskSlots;
		let masks = (block != null) ? GetMasks(block) : Masks;
		int low = 0, high = slots.Length;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (slots[middle] < interval.Start)
				low = middle + 1;
			else
				high = middle;
		}
		var slot = low;
		if (slot == slots.Length)
			return false;
		bool found = false;
		void AddMask(uint8* mask)
		{
			if (!found)
			{
				usable.Resize(mRegisterInfo.NumRegisters);
				usable.AddAll();
				found = true;
			}
			for (let register in usable)
			{
				if (MachineOperand.Clobbers(mask, (.)register))
					usable.Remove(register);
			}
		}
		int place = 0;
		while (true)
		{
			// The slot is not before the segment.
			while (slots[slot] < interval.mSegments[place].mEnd)
			{
				AddMask(masks[slot]);
				if (++slot == slots.Length)
					return found;
			}
			// The value is live into the instruction that has the mask but not through it. Only statepoints are different.
			if (slots[slot] == interval.mSegments[place].mEnd)
			{
				let inst = mIndexes.GetInstr(slots[slot]);
				if ((inst != null) && HasLiveThroughUse(inst, interval.mRegister))
					AddMask(masks[slot++]);
			}
			if ((++place == interval.mSegments.Count) || (slot == slots.Length) || (slots[slot] > interval.End))
				return found;
			while (interval.mSegments[place].mEnd < slots[slot])
				place++;
			while (slots[slot] < interval.mSegments[place].mStart)
			{
				if (++slot == slots.Length)
					return found;
			}
		}
	}

	/// Whether an instruction needs a value after what it calls has overwritten registers, although it ends there. So it is for what statepoints deoptimize with.
	static bool HasLiveThroughUse(MachineInstr inst, Register register)
	{
		if (inst.Opcode != TargetOpcode.STATEPOINT)
			return false;
		let opers = StatepointOpers(inst);
		if ((opers.Flags & StatepointFlags.cDeoptLiveIn) != 0)
			return false;
		let end = opers.GCPointerCountIndex;
		for (int i = opers.DeoptCountIndex; i < end; i++)
		{
			if (inst[i].IsReg && (inst[i].Reg == register))
				return true;
		}
		return false;
	}

	// Moves of instructions

	/// Updates everything after an instruction has been moved within its block. updateFlags is for when kill flags are to be right after it.
	public void HandleMove(MachineInstr inst, bool updateFlags = false)
	{
		let old = mIndexes.GetIndex(inst);
		mIndexes.Remove(inst);
		let index = mIndexes.Insert(inst);
		let mover = scope InstrMover(this, old, index, updateFlags);
		mover.Update(inst);
	}

	/// Changes live ranges for an instruction that has a new index.
	class InstrMover
	{
		LiveIntervals mIntervals;
		SlotIndex mOld;
		SlotIndex mNew;
		HashSet<LiveRange> mUpdated = new .() ~ delete _;
		bool mUpdateFlags;

		public this(LiveIntervals intervals, SlotIndex old, SlotIndex index, bool updateFlags)
		{
			mIntervals = intervals;
			mOld = old;
			mNew = index;
			mUpdateFlags = updateFlags;
		}

		public void Update(MachineInstr inst)
		{
			let registerInfo = mIntervals.mRegisterInfo;
			let regInfo = mIntervals.mRegInfo;
			bool hasMask = false;
			for (var operand in ref inst.mOperands)
			{
				hasMask |= operand.IsRegMask;
				if (!operand.IsReg)
					continue;
				if (operand.IsUse)
				{
					if (!operand.ReadsReg)
						continue;
					// The flag may move to another instruction.
					operand.IsKill = false;
				}
				let register = operand.Reg;
				if (!register.IsValid)
					continue;
				if (!register.IsVirtual)
				{
					for (let part in registerInfo.GetUnits(register.Physical))
					{
						// Without a range that has been computed there is nothing to update, but kill flags need one.
						let range = (mUpdateFlags && !regInfo.IsReservedUnit(part.mUnit)) ? mIntervals.GetUnit(part.mUnit) : mIntervals.GetCachedUnit(part.mUnit);
						if (range != null)
							UpdateRange(range, .None, part.mUnit, 0);
					}
					continue;
				}
				let interval = mIntervals[register];
				if (!interval.HasSubRanges)
				{
					UpdateRange(interval, register, 0, 0);
					continue;
				}
				let lanes = (operand.SubReg != 0) ? registerInfo.GetLaneMask(operand.SubReg) : regInfo.GetMaxLaneMask(register);
				for (let range in interval.SubRanges)
				{
					if ((range.mLanes & lanes) != 0)
						UpdateRange(range, register, 0, range.mLanes);
				}
				UpdateRange(interval, register, 0, 0);
				// If the main range has a hole that a sub range does not have, it is made again.
				for (let range in interval.SubRanges)
				{
					if (((range.mLanes & lanes) == 0) || interval.Covers(range))
						continue;
					interval.Clear();
					mIntervals.ConstructMainRange(interval);
					break;
				}
			}
			if (hasMask)
			{
				let slot = mIntervals.mMaskSlots.IndexOf(mOld.GetRegSlot());
				mIntervals.mMaskSlots[slot] = mNew.GetRegSlot();
			}
		}

		void UpdateRange(LiveRange range, Register register, MCRegUnit unit, LaneBitmask lanes)
		{
			if (!mUpdated.Add(range))
				return;
			if (SlotIndex.IsEarlierInstr(mOld, mNew))
				MoveDown(range);
			else
				MoveUp(range, register, unit, lanes);
		}

		/// Copies segments within the list, where the places may overlap.
		static void Copy(List<LiveRange.Segment> segments, int first, int end, int dest)
		{
			if (dest < first)
			{
				for (int i = first; i < end; i++)
					segments[dest + i - first] = segments[i];
			}
			else
			{
				for (int i = end - 1; i >= first; i--)
					segments[dest + i - first] = segments[i];
			}
		}

		void MoveDown(LiveRange range)
		{
			let segments = range.mSegments;
			let count = segments.Count;
			let oldIn = range.Find(mOld.BaseIndex);
			// Nothing at the old place.
			if ((oldIn == count) || SlotIndex.IsEarlierInstr(mOld, segments[oldIn].mStart))
				return;
			int oldOut;
			if (SlotIndex.IsEarlierInstr(segments[oldIn].mStart, mOld))
			{
				// A value comes in. If it lives beyond the new place, nothing changes.
				if (SlotIndex.IsEarlierEqualInstr(mNew, segments[oldIn].mEnd))
					return;
				// The instruction becomes the last user.
				let killInst = mIntervals.mIndexes.GetInstr(segments[oldIn].mEnd);
				if (killInst != null)
				{
					for (var inst = killInst.BundleStart; inst != null; inst = inst.IsBundledWithSucc ? inst.mNext : null)
					{
						for (var operand in ref inst.mOperands)
						{
							if (operand.IsReg && operand.IsUse)
								operand.IsKill = false;
						}
					}
				}
				// Another definition may come before the new place, when only some lanes are used or the register is reserved.
				let next = oldIn + 1;
				if ((next != count) && !SlotIndex.IsSameInstr(mOld, segments[next].mStart) && SlotIndex.IsEarlierInstr(segments[next].mStart, mNew))
				{
					let newIn = range.AdvanceTo(next, mNew.BaseIndex);
					if ((newIn == count) || !SlotIndex.IsEarlierInstr(segments[newIn].mStart, mNew))
						segments[newIn - 1].mEnd = mNew.GetRegSlot();
					segments[oldIn].mEnd = segments[next].mStart;
					return;
				}
				let isKill = SlotIndex.IsSameInstr(mOld, segments[oldIn].mEnd);
				segments[oldIn].mEnd = mNew.GetRegSlot(segments[oldIn].mEnd.IsEarlyClobber);
				if (!isKill)
					return;
				oldOut = next;
				if ((oldOut == count) || !SlotIndex.IsSameInstr(mOld, segments[oldOut].mStart))
					return;
			}
			else
				oldOut = oldIn;

			// The instruction defines a value.
			let oldValue = segments[oldOut].mValue;
			let newDef = mNew.GetRegSlot(segments[oldOut].mStart.IsEarlyClobber);
			if (SlotIndex.IsEarlierInstr(newDef, segments[oldOut].mEnd))
			{
				oldValue.mDef = segments[oldOut].mStart = newDef;
				return;
			}
			// The first segment that ends after the new place.
			let after = range.AdvanceTo(oldOut, mNew.GetRegSlot());
			if (!segments[oldOut].mEnd.IsDead && SlotIndex.IsEarlierInstr(segments[oldOut].mEnd, newDef))
			{
				// The value was used before the new place, by definitions of parts. One of the segments next to it takes the place of this one.
				VNInfo defValue = oldValue;
				if ((oldOut != 0) && !SlotIndex.IsEarlierInstr(segments[oldOut - 1].mEnd, segments[oldOut].mStart))
					segments[oldOut - 1].mEnd = segments[oldOut].mEnd;
				else
				{
					segments[oldOut + 1].mStart = segments[oldOut].mEnd;
					segments[oldOut + 1].mValue.mDef = segments[oldOut + 1].mStart;
				}
				if (after == count)
				{
					Copy(segments, oldOut + 1, count, oldOut);
					segments[count - 1] = .(newDef, newDef.DeadSlot, defValue);
					defValue.mDef = newDef;
					segments[count - 2].mEnd = newDef;
					return;
				}
				Copy(segments, oldOut + 1, after + 1, oldOut);
				let prev = after - 1;
				if (SlotIndex.IsEarlierInstr(segments[prev].mStart, newDef))
				{
					// The new place is within a segment, which is split.
					segments[after] = .(newDef, segments[prev].mEnd, segments[prev].mValue);
					segments[prev].mValue.mDef = newDef;
					segments[prev] = .(segments[prev].mStart, newDef, defValue);
					defValue.mDef = segments[prev].mStart;
				}
				else
				{
					// In a hole, from which the value lives to the next segment.
					segments[prev] = .(newDef, segments[after].mStart, defValue);
					defValue.mDef = newDef;
				}
				return;
			}
			if ((after != count) && SlotIndex.IsSameInstr(segments[after].mStart, newDef))
			{
				// There is another definition at the new place.
				range.RemoveValue(oldValue);
				return;
			}
			// A dead definition.
			Copy(segments, oldOut + 1, after, oldOut);
			oldValue.mDef = newDef;
			segments[after - 1] = .(newDef, newDef.DeadSlot, oldValue);
		}

		void MoveUp(LiveRange range, Register register, MCRegUnit unit, LaneBitmask lanes)
		{
			let segments = range.mSegments;
			let count = segments.Count;
			var oldIn = range.Find(mOld.BaseIndex);
			if ((oldIn == count) || SlotIndex.IsEarlierInstr(mOld, segments[oldIn].mStart))
				return;
			int oldOut;
			if (SlotIndex.IsEarlierInstr(segments[oldIn].mStart, mOld))
			{
				// If the value that comes in lives on, nothing changes.
				if (!SlotIndex.IsSameInstr(mOld, segments[oldIn].mEnd))
					return;
				// It now ends at the last use before the old place.
				let before = SlotIndex.Max(segments[oldIn].mStart.DeadSlot, mNew.GetRegSlot(segments[oldIn].mEnd.IsEarlyClobber));
				segments[oldIn].mEnd = FindLastUseBefore(before, register, unit, lanes);
				oldOut = oldIn + 1;
				if ((oldOut == count) || !SlotIndex.IsSameInstr(mOld, segments[oldOut].mStart))
					return;
			}
			else
			{
				oldOut = oldIn;
				oldIn = (oldOut != 0) ? oldOut - 1 : count;
			}

			// The instruction defines a value.
			var oldValue = segments[oldOut].mValue;
			let isDead = segments[oldOut].mEnd.IsDead;
			let newDef = mNew.GetRegSlot(segments[oldOut].mStart.IsEarlyClobber);
			let newOut = range.Find(mNew.GetRegSlot());
			if (SlotIndex.IsSameInstr(segments[newOut].mStart, mNew))
			{
				// There is another definition at the new place.
				if (isDead)
					range.RemoveValue(oldValue);
				else
				{
					oldValue.mDef = segments[oldOut].mStart = newDef;
					range.RemoveValue(segments[newOut].mValue);
				}
				return;
			}
			if (!isDead)
			{
				if ((oldIn == count) || !SlotIndex.IsEarlierInstr(newDef, segments[oldIn].mStart))
				{
					oldValue.mDef = segments[oldOut].mStart = newDef;
					// The definition may now be within the value before it.
					if ((oldIn != count) && SlotIndex.IsEarlierInstr(mNew, segments[oldIn].mEnd))
						segments[oldIn].mEnd = newDef;
					return;
				}
				// The definition moves over the one before it, so that the values of both have to be changed.
				oldValue = segments[oldIn].mValue;
				var end = segments[newOut + 1].mEnd;
				if ((oldIn != 0) && SlotIndex.IsEarlierInstr(mNew, segments[oldIn - 1].mEnd))
					// The segment at the new place is split.
					end = SlotIndex.Min(segments[oldIn].mStart, segments[newOut + 1].mStart);
				// The segment of the old definition now starts at the one before.
				segments[oldOut].mValue.mDef = segments[oldIn].mStart;
				segments[oldOut].mStart = segments[oldIn].mStart;
				Copy(segments, newOut, oldIn, newOut + 1);
				let next = newOut + 1;
				if (SlotIndex.IsEarlierInstr(segments[next].mStart, mNew))
				{
					segments[newOut] = .(segments[next].mStart, newDef, segments[next].mValue);
					segments[next] = .(newDef, end, oldValue);
					oldValue.mDef = newDef;
				}
				else
				{
					segments[newOut] = .(newDef, segments[next].mStart, oldValue);
					oldValue.mDef = newDef;
				}
				return;
			}
			if ((oldIn != count) && SlotIndex.IsEarlierInstr(segments[newOut].mStart, mNew) && SlotIndex.IsEarlierInstr(mNew, segments[newOut].mEnd))
			{
				// A dead definition of a part moves into a segment, which it splits. It is not dead there.
				Copy(segments, newOut, oldOut, newOut + 1);
				segments[newOut] = .(segments[newOut].mStart, newDef.GetRegSlot(), segments[newOut].mValue);
				segments[newOut + 1] = .(newDef.GetRegSlot(), segments[newOut + 1].mEnd, oldValue);
				oldValue.mDef = newDef;
				for (int i = newOut + 2; i <= oldOut; i++)
					segments[i].mValue = oldValue;
				let first = mIntervals.mIndexes.GetInstr(mNew);
				for (var inst = first; inst != null; inst = inst.IsBundledWithSucc ? inst.mNext : null)
				{
					for (var operand in ref inst.mOperands)
					{
						if (operand.IsReg && !operand.IsUse)
							operand.IsDead = false;
					}
				}
				return;
			}
			// A dead definition.
			Copy(segments, newOut, oldOut, newOut + 1);
			oldValue.mDef = newDef;
			segments[newOut] = .(newDef, newDef.DeadSlot, oldValue);
		}

		/// The last use before the old place, or the given point if there is none after it.
		SlotIndex FindLastUseBefore(SlotIndex before, Register register, MCRegUnit unit, LaneBitmask lanes)
		{
			let indexes = mIntervals.mIndexes;
			let registerInfo = mIntervals.mRegisterInfo;
			if (register.IsVirtual)
			{
				var last = before;
				for (let operand in mIntervals.mRegInfo.UsesNoDebug(register))
				{
					if (operand.IsUndef || ((operand.SubReg != 0) && (lanes != 0) && ((registerInfo.GetLaneMask(operand.SubReg) & lanes) == 0)))
						continue;
					let index = indexes.GetIndex(operand.mParent);
					if ((index > last) && (index < mOld))
						last = index.GetRegSlot();
				}
				return last;
			}
			// The lists of physical registers can be very long, so go through the instructions.
			let block = indexes.GetBlock(before);
			var inst = indexes.GetInstr(indexes.GetNextNonNullIndex(mOld));
			if (inst?.mParent != block)
				inst = null;
			for (inst = block.GetPrevious(inst); inst != null; inst = inst.PrevBundle)
			{
				if (inst.IsDebugOrPseudoInstr)
					continue;
				let index = indexes.GetIndex(inst);
				if (!SlotIndex.IsEarlierInstr(before, index))
					return before;
				for (var part = inst; part != null; part = part.IsBundledWithSucc ? part.mNext : null)
				{
					for (let operand in ref part.mOperands)
					{
						if (operand.IsReg && !operand.IsUndef && operand.Reg.IsPhysical && registerInfo.HasUnit(operand.Reg.Physical, unit))
							return index.GetRegSlot();
					}
				}
			}
			return before;
		}
	}

	/// What upstream prints for print<live-intervals>.
	public override void ToString(String strBuffer)
	{
		strBuffer.Append("********** INTERVALS **********\n");
		for (let range in mUnitRanges)
		{
			if (range == null)
				continue;
			mRegisterInfo.PrintUnit((.)@range.Index, strBuffer);
			strBuffer.AppendF($" {range}\n");
		}
		for (let interval in mIntervals)
		{
			if (interval != null)
				strBuffer.AppendF($"{interval}\n");
		}
		strBuffer.Append("RegMasks:");
		for (let slot in mMaskSlots)
			strBuffer.AppendF($" {slot}");
		strBuffer.Append('\n');
	}
}
