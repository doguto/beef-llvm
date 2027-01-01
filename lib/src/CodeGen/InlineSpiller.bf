// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/InlineSpiller.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Puts registers into memory. Each use gets a tiny register of its own, or uses the memory directly.
class InlineSpiller
{
	typealias Operand = (MachineInstr mInst, int mOperand);

	MachineFunction mFunc;
	MachineRegisterInfo mRegInfo;
	TargetInstrInfo mInstrInfo;
	TargetRegisterInfo mRegisterInfo;
	LiveIntervals mIntervals;
	LiveStacks mStacks;
	VirtRegMap mMap;
	LiveRegMatrix mMatrix;
	VirtRegAuxInfo mWeights;
	SpillHoister mHoister ~ delete _;

	// For the current register

	LiveRangeEdit mEdit;
	AllocationOrder mOrder;
	LiveInterval mSlotInterval;
	int mSlot;
	Register mOriginal;
	/// The register, and tiny ones that are connected to it by copies and that also go into the slot.
	List<Register> mSpilled = new .() ~ delete _;
	/// Registers whose values were all computed again.
	List<Register> mReplaced = new .() ~ delete _;
	/// Copies between these.
	HashSet<MachineInstr> mInnerCopies = new .() ~ delete _;
	/// Values that are needed after computing others again.
	HashSet<VNInfo> mUsedValues = new .() ~ delete _;
	List<MachineInstr> mDead = new .() ~ delete _;

	public this(MachineFunction func, LiveIntervals intervals, LiveStacks stacks, MachineDominatorTree dominators,
		MachineBlockFrequencyInfo frequencies, VirtRegMap map, VirtRegAuxInfo weights, LiveRegMatrix matrix)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mInstrInfo = func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mIntervals = intervals;
		mStacks = stacks;
		mMap = map;
		mWeights = weights;
		mMatrix = matrix;
		mHoister = new .(func, intervals, stacks, dominators, frequencies, map);
	}

	/// Spills the parent of the edit, which gets the new registers.
	public void Spill(LiveRangeEdit edit, AllocationOrder order)
	{
		mEdit = edit;
		mOrder = order;
		let register = edit.mParent.mRegister;
		mOriginal = mMap.GetOriginal(register);
		mSlot = mMap.GetStackSlot(mOriginal);
		mSlotInterval = null;
		Runtime.Assert(edit.mParent.IsSpillable, "attempting to spill already spilled value");
		CollectRegisters();
		RematerializeAll();
		if (!mSpilled.IsEmpty)
			SpillAll();
		edit.CalculateClassesAndHints(mWeights);
	}

	/// Called when all registers have been allocated.
	public void PostOptimize() => mHoister.HoistAll();

	/// The other register if an instruction copies the register from or to one, or none.
	Register GetCopied(MachineInstr inst, Register register)
	{
		if (inst.IsBundled)
			CodeGenError.Fatal("spilling registers in bundles is not supported yet");
		if (!mInstrInfo.IsCopyInstr(inst) || (inst[0].SubReg != inst[1].SubReg))
			return .None;
		return (inst[0].Reg == register) ? inst[1].Reg : (inst[1].Reg == register) ? inst[0].Reg : .None;
	}

	bool IsSibling(Register register) => register.IsVirtual && (mMap.GetOriginal(register) == mOriginal);

	/// Whether an instruction reads the register from the slot, or writes it to the slot.
	bool IsSlotAccess(MachineInstr inst, Register register, out bool isLoad)
	{
		var loaded = mInstrInfo.IsLoadFromStackSlot(inst, var slot);
		isLoad = loaded.IsValid;
		if (!isLoad)
			loaded = mInstrInfo.IsStoreToStackSlot(inst, out slot);
		return (loaded == register) && (slot == mSlot);
	}

	/// Whether a register only connects one instruction to the spilled register.
	bool IsSnippet(LiveInterval interval)
	{
		if (mIntervals.GetSingleBlock(interval) == null)
			return false;
		// Values that statepoints define do not count, since these fold the spills into their operands.
		int valueCount = interval.mValues.Count;
		for (let value in interval.mValues)
		{
			if (mIntervals.mIndexes.GetInstr(value.mDef)?.Opcode == TargetOpcode.STATEPOINT)
				valueCount--;
		}
		if (valueCount > 2)
			return false;
		MachineInstr user = null;
		for (let inst in mRegInfo.InstructionsNoDebug(interval.mRegister))
		{
			if (GetCopied(inst, mEdit.mParent.mRegister).IsValid || IsSlotAccess(inst, interval.mRegister, ?) ||
				StatepointOpers.IsFoldable(inst, interval.mRegister))
				continue;
			if ((user != null) && (inst != user))
				return false;
			user = inst;
		}
		return true;
	}

	/// What the last call of Spill did.
	public Span<Register> Spilled => mSpilled;
	public Span<Register> Replaced => mReplaced;

	void CollectRegisters()
	{
		let register = mEdit.mParent.mRegister;
		mSpilled.Clear();
		mReplaced.Clear();
		mSpilled.Add(register);
		mInnerCopies.Clear();
		// Only registers that have been split have siblings.
		if (mOriginal == register)
			return;
		for (let inst in mRegInfo.Instructions(register))
		{
			let copied = GetCopied(inst, register);
			if (!IsSibling(copied) || !IsSnippet(mIntervals[copied]))
				continue;
			mInnerCopies.Add(inst);
			if (!mSpilled.Contains(copied))
				mSpilled.Add(copied);
		}
	}

	/// If the source of a copy to the spilled register ends there, stores the source directly after its definition in the same block.
	bool HoistInBlock(LiveInterval interval, MachineInstr copy)
	{
		let index = mIntervals.mIndexes[copy];
		let source = mIntervals[copy[1].Reg];
		let value = source.GetValue(index);
		let block = mIntervals.mIndexes.GetBlock(value.mDef);
		if ((block != copy.mParent) || !source.Query(index).IsKill)
			return false;
		// The slot has the value from its definition on.
		let original = mIntervals[mOriginal];
		mSlotInterval.MergeValue(original, original.GetValue(index), mSlotInterval.mValues[0]);
		EliminateRedundantStores(source, value);
		let before = value.IsPHIDef ? block.SkipPHIsLabelsAndDebug(block.mFirst, source.mRegister) : mIntervals.mIndexes.GetInstr(value.mDef).NextBundle;
		let previous = block.GetPrevious(before);
		mInstrInfo.StoreRegToStackSlot(block, before, source.mRegister, false, mSlot, mRegInfo.GetClass(source.mRegister), .None);
		mIntervals.InsertRange(block, previous, before);
		let store = block.GetPrevious(before);
		if (store.PrevBundle == previous)
			mHoister.Add(store, mSlot, mOriginal);
		return true;
	}

	/// Removes stores of a value to the slot, and of copies of it, since the slot has it already.
	void EliminateRedundantStores(LiveInterval interval, VNInfo value)
	{
		let todo = scope List<(LiveInterval mInterval, VNInfo mValue)>();
		todo.Add((interval, value));
		while (!todo.IsEmpty)
		{
			let (current, currentValue) = todo.PopBack();
			let register = current.mRegister;
			if (mSpilled.Contains(register))
				continue;
			mSlotInterval.MergeValue(current, currentValue, mSlotInterval.mValues[0]);
			for (let inst in mRegInfo.UseInstructionsNoDebug(register))
			{
				if (!inst.MayStore && !mInstrInfo.IsCopyInstr(inst))
					continue;
				let index = mIntervals.mIndexes[inst];
				if (current.GetValue(index) != currentValue)
					continue;
				let copied = GetCopied(inst, register);
				if (copied.IsValid)
				{
					if (IsSibling(copied))
					{
						let copyInterval = mIntervals[copied];
						todo.Add((copyInterval, copyInterval.GetValue(index.GetRegSlot())));
					}
					continue;
				}
				if ((mInstrInfo.IsStoreToStackSlot(inst, let slot) == register) && (slot == mSlot))
				{
					// The instruction is removed later.
					inst.mDesc = mInstrInfo.Get(TargetOpcode.KILL);
					mDead.Add(inst);
					mHoister.Remove(inst, mSlot);
				}
			}
		}
	}

	/// Remembers that a value and all from which it can come are needed in the slot.
	void MarkUsed(LiveInterval interval, VNInfo value)
	{
		let todo = scope List<(LiveInterval mInterval, VNInfo mValue)>();
		todo.Add((interval, value));
		while (!todo.IsEmpty)
		{
			let (current, currentValue) = todo.PopBack();
			if (!mUsedValues.Add(currentValue))
				continue;
			if (currentValue.IsPHIDef)
			{
				for (let pred in mIntervals.mIndexes.GetBlock(currentValue.mDef).mPredecessors)
				{
					let incoming = current.GetValueBefore(mIntervals.mIndexes.GetEnd(pred));
					if (incoming != null)
						todo.Add((current, incoming));
				}
				continue;
			}
			let inst = mIntervals.mIndexes.GetInstr(currentValue.mDef);
			if (!mInnerCopies.Contains(inst))
				continue;
			let source = mIntervals[inst[1].Reg];
			todo.Add((source, source.GetValue(currentValue.mDef.GetRegSlot(true))));
		}
	}

	/// Whether some register is free just before an instruction.
	bool HasFreeRegister(MachineInstr inst)
	{
		let use = mIntervals.mIndexes[inst].GetRegSlot(true);
		if (mOrder == null)
			return false;
		for (let physical in mOrder)
		{
			if (!mMatrix.Check(use.PrevSlot, use, physical))
				return true;
		}
		return false;
	}

	/// Whether the registers for values that are computed again can always be assigned. Statepoints may have more operands than there are registers.
	bool CanGuaranteeAssignment(Register register, MachineInstr inst)
	{
		if ((inst.Opcode != TargetOpcode.STATEPOINT) || !mFunc.TargetMachine.mOptions.mRestrictStatepointRemat)
			return true;
		// For STATEPOINTs we allow re-materialization for fixed arguments only hoping that number of physical registers is enough to cover all fixed arguments.
		for (int i = StatepointOpers(inst).VariableIndex; i < inst.NumOperands; i++)
		{
			if (inst[i].IsReg && (inst[i].Reg == register))
				return false;
		}
		return true;
	}

	/// Computes the value for an instruction again in front of it. Returns whether that was possible.
	bool RematerializeFor(LiveInterval interval, MachineInstr inst)
	{
		let register = interval.mRegister;
		let operands = scope List<Operand>();
		let info = VirtRegInfo(inst, register, operands);
		if (!info.mReads)
			return false;
		let use = mIntervals.mIndexes[inst].GetRegSlot(true);
		let value = interval.GetValue(use.BaseIndex);
		if (value == null)
		{
			for (var operand in ref inst.mOperands)
			{
				if (operand.IsReg && operand.IsUse && (operand.Reg == register))
					operand.IsUndef = true;
			}
			return true;
		}
		if (mInnerCopies.Contains(inst))
			return false;
		let def = mIntervals.mIndexes.GetInstr(mIntervals[mOriginal].GetValue(use).mDef);
		// An operand that is tied to a definition must have the old register.
		if ((def == null) || !mEdit.CanRematerializeAt(def, use) || info.mTied)
		{
			MarkUsed(interval, value);
			return false;
		}
		if (def.CanFoldAsLoad && (def.MayLoad || !HasFreeRegister(inst)) && FoldMemoryOperand(operands, def))
		{
			mEdit.MarkRematerialized(value);
			return true;
		}
		// If we can't guarantee that we'll be able to actually assign the new vreg, we can't remat.
		if (!CanGuaranteeAssignment(register, inst))
		{
			MarkUsed(interval, value);
			return false;
		}
		let created = mEdit.CreateFrom(mOriginal);
		mRegInfo.ConstrainClass(created, mRegInfo.GetClass(register));
		let index = mEdit.RematerializeAt(inst.mParent, inst, created, value, def);
		mIntervals.mIndexes.GetInstr(index).mDebugLoc = inst.mDebugLoc;
		for (let (user, i) in operands)
		{
			var operand = ref user[i];
			if (operand.IsUse)
			{
				operand.Reg = created;
				operand.IsKill = true;
			}
		}
		return true;
	}

	/// Computes values again where that is possible.
	void RematerializeAll()
	{
		mUsedValues.Clear();
		bool changed = false;
		for (let register in mSpilled)
		{
			let interval = mIntervals[register];
			for (let inst in mRegInfo.Instructions(register))
				changed |= RematerializeFor(interval, inst);
		}
		if (!changed)
			return;
		// Remove values that are not used any more.
		for (let register in mSpilled)
		{
			for (let value in mIntervals[register].mValues)
			{
				if (value.IsUnused || value.IsPHIDef || mUsedValues.Contains(value))
					continue;
				let inst = mIntervals.mIndexes.GetInstr(value.mDef);
				inst.AddRegisterDead(register, mRegisterInfo);
				if (inst.AllDefsAreDead)
					mDead.Add(inst);
			}
		}
		if (mDead.IsEmpty)
			return;
		mEdit.EliminateDeadDefs(mDead, mSpilled);
		int count = 0;
		for (let register in mSpilled)
		{
			if (mRegInfo.IsUnusedNoDebug(register))
			{
				mReplaced.Add(register);
				mEdit.EraseRegister(register);
			}
			else
				mSpilled[count++] = register;
		}
		mSpilled.Resize(count);
	}

	/// Has an instruction use the slot, or do a load itself, in place of a register.
	bool FoldMemoryOperand(List<Operand> operands, MachineInstr load = null)
	{
		if (operands.IsEmpty)
			return false;
		let inst = operands[0].mInst;
		if ((operands.Back.mInst != inst) || inst.IsBundled)
			return false;
		let isCopy = mInstrInfo.IsCopyInstr(inst);
		// For a statepoint, the use is folded and the definition that is tied to it goes, whose uses get loads. For that both must not be tied.
		let isStatepoint = inst.Opcode == TargetOpcode.STATEPOINT;
		Register implicitRegister = .None;
		let toFold = scope List<int>();
		for (let (user, i) in operands)
		{
			let operand = ref inst[i];
			if (operand.IsUse && !operand.ReadsReg && !operand.IsTied)
				continue;
			if (operand.IsImplicit)
			{
				implicitRegister = operand.Reg;
				continue;
			}
			if ((load != null) && operand.IsDef)
				return false;
			// Tied uses belong to the definitions.
			if (isStatepoint || !inst.IsRegTiedToDef(i))
				toFold.Add(i);
		}
		if (toFold.IsEmpty)
			return false;
		let ties = scope List<(int def, int use)>();
		if (isStatepoint)
		{
			for (let i in toFold)
			{
				if (!inst[i].IsTied)
					continue;
				let other = inst.FindTiedOperand(i);
				ties.Add(inst[i].IsDef ? (i, other) : (other, i));
				inst.UntieOperand(i);
			}
		}
		let block = inst.mParent;
		let previous = inst.PrevBundle, next = inst.NextBundle;
		let folded = (load != null) ? mInstrInfo.FoldMemoryOperand(inst, toFold, load) : mInstrInfo.FoldMemoryOperand(inst, toFold, mSlot);
		if (folded == null)
		{
			for (let (def, use) in ties)
				inst.TieOperands(def, use);
			return false;
		}
		// Dead definitions of physical registers may not be in the new instruction.
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsPhysical || mRegInfo.IsReserved(operand.Reg) || operand.IsUse)
				continue;
			if (!PhysRegInfo(folded, operand.Reg.Physical, mRegisterInfo).mFullyDefined)
				mIntervals.RemovePhysRegDefAt(operand.Reg.Physical, mIntervals.mIndexes[inst].GetRegSlot());
		}
		if (mInstrInfo.IsStoreToStackSlot(inst, let slot).IsValid)
			mHoister.Remove(inst, slot);
		mIntervals.mIndexes.Replace(inst, folded);
		if (inst.ShouldUpdateAdditionalCallInfo)
			mFunc.MoveCallSite(inst, folded);
		if (inst.mDebugInstrNum != 0)
		{
			let operand = operands[0].mOperand;
			if (operand != 0)
				// Most likely this is a load being folded in. We don't know what the new operand indexes will be past that point.
				mFunc.SubstituteDebugValues(inst, folded, operand);
			else if (inst[0].IsDef && ((operands.Count == 1) || ((operands.Count == 2) && inst[1].IsTied && (inst[0].Reg == inst[1].Reg))))
				// The value of the old operand zero is in memory now.
				mFunc.AddDebugSubstitution((inst.mDebugInstrNum, 0), (mFunc.GetDebugInstrNum(folded), MachineFunction.cDebugOperandMemNumber));
		}
		inst.Erase();
		int count = 0;
		for (var added = (previous == null) ? block.mFirst : previous.NextBundle; added != next; added = added.NextBundle)
		{
			count++;
			if (added != folded)
				mIntervals.mIndexes.Insert(added);
		}
		// Implicit operands with the register were copied.
		if (implicitRegister.IsValid)
		{
			for (int i = folded.NumOperands - 1; i >= 0; i--)
			{
				if (!folded[i].IsReg || !folded[i].IsImplicit)
					break;
				if (folded[i].Reg == implicitRegister)
					folded.RemoveOperand(i);
			}
		}
		if (isCopy && (operands[0].mOperand == 0) && (count <= 1))
			mHoister.Add(folded, mSlot, mOriginal);
		return true;
	}

	/// Stores a register after an instruction.
	void InsertStore(Register register, bool isKill, MachineInstr inst)
	{
		Runtime.Assert(!inst.IsTerminator, "inserting a spill after a terminator");
		let block = inst.mParent;
		let next = inst.NextBundle;
		// The value of the slot does not matter after an implicit definition of all of it.
		let isReal = !inst.IsImplicitDef || (inst[0].SubReg != 0);
		if (isReal)
			mInstrInfo.StoreRegToStackSlot(block, next, register, isKill, mSlot, mRegInfo.GetClass(register), .None);
		else
			mFunc.Build(block, next, TargetOpcode.KILL, inst.mDebugLoc).Use(register, isKill ? .Kill : .None);
		let store = inst.NextBundle;
		mIntervals.InsertRange(block, inst, next);
		if (isReal && (store.NextBundle == next))
			mHoister.Add(store, mSlot, mOriginal);
	}

	/// Puts loads and stores around the uses of a register.
	void SpillAroundUses(Register register)
	{
		let interval = mIntervals[register];
		let operands = scope List<Operand>();
		for (let inst in mRegInfo.Instructions(register))
		{
			if (mInnerCopies.Contains(inst))
				continue;
			// The register is in the slot all the time now, so accesses to the slot are not necessary.
			if (IsSlotAccess(inst, register, let isLoad))
			{
				if (!isLoad)
					mHoister.Remove(inst, mSlot);
				mIntervals.mIndexes.Remove(inst);
				inst.Erase();
				continue;
			}
			operands.Clear();
			let info = VirtRegInfo(inst, register, operands);
			var index = mIntervals.mIndexes[inst].GetRegSlot();
			// The definition may be an early clobber.
			let value = interval.GetValue(index.GetRegSlot(true));
			if ((value != null) && SlotIndex.IsSameInstr(index, value.mDef))
				index = value.mDef;
			let copied = GetCopied(inst, register);
			if (copied.IsValid && IsSibling(copied))
			{
				if (mSpilled.Contains(copied))
				{
					mInnerCopies.Add(inst);
					continue;
				}
				if (info.mWrites)
				{
					if (HoistInBlock(interval, inst))
					{
						// This is a copy of what is in the slot.
						inst[0].IsDead = true;
						mDead.Add(inst);
						continue;
					}
				}
				else
				{
					// The slot has the value of the sibling already.
					let sibling = mIntervals[copied];
					EliminateRedundantStores(sibling, sibling.GetValue(index));
				}
			}
			if (FoldMemoryOperand(operands))
				continue;
			let created = mEdit.CreateFrom(register);
			if (info.mReads)
			{
				let previous = inst.PrevBundle;
				mInstrInfo.LoadRegFromStackSlot(inst.mParent, inst, created, mSlot, mRegInfo.GetClass(created), .None);
				mIntervals.InsertRange(inst.mParent, previous, inst, false);
			}
			bool hasLiveDef = false;
			for (let (user, i) in operands)
			{
				var operand = ref user[i];
				operand.Reg = created;
				if (operand.IsDef)
					hasLiveDef |= !operand.IsDead;
				else if (!user.IsRegTiedToDef(i))
					operand.IsKill = true;
			}
			if (info.mWrites && hasLiveDef)
				InsertStore(created, true, inst);
		}
	}

	void SpillAll()
	{
		if (mSlot == VirtRegMap.cNoStackSlot)
		{
			mSlot = mMap.AssignNewStackSlot(mOriginal);
			mSlotInterval = mStacks.GetOrCreate(mSlot, mRegInfo.GetClass(mOriginal));
			mSlotInterval.CreateValue(default, mStacks.mAlloc);
		}
		else
			mSlotInterval = mStacks[mSlot];
		if (mOriginal != mEdit.mParent.mRegister)
			mMap.AssignStackSlot(mEdit.mParent.mRegister, mSlot);
		for (let register in mSpilled)
			mSlotInterval.MergeSegments(mIntervals[register], mSlotInterval.mValues[0]);
		for (let register in mSpilled)
		{
			SpillAroundUses(register);
			if (mMap.GetStackSlot(register) == VirtRegMap.cNoStackSlot)
				mMap.AssignStackSlot(register, mSlot);
		}
		if (!mDead.IsEmpty)
			mEdit.EliminateDeadDefs(mDead, mSpilled);
		for (let register in mSpilled)
		{
			// Only the copies inside the slot are left.
			for (let inst in mRegInfo.Instructions(register))
			{
				mIntervals.mIndexes.RemoveSingle(inst);
				inst.Erase();
			}
		}
		for (let register in mSpilled)
			mEdit.EraseRegister(register);
	}
}
