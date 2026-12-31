// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LiveRangeEdit.cpp and llvm/include/llvm/CodeGen/LiveRangeEdit.h
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// What a pass does when a LiveRangeEdit changes something.
interface ILiveRangeEditOwner
{
	void WillErase(MachineInstr inst);
	/// Whether the interval of a register without uses can be removed.
	bool CanEraseRegister(Register register);
	void WillShrink(Register register);
	void DidClone(Register register, Register original);
}

/// Creates the registers that replace a register, and removes code that is dead after that.
class LiveRangeEdit
{
	/// The interval to replace, or null.
	public readonly LiveInterval mParent;
	List<Register> mNewRegisters;
	readonly int mFirstNew;
	MachineFunction mFunc;
	MachineRegisterInfo mRegInfo;
	TargetInstrInfo mInstrInfo;
	TargetRegisterInfo mRegisterInfo;
	LiveIntervals mIntervals;
	VirtRegMap mMap;
	ILiveRangeEditOwner mOwner;
	/// Definitions that are only kept so that they can be executed again elsewhere.
	HashSet<MachineInstr> mDeadRemats;
	/// Values of the parent that were computed again.
	HashSet<VNInfo> mRematerialized = new .() ~ delete _;

	/// Adds the registers to a list. The map, the owner and the set can be null.
	public this(LiveInterval parent, List<Register> newRegisters, MachineFunction func, LiveIntervals intervals, VirtRegMap map,
		ILiveRangeEditOwner owner = null, HashSet<MachineInstr> deadRemats = null)
	{
		mParent = parent;
		mNewRegisters = newRegisters;
		mFirstNew = newRegisters.Count;
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mInstrInfo = func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mIntervals = intervals;
		mMap = map;
		mOwner = owner;
		mDeadRemats = deadRemats;
		Runtime.Assert(mRegInfo.mOnNewRegister == null, "live ranges are being edited already");
		mRegInfo.mOnNewRegister = new => OnNewRegister;
	}

	public ~this()
	{
		DeleteAndNullify!(mRegInfo.mOnNewRegister);
	}

	void OnNewRegister(Register register)
	{
		mMap?.Grow();
		mNewRegisters.Add(register);
	}

	public int Count => mNewRegisters.Count - mFirstNew;
	public bool IsEmpty => Count == 0;
	public Register this[int index] => mNewRegisters[mFirstNew + index];
	public Span<Register> Registers => .(mNewRegisters.Ptr + mFirstNew, Count);
	public void RemoveLast() => mNewRegisters.PopBack();

	LiveInterval CreateEmptyInterval(Register old, bool createsSubRanges)
	{
		let register = mRegInfo.Clone(old);
		mMap?.SetSplitFrom(register, mMap.GetOriginal(old));
		let interval = mIntervals.CreateEmpty(register);
		if ((mParent != null) && !mParent.IsSpillable)
			interval.MarkNotSpillable();
		if (createsSubRanges)
		{
			// The order of the parts is the opposite of that in the original.
			for (let range in mIntervals[old].SubRanges)
				interval.CreateSubRange(range.mLanes);
		}
		return interval;
	}

	/// A new register for the parent, with an interval without segments.
	public LiveInterval CreateEmptyInterval() => CreateEmptyInterval(mParent.mRegister, true);

	/// A new register in place of another one.
	public Register CreateFrom(Register old)
	{
		let register = mRegInfo.Clone(old);
		mMap?.SetSplitFrom(register, mMap.GetOriginal(old));
		// Registers for intervals that cannot be spilled cannot be spilled as well.
		if ((mParent != null) && !mParent.IsSpillable)
			mIntervals[register].MarkNotSpillable();
		return register;
	}

	public Register Create() => CreateFrom(mParent.mRegister);

	/// Whether a definition can be executed again at an index.
	public bool CanRematerializeAt(MachineInstr original, SlotIndex use) =>
		mInstrInfo.IsReMaterializable(original) && VirtRegAuxInfo.AllUsesAvailableAt(original, use, mIntervals);

	/// Executes the definition of a value of the parent again. The new instruction takes the index of another one if there is one to replace.
	public SlotIndex RematerializeAt(MachineBasicBlock block, MachineInstr before, Register dest, VNInfo value, MachineInstr original, bool isLate = false,
		int subIndex = 0, MachineInstr replaced = null)
	{
		mInstrInfo.ReMaterialize(block, before, dest, subIndex, original);
		let inst = block.GetPrevious(before);
		// The original may be dead, but the new one is not.
		inst.ClearRegisterDeads(dest);
		mRematerialized.Add(value);
		let isEarlyClobber = inst[0].IsEarlyClobber;
		if (replaced != null)
			return mIntervals.mIndexes.Replace(replaced, inst).GetRegSlot(isEarlyClobber);
		return mIntervals.mIndexes.Insert(inst, isLate).GetRegSlot(isEarlyClobber);
	}

	/// Finds the classes, weights and hints of the new registers.
	public void CalculateClassesAndHints(VirtRegAuxInfo weights)
	{
		for (int i < Count)
		{
			mRegInfo.RecomputeClass(this[i]);
			weights.Calculate(mIntervals[this[i]]);
		}
	}

	public void MarkRematerialized(VNInfo value) => mRematerialized.Add(value);
	public bool DidRematerialize(VNInfo value) => mRematerialized.Contains(value);

	public void EraseRegister(Register register)
	{
		if ((mOwner != null) && mOwner.CanEraseRegister(register))
			mIntervals.Remove(register);
	}

	/// Puts the load that defines a register into the only instruction that uses it.
	bool FoldAsLoad(LiveInterval interval, List<MachineInstr> dead)
	{
		MachineInstr def = null, user = null;
		for (let operand in mRegInfo.OperandsNoDebug(interval.mRegister))
		{
			let inst = operand.mParent;
			if (operand.IsDef)
			{
				if (((def != null) && (def != inst)) || !inst.CanFoldAsLoad)
					return false;
				def = inst;
			}
			else if (!operand.IsUndef)
			{
				if (((user != null) && (user != inst)) || (operand.SubReg != 0))
					return false;
				user = inst;
			}
		}
		if ((def == null) || (user == null))
			return false;
		// The address must still be the same there.
		if (!VirtRegAuxInfo.AllUsesAvailableAt(def, mIntervals.mIndexes[user], mIntervals))
			return false;
		// Assume that there are stores between the load and the use.
		bool sawStore = true;
		if (!def.IsSafeToMove(ref sawStore))
			return false;
		let operands = scope List<int>();
		if (user.ReadsWritesVirtual(interval.mRegister, operands).writes)
			return false;
		let folded = mInstrInfo.FoldMemoryOperand(user, operands, def);
		if (folded == null)
			return false;
		mIntervals.mIndexes.Replace(user, folded);
		if (user.ShouldUpdateAdditionalCallInfo)
			mFunc.MoveCallSite(user, folded);
		user.Erase();
		def.AddRegisterDead(interval.mRegister, null);
		dead.Add(def);
		return true;
	}

	/// Whether the register, or the part that an operand reads, ends there.
	bool UseIsKill(LiveInterval interval, MachineOperand operand)
	{
		let index = mIntervals.mIndexes[operand.mParent].GetRegSlot();
		if (interval.Query(index).IsKill)
			return true;
		let lanes = mRegisterInfo.GetLaneMask(operand.SubReg);
		for (let range in interval.SubRanges)
		{
			if (((range.mLanes & lanes) != 0) && range.Query(index).IsKill)
				return true;
		}
		return false;
	}

	/// Removes an instruction whose definitions are dead, and collects the intervals that can be smaller without it.
	void EliminateDeadDef(MachineInstr inst, List<LiveInterval> toShrink)
	{
		let index = mIntervals.mIndexes[inst].GetRegSlot();
		// Inline assembly can have side effects that are not visible.
		if (inst.IsBundled || inst.IsInlineAsm)
			return;
		bool sawStore = false;
		if (!inst.IsSafeToMove(ref sawStore))
			return;
		let toErase = scope List<Register>();
		bool readsPhysRegs = false;
		// Whether this defines a value of the register before splitting.
		bool isOriginalDef = false;
		Register dest = .None;
		int destSub = 0;
		if ((mMap != null) && inst[0].IsReg && inst[0].IsDef && (inst.mDesc.mNumDefs == 1))
		{
			dest = inst[0].Reg;
			destSub = inst[0].SubReg;
			let original = mIntervals[mMap.GetOriginal(dest)].GetValue(index);
			isOriginalDef = (original != null) && SlotIndex.IsSameInstr(original.mDef, index);
		}
		bool hasLiveUses = false;
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg)
				continue;
			let register = operand.Reg;
			if (!register.IsVirtual)
			{
				// A physical register that is read may end here, and its range is not computed again.
				if (register.IsValid && operand.ReadsReg && !mRegInfo.IsReserved(register))
					readsPhysRegs = true;
				else if (operand.IsDef)
					mIntervals.RemovePhysRegDefAt(register.Physical, index);
				continue;
			}
			let interval = mIntervals[register];
			// Shrink registers that end here. The cost of the others is not worth it, apart from copies, which often connect parts of a register.
			if ((inst.ReadsVirtual(register) && (operand.IsDef || mInstrInfo.IsCopyInstr(inst))) ||
				(operand.ReadsReg && (mRegInfo.HasOneUseNoDebug(register) || UseIsKill(interval, operand))))
			{
				if (!toShrink.Contains(interval))
					toShrink.Add(interval);
			}
			else if (operand.ReadsReg)
				hasLiveUses = true;
			if (operand.IsDef)
			{
				if ((mOwner != null) && (interval.GetValue(index) != null))
					mOwner.WillShrink(register);
				mIntervals.RemoveVirtRegDefAt(interval, index);
				if (interval.IsEmpty)
					toErase.Add(register);
			}
		}
		if (isOriginalDef && (mDeadRemats != null) && !hasLiveUses && mInstrInfo.IsReMaterializable(inst))
		{
			// Other registers that were split from the same one may still need the instruction. Keep it with a new register that nothing uses, until
			// all of them have been allocated.
			let interval = CreateEmptyInterval(dest, false);
			let alloc = mIntervals.mAlloc;
			interval.AddSegment(.(index, index.DeadSlot, interval.CreateValue(index, alloc)));
			if (destSub != 0)
			{
				let range = interval.CreateSubRange(mRegisterInfo.GetLaneMask(destSub));
				range.AddSegment(.(index, index.DeadSlot, range.CreateValue(index, alloc)));
			}
			RemoveLast();
			mDeadRemats.Add(inst);
			inst.SubstituteRegister(dest, interval.mRegister, 0, mRegisterInfo);
		}
		else if (readsPhysRegs)
		{
			// Keep the uses of physical registers so that their ranges stay correct.
			inst.mDesc = mInstrInfo.Get(TargetOpcode.KILL);
			for (int i = inst.NumOperands - 1; i >= 0; i--)
			{
				if (!inst[i].IsReg || !inst[i].Reg.IsPhysical)
					inst.RemoveOperand(i);
			}
			inst.DropMemOperands();
		}
		else
		{
			mOwner?.WillErase(inst);
			mIntervals.mIndexes.Remove(inst);
			inst.Erase();
		}
		for (let register in toErase)
		{
			if (mIntervals.Has(register) && mRegInfo.IsUnusedNoDebug(register))
			{
				toShrink.Remove(mIntervals[register]);
				EraseRegister(register);
			}
		}
	}

	/// Removes instructions whose definitions are dead, and others that are dead without them. Registers that are being spilled are not split.
	public void EliminateDeadDefs(List<MachineInstr> dead, Span<Register> spilled = default)
	{
		let toShrink = scope List<LiveInterval>();
		while (true)
		{
			while (!dead.IsEmpty)
				EliminateDeadDef(dead.PopBack(), toShrink);
			if (toShrink.IsEmpty)
				return;
			let interval = toShrink.PopBack();
			if (FoldAsLoad(interval, dead))
				continue;
			let register = interval.mRegister;
			mOwner?.WillShrink(register);
			if (!mIntervals.ShrinkToUses(interval, dead) || (spilled.IndexOf(register) >= 0))
				continue;
			// Parts of the register that are not connected any more get their own registers.
			interval.RenumberValues();
			let parts = mIntervals.SplitSeparateComponents(interval, .. scope .());
			let original = (mMap != null) ? mMap.GetOriginal(register) : Register.None;
			for (let part in parts)
			{
				// If the register has not been split, the parts are registers of their own.
				if (original.IsValid && (original != register))
					mMap.SetSplitFrom(part.mRegister, original);
				mOwner?.DidClone(part.mRegister, register);
			}
		}
	}
}
