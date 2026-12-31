// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/VirtRegMap.h and the class in llvm/lib/CodeGen/VirtRegMap.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Where the allocator puts virtual registers.
class VirtRegMap
{
	public const int cNoStackSlot = int32.MaxValue;

	struct Entry
	{
		public MCRegister mPhysical;
		public int32 mSlot = (.)cNoStackSlot;
		/// The register that this one was split from.
		public Register mSplitFrom;
	}

	public readonly MachineFunction mFunc;
	/// The shapes of tiles, for targets that have them.
	public Dictionary<Register, TileShape> mShapes = new .() ~ delete _;
	List<Entry> mEntries = new .() ~ delete _;

	public this(MachineFunction func)
	{
		mFunc = func;
		Grow();
	}

	/// Makes place for registers that were created since.
	public void Grow()
	{
		while (mEntries.Count < mFunc.mRegInfo.NumVirtual)
			mEntries.Add(.());
	}

	ref Entry this[Register register] => ref mEntries[register.VirtualIndex];

	/// The assigned physical register, or 0.
	public MCRegister GetPhysical(Register register) => this[register].mPhysical;
	public bool HasPhysical(Register register) => this[register].mPhysical != 0;
	public void Assign(Register register, MCRegister physical)
	{
		Runtime.Assert(!HasPhysical(register), "attempt to assign physical register to already mapped virtual register");
		this[register].mPhysical = physical;
	}
	public void Unassign(Register register)
	{
		Runtime.Assert(HasPhysical(register), "attempt to clear a not assigned virtual register");
		this[register].mPhysical = 0;
	}
	public void UnassignAll()
	{
		for (var entry in ref mEntries)
			entry.mPhysical = 0;
	}

	/// Whether a register has the assignment that its hint asks for.
	public bool HasPreferredPhysical(Register register)
	{
		var hint = mFunc.mRegInfo.GetSimpleHint(register);
		if (!hint.IsValid)
			return false;
		if (hint.IsVirtual)
			hint = GetPhysical(hint);
		return Register(GetPhysical(register)) == hint;
	}

	/// Whether the hint of a register is a physical register by now.
	public bool HasKnownPreference(Register register)
	{
		let hint = mFunc.mRegInfo.GetHint(register).hint;
		return hint.IsPhysical || (hint.IsVirtual && HasPhysical(hint));
	}

	public void SetSplitFrom(Register register, Register original)
	{
		this[register].mSplitFrom = original;
		CopyShape(register, original);
	}
	/// Gives a register the shape of another one if that is known.
	public void CopyShape(Register register, Register original)
	{
		if (mShapes.TryGetValue(original, let shape))
			mShapes[register] = shape;
	}
	/// The same, or none if the register was not split from another one.
	public Register GetSplitFrom(Register register) => this[register].mSplitFrom;
	/// The register of the function before live range splitting that a register belongs to.
	public Register GetOriginal(Register register)
	{
		let original = this[register].mSplitFrom;
		return original.IsValid ? original : register;
	}

	/// Whether the register is not only in memory.
	public bool IsAssigned(Register register)
	{
		let entry = this[register];
		return (entry.mSlot == cNoStackSlot) || (entry.mSplitFrom.IsValid && (entry.mPhysical != 0));
	}

	/// The stack slot, or cNoStackSlot.
	public int GetStackSlot(Register register) => this[register].mSlot;

	public int AssignNewStackSlot(Register register)
	{
		let regClass = mFunc.mRegInfo.GetClass(register);
		var align = (uint64)regClass.mSpillAlignment / 8;
		// Without realignment the slot cannot be aligned more than the stack.
		if (!mFunc.mRegisterInfo.CanRealignStack(mFunc))
			align = Math.Min(align, mFunc.mFrameLowering.mStackAlign);
		let slot = mFunc.mFrame.CreateSpillObject(regClass.mSpillSize / 8, align);
		AssignStackSlot(register, slot);
		return slot;
	}

	public void AssignStackSlot(Register register, int slot)
	{
		Runtime.Assert(GetStackSlot(register) == cNoStackSlot, "attempt to assign stack slot to already spilled register");
		this[register].mSlot = (.)slot;
	}
}
