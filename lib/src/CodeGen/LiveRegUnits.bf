// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LiveRegUnits.cpp and llvm/include/llvm/CodeGen/LiveRegUnits.h
using System;
using BeefLLVM.ADT;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// The units of physical registers that are live at a point of a block, or that some instructions touch.
class LiveRegUnits
{
	readonly TargetRegisterInfo mRegisterInfo;
	public BitVector mUnits = new .() ~ delete _;

	public this(TargetRegisterInfo registerInfo)
	{
		mRegisterInfo = registerInfo;
		mUnits.Resize(registerInfo.NumRegUnits);
	}

	public void Clear() => mUnits.Clear();
	public bool IsEmpty => mUnits.IsEmpty;

	public void Add(MCRegister register)
	{
		for (let unit in mRegisterInfo.GetUnits(register))
			mUnits.Add(unit.mUnit);
	}

	public void Add(MCRegister register, LaneBitmask lanes)
	{
		for (let unit in mRegisterInfo.GetUnits(register))
		{
			if ((unit.mLanes & lanes) != 0)
				mUnits.Add(unit.mUnit);
		}
	}

	public void Remove(MCRegister register)
	{
		for (let unit in mRegisterInfo.GetUnits(register))
			mUnits.Remove(unit.mUnit);
	}

	bool IsClobbered(uint8* mask, int unit)
	{
		for (let root in mRegisterInfo.GetUnitRoots((.)unit))
		{
			if (MachineOperand.Clobbers(mask, root))
				return true;
		}
		return false;
	}

	/// Removes what a call with this mask changes.
	public void RemoveClobbered(uint8* mask)
	{
		for (int unit < mRegisterInfo.NumRegUnits)
		{
			if (mUnits[unit] && IsClobbered(mask, unit))
				mUnits.Remove(unit);
		}
	}

	public void AddClobbered(uint8* mask)
	{
		for (int unit < mRegisterInfo.NumRegUnits)
		{
			if (!mUnits[unit] && IsClobbered(mask, unit))
				mUnits.Add(unit);
		}
	}

	/// Whether no part of the register is in the set.
	public bool IsAvailable(MCRegister register)
	{
		for (let unit in mRegisterInfo.GetUnits(register))
		{
			if (mUnits[unit.mUnit])
				return false;
		}
		return true;
	}

	/// From behind an instruction to in front of it.
	public void StepBackward(MachineInstr inst)
	{
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsRegMask)
				RemoveClobbered(operand.Mask);
			else if (operand.IsReg && operand.IsDef && operand.Reg.IsPhysical)
				Remove(operand.Reg.Physical);
		}
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.ReadsReg && operand.Reg.IsPhysical)
				Add(operand.Reg.Physical);
		}
	}

	/// Adds everything that an instruction reads or changes.
	public void Accumulate(MachineInstr inst)
	{
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsRegMask)
				AddClobbered(operand.Mask);
			else if (operand.IsReg && operand.Reg.IsPhysical && (operand.IsDef || operand.ReadsReg))
				Add(operand.Reg.Physical);
		}
	}

	/// Adds what a bundle writes and reads to separate sets.
	public static void AccumulateUsedAndModified(MachineInstr bundle, LiveRegUnits modified, LiveRegUnits used, TargetRegisterInfo registerInfo)
	{
		for (let inst in bundle.Bundle)
		{
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsRegMask)
					modified.AddClobbered(operand.Mask);
				if (!operand.IsReg || !operand.Reg.IsPhysical)
					continue;
				if (!operand.IsDef)
					used.Add(operand.Reg.Physical);
				else if (!registerInfo.IsConstantPhysReg(operand.Reg.Physical))
					modified.Add(operand.Reg.Physical);
			}
		}
	}

	void AddCalleeSaved(MachineFunction func)
	{
		for (let register in func.mRegInfo.CalleeSavedRegs)
		{
			bool isRestored = true;
			for (let info in func.mFrame.mCalleeSaved)
			{
				if (info.mRegister == register)
				{
					isRestored = info.mIsRestored;
					break;
				}
			}
			if (isRestored)
				Add(register);
		}
	}

	/// Adds the callee-saved registers that the function does not save.
	void AddPristines(MachineFunction func)
	{
		if (!func.mFrame.mIsCalleeSavedValid)
			return;
		let pristine = scope LiveRegUnits(mRegisterInfo);
		pristine.AddCalleeSaved(func);
		for (let info in func.mFrame.mCalleeSaved)
			pristine.Remove(info.mRegister);
		mUnits.Add(pristine.mUnits);
	}

	public void AddLiveOuts(MachineBasicBlock block)
	{
		AddPristines(block.mFunc);
		block.ForEachLiveOut(scope [&](liveOut) => { Add(liveOut.mRegister, liveOut.mLanes); });
		if (block.IsReturnBlock && block.mFunc.mFrame.mIsCalleeSavedValid)
			AddCalleeSaved(block.mFunc);
	}

	public void AddLiveIns(MachineBasicBlock block)
	{
		AddPristines(block.mFunc);
		for (let liveIn in block.mLiveIns)
			Add(liveIn.mRegister, liveIn.mLanes);
	}
}
