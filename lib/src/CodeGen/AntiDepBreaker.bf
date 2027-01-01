// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/AntiDepBreaker.h
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Renames registers after the allocation where an instruction only has to wait because an earlier one still uses the register that it writes. Goes over a
/// block from the end to the start.
abstract class AntiDepBreaker
{
	protected readonly MachineFunction mFunc;
	protected readonly TargetInstrInfo mInstrInfo;
	protected readonly TargetRegisterInfo mRegisterInfo;
	protected readonly RegisterClassInfo mClassInfo;
	protected readonly int mNumRegisters;

	public this(MachineFunction func, RegisterClassInfo classInfo)
	{
		mFunc = func;
		mInstrInfo = func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mClassInfo = classInfo;
		mNumRegisters = mRegisterInfo.NumRegisters;
	}

	/// For a block with this many instructions.
	public abstract void StartBlock(MachineBasicBlock block, int size);
	/// An instruction between regions that has the index count, and is in front of one with the index end.
	public abstract void Observe(MachineInstr inst, int count, int end);
	/// Works on a region whose last instruction has the index end - 1. Returns whether something has changed.
	public abstract bool Break(ScheduleDAGInstrs graph, int end, List<(MachineInstr mValue, MachineInstr mPrevious)> debugValues);

	/// Calls visit with all registers that are live behind the block, some more than once.
	protected void VisitLiveOuts(MachineBasicBlock block, delegate void(MCRegister) visit)
	{
		for (let successor in block.mSuccessors)
		{
			for (let liveIn in successor.mLiveIns)
				visit(liveIn.mRegister);
		}
		// Callee-saved registers are live unless the function saves them.
		for (let register in mFunc.mRegInfo.CalleeSavedRegs)
		{
			if (block.IsReturnBlock || IsPristine(register))
				visit(register);
		}
	}

	bool IsPristine(MCRegister register)
	{
		if (!mFunc.mFrame.mIsCalleeSavedValid)
			return false;
		for (let info in mFunc.mFrame.mCalleeSaved)
		{
			if ((info.mRegister == register) || mRegisterInfo.IsSubRegister(info.mRegister, register))
				return false;
		}
		return true;
	}

	/// The debug values right behind an instruction follow the register.
	protected static void UpdateDebugValues(List<(MachineInstr mValue, MachineInstr mPrevious)> debugValues, MachineInstr inst, MCRegister register, MCRegister replacement)
	{
		MachineInstr last = null;
		for (let (value, previous) in debugValues.Reversed)
		{
			if ((previous == inst) || ((last != null) && (previous == last)))
			{
				for (var operand in ref value.mOperands)
				{
					if (operand.IsReg && (operand.Reg == register))
						operand.Reg = replacement;
				}
				last = value;
			}
			else if (last != null)
				break;
		}
	}
}
