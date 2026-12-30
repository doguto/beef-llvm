// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/DeadMachineInstructionElim.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Removes instructions whose results nobody reads. Runs before registers are allocated.
static class DeadMachineInstructionElim
{
	public static void Run(MachineFunction func, TargetInstrInfo instrInfo)
	{
		let uses = new int32[func.mVirtualRegisters.Count];
		defer delete uses;
		for (let block in func.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				for (let operand in ref inst.mOperands)
				{
					if (operand.IsUse && operand.mReg.IsVirtual)
						uses[operand.mReg.VirtualIndex]++;
				}
			}
		}
		let live = scope bool[func.mRegisterInfo.NumRegisters];
		bool changed = true;
		while (changed)
		{
			changed = false;
			for (int i = func.mBlocks.Count - 1; i >= 0; i--)
			{
				// Physical registers do not carry values from one block to another at this stage.
				Internal.MemSet(&live[0], 0, live.Count);
				var inst = func.mBlocks[i].mLast;
				while (inst != null)
				{
					let previous = inst.mPrev;
					if (IsDead(inst, uses, live, instrInfo.StatusRegister))
					{
						for (let operand in ref inst.mOperands)
						{
							if (operand.IsUse && operand.mReg.IsVirtual)
								uses[operand.mReg.VirtualIndex]--;
						}
						inst.Erase();
						changed = true;
					}
					else
						UpdateLive(func.mRegisterInfo, inst, live);
					inst = previous;
				}
			}
		}
	}

	static void UpdateLive(MCRegisterInfo registerInfo, MachineInstr inst, bool[] live)
	{
		void Mark(MCRegister register, bool value)
		{
			live[register] = value;
			for (let part in registerInfo.GetSubRegs(register))
				live[part.mRegister] = value;
		}
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.mIsDef && operand.mReg.IsPhysical)
				Mark(operand.mReg.Physical, false);
		}
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsUse && operand.mReg.IsPhysical)
			{
				Mark(operand.mReg.Physical, true);
				for (let outer in registerInfo.GetSuperRegs(operand.mReg.Physical))
					live[outer] = true;
			}
		}
	}

	static bool IsDead(MachineInstr inst, int32[] uses, bool[] live, MCRegister status)
	{
		let desc = inst.mDesc;
		if (inst.mIsVolatile || desc.IsCall || desc.IsTerminator || desc.MayStore || desc.HasUnmodeledSideEffects)
			return false;
		bool hasDef = false;
		for (let operand in ref inst.mOperands)
		{
			if (operand.mKind == .RegisterMask)
				return false;
			if (!operand.IsReg || !operand.mIsDef)
				continue;
			hasDef = true;
			if (operand.mReg.IsVirtual)
			{
				// Instructions that read what they define do not keep each other alive.
				int own = 0;
				for (let other in ref inst.mOperands)
				{
					if (other.IsUse && (other.mReg == operand.mReg))
						own++;
				}
				if (uses[operand.mReg.VirtualIndex] > own)
					return false;
			}
			else if (operand.mReg.IsPhysical && // Other registers are only written on purpose.
				(live[operand.mReg.Physical] || (operand.mReg.Physical != status)))
				return false;
		}
		return hasDef;
	}
}
