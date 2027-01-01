// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/RemoveLoadsIntoFakeUses.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Removes reloads of spilled registers that only a FAKE_USE uses, and that one with them. The spill slot still has the value for the debugger.
static class RemoveLoadsIntoFakeUses
{
	public static bool Run(MachineFunction func)
	{
		// With locations of variables from before register allocation there may be DBG_VALUEs of the restored values.
		if (!func.mUseDebugInstrRef || !func.mHasFakeUses || (func.FirstBlock == null))
			return false;
		bool changed = false;
		let instrInfo = func.mInstrInfo;
		let registerInfo = func.mRegisterInfo;
		let live = scope LiveRegUnits(registerInfo);
		// The FAKE_USEs that a load in front of them may be for.
		let fakeUses = scope List<MachineInstr>();
		for (let block in GraphUtils.GetPostOrder(func.FirstBlock, .. scope List<MachineBasicBlock>()))
		{
			fakeUses.Clear();
			live.AddLiveOuts(block);
			MachineInstr previous;
			for (var inst = block.mLast; inst != null; inst = previous)
			{
				previous = inst.mPrev;
				if (inst.IsFakeUse)
				{
					// Uses by FAKE_USEs do not count as such.
					if (!inst.mOperands.IsEmpty && inst[0].IsReg)
						fakeUses.Add(inst);
					continue;
				}
				if (instrInfo.IsLoadFromStackSlotPostFE(inst, let slot).IsValid && func.mFrame[slot].mIsSpillSlot)
				{
					let register = inst[0].Reg;
					// Don't delete live physreg defs, or any reserved register defs.
					if (!live.IsAvailable(register.Physical) || func.mRegInfo.IsReserved(register))
						continue;
					// The register may be larger than what the FAKE_USE wants.
					let unneeded = scope List<MachineInstr>();
					for (int i = fakeUses.Count - 1; i >= 0; i--)
					{
						if (fakeUses[i].ReadsRegister(register, registerInfo))
						{
							unneeded.Add(fakeUses[i]);
							fakeUses.RemoveAt(i);
						}
					}
					if (!unneeded.IsEmpty)
					{
						inst.Erase();
						for (let fakeUse in unneeded)
							fakeUse.Erase();
						changed = true;
					}
					continue;
				}
				// Behind another definition of the register a FAKE_USE does not concern loads in front of it.
				if (!fakeUses.IsEmpty)
				{
					for (let operand in ref inst.mOperands)
					{
						if (!operand.IsReg)
							continue;
						for (int i = fakeUses.Count - 1; i >= 0; i--)
						{
							if (fakeUses[i].ReadsRegister(operand.Reg, registerInfo))
								fakeUses.RemoveAt(i);
						}
					}
				}
				live.StepBackward(inst);
			}
		}
		return changed;
	}
}
