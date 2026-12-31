// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/RemoveLoadsIntoFakeUses.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Removes reloads that only fake uses need: debuggers find the value on the stack.
static class RemoveLoadsIntoFakeUses
{
	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		// Otherwise there may be debug instructions of the restored values that would become invalid.
		if (!func.mUseDebugInstrRef || !func.mHasFakeUses || (func.FirstBlock == null))
			return;
		let instrInfo = func.mInstrInfo;
		let registerInfo = func.mRegisterInfo;
		let fakeUses = scope List<MachineInstr>();
		let live = scope LiveRegUnits(registerInfo);
		for (let block in GraphUtils.GetPostOrder(func.FirstBlock, .. scope List<MachineBasicBlock>()))
		{
			fakeUses.Clear();
			live.AddLiveOuts(block);
			var next = block.LastBundle;
			while (next != null)
			{
				let inst = next;
				next = inst.PrevBundle;
				if (inst.Opcode == TargetOpcode.FAKE_USE)
				{
					// It is not recorded as a use, so that loads without others are found.
					if ((inst.NumOperands != 0) && inst[0].IsReg)
						fakeUses.Add(inst);
					continue;
				}
				if (instrInfo.IsLoadFromStackSlotPostFE(inst, let slot).IsValid && func.mFrame[slot].mIsSpillSlot)
				{
					let register = inst[0].Reg;
					if (!live.IsAvailable(register.Physical) || func.mRegInfo.IsReserved(register.Physical))
						continue;
					// The register that is loaded may be larger than that of the fake use.
					bool isFound = false;
					for (int index = fakeUses.Count - 1; index >= 0; index--)
					{
						if (!fakeUses[index].ReadsRegister(register, registerInfo))
							continue;
						fakeUses[index].Erase();
						fakeUses.RemoveAt(index);
						isFound = true;
					}
					if (isFound)
						inst.Erase();
					continue;
				}
				// Fake uses behind a definition do not count for loads in front of it.
				for (let operand in ref inst.mOperands)
				{
					if (!operand.IsReg)
						continue;
					for (int index = fakeUses.Count - 1; index >= 0; index--)
					{
						if (fakeUses[index].ReadsRegister(operand.Reg, registerInfo))
							fakeUses.RemoveAt(index);
					}
				}
				live.StepBackward(inst);
			}
		}
	}
}
