// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/DeadMachineInstructionElim.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Deletes instructions whose results nobody reads.
static class DeadMachineInstructionElim
{
	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations)
			return;
		let units = scope LiveRegUnits(func.mRegisterInfo);
		let order = GraphUtils.GetPostOrder(func.FirstBlock, .. scope List<MachineBasicBlock>());
		while (RunOnce(func, order, units)) {}
	}

	static bool RunOnce(MachineFunction func, List<MachineBasicBlock> order, LiveRegUnits units)
	{
		bool changed = false;
		// Upstream keeps what is live from one block to the next, which only means that less is deleted.
		for (let block in order)
		{
			units.AddLiveOuts(block);
			MachineInstr previous;
			for (var inst = block.LastBundle; inst != null; inst = previous)
			{
				previous = inst.PrevBundle;
				if (inst.IsDead(units))
				{
					inst.Erase();
					changed = true;
				}
				else
					units.StepBackward(inst);
			}
		}
		units.Clear();
		return changed;
	}
}
