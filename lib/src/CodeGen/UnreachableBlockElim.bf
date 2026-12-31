// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of what is about machine code in llvm/lib/CodeGen/UnreachableBlockElim.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Deletes blocks that cannot be reached, and PHI instructions that have a single value.
static class UnreachableMachineBlockElim
{
	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let reachable = scope HashSet<MachineBasicBlock>();
		for (let block in GraphUtils.GetPostOrder(func.FirstBlock, .. scope List<MachineBasicBlock>()))
			reachable.Add(block);
		let dead = scope List<MachineBasicBlock>();
		for (let block in func.Blocks)
		{
			if (reachable.Contains(block))
				continue;
			dead.Add(block);
			manager.mLoops?.RemoveBlock(block);
			while (!block.mSuccessors.IsEmpty)
			{
				RemovePHIValues(block.mSuccessors[0], block);
				block.RemoveSuccessor(0);
			}
		}
		if (!dead.IsEmpty)
			manager.Forget(.PostDominators);
		for (let block in dead)
		{
			for (let inst in block.AllInstructions)
				func.EraseCallSite(inst);
			block.Erase();
		}

		let regInfo = func.mRegInfo;
		for (let block in func.Blocks)
		{
			MachineInstr next;
			for (var phi = block.mFirst; (phi != null) && phi.IsPHI; phi = next)
			{
				next = phi.mNext;
				for (int i = phi.NumOperands - 1; i >= 2; i -= 2)
				{
					if (!block.IsPredecessor(phi[i].Block))
					{
						phi.RemoveOperand(i);
						phi.RemoveOperand(i - 1);
					}
				}
				if ((phi.NumOperands != 3) || (phi[1].Reg == phi[0].Reg))
					continue;
				let input = phi[1];
				let output = phi[0].Reg;
				if ((input.SubReg == 0) && (regInfo.ConstrainClass(input.Reg, regInfo.GetClass(output)) != null) && !input.IsUndef)
					regInfo.ReplaceRegister(output, input.Reg);
				else
					// The value has another class, or only a part of it is meant.
					func.Build(block, block.FirstNonPHI, TargetOpcode.COPY, phi.mDebugLoc).Def(output).Use(input.Reg, input.State, input.SubReg);
				phi.Erase();
			}
		}
		func.RenumberBlocks();
	}

	/// Drops the values that PHI instructions have for a predecessor.
	static void RemovePHIValues(MachineBasicBlock block, MachineBasicBlock predecessor)
	{
		for (let phi in block.PHIs)
		{
			for (int i = phi.NumOperands - 1; i >= 2; i -= 2)
			{
				if (phi[i].Block == predecessor)
				{
					phi.RemoveOperand(i);
					phi.RemoveOperand(i - 1);
				}
			}
		}
	}
}
