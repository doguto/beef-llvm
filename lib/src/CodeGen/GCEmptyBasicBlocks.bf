// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/GCEmptyBasicBlocks.cpp
using System.Collections;

namespace BeefLLVM.CodeGen;

/// Removes empty blocks after all other passes, when they would only confuse a profile that is mapped to addresses.
static class GCEmptyBasicBlocks
{
	/// Whether a block has more than labels and other things that aren't real code.
	static bool HasCode(MachineBasicBlock block)
	{
		for (var inst = block.mFirst; inst != null; inst = inst.mNext)
		{
			if (!inst.IsPosition && !inst.IsImplicitDef && !inst.IsKill && !inst.IsDebugInstr)
				return true;
		}
		return false;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		// The last block has no block behind it that the predecessors could use.
		for (var block = func.FirstBlock; (block != null) && (block.mNext != null);)
		{
			let next = block.mNext;
			// TODO: If a block is an EH pad, or its address is taken, we don't remove it. That is possible, but it probably requires a more complex logic.
			if (!block.mIsEHPad && !block.HasAddressTaken && !HasCode(block))
			{
				for (let previous in scope List<MachineBasicBlock>(block.mPredecessors.GetEnumerator()))
					previous.ReplaceUsesOfBlockWith(block, next);
				if (func.mJumpTables != null)
				{
					for (let table in func.mJumpTables.mTables)
					{
						for (var target in ref table)
						{
							if (target == block)
								target = next;
						}
					}
				}
				block.Erase();
			}
			block = next;
		}
	}

	public static void RunIfEnabled(MachineFunction func, MachinePassManager manager)
	{
		if (CodeGenTuning.sEraseEmptyBlocks)
			Run(func, manager);
	}
}
