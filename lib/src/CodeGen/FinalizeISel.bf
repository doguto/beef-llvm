// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/FinalizeISel.cpp
using System;

namespace BeefLLVM.CodeGen;

/// Expands the instructions that need code of the target, maybe with blocks of its own, right after instruction selection.
static class FinalizeISel
{
	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		func.mSubtarget.FinalizeLowering(func);
		for (var start = func.FirstBlock; start != null; start = start.mNext)
		{
			var block = start;
			MachineInstr next;
			for (var inst = block.mFirst; inst != null; inst = next)
			{
				next = inst.NextBundle;
				// Such instructions make the function call others with an aligned stack.
				if (func.mInstrInfo.IsFrameInstr(inst) || inst.IsStackAligningInlineAsm)
					func.mFrame.mAdjustsStack = true;
				if (!inst.UsesCustomInserter)
					continue;
				let name = func.mInstrInfo.GetName(inst.Opcode);
				let following = func.mSubtarget.EmitInstrWithCustomInserter(inst, block);
				if (following == null)
				{
					manager.mError.AppendF($"custom inserter for {name} is not supported yet");
					return;
				}
				if (following != block)
				{
					start = block = following;
					next = block.mFirst;
				}
			}
		}
	}
}
