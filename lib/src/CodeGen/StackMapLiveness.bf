// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/StackMapLivenessAnalysis.cpp
using System;

namespace BeefLLVM.CodeGen;

/// Adds to patch points which registers are live after them, so that the code there does not have to preserve others.
static class StackMapLiveness
{
	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (!func.mFrame.mHasPatchPoint || !func.TargetMachine.mOptions.mEnablePatchPointLiveness)
			return;
		let live = scope LivePhysRegs(func.mRegisterInfo);
		for (let block in func.Blocks)
		{
			live.Clear();
			live.AddLiveOuts(block);
			for (var inst = block.LastBundle; inst != null; inst = inst.PrevBundle)
			{
				if (inst.Opcode == TargetOpcode.PATCHPOINT)
				{
					let mask = func.CreateRegisterMask();
					for (let register in live)
						mask[register >> 3] |= (uint8)(1 << (register & 7));
					func.mRegisterInfo.AdjustStackMapLiveOutMask(mask);
					inst.Add(MachineOperand.RegisterLiveOut(mask));
				}
				live.StepBackward(inst);
			}
		}
	}
}
