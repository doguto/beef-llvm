// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86IndirectBranchTracking.cpp
using System;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Target;

/// Marks the places to which indirect branches may go, if the module asks for such a protection.
static class X86IndirectBranchTracking
{
	static void Mark(MachineBasicBlock block, MachineInstr before)
	{
		let opcode = X86RegisterInfo.Of(block.mFunc).mIs64Bit ? X86.ENDBR64 : X86.ENDBR32;
		if ((before == null) || (before.Opcode != opcode))
			block.mFunc.Build(block, before, opcode, MachineBasicBlock.FindDebugLoc(before));
	}

	static bool ReturnsTwice(MachineInstr call) =>
		(call.NumOperands > 0) && call[0].IsGlobal && ((call[0].Global as IRFunction)?.HasFnAttribute(.ReturnsTwice) == true);

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let source = func.mSource;
		if ((source.mModule.GetModuleFlag("cf-protection-branch") == null) && !CodeGenTuning.sEnableIndirectBranchTracking)
			return;
		// Large code calls everything through registers.
		if (!source.HasFnAttribute(.NoCfCheck) && ((func.TargetMachine?.mCodeModel == .Large) || !source.mLinkage.IsLocal || source.HasAddressTaken))
			Mark(func.FirstBlock, func.FirstBlock.mFirst);
		for (let block in func.Blocks)
		{
			if (block.mIsMachineBlockAddressTaken || block.IsIRBlockAddressTaken)
				Mark(block, block.mFirst);
			// Such functions return a second time by an indirect branch.
			for (let inst in block.Instructions)
			{
				if (inst.IsCall && ReturnsTwice(inst))
					Mark(block, inst.NextBundle);
			}
			// Exception handle may indirectly jump to catch pad, So we should add ENDBR before catch pad instructions. For SjLj exception model, it will
			// create a new BB(new landingpad) indirectly jump to the old landingpad.
			if (func.TargetMachine?.mOptions.mExceptionModel == .SjLj)
			{
				for (let inst in block.Instructions)
				{
					if (block.mIsEHPad)
					{
						// The new landing pad has no label.
						if (inst.IsDebugInstr)
							continue;
						Mark(block, inst);
						break;
					}
					if (inst.IsEHLabel && func.mCallSiteLandingPads.ContainsKey(inst[0].Symbol))
					{
						Mark(block, inst.NextBundle);
						break;
					}
				}
				continue;
			}
			if (!block.mIsEHPad)
				continue;
			for (let inst in block.Instructions)
			{
				if (inst.IsEHLabel)
				{
					Mark(block, inst.NextBundle);
					break;
				}
			}
		}
	}
}
