// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86SpeculativeExecutionSideEffectSuppression.cpp
using System;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

/// Puts an LFENCE before memory accesses and groups of branches, so that nothing leaks from what the processor runs on a guess.
static class X86SpeculativeExecutionSideEffectSuppression
{
	static bool HasConstantAddressingMode(MachineInstr inst)
	{
		for (int i = inst.mDesc.mNumDefs; i < inst.mOperands.Count; i++)
		{
			if (inst[i].IsReg && (inst[i].Reg != X86.RIP))
				return false;
		}
		return true;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let features = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		// It is also the fallback for load value injection without optimization.
		if (!CodeGenTuning.sEnableSESES && !features.UseSpeculativeExecutionSideEffectSuppression && !(features.UseLVILoadHardening && (func.OptLevel == .None)))
			return;
		for (let block in func.Blocks)
		{
			MachineInstr firstTerminator = null;
			bool followsFence = false;
			for (let inst in block.Instructions)
			{
				if (inst.Opcode == X86.LFENCE)
				{
					followsFence = true;
					continue;
				}
				// Terminators that load or store are treated separately.
				if (inst.MayLoadOrStore && !inst.IsTerminator)
				{
					if (!followsFence)
						func.Build(block, inst, X86.LFENCE, null);
					if (CodeGenTuning.sSESESOneFencePerBlock)
						break;
				}
				// The fence for a branch has to go before all terminators, as they have to stay together.
				if (inst.IsTerminator && (firstTerminator == null))
					firstTerminator = inst;
				if (!inst.IsBranch || CodeGenTuning.sSESESOmitBranchFences || (CodeGenTuning.sSESESOnlyNonConstant && HasConstantAddressingMode(inst)))
				{
					followsFence = false;
					continue;
				}
				if (!followsFence)
					func.Build(block, firstTerminator, X86.LFENCE, null);
				break;
			}
		}
	}
}
