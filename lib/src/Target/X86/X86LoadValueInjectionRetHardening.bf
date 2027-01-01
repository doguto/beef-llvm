// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86LoadValueInjectionRetHardening.cpp
using System;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

/// Puts an LFENCE between the load of a return address and the jump to it.
static class X86LoadValueInjectionRetHardening
{
	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		// TODO: Support 32-bit.
		if (!((X86CodeGenSubtarget)func.mSubtarget).mFeatures.UseLVIControlFlowIntegrity || !X86RegisterInfo.Of(func).mIs64Bit)
			return;
		let registerInfo = (X86RegisterInfo)func.mRegisterInfo;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.Opcode != X86.RET64)
					continue;
				let clobbered = registerInfo.FindDeadCallerSavedReg(block, inst);
				if (clobbered != 0)
				{
					func.Build(block, inst, X86.POP64r, null).Def(.(clobbered)).SetFlag(.FrameDestroy);
					func.Build(block, inst, X86.LFENCE, null);
					func.Build(block, inst, X86.JMP64r, null).Reg(.(clobbered));
					inst.Erase();
				}
				else
				{
					// In case there is no available scratch register, we can still read from RSP to assert that RSP points to a valid page. The write
					// to RSP is also helpful because it verifies that the stack's write permissions are intact.
					let write = func.Build(block, inst, X86.SHL64mi, null);
					X86InstrInfo.AddRegOffset(write, .(X86.RSP), false, 0).Imm(0);
					write.AddRegisterDead(X86.EFLAGS, registerInfo);
					func.Build(block, inst, X86.LFENCE, null);
				}
				break;
			}
		}
	}
}
