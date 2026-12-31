// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/ExpandPostRAPseudos.cpp
using System;

namespace BeefLLVM.CodeGen;

/// Replaces pseudo instructions by real ones once all registers are known.
static class ExpandPostRAPseudos
{
	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let instrInfo = func.mInstrInfo;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!inst.IsPseudo || instrInfo.ExpandPostRAPseudo(inst))
					continue;
				switch (inst.Opcode)
				{
				case TargetOpcode.SUBREG_TO_REG:
					LowerSubregToReg(inst, func);
				case TargetOpcode.COPY:
					instrInfo.LowerCopy(inst);
				case TargetOpcode.INSERT_SUBREG, TargetOpcode.EXTRACT_SUBREG:
					Runtime.FatalError("Sub-register pseudos should have been eliminated.");
				}
			}
		}
	}

	static void LowerSubregToReg(MachineInstr inst, MachineFunction func)
	{
		let dest = inst[0].Reg.Physical;
		let source = inst[2].Reg.Physical;
		let part = func.mRegisterInfo.GetSubReg(dest, (.)inst[3].Imm);
		// The registers may be the same, but this still says that all of dest is defined.
		if (inst.AllDefsAreDead || ((part == source) && (dest != source)))
		{
			inst.mDesc = func.mInstrInfo.Get(TargetOpcode.KILL);
			inst.RemoveOperand(3);
			inst.RemoveOperand(1);
			return;
		}
		if (part != source)
		{
			func.mInstrInfo.CopyPhysReg(inst.mParent, inst, inst.mDebugLoc, part, source, inst[2].IsKill);
			inst.PrevBundle.AddRegisterDefined(dest, func.mRegisterInfo);
		}
		inst.Erase();
	}
}
