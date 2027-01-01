// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FixupSetCC.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

/// Replaces the extension of a condition by a zero in front of the comparison into which the condition is put. That avoids a partial register write.
static class X86FixupSetCC
{
	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let regInfo = func.mRegInfo;
		let features = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		let dead = scope List<MachineInstr>();
		for (let block in func.Blocks)
		{
			MachineInstr flagsDef = null;
			for (let inst in block.Instructions)
			{
				if (inst.DefinesRegister(X86.EFLAGS, null))
					flagsDef = inst;
				if ((inst.Opcode != X86.SETCCr) && (inst.Opcode != X86.SETZUCCr))
					continue;
				let condition = inst[0].Reg;
				MachineInstr zext = null;
				for (let use in regInfo.UseInstructions(condition))
				{
					if (use.Opcode == X86.MOVZX32rr8)
						zext = use;
				}
				// The zero sets the flags as well, so nothing may need their old value.
				if ((zext == null) || (flagsDef == null) || flagsDef.ReadsRegister(X86.EFLAGS, null))
					continue;
				let regClass = func.mInstrInfo.mRegisterInfo.GetRegClass(features.Is64Bit ? X86RegClass.GR32 : X86RegClass.GR32_ABCD);
				if (regInfo.ConstrainClass(zext[0].Reg, regClass) == null)
					continue;
				let zero = regInfo.CreateVirtual(regClass);
				if (features.HasZU)
				{
					// The instruction clears the rest of the register itself.
					if (features.PreferLegacySetCC)
						inst.mDesc = func.mInstrInfo.Get(X86.SETZUCCr);
					func.Build(zext.mParent, zext, TargetOpcode.IMPLICIT_DEF, zext.mDebugLoc).Def(zero);
				}
				else
					func.Build(block, flagsDef, X86.MOV32r0, inst.mDebugLoc).Def(zero);
				func.Build(zext.mParent, zext, TargetOpcode.INSERT_SUBREG, zext.mDebugLoc).Def(zext[0].Reg).Use(zero).Use(condition)
					.Imm(X86.sub_8bit);
				if (zext.mDebugInstrNum != 0)
					func.mDebugSubstitutions.Add(.() { mSourceInst = zext.mDebugInstrNum, mDestInst = func.GetDebugInstrNum(inst) });
				dead.Add(zext);
			}
		}
		for (let inst in dead)
			inst.Erase();
	}
}
