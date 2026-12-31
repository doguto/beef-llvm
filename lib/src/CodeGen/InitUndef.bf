// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/InitUndef.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// The register allocator can give an undefined operand any register, even that of a result which is written before the operands are read. This gives such
/// operands a definition for the allocator, for which no code comes out.
static class InitUndef
{
	static bool HasEarlyClobber(MachineInstr inst)
	{
		for (let operand in inst.mOperands)
		{
			if (operand.IsReg && operand.IsDef && operand.IsEarlyClobber)
				return true;
		}
		return false;
	}

	static bool IsImplicitlyDefined(Register register, MachineRegisterInfo regInfo)
	{
		for (let def in regInfo.DefInstructions(register))
		{
			if (def.IsImplicitDef)
				return true;
		}
		return false;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let regInfo = func.mRegInfo;
		if (regInfo.mTracksSubRegLiveness)
			Runtime.FatalError("init-undef: liveness of parts of registers is not supported yet");
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if ((inst.mDesc.mNumDefs != 0) && inst.IsRegTiedToUse(0))
				{
					let use = inst.GetTiedUse(0);
					if (!inst[use].Reg.IsValid)
					{
						let register = regInfo.CreateVirtual(func.mInstrInfo.GetRegClass(inst.mDesc, use));
						func.Build(block, inst, TargetOpcode.IMPLICIT_DEF, inst.mDebugLoc).Def(register);
						inst[use].Reg = register;
					}
				}
				if (!HasEarlyClobber(inst))
					continue;
				for (int i = inst.NumExplicitDefs; i < inst.NumOperands; i++)
				{
					let operand = &inst[i];
					if (!operand.IsReg || operand.IsTied || !operand.Reg.IsVirtual || (!operand.IsUndef && !IsImplicitlyDefined(operand.Reg, regInfo)))
						continue;
					let register = regInfo.CreateVirtual(regInfo.GetClass(operand.Reg));
					func.Build(block, inst, TargetOpcode.INIT_UNDEF, inst.mDebugLoc).Def(register);
					operand.Reg = register;
					operand.IsUndef = false;
				}
			}
		}
	}
}
