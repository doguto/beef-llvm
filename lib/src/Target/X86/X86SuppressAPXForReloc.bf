// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86SuppressAPXForReloc.cpp
using System;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Suppresses APX features in instructions with relocations. A linker without support for the relocation types of APX could not relax them.
static class X86SuppressAPXForReloc
{
	static int GetDisplacementFlags(MachineInstr inst) =>
		inst[X86II.GetMemoryOperandNo(inst.mDesc.mTSFlags) + X86II.GetOperandBias(inst.mDesc) + X86.AddrDisp].TargetFlags;

	static void SuppressEGPRRegClass(MachineFunction func, MachineInstr inst, int index)
	{
		let register = inst[index].Reg;
		if (!register.IsVirtual)
			return;
		let regInfo = func.mRegInfo;
		regInfo.SetClass(register, ((X86RegisterInfo)func.mRegisterInfo).ConstrainRegClassToNonRex2(regInfo.GetClass(register)));
	}

	/// The result may be replaced by that of a phi that uses it, which may be an extended register. That would be
	/// after PHI elimination and machine copy propagation.
	static void SuppressEGPRRegClassInRegAndUses(MachineFunction func, MachineInstr inst, int index)
	{
		SuppressEGPRRegClass(func, inst, index);
		for (let user in func.mRegInfo.UseInstructions(inst[index].Reg))
		{
			if (user.IsPHI)
				SuppressEGPRRegClass(func, user, 0);
		}
	}

	static void HandleInstructionWithEGPR(MachineFunction func)
	{
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!X86InstrInfo.IsRelaxableMemInstr(inst))
					continue;
				let flags = GetDisplacementFlags(inst);
				if ((flags != X86II.MO_GOTTPOFF) && (flags != X86II.MO_GOTPCREL))
					continue;
				switch (inst.Opcode)
				{
				case X86.TEST32mr, X86.TEST64mr:
					SuppressEGPRRegClassInRegAndUses(func, inst, 5);
				case X86.CMP32rm, X86.CMP64rm, X86.MOV32rm, X86.MOV64rm:
					SuppressEGPRRegClassInRegAndUses(func, inst, 0);
				default:
					SuppressEGPRRegClassInRegAndUses(func, inst, 0);
					SuppressEGPRRegClassInRegAndUses(func, inst, 1);
				}
			}
		}
	}

	static void HandleNDDOrNFInstructions(MachineFunction func)
	{
		let info = func.mInstrInfo;
		let regInfo = func.mRegInfo;
		let regClass = func.mRegisterInfo.GetRegClass(X86RegClass.GR64_NOREX2);
		for (let block in func.Blocks)
		{
			MachineInstr next;
			for (var inst = block.mFirst; inst != null; inst = next)
			{
				next = inst.mNext;
				switch (inst.Opcode)
				{
				case X86.ADD64rm_NF, X86.ADD64mr_NF_ND, X86.ADD64rm_NF_ND:
					if (GetDisplacementFlags(inst) == X86II.MO_GOTTPOFF)
						Runtime.FatalError("Unexpected NF instruction!");
				case X86.ADD64rm_ND:
					let flags = GetDisplacementFlags(inst);
					if ((flags != X86II.MO_GOTTPOFF) && (flags != X86II.MO_GOTPCREL))
						break;
					let source = regInfo.CreateVirtual(regClass);
					func.Build(block, inst, TargetOpcode.COPY, inst.mDebugLoc).Def(source).Reg(inst[1].Reg);
					inst[1].Reg = source;
					inst.mDesc = info.Get(X86.ADD64rm);
					SuppressEGPRRegClassInRegAndUses(func, inst, 0);
					inst.TieOperands(0, 1);
				case X86.ADD64mr_ND:
					let start = X86II.GetMemoryOperandNo(inst.mDesc.mTSFlags);
					if (inst[start + X86.AddrDisp].TargetFlags != X86II.MO_GOTTPOFF)
						break;
					SuppressEGPRRegClassInRegAndUses(func, inst, 0);
					let source = regInfo.CreateVirtual(regClass);
					func.Build(block, inst, TargetOpcode.COPY, inst.mDebugLoc).Def(source).Reg(inst[6].Reg);
					let add = func.Build(block, inst, X86.ADD64rm, inst.mDebugLoc).Def(inst[0].Reg).Reg(source).Reg(inst[1].Reg).Imm(inst[2].Imm).Reg(inst[3].Reg)
						.Add(inst[4]).Reg(inst[5].Reg);
					if (inst.RegisterDefIsDead(X86.EFLAGS, null))
						add[add.FindDef(X86.EFLAGS, null)].IsDead = true;
					inst.Erase();
				default:
				}
			}
		}
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (CodeGenTuning.sEnableAPXForRelocation)
			return;
		let features = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		if (features.HasEGPR)
			HandleInstructionWithEGPR(func);
		if (features.HasNDD || features.HasNF)
			HandleNDDOrNFInstructions(func);
	}
}
