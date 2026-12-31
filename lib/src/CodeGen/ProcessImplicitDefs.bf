// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/ProcessImplicitDefs.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.CodeGen;

/// Turns uses of IMPLICIT_DEF into undefined operands.
static class ProcessImplicitDefs
{
	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let work = scope SetVector<MachineInstr>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.IsImplicitDef)
					work.Add(inst);
			}
			while (!work.IsEmpty)
				Process(work.PopBack(), func, work);
		}
	}

	/// Whether the instruction only passes on values, all of which are undefined.
	static bool CanBecomeImplicitDef(MachineInstr inst)
	{
		if (!inst.IsCopyLike && !inst.IsInsertSubreg && !inst.IsRegSequence && !inst.IsPHI)
			return false;
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsUse && operand.ReadsReg)
				return false;
		}
		return true;
	}

	static void Process(MachineInstr inst, MachineFunction func, SetVector<MachineInstr> work)
	{
		let register = inst[0].Reg;
		if (register.IsVirtual)
		{
			for (let use in func.mRegInfo.UsesNoDebug(register))
			{
				use.IsUndef = true;
				let user = use.mParent;
				if (!CanBecomeImplicitDef(user))
					continue;
				user.mDesc = func.mInstrInfo.Get(TargetOpcode.IMPLICIT_DEF);
				work.Add(user);
			}
			inst.Erase();
			return;
		}
		// The next instruction in the block that has to do with a physical register.
		bool found = false;
		for (var user = inst.mNext; (user != null) && !found; user = user.mNext)
		{
			for (var operand in ref user.mOperands)
			{
				if (!operand.IsReg || !operand.Reg.IsPhysical || !func.mRegisterInfo.Overlap(register, operand.Reg))
					continue;
				found = true;
				if (operand.IsUse)
					operand.IsUndef = true;
			}
		}
		if (found)
		{
			inst.Erase();
			return;
		}
		// The register may be live out. What a former copy read is not needed.
		for (int i = inst.NumOperands - 1; i > 0; i--)
			inst.RemoveOperand(i);
	}
}
