// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ArgumentStackSlotRebase.cpp
using System;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;

namespace BeefLLVM.Target;

/// Addresses the arguments on the stack through a register that the allocator chooses, where inline assembly overwrites the base pointer.
static class X86ArgumentStackSlotRebase
{
	/// Whether inline assembly changes the base pointer.
	static bool IsBasePointerClobbered(MachineFunction func)
	{
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!inst.IsInlineAsm)
					continue;
				for (let operand in inst.mOperands)
				{
					if (operand.IsReg && operand.Reg.IsPhysical && func.mRegisterInfo.IsSuperOrSubRegisterEq(X86RegisterInfo.cBasePointer, operand.Reg.Physical))
						return true;
				}
			}
		}
		return false;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let source = func.mSource;
		let registerInfo = (X86RegisterInfo)func.mRegisterInfo;
		if (source.HasFnAttribute(.Naked) || !registerInfo.HasBasePointer(func) || !IsBasePointerClobbered(func))
			return;
		if ((source.mCallingConv != CallingConv.cC) && (source.mCallingConv != CallingConv.cX86RegCall))
			return;
		let register = func.mRegInfo.CreateVirtual(registerInfo.GetRegClass(X86RegClass.GR64_ArgRef));
		let frame = func.mFrame;
		// The prologue does what this stands for. The slot keeps the register for the epilogue.
		let slot = frame.CreateSpillObject(X86RegisterInfo.cSlotSize, X86RegisterInfo.cSlotSize);
		let entry = func.FirstBlock;
		((X86MachineFunctionInfo)func.mInfo).mStackPointerSave = func.Build(entry, entry.mFirst, X86.PLEA64r, null).Def(register).Frame(slot).Imm(1).Reg(.None)
			.Imm(X86RegisterInfo.cSlotSize).Reg(.None).With(.FrameSetup);
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.IsDebugInstr)
					continue;
				for (int i < inst.mOperands.Count)
				{
					if (!inst[i].IsFrameIndex || !MachineFrameInfo.IsFixedIndex(inst[i].Index))
						continue;
					let offset = frame[inst[i].Index].mOffset;
					if (offset >= 0)
						registerInfo.ReplaceFrameIndex(inst, i, register, offset);
				}
			}
		}
	}
}
