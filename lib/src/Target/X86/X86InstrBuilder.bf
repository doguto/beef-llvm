// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86InstrBuilder.h
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

extension X86InstrInfo
{
	public static RegState Kill(bool isKill) => isKill ? .Kill : .None;
	public static RegState Dead(bool isDead) => isDead ? .Dead : .None;
	public static RegState Undef(bool isUndef) => isUndef ? .Undef : .None;

	/// The rest of an address after the base register.
	public static MachineInstr AddOffset(MachineInstr inst, int64 offset) => inst.Imm(1).Use(.None).Imm(offset).Use(.None);
	public static MachineInstr AddOffset(MachineInstr inst, MachineOperand offset) => inst.Imm(1).Use(.None).Add(offset).Use(.None);
	public static MachineInstr AddRegOffset(MachineInstr inst, Register register, bool isKill, int64 offset) => AddOffset(inst.Reg(register, Kill(isKill)), offset);
	public static MachineInstr AddRegReg(MachineInstr inst, Register register1, bool isKill1, int subReg1, Register register2, bool isKill2, int subReg2) =>
		inst.Reg(register1, Kill(isKill1), subReg1).Imm(1).Reg(register2, Kill(isKill2), subReg2).Imm(0).Use(.None);

	/// Adds the address of a stack object, and what the instruction does with it.
	public static MachineInstr AddFrameReference(MachineInstr inst, int index, MachineFunction func)
	{
		MachineMemOperand.Flags flags = .None;
		if (inst.mDesc.Has(.MayLoad))
			flags |= .Load;
		if (inst.mDesc.Has(.MayStore))
			flags |= .Store;
		let object = ref func.mFrame[index];
		let memory = func.CreateMemOperand(.FixedStack(func, index), flags, .Scalar((.)object.mSize * 8), object.mAlign);
		return AddOffset(inst.Frame(index), 0).With(memory, func);
	}
}
