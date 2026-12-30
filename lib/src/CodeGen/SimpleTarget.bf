// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/{TargetInstrInfo,TargetRegisterInfo,TargetFrameLowering}.h
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// What the simple pipeline needs to know about the target. The passes ported from upstream use TargetInstrInfo.
abstract class SimpleTarget
{
	/// The opcode of copies between any two registers, see CopyPhysReg.
	public abstract int CopyOpcode { get; }
	/// Defines a register without giving it a value.
	public abstract int ImplicitDefOpcode { get; }

	/// The register that compare instructions define.
	public abstract MCRegister StatusRegister { get; }

	/// Replaces a copy between physical registers with real instructions.
	public abstract void CopyPhysReg(MachineFunction func, MachineInstr before, MCRegister dest, MCRegister source);
	public abstract void StoreToStackSlot(MachineFunction func, MachineBasicBlock block, MachineInstr before, Register source, int frameIndex);
	public abstract void LoadFromStackSlot(MachineFunction func, MachineBasicBlock block, MachineInstr before, Register dest, int frameIndex);
	/// Replaces a pseudo instruction whose registers are known. Returns whether inst was one, in which case it is gone.
	public abstract bool ExpandPostRAPseudo(MachineFunction func, MachineInstr inst);

	/// Registers the allocator must not use, by number.
	public abstract void GetReservedRegisters(MachineFunction func, bool[] reserved);
	public abstract Span<MCRegister> GetCalleeSavedRegisters(MachineFunction func);

	/// Gives every frame object its place, adds prologue and epilogues, and replaces frame indices with addresses.
	public abstract void LowerFrame(MachineFunction func);
}
