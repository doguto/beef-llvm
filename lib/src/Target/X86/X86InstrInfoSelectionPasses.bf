// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86InstrInfo.cpp (CGBR and LDTLSCleanup)
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// Sets the register at the start of a function that instruction selection has taken for the address of the global offset table.
static class X86GlobalBaseReg
{
	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let register = ((X86MachineFunctionInfo)func.mInfo).mGlobalBaseReg;
		if (!func.TargetMachine.IsPositionIndependent || !register.IsValid)
			return;
		let block = func.FirstBlock;
		let place = block.mFirst;
		let debugLoc = MachineBasicBlock.FindDebugLoc(place);
		let features = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		if (!features.Is64Bit)
		{
			let counter = features.IsPICStyleGOT ? func.mRegInfo.CreateVirtual(func.mRegisterInfo.GetRegClass(X86RegClass.GR32)) : register;
			func.Build(block, place, X86.MOVPC32r, debugLoc).Def(counter).Imm(0);
			// Addresses are relative to the table instead of this place.
			if (features.IsPICStyleGOT)
				func.Build(block, place, X86.ADD32ri, debugLoc).Def(register).Reg(counter).Add(.External("_GLOBAL_OFFSET_TABLE_", X86II.MO_GOT_ABSOLUTE_ADDRESS));
			return;
		}
		if (func.TargetMachine.mCodeModel != .Large)
		{
			func.Build(block, place, X86.LEA64r, debugLoc).Def(register).Reg(X86.RIP).Imm(0).Reg(.None).Add(.External("_GLOBAL_OFFSET_TABLE_")).Reg(.None);
			return;
		}
		let baseSymbol = func.PICBaseSymbol;
		let regClass = func.mRegisterInfo.GetRegClass(X86RegClass.GR64);
		let here = func.mRegInfo.CreateVirtual(regClass);
		let distance = func.mRegInfo.CreateVirtual(regClass);
		func.Build(block, place, X86.LEA64r, debugLoc).Def(here).Reg(X86.RIP).Imm(0).Reg(.None).Add(.Symbol(baseSymbol)).Reg(.None).PreSymbol = baseSymbol;
		func.Build(block, place, X86.MOV64ri, debugLoc).Def(distance).Add(.External("_GLOBAL_OFFSET_TABLE_", X86II.MO_PIC_BASE_OFFSET));
		func.Build(block, place, X86.ADD64rr, debugLoc).Def(register).Reg(here, .Kill).Reg(distance, .Kill);
	}
}

/// Asks only once for the address of the thread's variables of this module, where one request dominates the others.
static class X86CleanupLocalDynamicTLS
{
	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations || (((X86MachineFunctionInfo)func.mInfo).mNumLocalDynamics < 2))
			return;
		// As upstream, x32 has the 64-bit registers here.
		let is64Bit = X86RegisterInfo.Of(func).mIs64Bit;
		let result = (MCRegister)(is64Bit ? X86.RAX : X86.EAX);
		let work = scope List<(DomTreeNode<MachineBasicBlock> mNode, Register mAddress)>();
		work.Add((manager.Dominators.mRootNode, .None));
		while (!work.IsEmpty)
		{
			var (node, address) = work.PopBack();
			MachineInstr next;
			for (var inst = node.mBlock.mFirst; inst != null; inst = next)
			{
				next = inst.NextBundle;
				if ((inst.Opcode != X86.TLS_base_addr64) && (inst.Opcode != X86.TLS_base_addr32))
					continue;
				if (address.IsValid)
				{
					func.Build(node.mBlock, inst, TargetOpcode.COPY, inst.mDebugLoc).Def(result).Reg(address);
					node.mBlock.Erase(inst);
					continue;
				}
				address = func.mRegInfo.CreateVirtual(func.mRegisterInfo.GetRegClass(is64Bit ? X86RegClass.GR64 : X86RegClass.GR32));
				func.Build(node.mBlock, next, TargetOpcode.COPY, inst.mDebugLoc).Def(address).Reg(result);
			}
			// The first child comes first.
			for (int i = node.mChildren.Count - 1; i >= 0; i--)
				work.Add((node.mChildren[i], address));
		}
	}
}
