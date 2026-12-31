// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86LowerTileCopy.cpp
using System;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Copies tiles through memory, since there is no instruction for it.
static class X86LowerTileCopy
{
	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (((X86MachineFunctionInfo)func.mInfo).mAMXProgModel != .ManagedRA)
			return;
		let hasEGPR = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures.HasEGPR;
		let registerInfo = func.mRegisterInfo;
		let tileClass = registerInfo.GetRegClass(X86RegClass.TILE), pointerClass = registerInfo.GetRegClass(X86RegClass.GR64);
		let candidates = scope BitVector();
		registerInfo.GetAllocatableSet(func, candidates, pointerClass);
		for (let block in func.Blocks)
		{
			let used = scope LiveRegUnits(registerInfo);
			used.AddLiveOuts(block);
			MachineInstr previous;
			for (var inst = block.LastBundle; inst != null; inst = previous)
			{
				previous = inst.PrevBundle;
				used.StepBackward(inst);
				if (!inst.IsCopy || !tileClass.Contains(inst[0].Reg.Physical) || !tileClass.Contains(inst[1].Reg.Physical))
					continue;
				let location = inst.mDebugLoc;
				let slot = func.mFrame.CreateSpillObject(tileClass.mSpillSize / 8, (.)tileClass.mSpillAlignment / 8);
				int strideSlot = 0;
				MCRegister stride = 0;
				for (let register in candidates)
				{
					if (used.IsAvailable((.)register))
					{
						stride = (.)register;
						break;
					}
				}
				let isSaved = stride == 0;
				if (isSaved)
				{
					// No register is free. Save one.
					stride = X86.RAX;
					strideSlot = func.mFrame.CreateSpillObject(pointerClass.mSpillSize / 8, (.)pointerClass.mSpillAlignment / 8);
					X86InstrInfo.AddFrameReference(func.Build(block, inst, X86.MOV64mr, location), func, strideSlot).Use(stride);
				}
				func.Build(block, inst, X86.MOV64ri, location).Def(stride).Imm(64);
				let store = X86InstrInfo.AddFrameReference(func.Build(block, inst, hasEGPR ? X86.TILESTORED_EVEX : X86.TILESTORED, location), func, slot)
					.Use(inst[1].Reg, inst[1].IsKill ? RegState.Kill : .None);
				store[X86.AddrIndexReg].Reg = stride;
				let load = X86InstrInfo.AddFrameReference(func.Build(block, inst, hasEGPR ? X86.TILELOADD_EVEX : X86.TILELOADD, location).Def(inst[0].Reg),
					func, slot);
				load[1 + X86.AddrIndexReg].Reg = stride;
				load[1 + X86.AddrIndexReg].IsKill = true;
				if (isSaved)
					X86InstrInfo.AddFrameReference(func.Build(block, inst, X86.MOV64rm, location).Def(stride), func, strideSlot);
				inst.Erase();
			}
		}
	}
}
