// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/KCFI.cpp and EmitKCFICheck in llvm/lib/Target/X86/X86ISelLowering.cpp
using System;
using BeefLLVM.TargetParser;
using System.Collections;
using BeefLLVM.Target;

namespace BeefLLVM.CodeGen;

/// Checks the type in front of functions before indirect calls with a type.
static class KCFI
{
	public static bool IsEnabled(MachineFunction func) => func.mSource.mModule.GetModuleFlag("kcfi") != null;

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (!IsEnabled(func))
			return;
		// Upstream uses registers that only 64-bit code has here.
		if (Triple(func.mSource.mModule.mTargetTriple).IsX86_32)
			CodeGenError.Fatal("KCFI checks in 32-bit code are not supported yet");
		for (let block in func.Blocks)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if (!inst.IsCall || (inst.CFIType == 0))
					continue;
				// If the call instruction is bundled, we can only emit a check safely if it's the first instruction in the bundle.
				if (inst.IsBundledWithPred && (inst.mPrev.Opcode != TargetOpcode.BUNDLE))
					CodeGenError.Fatal("Cannot emit a KCFI check for a bundled call");
				inst = EmitCheck(func, block, inst);
			}
		}
	}

	/// Returns the call, which may be a new one.
	static MachineInstr EmitCheck(MachineFunction func, MachineBasicBlock block, MachineInstr inst)
	{
		var call = inst;
		let type = inst.CFIType;
		// If the call target is a memory operand, unfold it and use R11 for the call, so KCFI_CHECK won't have to recompute the address.
		switch (inst.Opcode)
		{
		case X86.CALL64m, X86.CALL64m_NT, X86.TAILJMPm64, X86.TAILJMPm64_REX:
			let added = scope List<MachineInstr>();
			if (!func.mInstrInfo.UnfoldMemoryOperand(func, inst, .(X86.R11), true, false, added))
				CodeGenError.Fatal("Failed to unfold memory operand for a KCFI check");
			for (let part in added)
			{
				block.Insert(part, inst);
				call = part;
			}
			inst.Erase();
		}
		Register target = .(X86.R11);
		switch (call.Opcode)
		{
		case X86.CALL64r, X86.CALL64r_ImpCall, X86.CALL64r_NT, X86.TAILJMPr64, X86.TAILJMPr64_REX:
			call[0].IsRenamable = false;
			target = call[0].Reg;
		// The thunks for indirect calls take the target in R11.
		case X86.CALL64pcrel32, X86.TAILJMPd64:
		default: Runtime.FatalError("Unexpected CFI call opcode");
		}
		let check = func.Build(block, call, X86.KCFI_CHECK, call.mDebugLoc).Reg(target).Imm(type);
		// Clear the original call's CFI type.
		call.CFIType = 0;
		// If not already bundled, bundle the check and the call to prevent further changes.
		if (!call.IsBundledWithPred && !call.IsBundledWithSucc)
			MachineInstrBundle.Finalize(block, check, call.mNext);
		return call;
	}

	/// Dissolves the bundles again before output. (UnpackMachineBundles)
	public static void Unpack(MachineFunction func, MachinePassManager manager)
	{
		if (!IsEnabled(func))
			return;
		for (let block in func.Blocks)
		{
			var inst = block.mFirst;
			while (inst != null)
			{
				let next = inst.mNext;
				if (inst.Opcode == TargetOpcode.BUNDLE)
				{
					for (var part = next; (part != null) && part.IsBundledWithPred; part = part.mNext)
					{
						part.UnbundleFromPred();
						for (var operand in ref part.mOperands)
						{
							if (operand.IsReg && operand.IsInternalRead)
								operand.IsInternalRead = false;
						}
					}
					inst.Erase();
				}
				inst = next;
			}
		}
	}
}
