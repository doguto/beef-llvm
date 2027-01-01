// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ReturnThunks.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

/// Returns by a jump to a function that the program provides, where a function asks for that.
static class X86ReturnThunks
{
	const String cThunk = "__x86_return_thunk";

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (!func.mSource.HasFnAttribute(.FnRetThunkExtern) || (func.mSource.mName == cThunk))
			return;
		let returns = scope List<MachineInstr>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if ((inst.Opcode == X86.RET64) || (inst.Opcode == X86.RET32))
					returns.Add(inst);
			}
		}
		let hasPrefix = func.mSource.mModule.GetModuleFlag("indirect_branch_cs_prefix") != null;
		for (let inst in returns)
		{
			if (hasPrefix)
				func.Build(inst.mParent, null, X86.CS_PREFIX, inst.mDebugLoc);
			func.Build(inst.mParent, null, X86.TAILJMPd, inst.mDebugLoc).Add(.External(cThunk));
			inst.Erase();
		}
	}
}
