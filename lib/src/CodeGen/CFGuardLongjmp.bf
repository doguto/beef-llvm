// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/CFGuardLongjmp.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Inserts a symbol after each call to _setjmp, and tells the function about them: these are the places that longjmp may jump to.
static class CFGuardLongjmp
{
	static bool CallsFunctionThatReturnsTwice(MachineInstr inst)
	{
		if (!inst.IsCall)
			return false;
		for (int i < inst.NumOperands)
		{
			if (inst[i].IsGlobal && ((inst[i].Global as IRFunction)?.HasFnAttribute(.ReturnsTwice) ?? false))
				return true;
		}
		return false;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		// Skip modules for which the cfguard flag is not set.
		if (func.mSource.mModule.GetModuleFlag("cfguard") == null)
			return;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!CallsFunctionThatReturnsTwice(inst))
					continue;
				let symbol = func.mContext.GetOrCreateSymbol(scope $"$cfgsj_{func.mSource.Name}{func.mLongjmpTargets.Count}");
				inst.PostSymbol = symbol;
				func.mLongjmpTargets.Add(symbol);
			}
		}
	}
}
