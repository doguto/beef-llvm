// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/{FEntryInserter,PatchableFunction}.cpp
using System;

namespace BeefLLVM.CodeGen;

/// Room for patching and calls at the start of functions that ask for them.
static class FunctionEntryPasses
{
	/// Inserts the call of __fentry__.
	public static void InsertFEntry(MachineFunction func, MachinePassManager manager)
	{
		if (func.mSource.GetFnAttribute("fentry-call")?.mString != "true")
			return;
		let block = func.FirstBlock;
		func.Build(block, block.mFirst, TargetOpcode.FENTRY_CALL, null);
	}

	public static void InsertPatchable(MachineFunction func, MachinePassManager manager)
	{
		let block = func.FirstBlock;
		if (func.mSource.HasFnAttribute("patchable-function-entry"))
			func.Build(block, block.mFirst, TargetOpcode.PATCHABLE_FUNCTION_ENTER, null);
		else if (func.mSource.HasFnAttribute("patchable-function"))
		{
			let kind = func.mSource.GetFnAttribute("patchable-function").mString;
			if (kind != "prologue-short-redirect")
			{
				manager.mError.AppendF($"'{func.mSource.mName}': unknown value '{kind}' of the attribute 'patchable-function'");
				return;
			}
			func.Build(block, block.mFirst, TargetOpcode.PATCHABLE_OP, null).Imm(2);
			func.mAlign = Math.Max(func.mAlign, 16);
		}
	}
}
