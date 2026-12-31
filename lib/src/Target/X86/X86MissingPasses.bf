// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the conditions of machine passes that are not ported, from llvm/lib/CodeGen/{XRayInstrumentation,GCRootLowering}.cpp and
// llvm/lib/Target/X86/{X86SpeculativeLoadHardening,X86LoadValueInjectionLoadHardening,X86SuppressAPXForReloc}.cpp
using System;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

/// Refuses functions that need a pass which does not exist here, rather than leaving out what they ask for.
static class X86MissingPasses
{
	static StringView FindNeeded(MachineFunction func)
	{
		let source = func.mSource;
		if ((source.GetFnAttribute("function-instrument")?.mString == "xray-always") || source.HasFnAttribute("xray-instruction-threshold"))
			return "xray-instrumentation";
		if ((source.mGC != null) && ((source.mGC == "ocaml") || (source.mGC == "erlang")))
			return "gc-analysis";
		if (source.HasFnAttribute(.SpeculativeLoadHardening))
			return "x86-slh";
		let features = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		// Without optimization, x86-seses does it.
		if (features.UseLVILoadHardening && (func.OptLevel != .None))
			return "x86-lvi-load";
		if (!features.HasEGPR && !features.HasNDD && !features.HasNF)
			return "";
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.IsCall)
					continue;
				for (let operand in inst.mOperands)
				{
					if (!operand.IsReg && ((operand.TargetFlags == X86II.MO_GOTTPOFF) || (operand.TargetFlags == X86II.MO_GOTPCREL)))
						return "x86-suppress-apx-for-relocation";
				}
			}
		}
		return "";
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let needed = FindNeeded(func);
		if (!needed.IsEmpty)
			manager.mError.AppendF($"machine pass '{needed}', which the function '{func.mSource.mName}' asks for, is not supported yet");
	}
}
