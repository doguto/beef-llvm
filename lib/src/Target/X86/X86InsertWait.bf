// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86InsertWait.cpp
using System;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

/// Waits after x87 instructions so that their exceptions are raised in time, in functions for which that matters.
static class X86InsertWait
{
	static bool IsControl(int opcode)
	{
		switch (opcode)
		{
		case X86.FLDCW16m, X86.FLDENVm, X86.FSTENVm, X86.FRSTORm, X86.FSAVEm, X86.FINCSTP, X86.FDECSTP, X86.FFREE, X86.FFREEP, X86.FNOP, X86.WAIT: return true;
		default: return IsControlWithoutWait(opcode);
		}
	}

	static bool IsControlWithoutWait(int opcode)
	{
		switch (opcode)
		{
		case X86.FNINIT, X86.FNSTSW16r, X86.FNSTSWm, X86.FNSTCW16m, X86.FNCLEX: return true;
		default: return false;
		}
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (!func.mSource.HasFnAttribute(.StrictFP))
			return;
		for (let block in func.Blocks)
		{
			var inst = block.mFirst;
			while (inst != null)
			{
				let next = inst.NextBundle;
				// The next instruction waits itself.
				if (X86InstrInfo.IsX87(inst) && (inst.MayRaiseFPException || inst.MayLoadOrStore) && !IsControl(inst.Opcode) &&
					((next == null) || !X86InstrInfo.IsX87(next) || IsControlWithoutWait(next.Opcode)))
					func.Build(block, next, X86.WAIT, inst.mDebugLoc);
				inst = next;
			}
		}
	}
}
