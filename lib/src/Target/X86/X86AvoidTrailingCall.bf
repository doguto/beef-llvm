// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86AvoidTrailingCall.cpp
using System;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

/// The Windows x64 unwinder decodes the instruction stream during unwinding. The unwinder decodes forward from the current PC to detect epilogue code patterns.
///
/// First, this means that there must be an instruction after every call instruction for the unwinder to decode. LLVM must maintain the invariant that the last
/// instruction of a function or funclet is not a call, or the unwinder may decode into the next function. Similarly, a call may not immediately precede an
/// epilogue code pattern. As of this writing, the SEH_Epilogue pseudo instruction takes care of that.
///
/// Second, all non-tail call jump targets must be within the *half-open* interval of the bounds of the function. The unwinder distinguishes between internal jump
/// instructions and tail calls in an epilogue sequence by checking the jump target against the function bounds from the .pdata section. This means that the last
/// regular MBB of an LLVM function must not be empty if there are regular jumps targeting it.
///
/// This pass upholds these invariants by ensuring that blocks at the end of a function or funclet are a) not empty and b) do not end in a CALL instruction.
static class X86AvoidTrailingCall
{
	/// A real instruction is a non-meta, non-pseudo instruction. Some pseudos expand to nothing, and some expand to code. This logic conservatively assumes they
	/// might expand to nothing.
	static bool IsCallOrRealInstruction(MachineInstr inst) => inst.IsCall || (!inst.IsPseudo && !inst.IsMetaInstruction);

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		// We don't need to worry about any of the invariants described above if there is no unwind info (CFI).
		if (!func.mHasWinCFI)
			return;
		for (let block in func.Blocks)
		{
			// Look for basic blocks that precede funclet entries or are at the end of the function.
			if ((block.mNext != null) && !block.mNext.mIsEHFuncletEntry)
				continue;
			var last = block.LastBundle;
			while ((last != null) && !IsCallOrRealInstruction(last))
				last = last.PrevBundle;
			// If the block is empty or the last real instruction is a call instruction, insert an int3. If there is a call instruction, insert the int3 between
			// the call and any labels or other meta instructions. If the block is empty, insert at block end.
			if (last == null)
				func.Build(block, null, X86.INT3, null);
			else if (last.IsCall && !last.IsReturn)
				func.Build(block, last.NextBundle, X86.INT3, last.mDebugLoc);
		}
	}
}
