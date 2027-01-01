// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86WinEHUnwindV2.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;

namespace BeefLLVM.Target;

/// Marks the ends of functions for the second version of the unwind information of Windows, in which the unwinder need not decode instructions.
static class X86WinEHUnwindV2
{
	enum Mode
	{
		/// The function gets the first version where the second one does not fit.
		case Disabled, BestEffort, Required;
	}

	enum State
	{
		case InProlog, HasProlog, InEpilog, FinishedEpilog;
	}

	static Mode GetMode(MachineFunction func)
	{
		let value = CodeGenTuning.sForcedUnwindV2Mode ?? (int)((func.mSource.mModule.GetModuleFlag("winx64-eh-unwindv2") as ConstantInt)?.ZExtValue ?? 0);
		return (value == 0) ? .Disabled : (value == 2) ? .Required : .BestEffort;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let mode = GetMode(func);
		if (mode == .Disabled)
			return;
		let starts = scope List<MachineInstr>();
		let prologCodes = CheckShape(func, starts, let problem);
		if (!problem.IsEmpty)
		{
			if (mode == .Required)
				CodeGenError.Fatal(scope $"Windows x64 Unwind v2 is required, but LLVM has generated incompatible code in function '{func.mSource.Name}': {problem}");
			return;
		}
		if (starts.IsEmpty)
			return;
		// One more for the size of the epilogs, and the last one may not be at the end.
		if (prologCodes + starts.Count + 1 > CodeGenTuning.sMaxUnwindV2Codes)
		{
			if (mode == .Required)
				CodeGenError.Fatal(scope $"Windows x64 Unwind v2 is required, but the function '{func.mSource.Name}' has too many unwind codes. Try splitting the function or reducing the number of places where it exits early with a tail call.");
			return;
		}
		for (let inst in starts)
			func.Build(inst.mParent, inst, X86.SEH_UnwindV2Start, inst.mDebugLoc);
		let first = func.FirstBlock;
		var location = first.mFirst;
		while ((location != null) && (location.mDebugLoc == null))
			location = location.mNext;
		func.Build(first, first.mFirst, X86.SEH_UnwindVersion, location?.mDebugLoc).Imm(2);
	}

	/// Checks that each epilog undoes what the prolog does in the order that the unwinder expects, and collects the instructions from which on it has to know.
	/// Returns about how many unwind codes the prolog needs. problem is empty if all is fine.
	static int CheckShape(MachineFunction func, List<MachineInstr> starts, out StringView problem)
	{
		problem = "";
		var state = State.InProlog;
		let pushed = scope List<int64>();
		var hasStackAlloc = false;
		var hasSetFrame = false;
		var codes = 0;
		mixin Fail(StringView text)
		{
			problem = text;
			return 0;
		}
		void Expect(State expected, StringView what)
		{
			if (state != expected)
				CodeGenError.Fatal(scope $"'{func.mSource.Name}': {what}");
		}

		for (let block in func.Blocks)
		{
			// Epilogs do not cross the borders of blocks.
			var popCount = 0;
			var hasStackDealloc = false;
			MachineInstr start = null;
			for (let inst in block.Instructions)
			{
				switch (inst.Opcode)
				{
				case X86.SEH_PushReg:
					Expect(.InProlog, "SEH_PushReg outside of prolog");
					codes++;
					pushed.Add(inst[0].Imm);
				case X86.SEH_StackAlloc:
					Expect(.InProlog, "SEH_StackAlloc outside of prolog");
					// It may be a large one.
					codes += 3;
					hasStackAlloc = true;
				case X86.SEH_SetFrame:
					Expect(.InProlog, "SEH_SetFrame outside of prolog");
					codes++;
					hasSetFrame = true;
				case X86.SEH_SaveReg, X86.SEH_SaveXMM:
					Expect(.InProlog, "SEH_SaveXMM or SEH_SaveReg outside of prolog");
					codes += 3;
				case X86.SEH_PushFrame:
					Expect(.InProlog, "SEH_PushFrame outside of prolog");
					codes++;
				case X86.SEH_EndPrologue:
					Expect(.InProlog, "SEH_EndPrologue outside of prolog");
					state = .HasProlog;
				case X86.SEH_BeginEpilogue:
					Expect(.HasProlog, "SEH_BeginEpilogue in prolog or another epilog");
					state = .InEpilog;
				case X86.SEH_EndEpilogue:
					Expect(.InEpilog, "SEH_EndEpilogue outside of epilog");
					if (hasStackAlloc != hasStackDealloc)
						Fail!("The prolog made a stack allocation, but the epilog did not deallocate it");
					if (popCount != pushed.Count)
						Fail!("The prolog pushed more registers than the epilog popped");
					starts.Add(start ?? inst);
					state = .FinishedEpilog;
				case X86.MOV64rr:
					if (state == .InEpilog)
					{
						if (!hasSetFrame)
							Fail!("The epilog is setting frame back, but prolog did not set it");
						if (popCount > 0)
							Fail!("The epilog is setting the frame back after popping registers");
						if (hasStackDealloc)
							Fail!("Cannot set the frame back after the stack allocation has been deallocated");
					}
					else if (state == .FinishedEpilog)
						Fail!("Unexpected mov instruction after the epilog");
				case X86.LEA64r, X86.ADD64ri32:
					if (state == .InEpilog)
					{
						if (!hasStackAlloc)
							Fail!("The epilog is deallocating a stack allocation, but the prolog did not allocate one");
						if (popCount > 0)
							Fail!("The epilog is deallocating a stack allocation after popping registers");
						hasStackDealloc = true;
					}
					else if (state == .FinishedEpilog)
						Fail!("Unexpected lea or add instruction after the epilog");
				case X86.POP64r:
					if (state == .FinishedEpilog)
						Fail!("Registers are being popped after the epilog");
					if (state != .InEpilog)
						break;
					let register = (int64)inst[0].Reg.mID;
					if (hasStackAlloc && (popCount == 0) && !pushed.Contains(register))
					{
						// Adjusts the stack pointer.
						hasStackDealloc = true;
						break;
					}
					popCount++;
					if (hasStackAlloc != hasStackDealloc)
						Fail!("Cannot pop registers before the stack allocation has been deallocated");
					if (popCount > pushed.Count)
						Fail!("The epilog is popping more registers than the prolog pushed");
					if (pushed[pushed.Count - popCount] != register)
						Fail!("The epilog is popping a registers in a different order than the prolog pushed them");
					// The unwinder gets the size from the first of these on, without what adjusts the stack pointer.
					if (start == null)
						start = inst;
				default:
					if (inst.IsTerminator)
					{
						if (state == .FinishedEpilog)
							state = .HasProlog;
						else if (state == .InEpilog)
							CodeGenError.Fatal(scope $"'{func.mSource.Name}': Terminator in the middle of the epilog");
					}
					else if (!inst.IsDebugOrPseudoInstr && ((state == .FinishedEpilog) || (state == .InEpilog)))
						Fail!("Unexpected instruction in or after the epilog");
				}
			}
		}
		return codes;
	}
}
