// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/XRayInstrumentation.cpp
using System;
using System.Collections;

namespace BeefLLVM.CodeGen;

/// Marks the entry and the exits of functions, where XRay can put calls of its handlers while the program runs.
static class XRayInstrumentation
{
	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let source = func.mSource;
		let instrument = source.GetFnAttribute("function-instrument")?.mString;
		if ((instrument != null) && (instrument == "xray-never"))
			return;
		if ((instrument == null) || (instrument != "xray-always"))
		{
			let text = source.GetFnAttribute("xray-instruction-threshold")?.mString;
			uint64 threshold = uint64.MaxValue;
			if ((text != null) && (uint64.Parse(text) case .Ok(let value)))
				threshold = value;
			if (threshold == uint64.MaxValue)
				return;
			// Count the number of instructions.
			uint64 count = 0;
			for (let block in func.Blocks)
			{
				for (var inst = block.mFirst; inst != null; inst = inst.mNext)
				{
					// Those inside of bundles do not count.
					if (!inst.IsBundledWithPred)
						count++;
				}
			}
			// Functions with loops may take long even when they are small.
			if ((count < threshold) && (source.HasFnAttribute("xray-ignore-loops") || !HasLoop(func)))
				return;
		}
		// We look for the first non-empty block, so that we can insert the function instrumentation in the appropriate place.
		MachineInstr first = null;
		for (let block in func.Blocks)
		{
			first = block.mFirst;
			if (first != null)
				break;
		}
		if (first == null)
			return;
		if (!source.HasFnAttribute("xray-skip-entry"))
			func.Build(first.mParent, first, TargetOpcode.PATCHABLE_FUNCTION_ENTER, first.mDebugLoc);
		if (!source.HasFnAttribute("xray-skip-exit"))
			ReplaceReturns(func);
	}

	static bool HasLoop(MachineFunction func)
	{
		let dominators = scope MachineDominatorTree(func);
		let loops = scope MachineLoopInfo(dominators);
		return !loops.mTopLevel.IsEmpty;
	}

	/// Replaces all returns and tail calls by PATCHABLE_RET and PATCHABLE_TAIL_CALL with the opcode and the operands. This is for processors
	/// that have a single return instruction.
	static void ReplaceReturns(MachineFunction func)
	{
		let replaced = scope List<MachineInstr>();
		for (let block in func.Blocks)
		{
			for (var inst = block.FirstTerminator; inst != null; inst = inst.NextBundle)
			{
				int opcode;
				if (inst.IsReturn && inst.IsCall)
					// Treat the tail call as a return instruction, which has a different-looking sled than the normal return case.
					opcode = TargetOpcode.PATCHABLE_TAIL_CALL;
				else if (inst.Opcode == func.mInstrInfo.mReturnOpcode)
					opcode = TargetOpcode.PATCHABLE_RET;
				else
					continue;
				let patchable = func.Build(block, inst, opcode, inst.mDebugLoc).Imm(inst.Opcode);
				for (let operand in ref inst.mOperands)
					patchable.Add(operand);
				replaced.Add(inst);
			}
		}
		for (let inst in replaced)
			inst.Erase();
	}
}
