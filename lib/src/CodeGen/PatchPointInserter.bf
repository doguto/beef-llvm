// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/TargetLoweringBase.cpp: emitPatchPoint
using System;

namespace BeefLLVM.CodeGen;

/// Replaces the frame indices of a stack map, patch point or statepoint by what the tables describe.
static class PatchPointInserter
{
	public static void Run(MachineInstr inst, MachineBasicBlock block)
	{
		let func = block.mFunc;
		let frame = func.mFrame;
		bool hasFrameIndex = false;
		for (let operand in ref inst.mOperands)
			hasFrameIndex |= operand.IsFrameIndex;
		if (!hasFrameIndex)
			return;
		let result = func.Build(block, inst, inst.Opcode, inst.mDebugLoc);
		// Implicit operands of the description are among those that are copied.
		while (result.NumOperands != 0)
			result.RemoveOperand(result.NumOperands - 1);
		result.CloneMemOperands(inst);
		for (int i < inst.NumOperands)
		{
			var operand = inst[i];
			if (!operand.IsFrameIndex)
			{
				// Since Defs are coming before Uses, if Use is tied, then index of Def must be smaller that index of that Use. Also, Defs preserve their position
				// in new MI.
				let tied = operand.IsTied ? inst.FindTiedOperand(i) : i;
				if (operand.IsReg)
					operand.TiedTo = 0;
				result.Add(operand);
				if (tied < i)
					result.TieOperands(tied, result.NumOperands - 1);
				continue;
			}
			let index = operand.Index;
			// Used for spills inserted by StatepointLowering. This codepath is not used for patchpoints/stackmaps at all, for these spilling is done via
			// foldMemoryOperand callback only.
			if (frame[index].mIsStatepointSpillSlot)
			{
				Runtime.Assert(inst.Opcode == TargetOpcode.STATEPOINT);
				result.Imm(StackMaps.cIndirectMemRefOp).Imm((int64)frame[index].mSize).Frame(index).Imm(0);
			}
			// Used by patchpoint, and direct alloca arguments to statepoints
			else
				result.Imm(StackMaps.cDirectMemRefOp).Frame(index).Imm(0);
			// Note: STATEPOINT MMOs are added during SelectionDAG.
			if (inst.Opcode != TargetOpcode.STATEPOINT)
				result.AddMemOperand(func.CreateMemOperand(MachinePointerInfo.FixedStack(func, index), .Load, LLT.Scalar(func.DataLayout.PointerBits()),
					frame[index].mAlign), func);
		}
		inst.Erase();
	}
}
