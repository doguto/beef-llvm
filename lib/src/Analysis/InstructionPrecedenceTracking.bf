// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/InstructionPrecedenceTracking.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// Remembers the first special instruction of each block, so that asking whether one comes before some instruction is
/// cheap. Must be told about changes.
abstract class InstructionPrecedenceTracking
{
	Dictionary<BasicBlock, Instruction> mFirst = new .() ~ delete _;

	protected abstract bool IsSpecial(Instruction inst);

	/// Null if there is none.
	public Instruction GetFirst(BasicBlock block)
	{
		if (mFirst.TryGetValue(block, let known))
			return known;
		var inst = block.mFirst;
		while ((inst != null) && !IsSpecial(inst))
			inst = inst.mNext;
		mFirst[block] = inst;
		return inst;
	}

	public bool HasSpecial(BasicBlock block) => GetFirst(block) != null;

	/// Whether a special instruction comes before inst in its block.
	public bool IsPreceded(Instruction inst)
	{
		let first = GetFirst(inst.mParent);
		return (first != null) && first.ComesBefore(inst);
	}

	/// An instruction was or will be inserted into the block.
	public void OnInsert(Instruction inst, BasicBlock block)
	{
		if (IsSpecial(inst))
			mFirst.Remove(block);
	}

	/// To be called before an instruction goes away or changes.
	public void OnRemove(Instruction inst)
	{
		if (mFirst.TryGetValue(inst.mParent, let first) && (first == inst))
			mFirst.Remove(inst.mParent);
	}

	/// Users may stop to be special when an operand is replaced.
	public void OnReplace(Instruction inst)
	{
		for (let use in inst.Uses)
		{
			if (let user = use.mUser as Instruction)
				OnRemove(user);
		}
	}

	public void Clear() => mFirst.Clear();
}

/// Tracks instructions behind which execution may not go on, because they throw, exit or do not return.
class ImplicitControlFlowTracking : InstructionPrecedenceTracking
{
	protected override bool IsSpecial(Instruction inst) => !ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(inst);
}

/// Tracks instructions that may write memory.
class MemoryWriteTracking : InstructionPrecedenceTracking
{
	protected override bool IsSpecial(Instruction inst)
	{
		if ((inst as CallBase)?.IntrinsicID == .ExperimentalWidenableCondition)
			return false;
		return inst.MayWriteMemory;
	}
}
