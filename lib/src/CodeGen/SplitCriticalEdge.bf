// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the splitting of edges in llvm/lib/CodeGen/MachineBasicBlock.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

extension MachineBasicBlock
{
	/// The jump table that the block uses to jump, or -1.
	int JumpTableIndex
	{
		get
		{
			let terminator = FirstTerminator;
			return (terminator != null) ? mFunc.mInstrInfo.GetJumpTableIndex(terminator) : -1;
		}
	}

	/// Whether another block than this may use a jump table.
	bool JumpTableHasOtherUses(int table)
	{
		// All users of the table are predecessors of any block in it.
		MachineBasicBlock target = null;
		for (let block in mFunc.mJumpTables.mTables[table])
		{
			if (block != null)
			{
				target = block;
				break;
			}
		}
		if (target == null)
			return true;
		let condition = scope List<MachineOperand>();
		for (let pred in target.mPredecessors)
		{
			if (pred == this)
				continue;
			condition.Clear();
			// Such branches are direct.
			if (!mFunc.mInstrInfo.AnalyzeBranch(pred, ?, ?, condition))
				continue;
			let other = pred.JumpTableIndex;
			if ((other < 0) || (other == table))
				return true;
		}
		return false;
	}

	/// Whether SplitCriticalEdge can put a block on the edge.
	public bool CanSplitCriticalEdge(MachineBasicBlock successor)
	{
		if (successor.mIsEHPad || successor.mIsInlineAsmBrIndirectTarget)
			return false;
		let table = JumpTableIndex;
		if ((table >= 0) && !JumpTableHasOtherUses(table))
			return true;
		// The terminators must be known to change them.
		MachineBasicBlock target, otherwise;
		if (mFunc.mInstrInfo.AnalyzeBranch(this, out target, out otherwise, scope .()))
			return false;
		// A branch that goes to the same block in either case has two edges.
		return (target == null) || (target != otherwise);
	}

	/// Puts a new block, which it returns, on the edge to a successor, or returns null if that is not possible. The analyses that
	/// the manager has stay right. liveIns has the numbers of the virtual registers that come into each block, if known.
	public MachineBasicBlock SplitCriticalEdge(MachineBasicBlock successor, MachinePassManager manager, Span<SparseBitVector> liveIns = default)
	{
		if (!CanSplitCriticalEdge(successor))
			return null;
		var fallThrough = mNext;
		let added = mFunc.CreateBlock();
		added.mCallFrameSize = successor.mCallFrameSize;
		let table = JumpTableIndex;
		if (table >= 0)
		{
			for (var block in ref mFunc.mJumpTables.mTables[table])
			{
				if (block == successor)
					block = added;
			}
		}
		mFunc.InsertBlock(added, mNext);
		manager.OnEdgeSplitStart(added);

		// Changing the terminators loses the kills of registers there.
		let liveVariables = manager.mLiveVariables;
		let killed = scope List<Register>();
		if (liveVariables != null)
		{
			for (var inst = FirstInstrTerminator; inst != null; inst = inst.mNext)
			{
				for (var operand in ref inst.mOperands)
				{
					if (!operand.IsUse || !operand.Reg.IsValid || !operand.IsKill || operand.IsUndef)
						continue;
					let register = operand.Reg;
					if (register.IsPhysical || liveVariables[register].RemoveKill(inst))
					{
						killed.Add(register);
						operand.IsKill = false;
					}
				}
			}
		}

		ReplaceUsesOfBlockWith(successor, added);
		if (fallThrough == successor)
			fallThrough = added;
		if (table < 0)
			UpdateTerminator(fallThrough);
		added.AddSuccessor(successor);
		if (!added.IsLayoutSuccessor(successor))
		{
			// A merged location with a line is that of all branches.
			let location = FindBranchDebugLoc();
			let isKnown = (location != null) && ((DebugInfo.GetNumber(location, "line") != 0) || (DebugInfo.GetNumber(location, "column") != 0));
			mFunc.mInstrInfo.InsertBranch(added, successor, null, .(), isKnown ? location : null);
		}
		successor.ReplacePHIUsesWith(this, added);
		for (let liveIn in successor.mLiveIns)
			added.mLiveIns.Add(liveIn);

		if (liveVariables != null)
		{
			while (!killed.IsEmpty)
			{
				let register = killed.PopBack();
				for (var inst = mLast; inst != null; inst = inst.mPrev)
				{
					if (!inst.AddRegisterKilled(register, mFunc.mRegisterInfo))
						continue;
					if (register.IsVirtual)
						liveVariables[register].mKills.Add(inst);
					break;
				}
			}
			liveVariables.AddBlock(added, successor, liveIns);
		}
		manager.OnEdgeSplit(this, added, successor);
		return added;
	}
}
