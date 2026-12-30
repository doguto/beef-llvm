// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/MustExecute.cpp (ICFLoopSafetyInfo) and LoopBlocksRPO in llvm/include/llvm/Analysis/LoopIterator.h
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// Tells which instructions of a loop are executed whenever the loop is entered. Has to be told about instructions that
/// are inserted, moved or removed.
class LoopSafetyInfo
{
	ImplicitControlFlowTracking mControlFlow = new .() ~ delete _;
	MemoryWriteTracking mWrites = new .() ~ delete _;
	/// Execution may end in some block, for example by an exception.
	public readonly bool mAnyBlockMayThrow;
	/// The funclets that blocks belong to. Null without funclets.
	public readonly Dictionary<BasicBlock, List<BasicBlock>> mColors ~ if (_ != null) DeleteDictionaryAndValues!(_);

	public this(Loop loop)
	{
		for (let block in loop.mBlocks)
		{
			if (mControlFlow.HasSpecial(block))
			{
				mAnyBlockMayThrow = true;
				break;
			}
		}
		let func = loop.Header.mFunc;
		if (EHPersonality.Classify(func.Personality).IsScoped)
			mColors = EHPersonality.ColorFunclets(func);
	}

	/// For a new block in the same funclets as another one.
	public void CopyColors(BasicBlock block, BasicBlock from)
	{
		if (mColors != null)
			mColors[block] = new .(mColors[from]);
	}

	public void OnInsert(Instruction inst, BasicBlock block)
	{
		mControlFlow.OnInsert(inst, block);
		mWrites.OnInsert(inst, block);
	}

	public void OnRemove(Instruction inst)
	{
		mControlFlow.OnRemove(inst);
		mWrites.OnRemove(inst);
	}

	/// The first iteration does not leave the loop through this exit.
	static bool IsNotTakenFirst(BasicBlock exit, DominatorTree tree, Loop loop)
	{
		let block = exit.SinglePredecessor;
		if (block == null)
			return false;
		let branch = block.Terminator;
		if ((branch.mOpcode != .Br) || (branch.NumOperands != 3))
			return false;
		if (let constant = branch.GetOperand(0) as ConstantInt)
			return branch.GetSuccessor(constant.IsNullValue ? 0 : 1) == exit;
		let compare = branch.GetOperand(0) as CmpInst;
		if (compare == null)
			return false;
		var predicate = compare.mPredicate;
		var phi = compare.GetOperand(0) as PHINode;
		var other = compare.GetOperand(1);
		if ((phi == null) || (phi.mParent != loop.Header))
		{
			predicate = predicate.Swapped;
			phi = compare.GetOperand(1) as PHINode;
			other = compare.GetOperand(0);
			if ((phi == null) || (phi.mParent != loop.Header))
				return false;
		}
		let start = phi.GetValueFor(loop.Preheader);
		let result = InstructionSimplify.SimplifyCmpInst(predicate, start, other, .(exit.mFunc.mModule.mDataLayout, null, tree, null, branch)) as Constant;
		if (result == null)
			return false;
		return (exit == branch.GetSuccessor(0)) ? result.IsZeroValue : result.IsAllOnesValue;
	}

	/// The blocks of the loop that come before block in an iteration.
	static void GetPredecessors(Loop loop, BasicBlock block, HashSet<BasicBlock> result)
	{
		if (block == loop.Header)
			return;
		let worklist = scope List<BasicBlock>();
		void Add(BasicBlock from)
		{
			for (let pred in from.GetPredecessors(.. scope .()))
			{
				if (loop.Contains(pred) && result.Add(pred))
					worklist.Add(pred);
			}
		}
		Add(block);
		while (!worklist.IsEmpty)
		{
			let pred = worklist.PopBack();
			if (pred != loop.Header)
				Add(pred);
		}
	}

	bool IsReachedOnAllPaths(BasicBlock block, DominatorTree tree, Loop loop)
	{
		if (block == loop.Header)
			return true;
		let before = scope HashSet<BasicBlock>();
		GetPredecessors(loop, block, before);
		// A latch before the block starts an iteration without reaching it.
		for (let latch in loop.Header.GetPredecessors(.. scope .()))
		{
			if (before.Contains(latch))
				return false;
		}
		let isChecked = scope HashSet<BasicBlock>();
		for (let pred in before)
		{
			if (mControlFlow.HasSpecial(pred))
				return false;
			// Only reached through the block, by a loop inside.
			if (tree.Dominates(block, pred))
				continue;
			for (let succ in pred.GetSuccessors(.. scope .()))
			{
				if (!isChecked.Add(succ) || (succ == block) || before.Contains(succ))
					continue;
				if (loop.Contains(succ) || !IsNotTakenFirst(succ, tree, loop))
					return false;
			}
		}
		return true;
	}

	public bool IsGuaranteedToExecute(Instruction inst, DominatorTree tree, Loop loop) =>
		!mControlFlow.IsPreceded(inst) && IsReachedOnAllPaths(inst.mParent, tree, loop);

	/// In an iteration.
	public bool IsPrecededByWrite(Instruction inst, Loop loop)
	{
		if (mWrites.IsPreceded(inst))
			return true;
		let before = scope HashSet<BasicBlock>();
		GetPredecessors(loop, inst.mParent, before);
		for (let pred in before)
		{
			if (mWrites.HasSpecial(pred))
				return true;
		}
		return false;
	}
}

extension Loop
{
	/// The blocks in reverse post order of the way through an iteration.
	public void GetReversePostOrder(List<BasicBlock> order)
	{
		let visited = scope HashSet<BasicBlock>()..Add(Header);
		// Blocks with the successors that are left to visit, last one first.
		let stack = scope List<(BasicBlock block, List<BasicBlock> successors)>();
		void Push(BasicBlock block)
		{
			let successors = new List<BasicBlock>();
			block.GetSuccessors(successors);
			BeefLLVM.Support.GraphUtils.Reverse(successors);
			stack.Add((block, successors));
		}
		Push(Header);
		while (!stack.IsEmpty)
		{
			let (block, successors) = stack.Back;
			if (successors.IsEmpty)
			{
				order.Add(block);
				delete successors;
				stack.PopBack();
				continue;
			}
			let succ = successors.PopBack();
			if (Contains(succ) && visited.Add(succ))
				Push(succ);
		}
		BeefLLVM.Support.GraphUtils.Reverse(order);
	}
}
