// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/LoopIterator.h and containsIrreducibleCFG in llvm/include/llvm/Analysis/CFG.h
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// The blocks of a loop in depth first order.
class LoopBlocksDFS
{
	public List<BasicBlock> mPostOrder = new .() ~ delete _;
	/// Positions in the post order.
	Dictionary<BasicBlock, int> mNumbers = new .() ~ delete _;

	public this(Loop loop, LoopInfo loops)
	{
		let work = scope List<(BasicBlock block, int successor)>();
		mNumbers[loop.Header] = -1;
		work.Add((loop.Header, 0));
		while (!work.IsEmpty)
		{
			let (block, index) = work.Back;
			let terminator = block.Terminator;
			if (index == terminator.NumSuccessors)
			{
				mNumbers[block] = mPostOrder.Count;
				mPostOrder.Add(block);
				work.PopBack();
				continue;
			}
			work.Back = (block, index + 1);
			let successor = terminator.GetSuccessor(index);
			// Blocks that no longer belong to a loop may still be in its list.
			if (loop.Contains(loops.GetLoop(successor)) && mNumbers.TryAdd(successor, -1))
				work.Add((successor, 0));
		}
	}

	public int Count => mPostOrder.Count;
	/// The blocks in reverse post order.
	public BasicBlock GetRPO(int index) => mPostOrder[mPostOrder.Count - 1 - index];

	/// An edge leads back to a block that is not the header of a loop around its start.
	public bool HasIrreducibleCFG(LoopInfo loops)
	{
		let successors = scope List<BasicBlock>();
		for (let block in mPostOrder)
		{
			successors.Clear();
			block.GetSuccessors(successors);
			for (let successor in successors)
			{
				if (!mNumbers.TryGetValue(successor, let number) || (number < @block.Index))
					continue;
				var loop = loops.GetLoop(block);
				while ((loop != null) && (loop.Header != successor))
					loop = loop.Parent;
				if (loop == null)
					return true;
			}
		}
		return false;
	}
}
