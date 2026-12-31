// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LoopTraversal.cpp and llvm/include/llvm/CodeGen/LoopTraversal.h
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// An order in which analyses visit blocks so that most of the time all predecessors are known: in reverse post order, but the blocks of a loop are
/// visited again right after the end of the loop.
static class LoopTraversal
{
	public struct Step
	{
		public MachineBasicBlock mBlock;
		/// Whether this is the first visit.
		public bool mIsPrimary;
		/// Whether nothing about its predecessors will change any more.
		public bool mIsDone;
	}

	struct BlockInfo
	{
		public bool mIsVisited;
		/// Edges into it whose sources have been visited, now and at the first visit, and those whose sources are done.
		public int32 mProcessed, mPrimary, mCompleted;
	}

	public static void GetOrder(MachineFunction func, List<Step> result)
	{
		let infos = scope BlockInfo[func.NumBlockIDs];
		bool IsDone(MachineBasicBlock block)
		{
			let info = infos[block.mNumber];
			return info.mIsVisited && (info.mCompleted == info.mPrimary) && (info.mProcessed == block.mPredecessors.Count);
		}
		let blocks = GraphUtils.GetReversePostOrder(func.FirstBlock, .. scope List<MachineBasicBlock>());
		let work = scope List<MachineBasicBlock>();
		for (let block in blocks)
		{
			infos[block.mNumber].mIsVisited = true;
			infos[block.mNumber].mPrimary = infos[block.mNumber].mProcessed;
			bool isPrimary = true;
			work.Add(block);
			while (!work.IsEmpty)
			{
				let active = work.PopBack();
				let isDone = IsDone(active);
				result.Add(.() { mBlock = active, mIsPrimary = isPrimary, mIsDone = isDone });
				for (let successor in active.mSuccessors)
				{
					if (IsDone(successor))
						continue;
					if (isPrimary)
						infos[successor.mNumber].mProcessed++;
					if (isDone)
						infos[successor.mNumber].mCompleted++;
					if (IsDone(successor))
						work.Add(successor);
				}
				isPrimary = false;
			}
		}
		// What is left depends on itself.
		for (let block in blocks)
		{
			if (!IsDone(block))
				result.Add(.() { mBlock = block, mIsPrimary = false, mIsDone = true });
		}
	}
}
