// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/DomTreeUpdater.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.IR;

/// An edge of the control flow graph that is new or gone.
struct CFGUpdate : this(bool mIsInsert, BasicBlock mFrom, BasicBlock mTo)
{
	public static Self Insert(BasicBlock from, BasicBlock to) => .(true, from, to);
	public static Self Delete(BasicBlock from, BasicBlock to) => .(false, from, to);
}

extension DominatorTree
{
	/// Follows changes that have been made to the graph. Those that are not true, such as a deleted edge with another one still
	/// between the blocks, are ignored.
	public void ApplyUpdates(Span<CFGUpdate> updates)
	{
		if (updates.IsEmpty)
			return;
		int count = 0;
		for (let update in updates)
		{
			let exists = update.mFrom.GetSuccessors(.. scope .()).Contains(update.mTo);
			if (exists != update.mIsInsert)
				continue;
			count++;
			if (exists)
				InsertEdge(update.mFrom, update.mTo);
			else
				DeleteEdge(update.mFrom, update.mTo);
		}
		// One by one, the steps above see changes that they were not told about yet.
		if (count > 1)
		{
			let func = mRootNode.mBlock.mFunc;
			let fresh = scope DominatorTree(func);
			if (!IsSame(fresh))
				Recalculate(func);
		}
	}
}
