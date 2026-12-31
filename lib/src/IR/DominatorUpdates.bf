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

	/// Passes on the first update of each edge if the graph has the change.
	public static void AddValid(Span<CFGUpdate> updates, delegate void(CFGUpdate update) add)
	{
		for (int i < updates.Length)
		{
			let update = updates[i];
			bool isKnown = update.mFrom == update.mTo;
			for (int j = 0; (j < i) && !isKnown; j++)
				isKnown = (updates[j].mFrom == update.mFrom) && (updates[j].mTo == update.mTo);
			if (!isKnown && (update.mFrom.GetSuccessors(.. scope .()).Contains(update.mTo) == update.mIsInsert))
				add(update);
		}
	}
}

extension DominatorTree
{
	/// Follows changes that have been made to the graph. Those that are not true, such as a deleted edge with another one still
	/// between the blocks, are ignored.
	public void ApplyUpdates(Span<CFGUpdate> updates)
	{
		let valid = scope List<GraphDiff<BasicBlock>.Update>();
		CFGUpdate.AddValid(updates, scope [&] (update) => { valid.Add(.(update.mIsInsert, update.mFrom, update.mTo)); });
		ApplyUpdates(valid);
	}
}

/// Collects changes of the graph and brings the dominator tree up to date with all of them at once. Until then, blocks that are deleted
/// remain in the function with nothing but unreachable in them.
class DomTreeUpdater
{
	DominatorTree mTree;
	List<GraphDiff<BasicBlock>.Update> mPending = new .() ~ delete _;
	List<BasicBlock> mDeleted = new .() ~ delete _;
	HashSet<BasicBlock> mIsDeleted = new .() ~ delete _;

	public this(DominatorTree tree)
	{
		mTree = tree;
	}

	/// All changes must be true, and those of the same edge in order.
	public void ApplyUpdates(Span<CFGUpdate> updates)
	{
		for (let update in updates)
		{
			if (update.mFrom != update.mTo)
				mPending.Add(.(update.mIsInsert, update.mFrom, update.mTo));
		}
	}

	/// Ignores changes that are not true.
	public void ApplyUpdatesPermissive(Span<CFGUpdate> updates)
	{
		CFGUpdate.AddValid(updates, scope [&] (update) => { mPending.Add(.(update.mIsInsert, update.mFrom, update.mTo)); });
	}

	public bool IsPendingDeletion(BasicBlock block) => mIsDeleted.Contains(block);

	/// For a block without predecessors that has only unreachable left.
	public void DeleteBlock(BasicBlock block)
	{
		if (mIsDeleted.Add(block))
			mDeleted.Add(block);
	}

	void EraseDeleted(bool eraseNodes)
	{
		for (let block in mDeleted)
		{
			if (eraseNodes && (mTree.GetNode(block) != null))
				mTree.EraseNode(block);
			block.EraseFromParent();
		}
		mDeleted.Clear();
		mIsDeleted.Clear();
	}

	public void Flush()
	{
		if (!mPending.IsEmpty)
			mTree.ApplyUpdates(mPending);
		mPending.Clear();
		EraseDeleted(true);
	}

	/// For a new entry block.
	public void Recalculate(IRFunction func)
	{
		EraseDeleted(false);
		mPending.Clear();
		mTree.Recalculate(func);
	}
}
