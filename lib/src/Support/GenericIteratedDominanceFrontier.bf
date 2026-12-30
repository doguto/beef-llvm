// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Support/GenericIteratedDominanceFrontier.h
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.Support;

/// Finds where definitions of a variable meet, which is where phi nodes go.
static class IteratedDominanceFrontier
{
	/// Appends the iterated dominance frontier of the defining blocks. With liveIn, only blocks at whose start the
	/// variable is still needed count.
	public static void Calculate<T>(GenericDomTree<T> tree, HashSet<T> defBlocks, HashSet<T> liveIn, List<T> result)
		where T : class, IHashable, IGraphNode<T>
	{
		tree.UpdateDFSNumbers();
		// Deepest first; the DFS number makes the order of blocks on one level definite.
		let queue = scope MaxHeap<DomTreeNode<T>>();
		let visitedQueue = scope HashSet<DomTreeNode<T>>();
		let visitedWork = scope HashSet<DomTreeNode<T>>();
		for (let block in defBlocks)
		{
			let node = tree.GetNode(block);
			if (node == null)
				continue;
			queue.Push(((int64)node.mLevel << 32) | node.mDFSIn, node);
			visitedWork.Add(node);
		}

		let work = scope List<DomTreeNode<T>>();
		let next = scope List<T>();
		while (!queue.IsEmpty)
		{
			let root = queue.Pop();
			// Edges from the subtree of root to nodes that are no deeper than root leave its region.
			work.Add(root);
			while (!work.IsEmpty)
			{
				let node = work.PopBack();
				next.Clear();
				if (tree.mIsPostDom)
					node.mBlock.GetPredecessors(next);
				else
					node.mBlock.GetSuccessors(next);
				for (let block in next)
				{
					let target = tree.GetNode(block);
					if ((target == null) || (target.mLevel > root.mLevel) || !visitedQueue.Add(target))
						continue;
					if ((liveIn != null) && !liveIn.Contains(block))
						continue;
					result.Add(block);
					if (!defBlocks.Contains(block))
						queue.Push(((int64)target.mLevel << 32) | target.mDFSIn, target);
				}
				for (let child in node.mChildren)
				{
					if (visitedWork.Add(child))
						work.Add(child);
				}
			}
		}
	}
}
