// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Support/{GenericLoopInfo,GenericLoopInfoImpl}.h
using System;
using System.Collections;
using System.Diagnostics;

namespace BeefLLVM.Support;

/// A natural loop: a header that dominates every block with an edge back to it.
class GenericLoop<T> where T : class, IHashable, IGraphNode<T>
{
	public GenericLoop<T> mParent;
	public List<GenericLoop<T>> mSubLoops = new .() ~ DeleteContainerAndItems!(_);
	/// The header first. Includes the blocks of inner loops.
	public List<T> mBlocks = new .() ~ delete _;
	HashSet<T> mBlockSet = new .() ~ delete _;

	public this(T header)
	{
		AddBlockEntry(header);
	}

	/// For a loop whose blocks are added later, the header first.
	public this()
	{
	}

	public T Header => mBlocks[0];
	public bool IsInnermost => mSubLoops.IsEmpty;
	public bool Contains(T block) => mBlockSet.Contains(block);

	public bool Contains(GenericLoop<T> loop)
	{
		var current = loop;
		while ((current != null) && (current != this))
			current = current.mParent;
		return current != null;
	}

	public int Depth
	{
		get
		{
			int depth = 1;
			for (var loop = mParent; loop != null; loop = loop.mParent)
				depth++;
			return depth;
		}
	}

	public GenericLoop<T> Outermost
	{
		get
		{
			var loop = this;
			while (loop.mParent != null)
				loop = loop.mParent;
			return loop;
		}
	}

	public void AddBlockEntry(T block)
	{
		mBlocks.Add(block);
		mBlockSet.Add(block);
	}

	public void RemoveBlockEntry(T block)
	{
		mBlocks.Remove(block);
		mBlockSet.Remove(block);
	}

	public void MoveToHeader(T block)
	{
		Swap!(mBlocks[mBlocks.IndexOf(block)], mBlocks[0]);
	}

	public void AddChild(GenericLoop<T> loop)
	{
		loop.mParent = this;
		mSubLoops.Add(loop);
	}

	/// The caller takes over the loop.
	public void RemoveChild(GenericLoop<T> loop)
	{
		loop.mParent = null;
		mSubLoops.Remove(loop);
	}

	/// The caller takes over the old loop.
	public void ReplaceChild(GenericLoop<T> old, GenericLoop<T> loop)
	{
		mSubLoops[mSubLoops.IndexOf(old)] = loop;
		loop.mParent = this;
		old.mParent = null;
	}

	/// The number of edges back to the header.
	public int NumBackEdges
	{
		get
		{
			int count = 0;
			for (let pred in Header.GetPredecessors(.. scope .()))
			{
				if (Contains(pred))
					count++;
			}
			return count;
		}
	}

	/// An edge back to the header starts here.
	public bool IsLatch(T block) => HasSuccessor(block, scope [&](successor) => successor == Header);
	public bool IsExiting(T block) => HasSuccessor(block, scope [&](successor) => !Contains(successor));

	static bool HasSuccessor(T block, delegate bool(T) test)
	{
		let successors = scope List<T>();
		block.GetSuccessors(successors);
		for (let successor in successors)
		{
			if (test(successor))
				return true;
		}
		return false;
	}

	public void GetExitingBlocks(List<T> result)
	{
		for (let block in mBlocks)
		{
			if (IsExiting(block))
				result.Add(block);
		}
	}

	/// Appends the target of every edge that leaves the loop, so a block may appear more than once.
	public void GetExitBlocks(List<T> result)
	{
		let successors = scope List<T>();
		for (let block in mBlocks)
		{
			successors.Clear();
			block.GetSuccessors(successors);
			for (let successor in successors)
			{
				if (!Contains(successor))
					result.Add(successor);
			}
		}
	}

	public void GetUniqueExitBlocks(List<T> result)
	{
		let exits = scope List<T>();
		GetExitBlocks(exits);
		let seen = scope HashSet<T>();
		for (let block in exits)
		{
			if (seen.Add(block))
				result.Add(block);
		}
	}

	/// The only element of the list, or null.
	static T Single(List<T> blocks) => (blocks.Count == 1) ? blocks[0] : null;
	public T ExitingBlock => Single(GetExitingBlocks(.. scope .()));
	public T ExitBlock => Single(GetExitBlocks(.. scope .()));
	public T UniqueExitBlock => Single(GetUniqueExitBlocks(.. scope .()));

	/// Every predecessor of an exit block is inside the loop.
	public bool HasDedicatedExits
	{
		get
		{
			let preds = scope List<T>();
			for (let block in GetUniqueExitBlocks(.. scope .()))
				block.GetPredecessors(preds);
			for (let pred in preds)
			{
				if (!Contains(pred))
					return false;
			}
			return true;
		}
	}

	/// The only block outside the loop that branches to the header, or null.
	public T Predecessor
	{
		get
		{
			T found = null;
			for (let pred in Header.GetPredecessors(.. scope .()))
			{
				if (Contains(pred))
					continue;
				if ((found != null) && (found != pred))
					return null;
				found = pred;
			}
			return found;
		}
	}

	/// The block with the only edge back to the header, or null.
	public T Latch
	{
		get
		{
			T found = null;
			for (let pred in Header.GetPredecessors(.. scope .()))
			{
				if (!Contains(pred))
					continue;
				if (found != null)
					return null;
				found = pred;
			}
			return found;
		}
	}

	protected virtual void PrintPrefix(String strBuffer)
	{
	}

	public void Print(String strBuffer, int depth = 0)
	{
		strBuffer.Append(' ', depth * 2);
		PrintPrefix(strBuffer);
		strBuffer.AppendF($"Loop at depth {Depth} containing: ");
		for (let block in mBlocks)
		{
			if (@block.Index > 0)
				strBuffer.Append(',');
			block.PrintName(strBuffer);
			if (block == Header)
				strBuffer.Append("<header>");
			if (IsLatch(block))
				strBuffer.Append("<latch>");
			if (IsExiting(block))
				strBuffer.Append("<exiting>");
		}
		strBuffer.Append('\n');
		for (let loop in mSubLoops)
			loop.Print(strBuffer, depth + 2);
	}
}

/// The loop nest of a function.
class GenericLoopInfo<T, TLoop> where T : class, IHashable, IGraphNode<T> where TLoop : GenericLoop<T>, delete
{
	/// In reverse program order.
	public List<TLoop> mTopLevel = new .() ~ DeleteContainerAndItems!(_);
	/// The innermost loop around each block.
	public Dictionary<T, TLoop> mLoops = new .() ~ delete _;
	function TLoop(T header) mCreate;

	public this(function TLoop(T header) create)
	{
		mCreate = create;
	}

	public TLoop GetLoop(T block) => mLoops.TryGetValue(block, let loop) ? loop : null;
	public bool IsLoopHeader(T block) => GetLoop(block)?.Header == block;
	public int GetDepth(T block) => (GetLoop(block) != null) ? GetLoop(block).Depth : 0;
	public bool IsHeader(T block) => GetLoop(block)?.Header == block;

	public void Analyze(GenericDomTree<T> tree)
	{
		ClearAndDeleteItems!(mTopLevel);
		mLoops.Clear();
		if (tree.mRootNode == null)
			return;
		let nodes = scope List<DomTreeNode<T>>();
		GetPostOrder(tree.mRootNode, nodes);
		let preds = scope List<T>();
		for (let node in nodes)
		{
			preds.Clear();
			node.mBlock.GetPredecessors(preds);
			preds.RemoveAll(scope (pred) =>
				{
					let predNode = tree.GetNode(pred);
					return (predNode == null) || !tree.Dominates(node, predNode);
				});
			if (!preds.IsEmpty)
				DiscoverLoop(mCreate(node.mBlock), preds, tree);
		}

		// Fill the lists in post-order and reverse them once a loop is complete.
		let order = scope List<T>();
		GraphUtils.GetPostOrder(tree.mRootNode.mBlock, order);
		for (let block in order)
		{
			var loop = GetLoop(block);
			if ((loop != null) && (loop.Header == block))
			{
				if (loop.mParent != null)
					loop.mParent.mSubLoops.Add(loop);
				else
					mTopLevel.Add(loop);
				GraphUtils.Reverse(loop.mBlocks, 1);
				GraphUtils.Reverse(loop.mSubLoops);
				loop = (TLoop)loop.mParent;
			}
			for (; loop != null; loop = (TLoop)loop.mParent)
				loop.AddBlockEntry(block);
		}
	}

	static void GetPostOrder(DomTreeNode<T> root, List<DomTreeNode<T>> order)
	{
		let work = scope List<(DomTreeNode<T> node, int child)>();
		work.Add((root, 0));
		while (!work.IsEmpty)
		{
			let (node, child) = work.Back;
			if (child == node.mChildren.Count)
			{
				order.Add(node);
				work.PopBack();
				continue;
			}
			work.Back = (node, child + 1);
			work.Add((node.mChildren[child], 0));
		}
	}

	/// Maps the blocks that reach the back edges without passing the header.
	void DiscoverLoop(TLoop loop, List<T> backEdges, GenericDomTree<T> tree)
	{
		let work = scope List<T>(backEdges.GetEnumerator());
		let preds = scope List<T>();
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			let inner = GetLoop(block);
			if (inner == null)
			{
				if (!tree.IsReachable(block))
					continue;
				mLoops[block] = loop;
				if (block != loop.Header)
					block.GetPredecessors(work);
				continue;
			}
			let outermost = inner.Outermost;
			if (outermost == loop)
				continue;
			outermost.mParent = loop;
			preds.Clear();
			outermost.Header.GetPredecessors(preds);
			for (let pred in preds)
			{
				if (GetLoop(pred) != outermost)
					work.Add(pred);
			}
		}
	}

	/// Outer loops before the ones inside them, in program order.
	public void GetLoopsInPreorder(List<TLoop> result)
	{
		for (int i = mTopLevel.Count - 1; i >= 0; i--)
			AddPreorder(mTopLevel[i], result);
	}

	static void AddPreorder(GenericLoop<T> loop, List<TLoop> result)
	{
		result.Add((TLoop)loop);
		for (let inner in loop.mSubLoops)
			AddPreorder(inner, result);
	}

	/// Puts a new block into a loop and those around it.
	public void AddBlock(T block, TLoop loop)
	{
		mLoops[block] = loop;
		for (var current = loop; current != null; current = (TLoop)current.mParent)
			current.AddBlockEntry(block);
	}

	/// Puts loop in the place of old among the outermost ones. The caller takes over old.
	public void ReplaceTopLevel(TLoop old, TLoop loop)
	{
		mTopLevel[mTopLevel.IndexOf(old)] = loop;
	}

	/// Forgets a block that is about to go away.
	public void RemoveBlock(T block)
	{
		for (var loop = GetLoop(block); loop != null; loop = (TLoop)loop.mParent)
			loop.RemoveBlockEntry(block);
		mLoops.Remove(block);
	}

	public override void ToString(String strBuffer)
	{
		for (let loop in mTopLevel)
			loop.Print(strBuffer);
	}
}
