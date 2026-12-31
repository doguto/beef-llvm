// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Support/{GenericDomTree,GenericDomTreeConstruction}.h
using System;
using System.Collections;
using System.Diagnostics;

namespace BeefLLVM.Support;

class DomTreeNode<T> where T : class, IHashable, IGraphNode<T>
{
	/// Null for the virtual exit of a post-dominator tree.
	public T mBlock;
	public DomTreeNode<T> mIDom;
	public List<DomTreeNode<T>> mChildren = new .() ~ delete _;
	public int mLevel;
	public int mDFSIn = -1;
	public int mDFSOut = -1;

	public this(T block, DomTreeNode<T> idom)
	{
		mBlock = block;
		mIDom = idom;
		mLevel = (idom != null) ? idom.mLevel + 1 : 0;
	}

	public void SetIDom(DomTreeNode<T> idom)
	{
		if (mIDom == idom)
			return;
		mIDom.mChildren.Remove(this);
		mIDom = idom;
		idom.mChildren.Add(this);
		UpdateLevel();
	}

	public void UpdateLevel()
	{
		if (mLevel == mIDom.mLevel + 1)
			return;
		let work = scope List<DomTreeNode<T>>();
		work.Add(this);
		while (!work.IsEmpty)
		{
			let node = work.PopBack();
			node.mLevel = node.mIDom.mLevel + 1;
			for (let child in node.mChildren)
			{
				if (child.mLevel != child.mIDom.mLevel + 1)
					work.Add(child);
			}
		}
	}

	bool DominatedBy(DomTreeNode<T> other) => (mDFSIn >= other.mDFSIn) && (mDFSOut <= other.mDFSOut);
	public static bool InSubtree(DomTreeNode<T> node, DomTreeNode<T> root) => node.DominatedBy(root);
}

/// Dominators, or post-dominators below a virtual exit block, built with the Semi-NCA algorithm.
/// Changes to the graph need another Calculate, the direct edits below, or for dominators InsertEdge and DeleteEdge.
class GenericDomTree<T> where T : class, IHashable, IGraphNode<T>
{
	class Info
	{
		public int mNumber, mParent, mSemi, mLabel;
		public T mIDom;
		public List<int> mReverseChildren = new .() ~ delete _;

		public void Clear()
		{
			mNumber = mParent = mSemi = mLabel = 0;
			mIDom = null;
			mReverseChildren.Clear();
		}
	}

	/// The numbered nodes of one construction. Numbers start at 1.
	class Builder
	{
		public bool mIsPostDom;
		GraphDiff<T> mView;
		public List<T> mNodes = new .() ~ delete _;
		public Dictionary<T, Info> mInfos = new .() ~ DeleteDictionaryAndValues!(_);
		public Info mVirtualInfo = new .() ~ delete _;

		public this(bool isPostDom, GraphDiff<T> view = null)
		{
			mIsPostDom = isPostDom;
			mView = view;
			mNodes.Add(null);
		}

		public Info GetInfo(T node)
		{
			if (node == null)
				return mVirtualInfo;
			if (mInfos.TryGetValue(node, let info))
				return info;
			let created = new Info();
			mInfos[node] = created;
			return created;
		}

		public void AddVirtualRoot()
		{
			let info = GetInfo(null);
			info.mNumber = info.mSemi = info.mLabel = 1;
			mNodes.Add(null);
		}

		/// Numbers what start reaches: along the edges for dominators, against them for post-dominators, and the other
		/// way round when reverse is set.
		/// Edges for which descend is false are not followed.
		public int RunDFS(T start, int lastNumber, bool reverse, int attachTo, Dictionary<T, int> order = null, delegate bool(T from, T to) descend = null)
		{
			var lastNumber;
			let work = scope List<(T node, int parent)>();
			let next = scope List<T>();
			work.Add((start, attachTo));
			GetInfo(start).mParent = attachTo;
			while (!work.IsEmpty)
			{
				let (node, parent) = work.PopBack();
				let info = GetInfo(node);
				info.mReverseChildren.Add(parent);
				if (info.mNumber != 0)
					continue;
				info.mParent = parent;
				info.mNumber = info.mSemi = info.mLabel = ++lastNumber;
				mNodes.Add(node);

				next.Clear();
				if (reverse != mIsPostDom)
					GetPredecessors(node, next, mView);
				else
					GetSuccessors(node, next, mView);
				if ((order != null) && (next.Count > 1))
				{
					// Insertion sort: stable and short lists.
					for (int i = 1; i < next.Count; i++)
					{
						let moved = next[i];
						int to = i;
						for (; (to > 0) && (order[next[to - 1]] > order[moved]); to--)
							next[to] = next[to - 1];
						next[to] = moved;
					}
				}
				for (let successor in next)
				{
					if ((descend == null) || descend(node, successor))
						work.Add((successor, lastNumber));
				}
			}
			return lastNumber;
		}

		int Eval(int number, int lastLinked, List<Info> stack, List<Info> infos)
		{
			var info = infos[number];
			if (info.mParent < lastLinked)
				return info.mLabel;
			repeat
			{
				stack.Add(info);
				info = infos[info.mParent];
			}
			while (info.mParent >= lastLinked);

			// Path compression.
			var parent = info;
			var parentLabel = infos[parent.mLabel];
			repeat
			{
				info = stack.PopBack();
				info.mParent = parent.mParent;
				let label = infos[info.mLabel];
				if (parentLabel.mSemi < label.mSemi)
					info.mLabel = parent.mLabel;
				else
					parentLabel = label;
				parent = info;
			}
			while (!stack.IsEmpty);
			return info.mLabel;
		}

		public void RunSemiNCA()
		{
			let infos = scope List<Info>();
			infos.Add(null);
			for (int i = 1; i < mNodes.Count; i++)
			{
				let info = GetInfo(mNodes[i]);
				info.mIDom = mNodes[info.mParent];
				infos.Add(info);
			}
			let stack = scope List<Info>();
			for (int i = mNodes.Count - 1; i >= 2; i--)
			{
				let info = infos[i];
				info.mSemi = info.mParent;
				for (let number in info.mReverseChildren)
				{
					let semi = infos[Eval(number, i + 1, stack, infos)].mSemi;
					if (semi < info.mSemi)
						info.mSemi = semi;
				}
			}
			for (int i = 2; i < mNodes.Count; i++)
			{
				let info = infos[i];
				let semi = infos[info.mSemi].mNumber;
				var candidate = info.mIDom;
				while (GetInfo(candidate).mNumber > semi)
					candidate = GetInfo(candidate).mIDom;
				info.mIDom = candidate;
			}
		}
	}

	static void GetPredecessors(T node, List<T> result, GraphDiff<T> view)
	{
		node.GetPredecessors(result);
		view?.AdjustPredecessors(node, result);
	}

	/// The last ones first.
	static void GetSuccessors(T node, List<T> result, GraphDiff<T> view)
	{
		node.GetSuccessors(result);
		GraphUtils.Reverse(result);
		view?.AdjustSuccessors(node, result);
	}

	public readonly bool mIsPostDom;
	/// The graph at the current one of several updates, or null.
	GraphDiff<T> mView;
	/// The length of the array of nodes upstream, which has blocks at their numbers. It decides when to compute everything again.
	int mStorageSize;
	public List<T> mRoots = new .() ~ delete _;
	public DomTreeNode<T> mRootNode;
	Dictionary<T, DomTreeNode<T>> mNodes = new .() ~ DeleteDictionaryAndValues!(_);
	DomTreeNode<T> mVirtualNode ~ delete _;
	bool mDFSValid;
	int mSlowQueries;

	public this(bool isPostDom)
	{
		mIsPostDom = isPostDom;
	}

	public DomTreeNode<T> GetNode(T block)
	{
		if (block == null)
			return mVirtualNode;
		return mNodes.TryGetValue(block, let node) ? node : null;
	}

	DomTreeNode<T> CreateNode(T block, DomTreeNode<T> idom = null)
	{
		let node = new DomTreeNode<T>(block, idom);
		if (block == null)
			mVirtualNode = node;
		else
		{
			mNodes[block] = node;
			let number = block.GetNumber(let end);
			if (number + 1 >= mStorageSize)
				mStorageSize = Math.Max(end, number + 2);
		}
		if (idom != null)
			idom.mChildren.Add(node);
		return node;
	}

	static bool HasSuccessors(T node)
	{
		let successors = scope List<T>();
		node.GetSuccessors(successors);
		return !successors.IsEmpty;
	}

	/// Nodes without successors, and one node for each infinite loop.
	void FindPostDomRoots(Span<T> blocks)
	{
		let builder = scope Builder(true);
		builder.AddVirtualRoot();
		int number = 1;
		for (let block in blocks)
		{
			if (HasSuccessors(block))
				continue;
			mRoots.Add(block);
			number = builder.RunDFS(block, number, false, 1);
		}
		if (blocks.Length + 1 == number)
			return;

		// The order of blocks decides, so that swapped branch targets give the same tree.
		let order = scope Dictionary<T, int>();
		for (let block in blocks)
			order[block] = @block.Index;
		for (let block in blocks)
		{
			if (builder.GetInfo(block).mNumber != 0)
				continue;
			// The furthest point that can be reached becomes the root.
			let last = builder.RunDFS(block, number, true, number, order);
			let furthest = builder.mNodes[last];
			mRoots.Add(furthest);
			for (int i = last; i > number; i--)
			{
				builder.GetInfo(builder.mNodes[i]).Clear();
				builder.mNodes.PopBack();
			}
			number = builder.RunDFS(furthest, number, false, 1);
		}

		// Drop roots from which another root can be reached.
		for (int i = 0; i < mRoots.Count; i++)
		{
			if (!HasSuccessors(mRoots[i]))
				continue;
			let walk = scope Builder(true);
			let count = walk.RunDFS(mRoots[i], 0, true, 0);
			for (int at = 2; at <= count; at++)
			{
				if (!mRoots.Contains(walk.mNodes[at]))
					continue;
				mRoots[i] = mRoots.Back;
				mRoots.PopBack();
				i--;
				break;
			}
		}
	}

	/// Builds the tree for the given blocks, the first of which is the entry.
	public void Calculate(Span<T> blocks)
	{
		for (let node in mNodes.Values)
			delete node;
		mNodes.Clear();
		mStorageSize = 0;
		DeleteAndNullify!(mVirtualNode);
		mRoots.Clear();
		mRootNode = null;
		mDFSValid = false;
		mSlowQueries = 0;
		if (blocks.IsEmpty)
			return;

		let builder = scope Builder(mIsPostDom);
		if (mIsPostDom)
		{
			FindPostDomRoots(blocks);
			builder.AddVirtualRoot();
			int number = 1;
			for (let root in mRoots)
				number = builder.RunDFS(root, number, false, 1);
		}
		else
		{
			mRoots.Add(blocks[0]);
			builder.RunDFS(blocks[0], 0, false, 0);
		}
		builder.RunSemiNCA();

		mRootNode = CreateNode(mIsPostDom ? null : blocks[0]);
		for (int i = 2; i < builder.mNodes.Count; i++)
			GetOrCreate(builder.mNodes[i], builder);
	}

	DomTreeNode<T> GetOrCreate(T block, Builder builder)
	{
		let existing = GetNode(block);
		return existing ?? CreateNode(block, GetOrCreate(builder.GetInfo(block).mIDom, builder));
	}

	// Queries. Unreachable blocks have no node: everything dominates them, and they dominate only themselves.

	public bool IsReachable(T block) => GetNode(block) != null;

	public bool Dominates(DomTreeNode<T> a, DomTreeNode<T> b)
	{
		if ((a == b) || (b == null))
			return true;
		if (a == null)
			return false;
		if (b.mIDom == a)
			return true;
		if ((a.mIDom == b) || (a.mLevel >= b.mLevel))
			return false;
		if (!mDFSValid)
		{
			// Numbering pays off once there are many queries.
			if (++mSlowQueries <= 32)
			{
				var node = b;
				while ((node.mIDom != null) && (node.mIDom.mLevel >= a.mLevel))
					node = node.mIDom;
				return node == a;
			}
			UpdateDFSNumbers();
		}
		return DomTreeNode<T>.InSubtree(b, a);
	}

	public bool Dominates(T a, T b) => (a == b) || Dominates(GetNode(a), GetNode(b));
	public bool ProperlyDominates(T a, T b) => (a != b) && Dominates(GetNode(a), GetNode(b));
	public bool ProperlyDominates(DomTreeNode<T> a, DomTreeNode<T> b) => (a != b) && Dominates(a, b);

	/// Both blocks must be reachable. Null for the virtual exit.
	public T FindNearestCommonDominator(T a, T b)
	{
		if (!mIsPostDom && ((a == mRoots[0]) || (b == mRoots[0])))
			return mRoots[0];
		var nodeA = GetNode(a);
		var nodeB = GetNode(b);
		while (nodeA != nodeB)
		{
			if (nodeA.mLevel < nodeB.mLevel)
				Swap!(nodeA, nodeB);
			nodeA = nodeA.mIDom;
		}
		return nodeA.mBlock;
	}

	/// Appends the blocks that block dominates, itself included.
	public void GetDescendants(T block, List<T> result)
	{
		let root = GetNode(block);
		if (root == null)
			return;
		let work = scope List<DomTreeNode<T>>();
		work.Add(root);
		while (!work.IsEmpty)
		{
			let node = work.PopBack();
			result.Add(node.mBlock);
			work.AddRange(node.mChildren);
		}
	}

	public void UpdateDFSNumbers()
	{
		if (mDFSValid)
		{
			mSlowQueries = 0;
			return;
		}
		if (mRootNode == null)
			return;
		let work = scope List<(DomTreeNode<T> node, int child)>();
		int number = 0;
		mRootNode.mDFSIn = number++;
		work.Add((mRootNode, 0));
		while (!work.IsEmpty)
		{
			let (node, child) = work.Back;
			if (child == node.mChildren.Count)
			{
				node.mDFSOut = number++;
				work.PopBack();
				continue;
			}
			work.Back = (node, child + 1);
			node.mChildren[child].mDFSIn = number++;
			work.Add((node.mChildren[child], 0));
		}
		mSlowQueries = 0;
		mDFSValid = true;
	}

	// Edits

	public DomTreeNode<T> AddNewBlock(T block, T idom)
	{
		mDFSValid = false;
		return CreateNode(block, GetNode(idom));
	}

	public void ChangeImmediateDominator(T block, T idom)
	{
		mDFSValid = false;
		GetNode(block).SetIDom(GetNode(idom));
	}

	/// Adds a block that some of the edges into its only successor now pass, before other edges change.
	public void SplitBlock(T newBlock)
	{
		let successors = newBlock.GetSuccessors(.. scope .());
		Debug.Assert(successors.Count == 1);
		let successor = successors[0];
		bool dominatesSuccessor = true;
		for (let pred in successor.GetPredecessors(.. scope .()))
		{
			if ((pred != newBlock) && IsReachable(pred) && !Dominates(successor, pred))
			{
				dominatesSuccessor = false;
				break;
			}
		}
		T idom = null;
		for (let pred in newBlock.GetPredecessors(.. scope .()))
		{
			if (IsReachable(pred))
				idom = (idom != null) ? FindNearestCommonDominator(idom, pred) : pred;
		}
		if (idom == null)
			return;
		AddNewBlock(newBlock, idom);
		if (dominatesSuccessor)
			ChangeImmediateDominator(successor, newBlock);
	}

	/// Adds a new entry block in front of the old one.
	public void SetNewRoot(T block)
	{
		mDFSValid = false;
		let old = mRootNode;
		mRootNode = CreateNode(block, null);
		mRoots[0] = block;
		old.SetIDom(mRootNode);
	}

	/// Removes a block that dominates no other.
	public void EraseNode(T block)
	{
		let node = GetNode(block);
		Debug.Assert(node.mChildren.IsEmpty);
		mDFSValid = false;
		if (node.mIDom != null)
			RemoveUnordered(node.mIDom.mChildren, node);
		mNodes.Remove(block);
		delete node;
		if (mIsPostDom && mRoots.Contains(block))
			RemoveUnordered(mRoots, block);
	}

	// Incremental updates, for dominators only. The graph must already have the change.

	/// Follows several changes. Each edge can appear only once, and all of them must be true.
	public void ApplyUpdates(Span<GraphDiff<T>.Update> updates)
	{
		let view = scope GraphDiff<T>(updates);
		int count = view.Count;
		if (count == 0)
			return;
		if (count == 1)
		{
			Apply(view.Pop());
			return;
		}
		if (count > ((mStorageSize <= 100) ? mStorageSize : mStorageSize / 40))
		{
			RebuildAll();
			return;
		}
		mView = view;
		// Computing the whole tree uses the graph with all changes.
		while ((view.Count > 0) && (mView != null))
			Apply(view.Pop());
		mView = null;
	}

	void Apply(GraphDiff<T>.Update update)
	{
		if (update.mIsInsert)
			InsertEdge(update.mFrom, update.mTo);
		else
			DeleteEdge(update.mFrom, update.mTo);
	}

	void RebuildAll()
	{
		mView = null;
		var root = mRoots[0];
		Calculate(.(&root, 1));
	}

	public void InsertEdge(T from, T to)
	{
		Debug.Assert(!mIsPostDom);
		let fromNode = GetNode(from);
		if (fromNode == null)
			return;
		mDFSValid = false;
		if (let toNode = GetNode(to))
			InsertReachable(fromNode, toNode);
		else
			InsertUnreachable(fromNode, to);
	}

	void InsertReachable(DomTreeNode<T> from, DomTreeNode<T> to)
	{
		let common = GetNode(FindNearestCommonDominator(from.mBlock, to.mBlock));
		int commonLevel = common.mLevel;
		if (commonLevel + 1 >= to.mLevel)
			return;

		// A node is affected if a path leads to it from the new edge on which no node is above it in the tree. Visit
		// the deepest nodes first.
		let bucket = scope List<DomTreeNode<T>>();
		let visited = scope HashSet<DomTreeNode<T>>();
		let affected = scope List<DomTreeNode<T>>();
		let unaffected = scope List<DomTreeNode<T>>();
		let successors = scope List<T>();
		bucket.Add(to);
		visited.Add(to);
		while (!bucket.IsEmpty)
		{
			var node = PopDeepest(bucket);
			affected.Add(node);
			let level = node.mLevel;
			while (true)
			{
				successors.Clear();
				GetSuccessors(node.mBlock, successors, mView);
				for (let successor in successors)
				{
					let next = GetNode(successor);
					// Other new edges may lead to blocks that are not in the tree yet.
					if ((next == null) || (next.mLevel <= commonLevel + 1) || !visited.Add(next))
						continue;
					if (next.mLevel > level)
						unaffected.Add(next);
					else
						PushByLevel(bucket, next);
				}
				if (unaffected.IsEmpty)
					break;
				node = unaffected.PopBack();
			}
		}
		for (let node in affected)
			node.SetIDom(common);
	}

	// A heap with the deepest node on top. Which one of several on the same level comes first is up to the C++ library upstream; this is
	// what std::push_heap and std::pop_heap of libstdc++ do.

	static void PushByLevel(List<DomTreeNode<T>> heap, DomTreeNode<T> node)
	{
		heap.Add(node);
		RaiseInHeap(heap, heap.Count - 1, node);
	}

	static void RaiseInHeap(List<DomTreeNode<T>> heap, int position, DomTreeNode<T> node)
	{
		int hole = position;
		while ((hole > 0) && (heap[(hole - 1) / 2].mLevel < node.mLevel))
		{
			heap[hole] = heap[(hole - 1) / 2];
			hole = (hole - 1) / 2;
		}
		heap[hole] = node;
	}

	static DomTreeNode<T> PopDeepest(List<DomTreeNode<T>> heap)
	{
		let top = heap[0];
		let moved = heap.PopBack();
		int count = heap.Count;
		if (count == 0)
			return top;
		int hole = 0;
		while (2 * hole + 2 < count)
		{
			int child = 2 * hole + 2;
			if (heap[child].mLevel < heap[child - 1].mLevel)
				child--;
			heap[hole] = heap[child];
			hole = child;
		}
		if (2 * hole + 2 == count)
		{
			heap[hole] = heap[2 * hole + 1];
			hole = 2 * hole + 1;
		}
		RaiseInHeap(heap, hole, moved);
		return top;
	}

	void InsertUnreachable(DomTreeNode<T> from, T to)
	{
		let connecting = scope List<(T from, DomTreeNode<T> to)>();
		let builder = scope Builder(false, mView);
		builder.RunDFS(to, 0, false, 0, null, scope [&](start, end) =>
			{
				let node = GetNode(end);
				if (node != null)
					connecting.Add((start, node));
				return node == null;
			});
		builder.RunSemiNCA();
		builder.GetInfo(to).mIDom = from.mBlock;
		for (int i = 1; i < builder.mNodes.Count; i++)
			GetOrCreate(builder.mNodes[i], builder);
		for (let (start, end) in connecting)
			InsertReachable(GetNode(start), end);
	}

	public void DeleteEdge(T from, T to)
	{
		Debug.Assert(!mIsPostDom);
		let fromNode = GetNode(from);
		let toNode = GetNode(to);
		if ((fromNode == null) || (toNode == null))
			return;
		let common = GetNode(FindNearestCommonDominator(from, to));
		if (toNode == common)
			return;
		mDFSValid = false;
		if ((fromNode != toNode.mIDom) || HasProperSupport(toNode))
			RebuildBelow(common);
		else
			DeleteUnreachable(toNode);
	}

	/// Whether the node can be reached without passing through itself.
	bool HasProperSupport(DomTreeNode<T> node)
	{
		for (let pred in GetPredecessors(node.mBlock, .. scope .(), mView))
		{
			if (IsReachable(pred) && (FindNearestCommonDominator(node.mBlock, pred) != node.mBlock))
				return true;
		}
		return false;
	}

	/// Computes the subtree of top again. If a node is no longer reachable, as the graph has changes that come later, that is done for the
	/// whole tree.
	void RebuildBelow(DomTreeNode<T> top)
	{
		let above = top.mIDom;
		if (above == null)
		{
			RebuildAll();
			return;
		}
		let level = top.mLevel;
		let builder = scope Builder(false, mView);
		builder.RunDFS(top.mBlock, 0, false, 0, null, scope [&](start, end) =>
			{
				let node = GetNode(end);
				return (node != null) && (node.mLevel > level);
			});
		if (builder.mNodes.Count - 1 != GetDescendants(top.mBlock, .. scope .()).Count)
		{
			RebuildAll();
			return;
		}
		builder.RunSemiNCA();
		builder.GetInfo(top.mBlock).mIDom = above.mBlock;
		for (int i = 1; i < builder.mNodes.Count; i++)
			GetNode(builder.mNodes[i]).SetIDom(GetNode(builder.GetInfo(builder.mNodes[i]).mIDom));
	}

	void DeleteUnreachable(DomTreeNode<T> to)
	{
		// What the lost region leads to may get a dominator further down.
		let affected = scope List<T>();
		let level = to.mLevel;
		let builder = scope Builder(false, mView);
		let last = builder.RunDFS(to.mBlock, 0, false, 0, null, scope [&](start, end) =>
			{
				if (GetNode(end).mLevel > level)
					return true;
				if (!affected.Contains(end))
					affected.Add(end);
				return false;
			});
		// Something below may have lost its way there before this was told.
		if (last != GetDescendants(to.mBlock, .. scope .()).Count)
		{
			RebuildAll();
			return;
		}
		var top = to;
		for (let block in affected)
		{
			let node = GetNode(block);
			let common = GetNode(FindNearestCommonDominator(block, to.mBlock));
			if ((common != node) && (common.mLevel < top.mLevel))
				top = common;
		}
		if (top.mIDom == null)
		{
			RebuildBelow(top);
			return;
		}
		for (int i = last; i > 0; i--)
			EraseNode(builder.mNodes[i]);
		if (top != to)
			RebuildBelow(top);
	}

	static void RemoveUnordered<E>(List<E> list, E item) where E : class
	{
		list[list.IndexOf(item)] = list.Back;
		list.PopBack();
	}

	/// Whether both trees relate the same blocks in the same way.
	public bool IsSame(GenericDomTree<T> other)
	{
		if ((mNodes.Count != other.mNodes.Count) || (mRoots.Count != other.mRoots.Count))
			return false;
		for (let root in mRoots)
		{
			if (!other.mRoots.Contains(root))
				return false;
		}
		for (let (block, node) in mNodes)
		{
			let match = other.GetNode(block);
			if ((match == null) || (match.mIDom?.mBlock != node.mIDom?.mBlock) || (match.mLevel != node.mLevel))
				return false;
		}
		return true;
	}

	public override void ToString(String strBuffer)
	{
		strBuffer.Append("=============================--------------------------------\n");
		strBuffer.Append(mIsPostDom ? "Inorder PostDominator Tree: " : "Inorder Dominator Tree: ");
		if (!mDFSValid)
			strBuffer.AppendF($"DFSNumbers invalid: {mSlowQueries} slow queries.");
		strBuffer.Append('\n');
		if (mRootNode != null)
			Print(mRootNode, strBuffer, 1);
		strBuffer.Append("Roots: ");
		for (let root in mRoots)
		{
			root.PrintName(strBuffer);
			strBuffer.Append(' ');
		}
		strBuffer.Append('\n');
	}

	void Print(DomTreeNode<T> node, String strBuffer, int level)
	{
		strBuffer.Append(' ', 2 * level);
		strBuffer.AppendF($"[{level}] ");
		if (node.mBlock != null)
			node.mBlock.PrintName(strBuffer);
		else
			strBuffer.Append(" <<exit node>>");
		strBuffer.AppendF($" {{{(uint32)node.mDFSIn},{(uint32)node.mDFSOut}}} [{node.mLevel}]\n");
		for (let child in node.mChildren)
			Print(child, strBuffer, level + 1);
	}
}
