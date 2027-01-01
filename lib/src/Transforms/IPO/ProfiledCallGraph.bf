// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Transforms/IPO/ProfiledCallGraph.h and of the iterators in llvm/include/llvm/ADT/SCCIterator.h for it
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.ProfileData;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.IPO;

/// The calls that a profile saw, whether they were inlined or not
class ProfiledCallGraph
{
	public class Edge
	{
		public Node mSource, mTarget;
		public uint64 mWeight;
	}

	public class Node
	{
		public FunctionId mFunc;
		public SortedMap<FunctionId, Edge> mEdges = new .() ~ delete _;
		// For the search for strongly connected components
		public int mNumber, mLowest;
		// For the order within one
		public Node mGroup;
		public int mNumIncoming;
		public bool mIsQueued, mIsMember;

		public ~this()
		{
			for (let edge in mEdges)
				delete edge.value;
		}
	}

	Node mRoot = new .() ~ delete _;
	List<Node> mNodes = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<uint64, Node> mByName = new .() ~ delete _;

	public this(SampleProfileMap profiles)
	{
		for (let entry in profiles)
			AddCalls(entry.value);
	}

	public this(SampleContextTracker tracker)
	{
		let queue = scope List<ContextTrieNode>();
		for (let child in tracker.mRoot.mChildren)
		{
			AddFunction(child.value.mFunc);
			queue.Add(child.value);
		}
		for (int i = 0; i < queue.Count; i++)
		{
			let caller = queue[i];
			// The targets of calls may contradict the contexts. Only the latter count.
			for (let child in caller.mChildren)
			{
				let callee = child.value;
				AddFunction(callee.mFunc);
				queue.Add(callee);
				uint64 weight = 0;
				if ((callee.mSamples != null) && (caller.mSamples != null))
				{
					weight = callee.mSamples.HeadSamplesEstimate;
					if (let targets = caller.mSamples.FindBody(callee.mCallsite)?.mTargets)
						weight = Math.Max(weight, targets.Get(callee.mSamples.Function));
				}
				AddCall(caller.mFunc, callee.mFunc, weight);
			}
		}
	}

	public void AddFunction(FunctionId func)
	{
		if (!mByName.TryAdd(func.Hash, ?, let node))
			return;
		*node = new .() { mFunc = func };
		mNodes.Add(*node);
		// This makes every node reachable.
		AddEdge(mRoot, *node, 0);
	}

	static void AddEdge(Node source, Node target, uint64 weight)
	{
		if (source.mEdges.TryAdd(target.mFunc, let edge))
			*edge = new .() { mSource = source, mTarget = target };
		(*edge).mWeight += weight;
	}

	void AddCall(FunctionId caller, FunctionId callee, uint64 weight)
	{
		if (mByName.TryGetValue(callee.Hash, let target))
			AddEdge(mByName[caller.Hash], target, weight);
	}

	void AddCalls(FunctionSamples samples)
	{
		AddFunction(samples.Function);
		for (let entry in samples.mBody)
		{
			if (entry.value.mTargets == null)
				continue;
			for (let target in entry.value.mTargets)
			{
				AddFunction(target.key);
				AddCall(samples.Function, target.key, target.value);
			}
		}
		for (let site in samples.mCallsites)
		{
			for (let callee in site.value)
			{
				AddFunction(callee.key);
				AddCall(samples.Function, callee.key, callee.value.HeadSamplesEstimate);
				AddCalls(callee.value);
			}
		}
	}

	/// Callees come before callers. In cycles, the heaviest edges decide if the weights matter.
	public void GetPostOrder(bool sortsCycles, List<FunctionId> order)
	{
		// Tarjan's algorithm
		int lastNumber = 0;
		let pending = scope List<Node>();
		let stack = scope List<(Node node, int next)>();
		let component = scope List<Node>();
		mRoot.mNumber = mRoot.mLowest = ++lastNumber;
		pending.Add(mRoot);
		stack.Add((mRoot, 0));
		while (!stack.IsEmpty)
		{
			let (node, index) = stack.Back;
			if (index < node.mEdges.Count)
			{
				stack.Back.next++;
				let target = node.mEdges[index].value.mTarget;
				if (target.mNumber == 0)
				{
					target.mNumber = target.mLowest = ++lastNumber;
					pending.Add(target);
					stack.Add((target, 0));
				}
				else
					node.mLowest = Math.Min(node.mLowest, target.mNumber);
				continue;
			}
			stack.PopBack();
			if (!stack.IsEmpty)
				stack.Back.node.mLowest = Math.Min(stack.Back.node.mLowest, node.mLowest);
			if (node.mLowest != node.mNumber)
				continue;
			component.Clear();
			repeat
			{
				component.Add(pending.PopBack());
				component.Back.mNumber = int.MaxValue;
			}
			while (component.Back != node);
			if (sortsCycles && (component.Count > 1))
				SortCycle(component);
			for (let member in component)
				order.Add(member.mFunc);
		}
	}

	static Node FindGroup(Node node)
	{
		var node;
		while (node.mGroup != node)
		{
			node.mGroup = node.mGroup.mGroup;
			node = node.mGroup;
		}
		return node;
	}

	/// Goes through a spanning tree of the heaviest edges from the roots down. The result starts with the leaves. (scc_member_iterator)
	static void SortCycle(List<Node> nodes)
	{
		for (let node in nodes)
		{
			node.mGroup = node;
			node.mIsMember = true;
		}
		let edges = scope List<Edge>();
		for (let node in nodes)
		{
			for (let edge in node.mEdges)
			{
				if (edge.value.mTarget.mIsMember)
					edges.Add(edge.value);
			}
		}
		StableSort.Sort(edges, scope (a, b) => b.mWeight <=> a.mWeight);
		let tree = scope HashSet<Edge>();
		for (let edge in edges)
		{
			let source = FindGroup(edge.mSource), target = FindGroup(edge.mTarget);
			if (source == target)
				continue;
			target.mGroup = source;
			tree.Add(edge);
			edge.mTarget.mNumIncoming++;
		}
		let queue = scope List<Node>();
		for (let edge in edges)
		{
			if (!edge.mSource.mIsQueued && (edge.mSource.mNumIncoming == 0))
			{
				edge.mSource.mIsQueued = true;
				queue.Add(edge.mSource);
			}
		}
		for (int i = 0; i < queue.Count; i++)
		{
			for (let edge in queue[i].mEdges)
			{
				if (tree.Contains(edge.value) && (--edge.value.mTarget.mNumIncoming == 0))
					queue.Add(edge.value.mTarget);
			}
		}
		Runtime.Assert(queue.Count == nodes.Count);
		for (let node in nodes)
			node.mIsMember = false;
		GraphUtils.Reverse(queue);
		nodes.Clear();
		nodes.AddRange(queue);
	}
}
