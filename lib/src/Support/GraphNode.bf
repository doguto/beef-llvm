// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/{GraphTraits,PostOrderIterator,SCCIterator}.h
using System;
using System.Collections;

namespace BeefLLVM.Support;

/// A block of a control flow graph. Edges that exist twice are listed twice.
interface IGraphNode<T>
{
	void GetSuccessors(List<T> successors);
	void GetPredecessors(List<T> predecessors);
	void PrintName(String strBuffer);
	/// A number within the graph, and one above all numbers given so far.
	int GetNumber(out int end);
}

static class GraphUtils
{
	/// Reverses the elements from start to the end.
	public static void Reverse<T>(List<T> list, int start = 0)
	{
		for (int a = start, int b = list.Count - 1; a < b; a++, b--)
			Swap!(list[a], list[b]);
	}

	/// Appends every node reachable from entry after all of its successors in the depth-first tree.
	public static void GetPostOrder<T>(T entry, List<T> order) where T : class, IHashable, IGraphNode<T>
	{
		let visited = scope HashSet<T>();
		// Successors not yet visited, last first, with the node they belong to underneath.
		let stack = scope List<(T node, bool expanded)>();
		let successors = scope List<T>();
		stack.Add((entry, false));
		while (!stack.IsEmpty)
		{
			let (node, expanded) = stack.PopBack();
			if (expanded)
			{
				order.Add(node);
				continue;
			}
			if (!visited.Add(node))
				continue;
			stack.Add((node, true));
			successors.Clear();
			node.GetSuccessors(successors);
			for (int i = successors.Count - 1; i >= 0; i--)
			{
				if (!visited.Contains(successors[i]))
					stack.Add((successors[i], false));
			}
		}
	}

	public static void GetReversePostOrder<T>(T entry, List<T> order) where T : class, IHashable, IGraphNode<T>
	{
		GetPostOrder(entry, order);
		Reverse(order);
	}

	/// Finds the strongly connected components of the nodes reachable from the entry. They follow each other in the first list, and the second one has
	/// their ends.
	public static void GetComponents(int entry, Span<List<int>> successors, List<int> nodes, List<int> ends)
	{
		// The time of the visit of each node, 0 if it was not visited, and the earliest one that can be reached from it.
		let visits = scope int[successors.Length];
		let lowest = scope int[successors.Length];
		int time = 0;
		let open = scope List<int>();
		let path = scope List<(int node, int next)>();
		void Visit(int node, ref int time)
		{
			visits[node] = lowest[node] = ++time;
			open.Add(node);
			path.Add((node, 0));
		}
		Visit(entry, ref time);
		while (!path.IsEmpty)
		{
			let node = path.Back.node;
			let next = path.Back.next;
			if (next < successors[node].Count)
			{
				path.Back.next++;
				let succ = successors[node][next];
				if (visits[succ] == 0)
					Visit(succ, ref time);
				else
					lowest[node] = Math.Min(lowest[node], lowest[succ]);
				continue;
			}
			path.PopBack();
			if (!path.IsEmpty)
				lowest[path.Back.node] = Math.Min(lowest[path.Back.node], lowest[node]);
			if (lowest[node] != visits[node])
				continue;
			// The node was visited first in its component.
			int member;
			repeat
			{
				member = open.PopBack();
				nodes.Add(member);
				// Edges to it from other components must not count.
				lowest[member] = int.MaxValue;
			}
			while (member != node);
			ends.Add(nodes.Count);
		}
	}
}
