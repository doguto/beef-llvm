// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/{GraphTraits,PostOrderIterator}.h
using System;
using System.Collections;

namespace BeefLLVM.Support;

/// A block of a control flow graph. Edges that exist twice are listed twice.
interface IGraphNode<T>
{
	void GetSuccessors(List<T> successors);
	void GetPredecessors(List<T> predecessors);
	void PrintName(String strBuffer);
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
}
