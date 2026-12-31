// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Support/{CFGDiff,CFGUpdate}.h
using System;
using System.Collections;

namespace BeefLLVM.Support;

/// A graph as it was before some updates that have been made to it. Taking the updates back one after the other leads to the current state.
/// Edges are treated as a set.
class GraphDiff<T> where T : class, IHashable, IGraphNode<T>
{
	public struct Update : this(bool mIsInsert, T mFrom, T mTo);

	/// Edges that the graph has now but not yet at this point, and those that it has lost since.
	class Changes
	{
		public List<T> mAbsent = new .() ~ delete _;
		public List<T> mPresent = new .() ~ delete _;

		public List<T> For(bool isInsert) => isInsert ? mAbsent : mPresent;
	}

	Dictionary<T, Changes> mSuccessors = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<T, Changes> mPredecessors = new .() ~ DeleteDictionaryAndValues!(_);
	/// The next one to apply is at the end.
	List<Update> mUpdates = new .() ~ delete _;

	public int Count => mUpdates.Count;

	public this(Span<Update> updates)
	{
		// Updates that cancel each other out go away. The last one of an edge decides about the place.
		for (int i = updates.Length - 1; i >= 0; i--)
		{
			let update = updates[i];
			bool isKnown = false;
			int balance = 0;
			for (int j < updates.Length)
			{
				let other = updates[j];
				if ((other.mFrom != update.mFrom) || (other.mTo != update.mTo))
					continue;
				isKnown |= j > i;
				balance += other.mIsInsert ? 1 : -1;
			}
			if (!isKnown && (balance != 0))
				mUpdates.Add(.(balance > 0, update.mFrom, update.mTo));
		}
		for (let update in mUpdates)
		{
			GetChanges(mSuccessors, update.mFrom).For(update.mIsInsert).Add(update.mTo);
			GetChanges(mPredecessors, update.mTo).For(update.mIsInsert).Add(update.mFrom);
		}
	}

	static Changes GetChanges(Dictionary<T, Changes> map, T node)
	{
		if (map.TryAdd(node, ?, var changes))
			*changes = new .();
		return *changes;
	}

	/// Moves on to the state after the next update.
	public Update Pop()
	{
		let update = mUpdates.PopBack();
		mSuccessors[update.mFrom].For(update.mIsInsert).PopBack();
		mPredecessors[update.mTo].For(update.mIsInsert).PopBack();
		return update;
	}

	static void Adjust(Dictionary<T, Changes> map, T node, List<T> children)
	{
		if (!map.TryGetValue(node, let changes))
			return;
		for (let child in changes.mAbsent)
			children.RemoveAll(scope (known) => known == child);
		children.AddRange(changes.mPresent);
	}

	/// To be called with the current ones, which are the last ones first.
	public void AdjustSuccessors(T node, List<T> successors) => Adjust(mSuccessors, node, successors);
	public void AdjustPredecessors(T node, List<T> predecessors) => Adjust(mPredecessors, node, predecessors);
}
