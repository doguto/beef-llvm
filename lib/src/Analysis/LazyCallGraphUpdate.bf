// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the part of llvm/lib/Analysis/LazyCallGraph.cpp that changes a call graph
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

extension LazyCallGraph
{
	/// SCCs that can reach each other by references.
	public class RefSCC : IHashable
	{
		/// Null once this was split up.
		public LazyCallGraph mGraph;
		/// In post-order.
		public List<SCC> mSCCs = new .() ~ delete _;
		public Dictionary<SCC, int> mIndices = new .() ~ delete _;

		public this(LazyCallGraph graph)
		{
			mGraph = graph;
		}

		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(this) >> 4;

		public void UpdateIndices(int from = 0)
		{
			for (int i = from; i < mSCCs.Count; i++)
				mIndices[mSCCs[i]] = i;
		}

		/// Turns a reference into a call. Returns whether SCCs were merged into that of the target. These are given to merged before.
		public bool SwitchInternalEdgeToCall(Node source, Node target, delegate void(Span<SCC>) merged)
		{
			let sourceSCC = mGraph.LookupSCC(source), targetSCC = mGraph.LookupSCC(target);
			if (sourceSCC == targetSCC)
			{
				source.Edges.SetKind(target, true);
				return false;
			}
			let sourceIndex = mIndices[sourceSCC], targetIndex = mIndices[targetSCC];
			if (targetIndex < sourceIndex)
			{
				source.Edges.SetKind(target, true);
				return false;
			}
			void GetSourceConnected(HashSet<SCC> set)
			{
				set.Add(sourceSCC);
				for (int i = sourceIndex + 1; i <= targetIndex; i++)
				{
					if (IsConnected(mSCCs[i], true, scope (node) => set.Contains(mGraph.LookupSCC(node))))
						set.Add(mSCCs[i]);
				}
			}
			void GetTargetConnected(HashSet<SCC> set)
			{
				set.Add(targetSCC);
				let work = scope List<SCC>();
				work.Add(targetSCC);
				while (!work.IsEmpty)
				{
					for (let node in work.PopBack().mNodes)
					{
						for (let edge in node.Edges.mEdges)
						{
							if (!edge.IsLiveCall)
								continue;
							let scc = mGraph.LookupSCC(edge.mNode);
							if ((scc.mOuter == this) && (mIndices[scc] > sourceIndex) && set.Add(scc))
								work.Add(scc);
						}
					}
				}
			}
			let (first, end) = UpdatePostOrder<SCC>(sourceSCC, targetSCC, mSCCs, mIndices, scope => GetSourceConnected, scope => GetTargetConnected);
			let range = scope List<SCC>();
			for (int i = first; i < end; i++)
				range.Add(mSCCs[i]);
			merged?.Invoke(range);
			if (!range.IsEmpty)
			{
				for (let scc in range)
				{
					mIndices.Remove(scc);
					for (let node in scc.mNodes)
					{
						targetSCC.mNodes.Add(node);
						mGraph.mSCCs[node] = targetSCC;
					}
					scc.Clear();
				}
				mSCCs.RemoveRange(first, range.Count);
				UpdateIndices(first);
			}
			source.Edges.SetKind(target, true);
			return !range.IsEmpty;
		}

		static bool IsConnected(SCC scc, bool onlyCalls, delegate bool(Node) test)
		{
			for (let node in scc.mNodes)
			{
				for (let edge in node.Edges.mEdges)
				{
					if ((onlyCalls ? edge.IsLiveCall : edge.IsAlive) && test(edge.mNode))
						return true;
				}
			}
			return false;
		}

		/// Between SCCs.
		public void SwitchTrivialInternalEdgeToRef(Node source, Node target) => source.Edges.SetKind(target, false);

		/// Within one SCC, which may fall apart. Adds the new ones, all but that of the target. They are in front of it in post-order.
		public void SwitchInternalEdgeToRef(Node source, Node target, List<SCC> newSCCs)
		{
			let old = mGraph.LookupSCC(target);
			source.Edges.SetKind(target, false);
			let work = scope List<Node>(old.mNodes.GetEnumerator());
			old.mNodes.Clear();
			for (let node in work)
			{
				node.mDFSNumber = node.mLowLink = 0;
				mGraph.mSCCs.Remove(node);
			}
			// All could reach the target before, so what can still do so stays with it.
			mGraph.AddToSCC(old, target);
			let stack = scope List<(Node mNode, int mEdge)>();
			let pending = scope List<Node>();
			for (let root in work)
			{
				if (root.mDFSNumber != 0)
					continue;
				root.mDFSNumber = root.mLowLink = 1;
				int nextNumber = 2;
				stack.Add((root, root.Edges.Next(0, true)));
				while (!stack.IsEmpty)
				{
					var (node, edge) = stack.PopBack();
					while (edge < node.Edges.mEdges.Count)
					{
						let child = node.Edges.mEdges[edge].mNode;
						if (child.mDFSNumber == 0)
						{
							stack.Add((node, edge));
							child.mDFSNumber = child.mLowLink = nextNumber++;
							node = child;
							edge = node.Edges.Next(0, true);
							continue;
						}
						if (child.mDFSNumber == -1)
						{
							if (mGraph.LookupSCC(child) == old)
							{
								mGraph.AddToSCC(old, node);
								for (let member in pending)
									mGraph.AddToSCC(old, member);
								pending.Clear();
								while (!stack.IsEmpty)
									mGraph.AddToSCC(old, stack.PopBack().mNode);
								node = null;
								break;
							}
						}
						else
							node.mLowLink = Math.Min(node.mLowLink, child.mLowLink);
						edge = node.Edges.Next(edge + 1, true);
					}
					if (node == null)
						break;
					pending.Add(node);
					if (node.mLowLink != node.mDFSNumber)
						continue;
					let scc = mGraph.CreateSCC(this);
					for (let member in PopSCC(pending, node.mDFSNumber, .. scope .()))
						mGraph.AddToSCC(scc, member);
					newSCCs.Add(scc);
				}
			}
			let index = mIndices[old];
			mSCCs.Insert(index, newSCCs);
			UpdateIndices(index);
		}

		/// To another RefSCC that this one refers to.
		public void SwitchOutgoingEdge(Node source, Node target, bool isCall) => source.Edges.SetKind(target, isCall);
		public void InsertInternalRefEdge(Node source, Node target) => source.Edges.Insert(target, false);
		public void InsertOutgoingEdge(Node source, Node target, bool isCall) => source.Edges.Insert(target, isCall);
		public void RemoveOutgoingEdge(Node source, Node target) => source.Edges.Remove(target);

		/// Removes references within this RefSCC, which may fall apart. Then the parts replace it.
		public void RemoveInternalRefEdges(Span<(Node mSource, Node mTarget)> edges)
		{
			for (let (source, target) in edges)
				source.Edges.Remove(target);
			bool isTrivial = true;
			for (let (source, target) in edges)
				isTrivial &= (source == target) || (mGraph.LookupSCC(source) == mGraph.LookupSCC(target));
			if (isTrivial)
				return;

			let work = scope List<Node>();
			for (let scc in mSCCs)
			{
				for (let node in scc.mNodes)
				{
					node.mDFSNumber = node.mLowLink = 0;
					work.Add(node);
				}
			}
			let total = work.Count;
			int numResults = 0;
			let stack = scope List<(Node mNode, int mEdge)>();
			let pending = scope List<Node>();
			while (!work.IsEmpty)
			{
				let root = work.PopBack();
				if (root.mDFSNumber != 0)
					continue;
				root.mDFSNumber = root.mLowLink = 1;
				int nextNumber = 2;
				stack.Add((root, root.Edges.Next(0, false)));
				while (!stack.IsEmpty)
				{
					var (node, edge) = stack.PopBack();
					while (edge < node.Edges.mEdges.Count)
					{
						let child = node.Edges.mEdges[edge].mNode;
						if (child.mDFSNumber == 0)
						{
							stack.Add((node, edge));
							child.mDFSNumber = child.mLowLink = nextNumber++;
							node = child;
							edge = node.Edges.Next(0, false);
							continue;
						}
						if (child.mDFSNumber != -1)
							node.mLowLink = Math.Min(node.mLowLink, child.mLowLink);
						edge = node.Edges.Next(edge + 1, false);
					}
					pending.Add(node);
					if (node.mLowLink != node.mDFSNumber)
						continue;
					// The low link holds the number of the part from now on.
					let members = PopSCC(pending, node.mDFSNumber, .. scope .());
					let number = numResults++;
					for (let member in members)
					{
						member.mDFSNumber = -1;
						member.mLowLink = number;
					}
					if (members.Count == total)
					{
						for (let member in members)
							member.mLowLink = -1;
						return;
					}
				}
			}

			let results = scope List<RefSCC>();
			for (int i < numResults)
				results.Add(mGraph.CreateRefSCC());
			let index = mGraph.mRefSCCIndices[this];
			mGraph.mPostOrder.RemoveAt(index);
			mGraph.mPostOrder.Insert(index, results);
			mGraph.mRefSCCIndices.Remove(this);
			mGraph.UpdateRefSCCIndices(index);
			for (let scc in mSCCs)
			{
				let result = results[scc.mNodes[0].mLowLink];
				for (let node in scc.mNodes)
					node.mLowLink = -1;
				result.mIndices[scc] = result.mSCCs.Count;
				result.mSCCs.Add(scc);
				scc.mOuter = result;
			}
			mGraph = null;
			mSCCs.Clear();
			mIndices.Clear();
		}

		/// The source can reach the target already.
		public void InsertTrivialRefEdge(Node source, Node target) => source.Edges.AddNew(target, false);

		/// Another function takes the place of the one of the node.
		public void ReplaceNodeFunction(Node node, IRFunction func)
		{
			let old = node.mFunc;
			node.mFunc = func;
			mGraph.mNodes.Remove(old);
			mGraph.mNodes[func] = node;
			if (mGraph.mLibFunctions.Remove(old))
				mGraph.mLibFunctions.Add(func);
		}
	}

	void UpdateRefSCCIndices(int from)
	{
		for (int i = from; i < mPostOrder.Count; i++)
			mRefSCCIndices[mPostOrder[i]] = i;
	}

	/// Moves elements between source and target so that an edge from source to target fits in the post-order. Returns the range of those that are
	/// in a cycle with the target now.
	static (int mFirst, int mEnd) UpdatePostOrder<T>(T source, T target, List<T> order, Dictionary<T, int> indices, delegate void(HashSet<T>) getSourceConnected,
		delegate void(HashSet<T>) getTargetConnected) where T : class, IHashable
	{
		var sourceIndex = indices[source];
		var targetIndex = indices[target];
		// Moves what is chosen to the front, or else to the back. Returns the end of the front part.
		int Partition(int first, int end, HashSet<T> set, bool isFront)
		{
			let front = scope List<T>(), back = scope List<T>();
			for (int i = first; i < end; i++)
				((set.Contains(order[i]) == isFront) ? front : back).Add(order[i]);
			int index = first;
			for (let item in front)
				order[index++] = item;
			for (let item in back)
				order[index++] = item;
			for (int i = first; i < end; i++)
				indices[order[i]] = i;
			return first + front.Count;
		}
		let connected = scope HashSet<T>();
		getSourceConnected(connected);
		let newSource = Partition(sourceIndex, targetIndex + 1, connected, false);
		if (!connected.Contains(target))
			return (newSource - 1, newSource - 1);
		sourceIndex = newSource;
		if (sourceIndex + 1 < targetIndex)
		{
			connected.Clear();
			getTargetConnected(connected);
			targetIndex = Partition(sourceIndex + 1, targetIndex + 1, connected, true) - 1;
		}
		return (sourceIndex, targetIndex);
	}

	/// The function has no uses any more. It is taken out later, but calls nothing from now on.
	public void MarkDead(IRFunction func)
	{
		for (var edge in ref mNodes[func].Edges.mEdges)
			edge.mIsCall = false;
	}

	public void RemoveDeadFunctions(List<IRFunction> funcs)
	{
		if (funcs.IsEmpty)
			return;
		let order = scope SetVector<RefSCC>();
		for (let func in funcs)
			order.Add(LookupRefSCC(Lookup(func)));
		for (let refSCC in order.mItems)
		{
			let nodes = scope List<Node>();
			for (let func in funcs)
			{
				if (LookupRefSCC(Lookup(func)) == refSCC)
					nodes.Add(Lookup(func));
			}
			let edges = scope List<(Node mSource, Node mTarget)>();
			for (let node in nodes)
			{
				for (let target in node.Edges.GetNodes(false, .. scope .()))
				{
					if (LookupRefSCC(target) == refSCC)
						edges.Add((node, target));
					else
						refSCC.RemoveOutgoingEdge(node, target);
				}
			}
			refSCC.RemoveInternalRefEdges(edges);
			for (let node in nodes)
			{
				let dead = LookupRefSCC(node);
				dead.mSCCs.Clear();
				dead.mIndices.Clear();
				dead.mGraph = null;
			}
		}
		for (let func in funcs)
		{
			let node = Lookup(func);
			mEntries.Remove(node);
			mSCCs.Remove(node);
			mNodes.Remove(func);
			mLibFunctions.Remove(func);
			node.ClearEdges();
			node.mGraph = null;
			node.mFunc = null;
		}
	}
}
