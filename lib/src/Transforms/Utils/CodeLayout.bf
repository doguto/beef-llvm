// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/CodeLayout.cpp, without the order of functions (CDSort), which only linkers use
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.Transforms.Utils;

/// Finds an order for the blocks of a function that keeps jumps short, by the Ext-TSP model: fall-through edges count fully, and short jumps count
/// less the longer they are. See "Improved Basic Block Reordering", A. Newell and S. Pupyrev, IEEE Transactions on Computers 2020.
static class CodeLayout
{
	public struct EdgeCount : this(int mSource, int mTarget, uint64 mCount);

	// Options (see CodeGenTuning). They hold for the whole process, as in upstream.
	public static double sForwardWeightCond = 0.1, sForwardWeightUncond = 0.1, sBackwardWeightCond = 0.1, sBackwardWeightUncond = 0.1;
	public static double sFallthroughWeightCond = 1.0, sFallthroughWeightUncond = 1.05;
	public static uint64 sForwardDistance = 1024, sBackwardDistance = 640;
	public static int sMaxChainSize = 512, sChainSplitThreshold = 128;
	public static double sMaxMergeDensityRatio = 100;

	/// For comparisons
	const double cEpsilon = 1e-8;

	static double GetJumpScore(uint64 distance, uint64 maxDistance, uint64 count, double weight)
	{
		if (distance > maxDistance)
			return 0;
		let probability = 1.0 - (double)distance / (double)maxDistance;
		return weight * probability * (double)count;
	}

	/// The score of a jump between two blocks with these estimated addresses.
	static double GetScore(uint64 sourceAddress, uint64 sourceSize, uint64 targetAddress, uint64 count, bool isConditional)
	{
		let end = sourceAddress + sourceSize;
		if (end == targetAddress)
			return GetJumpScore(0, 1, count, isConditional ? sFallthroughWeightCond : sFallthroughWeightUncond);
		if (end < targetAddress)
			return GetJumpScore(targetAddress - end, sForwardDistance, count, isConditional ? sForwardWeightCond : sForwardWeightUncond);
		return GetJumpScore(end - targetAddress, sBackwardDistance, count, isConditional ? sBackwardWeightCond : sBackwardWeightUncond);
	}

	/// How to put two chains X and Y together. X may be split into X1 and X2 first.
	enum MergeType
	{
		case X_Y, Y_X, X1_Y_X2, Y_X2_X1, X2_X1_Y;
	}

	struct MergeGain
	{
		public double mScore;
		/// Where X is split
		public int mOffset;
		public MergeType mType;

		public this() : this(-1.0, 0, .X_Y) {}
		public this(double score, int offset, MergeType type)
		{
			mScore = score;
			mOffset = offset;
			mType = type;
		}

		/// Whether the other one is preferred.
		public bool IsLessThan(MergeGain other) => (other.mScore > cEpsilon) && (other.mScore > mScore + cEpsilon);

		public void UpdateIfLessThan(MergeGain other) mut
		{
			if (IsLessThan(other))
				this = other;
		}
	}

	class Node
	{
		/// In the original order
		public int mIndex;
		/// In its chain
		public int mCurIndex;
		public uint64 mSize;
		public uint64 mCount;
		public Chain mChain;
		public uint64 mEstimatedAddress;
		public Node mForcedSucc, mForcedPred;
		public List<Jump> mOutJumps = new .() ~ delete _;
		public List<Jump> mInJumps = new .() ~ delete _;

		public bool IsEntry => mIndex == 0;
		public bool IsSuccessor(Node other)
		{
			for (let jump in mOutJumps)
			{
				if (jump.mTarget == other)
					return true;
			}
			return false;
		}
	}

	class Jump
	{
		public Node mSource, mTarget;
		public uint64 mCount;
		public bool mIsConditional;
	}

	/// An ordered sequence of nodes
	class Chain
	{
		public int mId;
		/// Of the jumps inside
		public double mScore;
		/// A sum of counts, which could overflow an integer.
		public double mCount;
		public uint64 mSize;
		public List<Node> mNodes = new .() ~ delete _;
		/// Chains with jumps from or to this one, at most one edge for each
		public List<(Chain mOther, ChainEdge mEdge)> mEdges = new .() ~ delete _;

		public double Density => mCount / (double)mSize;
		public bool IsEntry => mNodes[0].mIndex == 0;
		public bool IsCold
		{
			get
			{
				for (let node in mNodes)
				{
					if (node.mCount > 0)
						return false;
				}
				return true;
			}
		}

		public ChainEdge GetEdge(Chain other)
		{
			for (let entry in mEdges)
			{
				if (entry.mOther == other)
					return entry.mEdge;
			}
			return null;
		}

		public void RemoveEdge(Chain other)
		{
			let index = mEdges.FindIndex(scope (entry) => entry.mOther == other);
			if (index >= 0)
				mEdges.RemoveAt(index);
		}

		/// Takes over the nodes of another chain. merged has those of both.
		public void Merge(Chain other, List<Node> merged)
		{
			mNodes.Clear();
			mNodes.AddRange(merged);
			mCount += other.mCount;
			mSize += other.mSize;
			mId = mNodes[0].mIndex;
			for (let node in mNodes)
			{
				node.mChain = this;
				node.mCurIndex = @node.Index;
			}
		}

		public void MergeEdges(Chain other)
		{
			for (let (target, edge) in other.mEdges)
			{
				let newTarget = (target == other) ? this : target;
				let current = GetEdge(newTarget);
				if (current == null)
				{
					edge.ChangeEndpoint(other, this);
					mEdges.Add((newTarget, edge));
					if ((target != this) && (target != other))
						target.mEdges.Add((this, edge));
				}
				else
				{
					current.mJumps.AddRange(edge.mJumps);
					edge.mJumps.Clear();
				}
				if (target != other)
					target.RemoveEdge(other);
			}
		}
	}

	/// All jumps between two chains, or those inside of one
	class ChainEdge
	{
		public Chain mSource, mTarget;
		public List<Jump> mJumps = new .() ~ delete _;
		/// The best ways to merge the source with the target and the other way round. Null if they are not known.
		public MergeGain? mGainForward, mGainBackward;

		public bool IsSelfEdge => mSource == mTarget;

		public void ChangeEndpoint(Chain from, Chain to)
		{
			if (from == mSource)
				mSource = to;
			if (from == mTarget)
				mTarget = to;
		}
	}

	/// Appends the nodes of both chains in the order of the type.
	static void MergeNodes(List<Node> x, List<Node> y, int offset, MergeType type, List<Node> merged)
	{
		void Add(List<Node> nodes, int start, int end)
		{
			for (int i = start; i < end; i++)
				merged.Add(nodes[i]);
		}
		switch (type)
		{
		case .X_Y:
			Add(x, 0, x.Count);
			Add(y, 0, y.Count);
		case .Y_X:
			Add(y, 0, y.Count);
			Add(x, 0, x.Count);
		case .X1_Y_X2:
			Add(x, 0, offset);
			Add(y, 0, y.Count);
			Add(x, offset, x.Count);
		case .Y_X2_X1:
			Add(y, 0, y.Count);
			Add(x, offset, x.Count);
			Add(x, 0, offset);
		case .X2_X1_Y:
			Add(x, offset, x.Count);
			Add(x, 0, offset);
			Add(y, 0, y.Count);
		}
	}

	class ExtTSP
	{
		readonly int mCount;
		/// Of each node, also those that are never taken
		List<int>[] mSuccessors ~ DeleteContainerAndItems!(_);
		List<int>[] mPredecessors ~ DeleteContainerAndItems!(_);
		List<Node> mNodes = new .() ~ DeleteContainerAndItems!(_);
		List<Jump> mJumps = new .() ~ DeleteContainerAndItems!(_);
		List<Chain> mChains = new .() ~ DeleteContainerAndItems!(_);
		List<ChainEdge> mEdges = new .() ~ DeleteContainerAndItems!(_);
		/// The chains that can still be merged
		List<Chain> mHotChains = new .() ~ delete _;
		List<Node> mMerged = new .() ~ delete _;

		public this(Span<uint64> sizes, Span<uint64> counts, List<EdgeCount> edges)
		{
			mCount = sizes.Length;
			mSuccessors = new .[mCount];
			mPredecessors = new .[mCount];
			for (int i < mCount)
			{
				mSuccessors[i] = new .();
				mPredecessors[i] = new .();
				// The entry is executed at least once.
				let count = ((i == 0) && (counts[i] == 0)) ? 1 : counts[i];
				mNodes.Add(new .() { mIndex = i, mSize = Math.Max(sizes[i], 1), mCount = count });
			}

			let outDegree = scope int[mCount];
			for (let edge in edges)
			{
				outDegree[edge.mSource]++;
				if (edge.mSource == edge.mTarget)
					continue;
				mSuccessors[edge.mSource].Add(edge.mTarget);
				mPredecessors[edge.mTarget].Add(edge.mSource);
				if (edge.mCount == 0)
					continue;
				let source = mNodes[edge.mSource];
				let target = mNodes[edge.mTarget];
				let jump = new Jump() { mSource = source, mTarget = target, mCount = edge.mCount };
				mJumps.Add(jump);
				target.mInJumps.Add(jump);
				source.mOutJumps.Add(jump);
				source.mCount = Math.Max(source.mCount, edge.mCount);
				target.mCount = Math.Max(target.mCount, edge.mCount);
			}
			for (let jump in mJumps)
				jump.mIsConditional = outDegree[jump.mSource.mIndex] > 1;

			for (let node in mNodes)
			{
				let chain = new Chain() { mId = node.mIndex, mCount = (double)node.mCount, mSize = node.mSize };
				chain.mNodes.Add(node);
				mChains.Add(chain);
				node.mChain = chain;
				if (node.mCount > 0)
					mHotChains.Add(chain);
			}
			for (let node in mNodes)
			{
				for (let jump in node.mOutJumps)
				{
					let target = jump.mTarget.mChain;
					var edge = node.mChain.GetEdge(target);
					if (edge == null)
					{
						edge = new .() { mSource = node.mChain, mTarget = target };
						mEdges.Add(edge);
						node.mChain.mEdges.Add((target, edge));
						target.mEdges.Add((node.mChain, edge));
					}
					edge.mJumps.Add(jump);
				}
			}
		}

		public void Run(List<int> order)
		{
			MergeForcedPairs();
			MergeChainPairs();
			MergeColdChains();
			ConcatChains(order);
		}

		/// Merges nodes with their only successor if that has no other predecessor.
		void MergeForcedPairs()
		{
			for (let node in mNodes)
			{
				let successors = mSuccessors[node.mIndex];
				if ((successors.Count == 1) && (mPredecessors[successors[0]].Count == 1) && (successors[0] != 0))
				{
					node.mForcedSucc = mNodes[successors[0]];
					mNodes[successors[0]].mForcedPred = node;
				}
			}
			// A cycle starts with its first node, which keeps the original order of loops.
			for (let node in mNodes)
			{
				if ((node.mForcedSucc == null) || (node.mForcedPred == null))
					continue;
				var successor = node.mForcedSucc;
				while ((successor != null) && (successor != node))
					successor = successor.mForcedSucc;
				if (successor == null)
					continue;
				node.mForcedPred.mForcedSucc = null;
				node.mForcedPred = null;
			}
			for (let node in mNodes)
			{
				if (node.mForcedPred != null)
					continue;
				for (var next = node.mForcedSucc; next != null; next = next.mForcedSucc)
					MergeChains(node.mChain, next.mChain, 0, .X_Y);
			}
		}

		/// Merges the best pair as long as that improves the score.
		void MergeChainPairs()
		{
			while (mHotChains.Count > 1)
			{
				Chain bestPred = null, bestSucc = null;
				var best = MergeGain();
				for (let pred in mHotChains)
				{
					for (let (succ, edge) in pred.mEdges)
					{
						if (edge.IsSelfEdge || (pred.mNodes.Count + succ.mNodes.Count >= sMaxChainSize))
							continue;
						// Don't merge chains with vastly different densities.
						let predDensity = pred.Density;
						let succDensity = succ.Density;
						if (Math.Max(predDensity, succDensity) / Math.Min(predDensity, succDensity) > sMaxMergeDensityRatio)
							continue;
						let gain = GetBestMergeGain(pred, succ, edge);
						if (gain.mScore <= cEpsilon)
							continue;
						bool isBetter = best.IsLessThan(gain);
						if (!isBetter && (Math.Abs(gain.mScore - best.mScore) < cEpsilon))
							isBetter = (pred.mId != bestPred.mId) ? (pred.mId < bestPred.mId) : (succ.mId < bestSucc.mId);
						if (isBetter)
						{
							best = gain;
							bestPred = pred;
							bestSucc = succ;
						}
					}
				}
				if (best.mScore <= cEpsilon)
					break;
				MergeChains(bestPred, bestSucc, best.mOffset, best.mType);
			}
		}

		/// Keeps the original order where nothing is known.
		void MergeColdChains()
		{
			for (int source < mCount)
			{
				// Original fall-through edges come last.
				let successors = mSuccessors[source];
				for (int i = successors.Count - 1; i >= 0; i--)
				{
					let target = successors[i];
					let sourceChain = mNodes[source].mChain;
					let targetChain = mNodes[target].mChain;
					if ((sourceChain != targetChain) && !targetChain.IsEntry && (sourceChain.mNodes.Back.mIndex == source) &&
						(targetChain.mNodes.Front.mIndex == target) && (sourceChain.IsCold == targetChain.IsCold))
						MergeChains(sourceChain, targetChain, 0, .X_Y);
				}
			}
		}

		static double GetNodesScore(List<Node> nodes, List<Jump> jumps, List<Jump> moreJumps = null)
		{
			uint64 address = 0;
			for (let node in nodes)
			{
				node.mEstimatedAddress = address;
				address += node.mSize;
			}
			double score = 0;
			void Add(Jump jump) => score += GetScore(jump.mSource.mEstimatedAddress, jump.mSource.mSize, jump.mTarget.mEstimatedAddress, jump.mCount, jump.mIsConditional);
			for (let jump in jumps)
				Add(jump);
			if (moreJumps != null)
			{
				for (let jump in moreJumps)
					Add(jump);
			}
			return score;
		}

		MergeGain ComputeMergeGain(Chain pred, Chain succ, List<Jump> jumps, List<Jump> predJumps, int offset, MergeType type)
		{
			mMerged.Clear();
			MergeNodes(pred.mNodes, succ.mNodes, offset, type, mMerged);
			// The entry has to stay the first one.
			if ((pred.IsEntry || succ.IsEntry) && !mMerged[0].IsEntry)
				return MergeGain();
			return MergeGain(GetNodesScore(mMerged, jumps, predJumps) - pred.mScore, offset, type);
		}

		/// Tries all ways to merge two chains.
		MergeGain GetBestMergeGain(Chain pred, Chain succ, ChainEdge edge)
		{
			if (let known = (pred == edge.mSource) ? edge.mGainForward : edge.mGainBackward)
				return known;
			let predJumps = pred.GetEdge(pred)?.mJumps;
			var gain = MergeGain();
			void Try(int offset, params Span<MergeType> types)
			{
				// Without a split, or with a split behind a node that wants to keep its successor
				if ((offset == 0) || (offset == pred.mNodes.Count) || (pred.mNodes[offset - 1].mForcedSucc != null))
					return;
				for (let type in types)
					gain.UpdateIfLessThan(ComputeMergeGain(pred, succ, edge.mJumps, predJumps, offset, type));
			}

			gain.UpdateIfLessThan(ComputeMergeGain(pred, succ, edge.mJumps, predJumps, 0, .X_Y));
			// Attach a part of pred before the first node of succ.
			for (let jump in succ.mNodes.Front.mInJumps)
			{
				if (jump.mSource.mChain == pred)
					Try(jump.mSource.mCurIndex + 1, .X1_Y_X2, .X2_X1_Y);
			}
			// Attach a part of pred after the last node of succ.
			for (let jump in succ.mNodes.Back.mOutJumps)
			{
				if (jump.mTarget.mChain == pred)
					Try(jump.mTarget.mCurIndex, .X1_Y_X2, .Y_X2_X1);
			}
			// Split pred anywhere else, except between nodes that one jump connects.
			if (pred.mNodes.Count <= sChainSplitThreshold)
			{
				for (int offset = 1; offset < pred.mNodes.Count; offset++)
				{
					if (!pred.mNodes[offset - 1].IsSuccessor(pred.mNodes[offset]))
						Try(offset, .X1_Y_X2, .Y_X2_X1, .X2_X1_Y);
				}
			}
			if (pred == edge.mSource)
				edge.mGainForward = gain;
			else
				edge.mGainBackward = gain;
			return gain;
		}

		void MergeChains(Chain into, Chain from, int offset, MergeType type)
		{
			mMerged.Clear();
			MergeNodes(into.mNodes, from.mNodes, offset, type, mMerged);
			into.Merge(from, mMerged);
			into.MergeEdges(from);
			from.mNodes.Clear();
			from.mEdges.Clear();
			if (let edge = into.GetEdge(into))
				into.mScore = GetNodesScore(into.mNodes, edge.mJumps);
			mHotChains.Remove(from);
			for (let entry in into.mEdges)
			{
				entry.mEdge.mGainForward = null;
				entry.mEdge.mGainBackward = null;
			}
		}

		/// The densest chains come first, behind the one with the entry.
		void ConcatChains(List<int> order)
		{
			let sorted = scope List<Chain>();
			for (let chain in mChains)
			{
				if (!chain.mNodes.IsEmpty)
					sorted.Add(chain);
			}
			sorted.Sort(scope (a, b) =>
				{
					if (a.IsEntry != b.IsEntry)
						return a.IsEntry ? -1 : 1;
					if (a.Density != b.Density)
						return (a.Density > b.Density) ? -1 : 1;
					return a.mId <=> b.mId;
				});
			for (let chain in sorted)
			{
				for (let node in chain.mNodes)
					order.Add(node.mIndex);
			}
		}
	}

	/// Appends the numbers of the nodes in an order that keeps the first node first.
	public static void ComputeExtTSP(Span<uint64> sizes, Span<uint64> counts, List<EdgeCount> edges, List<int> order) =>
		scope ExtTSP(sizes, counts, edges).Run(order);

	public static double GetExtTSPScore(Span<int> order, Span<uint64> sizes, List<EdgeCount> edges)
	{
		let addresses = scope uint64[sizes.Length];
		for (int i = 1; i < order.Length; i++)
			addresses[order[i]] = addresses[order[i - 1]] + sizes[order[i - 1]];
		let outDegree = scope int[sizes.Length];
		for (let edge in edges)
			outDegree[edge.mSource]++;
		double score = 0;
		for (let edge in edges)
			score += GetScore(addresses[edge.mSource], sizes[edge.mSource], addresses[edge.mTarget], edge.mCount, outDegree[edge.mSource] > 1);
		return score;
	}
}
