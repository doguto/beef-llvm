// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Transforms/Utils/SampleProfileLoaderBaseImpl.h and the class in
// llvm/include/llvm/Transforms/Utils/SampleProfileInference.h
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Utils;

/// Finds out how often each block and each edge of a function ran from the samples of some of the blocks.
class SampleWeights<T, TLoop> where T : class, IHashable, IGraphNode<T> where TLoop : GenericLoop<T>, delete
{
	struct Edge
	{
		public int mSource, mTarget;
		public uint64 mWeight;
		public bool mIsKnown;
	}

	/// Blocks that always run as often as each other share one of these, except that the weight of a block may still be changed on its own.
	struct Block
	{
		public uint64 mWeight;
		/// The samples themselves
		public uint64? mSamples;
		public bool mIsKnown;
		public int mClass = -1;
	}

	List<T> mBlocks = new .() ~ delete _;
	Dictionary<T, int> mIndices = new .() ~ delete _;
	List<Block> mStates = new .() ~ delete _;
	List<Edge> mEdges = new .() ~ delete _;
	/// By source and target
	Dictionary<int64, int> mEdgeIndices = new .() ~ delete _;
	List<List<int>> mSuccessors = new .() ~ DeleteContainerAndItems!(_);
	List<List<int>> mPredecessors = new .() ~ DeleteContainerAndItems!(_);

	/// The first block is the entry.
	public void AddBlock(T block, uint64? samples)
	{
		mIndices[block] = mBlocks.Count;
		mBlocks.Add(block);
		mStates.Add(.() { mWeight = samples.GetValueOrDefault(), mSamples = samples, mIsKnown = samples != null });
	}

	public uint64 this[T block] => mStates[mIndices[block]].mWeight;
	public uint64 GetEdge(T source, T target) =>
		mEdgeIndices.TryGetValue(((int64)mIndices[source] << 32) | mIndices[target], let index) ? mEdges[index].mWeight : 0;

	/// Call this after all blocks are there. Edges that exist several times count as one.
	void AddEdges()
	{
		for (int i < mBlocks.Count)
		{
			mSuccessors.Add(new .());
			mPredecessors.Add(new .());
		}
		let successors = scope List<T>();
		for (int source < mBlocks.Count)
		{
			successors.Clear();
			mBlocks[source].GetSuccessors(successors);
			for (let successor in successors)
			{
				let target = mIndices[successor];
				if (!mEdgeIndices.TryAdd(((int64)source << 32) | target, mEdges.Count))
					continue;
				mSuccessors[source].Add(mEdges.Count);
				mPredecessors[target].Add(mEdges.Count);
				mEdges.Add(.() { mSource = source, mTarget = target });
			}
		}
	}

	/// Blocks that run only together get the same weight, and the edges the difference between those of the blocks.
	public void Propagate(GenericDomTree<T> dominators, GenericDomTree<T> postDominators, GenericLoopInfo<T, TLoop> loops, uint64 headSamples,
		int maxIterations)
	{
		FindClasses(dominators, postDominators, loops, headSamples);
		AddEdges();
		// The header runs at least as often as the blocks in the loop.
		for (let block in mBlocks)
		{
			let loop = loops.GetLoop(block);
			if (loop == null)
				continue;
			let header = mIndices[loop.Header];
			mStates[header].mWeight = Math.Max(mStates[header].mWeight, mStates[@block.Index].mWeight);
		}
		int left = maxIterations;
		// The first phase finds the weights of the blocks. The second one starts again with the edges because the first weights may have
		// changed since. Only then the edges decide for blocks without samples.
		RunPhase(false, ref left);
		for (var edge in ref mEdges)
			edge.mIsKnown = false;
		RunPhase(false, ref left);
		RunPhase(true, ref left);
	}

	void RunPhase(bool setsBlocks, ref int left)
	{
		bool changed = true;
		while (changed && (left-- > 0))
			changed = PropagateOnce(setsBlocks);
	}

	void FindClasses(GenericDomTree<T> dominators, GenericDomTree<T> postDominators, GenericLoopInfo<T, TLoop> loops, uint64 headSamples)
	{
		let dominated = scope List<T>();
		for (let block in mBlocks)
		{
			let index = @block.Index;
			if (mStates[index].mClass >= 0)
				continue;
			mStates[index].mClass = index;
			dominated.Clear();
			dominators.GetDescendants(block, dominated);
			var weight = mStates[index].mWeight;
			let loop = loops.GetLoop(block);
			for (let other in dominated)
			{
				if ((other == block) || !postDominators.Dominates(other, block) || (loops.GetLoop(other) != loop))
					continue;
				ref Block state = ref mStates[mIndices[other]];
				state.mClass = index;
				mStates[index].mIsKnown |= state.mIsKnown;
				weight = Math.Max(weight, state.mWeight);
			}
			mStates[index].mWeight = (index == 0) ? headSamples + 1 : weight;
		}
		for (var state in ref mStates)
			state.mWeight = mStates[state.mClass].mWeight;
	}

	static uint64 Subtract(uint64 a, uint64 b) => (a >= b) ? a - b : 0;

	bool PropagateOnce(bool setsBlocks)
	{
		bool changed = false;
		for (int index < mBlocks.Count)
		{
			let leader = mStates[index].mClass;
			for (int direction < 2)
			{
				let edges = (direction == 0) ? mPredecessors[index] : mSuccessors[index];
				uint64 total = 0;
				int numUnknown = 0, unknown = -1, own = -1;
				for (let edge in edges)
				{
					if (mEdges[edge].mIsKnown)
						total += mEdges[edge].mWeight;
					else
					{
						numUnknown++;
						unknown = edge;
					}
					if ((direction == 0) && (mEdges[edge].mSource == index))
						own = edge;
				}
				ref Block state = ref mStates[leader];
				if (numUnknown == 0)
				{
					if (!state.mIsKnown)
					{
						if (total > state.mWeight)
						{
							state.mWeight = total;
							changed = true;
						}
					}
					else if ((edges.Count == 1) && (mEdges[edges[0]].mWeight < state.mWeight))
					{
						mEdges[edges[0]].mWeight = state.mWeight;
						changed = true;
					}
				}
				else if ((numUnknown == 1) && state.mIsKnown)
				{
					ref Edge edge = ref mEdges[unknown];
					let other = mStates[mStates[(direction == 0) ? edge.mSource : edge.mTarget].mClass];
					edge.mWeight = Subtract(state.mWeight, total);
					if (other.mIsKnown)
						edge.mWeight = Math.Min(edge.mWeight, other.mWeight);
					edge.mIsKnown = true;
					changed = true;
				}
				else if ((numUnknown > 1) && state.mIsKnown)
				{
					if (state.mWeight == 0)
					{
						for (let edge in edges)
						{
							mEdges[edge].mWeight = 0;
							mEdges[edge].mIsKnown = true;
						}
					}
					else if (own >= 0)
					{
						mEdges[own].mWeight = Subtract(mStates[index].mWeight, total);
						mEdges[own].mIsKnown = true;
						changed = true;
					}
				}
				if (setsBlocks && (total > 0) && !state.mIsKnown)
				{
					state.mIsKnown = true;
					state.mWeight = total;
					changed = true;
				}
			}
		}
		return changed;
	}

	/// Changes the samples as little as possible so that they fit together. (profi)
	public void Infer(delegate bool(T source, T target, int numSuccessors, int successor) isUnlikely)
	{
		AddEdges();
		for (var state in ref mStates)
			state.mWeight = 0;
		let isReachable = scope bool[mBlocks.Count], isLeading = scope bool[mBlocks.Count];
		let work = scope List<int>() { 0 };
		isReachable[0] = true;
		while (!work.IsEmpty)
		{
			for (let edge in mSuccessors[work.PopBack()])
			{
				let target = mEdges[edge].mTarget;
				if (!isReachable[target])
				{
					isReachable[target] = true;
					work.Add(target);
				}
			}
		}
		for (int i < mBlocks.Count)
		{
			if (mSuccessors[i].IsEmpty)
			{
				isLeading[i] = true;
				work.Add(i);
			}
		}
		while (!work.IsEmpty)
		{
			for (let edge in mPredecessors[work.PopBack()])
			{
				let source = mEdges[edge].mSource;
				if (!isLeading[source])
				{
					isLeading[source] = true;
					work.Add(source);
				}
			}
		}
		let func = scope FlowFunction();
		let flowIndices = scope int[mBlocks.Count];
		let indices = scope List<int>();
		bool hasSamples = false;
		for (int i < mBlocks.Count)
		{
			flowIndices[i] = -1;
			if (!isReachable[i] || !isLeading[i])
				continue;
			flowIndices[i] = func.mBlocks.Count;
			indices.Add(i);
			func.AddBlock(mStates[i].mSamples);
			mStates[i].mWeight = mStates[i].mSamples.GetValueOrDefault();
			hasSamples |= mStates[i].mWeight > 0;
		}
		if ((indices.Count <= 1) || !hasSamples)
			return;
		let jumps = scope List<int>();
		for (let source in indices)
		{
			for (let edge in mSuccessors[source])
			{
				let target = mEdges[edge].mTarget;
				if (flowIndices[target] < 0)
					continue;
				let jump = func.AddJump(flowIndices[source], flowIndices[target]);
				jump.mIsUnlikely = (isUnlikely != null) && isUnlikely(mBlocks[source], mBlocks[target], mSuccessors[source].Count, @edge.Index);
				jumps.Add(edge);
			}
		}
		func.Infer();
		for (let block in func.mBlocks)
			mStates[indices[@block.Index]].mWeight = block.mFlow;
		for (let jump in func.mJumps)
			mEdges[jumps[@jump.Index]].mWeight = jump.mFlow;
	}
}
