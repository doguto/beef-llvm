// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Transforms/Instrumentation/CFGMST.h
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Instrumentation;

class CFGEdge
{
	/// Null for the edge into the function, or those out of it
	public BasicBlock mSource, mDest;
	public uint64 mWeight;
	public bool mInTree, mRemoved, mIsCritical;
	public uint64? mCount;
}

class CFGBlock
{
	public CFGBlock mGroup;
	public uint32 mIndex, mRank;
	public uint64? mCount;
	public int mUnknownIn, mUnknownOut;
	public List<CFGEdge> mIn = new .() ~ delete _, mOut = new .() ~ delete _;
}

/// A spanning tree of the control flow graph that has the most frequent edges. Only the other edges need counters, because the counts of these follow
/// from them.
class CFGSpanningTree
{
	IRFunction mFunc;
	BranchProbabilityInfo mProbabilities;
	BlockFrequencyInfo mFrequencies;
	LoopInfo mLoops;
	bool mCountsEntry, mCountsLoopEntries, mHasExit;
	public List<CFGEdge> mEdges = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<BasicBlock, CFGBlock> mBlocks = new .() ~ DeleteDictionaryAndValues!(_);
	/// Where the function comes from and returns to
	CFGBlock mOutside ~ delete _;

	public this(IRFunction func, bool countsEntry, bool countsLoopEntries, BranchProbabilityInfo probabilities, BlockFrequencyInfo frequencies, LoopInfo loops)
	{
		mFunc = func;
		mCountsEntry = countsEntry;
		mCountsLoopEntries = countsLoopEntries;
		mProbabilities = probabilities;
		mFrequencies = frequencies;
		mLoops = loops;
		BuildEdges();
		Algorithms.StableSort(mEdges, scope (a, b) => a.mWeight > b.mWeight);
		ComputeTree();
		if ((mEdges.Count > 1) && countsEntry)
			Swap!(mEdges[0], mEdges[mEdges.Count - 1]);
	}

	/// Null for blocks without edges
	public CFGBlock Find(BasicBlock block) => (block == null) ? mOutside : mBlocks.TryGetValue(block, let info) ? info : null;

	CFGBlock GetOrAdd(BasicBlock block)
	{
		if (let info = Find(block))
			return info;
		let info = new CFGBlock();
		info.mGroup = info;
		info.mIndex = (.)(mBlocks.Count + ((mOutside != null) ? 1 : 0));
		if (block == null)
			mOutside = info;
		else
			mBlocks[block] = info;
		return info;
	}

	public CFGEdge Add(BasicBlock source, BasicBlock dest, uint64 weight)
	{
		GetOrAdd(source);
		GetOrAdd(dest);
		let edge = new CFGEdge() { mSource = source, mDest = dest, mWeight = weight };
		mEdges.Add(edge);
		return edge;
	}

	static CFGBlock FindGroup(CFGBlock block)
	{
		var root = block;
		while (root.mGroup != root)
			root = root.mGroup;
		for (var i = block; i != root;)
		{
			let next = i.mGroup;
			i.mGroup = root;
			i = next;
		}
		return root;
	}

	bool Unite(CFGEdge edge)
	{
		let a = FindGroup(Find(edge.mSource)), b = FindGroup(Find(edge.mDest));
		if (a == b)
			return false;
		if (a.mRank < b.mRank)
			a.mGroup = b;
		else
		{
			b.mGroup = a;
			if (a.mRank == b.mRank)
				a.mRank++;
		}
		return true;
	}

	/// The way out of a coroutine that is suspended is not counted.
	public static bool IsCoroSuspendExit(BasicBlock source, BasicBlock dest)
	{
		if (!source.mFunc.IsPresplitCoroutine)
			return false;
		let terminator = source.Terminator;
		if (terminator.mOpcode != .Switch)
			return false;
		let call = terminator.GetOperand(0) as CallBase;
		return (call?.IntrinsicID == .CoroSuspend) && (terminator.GetSuccessor(0) == dest);
	}

	void BuildEdges()
	{
		let entry = mFunc.mFirst;
		uint64 entryWeight = mCountsEntry ? 0 : mFrequencies[entry].mValue;
		let entryIn = Add(null, entry, entryWeight);
		if (entry.Terminator.NumSuccessors == 0)
		{
			Add(entry, null, entryWeight);
			return;
		}
		CFGEdge entryOut = null, exitOut = null, exitIn = null;
		uint64 maxEntryOut = 0, maxExitOut = 0, maxExitIn = 0;
		for (let block in mFunc.Blocks)
		{
			let terminator = block.Terminator;
			let blockWeight = mFrequencies[block].mValue;
			if (terminator.NumSuccessors == 0)
			{
				mHasExit = true;
				let edge = Add(block, null, blockWeight);
				if (blockWeight > maxExitOut)
				{
					maxExitOut = blockWeight;
					exitOut = edge;
				}
				continue;
			}
			for (int i < terminator.NumSuccessors)
			{
				let target = terminator.GetSuccessor(i);
				let isCritical = CriticalEdges.IsCritical(terminator, i);
				var scale = blockWeight;
				if (isCritical)
					scale = (scale < uint64.MaxValue / 1000) ? scale * 1000 : uint64.MaxValue;
				var weight = mProbabilities.GetEdgeProbability(block, target).Scale(scale);
				if (mCountsLoopEntries && mLoops.IsLoopHeader(target) && !mLoops.GetLoop(target).Contains(block))
					weight = 0;
				weight = Math.Max(weight, 1);
				let edge = Add(block, target, weight);
				edge.mIsCritical = isCritical;
				edge.mRemoved = IsCoroSuspendExit(block, target);
				if ((block == entry) && (weight > maxEntryOut))
				{
					maxEntryOut = weight;
					entryOut = edge;
				}
				if ((target.Terminator.NumSuccessors == 0) && (weight > maxExitIn))
				{
					maxExitIn = weight;
					exitIn = edge;
				}
			}
		}

		// Counters at the exit are better than at the entry if they run nearly as often: a counter of a function that is being inlined is
		// best where the loops are.
		if ((entryWeight >= maxExitOut) && (entryWeight &* 2 < maxExitOut &* 3))
		{
			entryIn.mWeight = maxExitOut;
			exitOut.mWeight = entryWeight + 1;
		}
		if ((maxEntryOut >= maxExitIn) && (maxEntryOut &* 2 < maxExitIn &* 3))
		{
			entryOut.mWeight = maxExitIn;
			exitIn.mWeight = maxEntryOut + 1;
		}
	}

	void ComputeTree()
	{
		// Critical edges into landing pads can't be split, so they come first.
		for (let edge in mEdges)
		{
			if (!edge.mRemoved && edge.mIsCritical && (edge.mDest != null) && edge.mDest.IsLandingPad && Unite(edge))
				edge.mInTree = true;
		}
		for (let edge in mEdges)
		{
			// Without an exit, the entry always needs its counter.
			if (!edge.mRemoved && (mHasExit || (edge.mSource != null)) && Unite(edge))
				edge.mInTree = true;
		}
	}
}
