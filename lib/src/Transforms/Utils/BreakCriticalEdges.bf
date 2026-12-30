// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/BreakCriticalEdges.cpp and of isCriticalEdge in llvm/lib/Analysis/CFG.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Transforms.Utils;

struct CriticalEdgeOptions
{
	public DominatorTree mTree;
	public LoopInfo mLoops;
	public MemorySSAUpdater mMemory;
	/// Edges from the same terminator to the same block share the new one.
	public bool mMergeIdenticalEdges;
	public bool mPreserveLCSSA;
	/// Do not split if that means that a loop exit has predecessors outside of the loop.
	public bool mPreserveLoopSimplify;

	public this(DominatorTree tree, LoopInfo loops, MemorySSAUpdater memory = null)
	{
		mTree = tree;
		mLoops = loops;
		mMemory = memory;
		mMergeIdenticalEdges = false;
		mPreserveLCSSA = false;
		mPreserveLoopSimplify = true;
	}
}

static class CriticalEdges
{
	/// Whether the edge starts at a block with others out of it and ends at one with others into it.
	public static bool IsCritical(Instruction terminator, int index, bool allowIdenticalEdges = false)
	{
		if (terminator.NumSuccessors == 1)
			return false;
		let preds = terminator.GetSuccessor(index).GetPredecessors(.. scope .());
		if (!allowIdenticalEdges)
			return preds.Count > 1;
		for (let pred in preds)
		{
			if (pred != terminator.mParent)
				return true;
		}
		return false;
	}

	/// Puts a block on the edge if it is critical. Returns the block, or null if there is no need or no way to.
	public static BasicBlock Split(Instruction terminator, int index, CriticalEdgeOptions options)
	{
		if (!IsCritical(terminator, index, options.mMergeIdenticalEdges))
			return null;
		let source = terminator.mParent, dest = terminator.GetSuccessor(index);
		if (dest.FirstNonPhi.IsEHPad || (terminator.mOpcode == .IndirectBr))
			return null;

		// If the edge is the only one into a loop exit that does not come from the loop itself, the others need a block too.
		let loops = options.mLoops;
		let sourceLoop = loops?.GetLoop(source);
		let loopPreds = scope List<BasicBlock>();
		if (sourceLoop != null)
		{
			for (let pred in dest.GetPredecessors(.. scope .()))
			{
				if (pred == source)
					continue;
				if (loops.GetLoop(pred) != sourceLoop)
				{
					loopPreds.Clear();
					break;
				}
				loopPreds.Add(pred);
			}
			for (let pred in loopPreds)
			{
				if (pred.Terminator.mOpcode != .IndirectBr)
					continue;
				if (options.mPreserveLoopSimplify)
					return null;
				loopPreds.Clear();
				break;
			}
		}

		let context = source.Context;
		let block = new BasicBlock(context);
		source.mFunc.Insert(block, source.mNext);
		source.mFunc.mSymbols.SetName(block, scope $"{source.Name}.{dest.Name}_crit_edge");
		let branch = new Instruction(.Br, context.VoidType, dest);
		block.Insert(branch);
		branch.DebugLoc = terminator.DebugLoc;
		let loopKind = context.GetMDKind("llvm.loop");
		if (let loopID = terminator.GetMetadata(loopKind))
			branch.SetMetadata(loopKind, loopID);
		terminator.SetSuccessor(index, block);
		int entry = 0;
		for (var inst = dest.mFirst; inst.mOpcode == .PHI; inst = inst.mNext)
		{
			let phi = (PHINode)inst;
			// Usually the entry has the same place in all nodes.
			if ((entry >= phi.NumIncoming) || (phi.GetIncomingBlock(entry) != source))
			{
				entry = 0;
				while (phi.GetIncomingBlock(entry) != source)
					entry++;
			}
			phi.SetIncomingBlock(entry, block);
		}
		let sources = scope List<BasicBlock>();
		sources.Add(source);
		if (options.mMergeIdenticalEdges)
		{
			for (int i = index + 1; i < terminator.NumSuccessors; i++)
			{
				if (terminator.GetSuccessor(i) != dest)
					continue;
				dest.RemovePredecessor(source, true);
				terminator.SetSuccessor(i, block);
				sources.Add(source);
			}
		}

		options.mTree?.SplitBlock(block);
		options.mMemory?.WireOldPredecessorsToNewBlock(dest, block, scope BasicBlock[](source), options.mMergeIdenticalEdges);
		if (sourceLoop == null)
			return block;
		if (let destLoop = loops.GetLoop(dest))
		{
			Loop around;
			if (sourceLoop.Contains(destLoop))
				around = sourceLoop;
			else if (destLoop.Contains(sourceLoop))
				around = destLoop;
			else
				around = destLoop.Parent;
			if (around != null)
				loops.AddBlock(block, around);
		}
		if (!sourceLoop.Contains(dest))
		{
			if (options.mPreserveLCSSA)
				BasicBlockUtils.CreatePhisForSplitLoopExit(sources, block, dest);
			if (!loopPreds.IsEmpty)
			{
				let exit = BasicBlockUtils.SplitBlockPredecessors(dest, loopPreds, "split", options.mTree, loops, options.mPreserveLCSSA, options.mMemory);
				if (options.mPreserveLCSSA)
					BasicBlockUtils.CreatePhisForSplitLoopExit(loopPreds, exit, dest);
			}
		}
		return block;
	}

	/// Puts a block on the edge from source to dest if it is critical.
	public static BasicBlock Split(BasicBlock source, BasicBlock dest, CriticalEdgeOptions options)
	{
		let terminator = source.Terminator;
		int index = 0;
		while (terminator.GetSuccessor(index) != dest)
			index++;
		return Split(terminator, index, options);
	}

	public static bool SplitAll(IRFunction func, CriticalEdgeOptions options)
	{
		bool changed = false;
		for (var block = func.mFirst; block != null; block = block.mNext)
		{
			let terminator = block.Terminator;
			if ((terminator.NumSuccessors <= 1) || (terminator.mOpcode == .IndirectBr))
				continue;
			for (int i < terminator.NumSuccessors)
				changed |= Split(terminator, i, options) != null;
		}
		return changed;
	}
}

class BreakCriticalEdgesPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		// Loops cannot be updated without the tree.
		let tree = analyses.GetCached<DominatorTree>(func);
		let loops = (tree != null) ? analyses.GetCached<LoopInfo>(func) : null;
		if (!CriticalEdges.SplitAll(func, .(tree, loops)))
			return .All();
		return PreservedAnalyses.None().Preserve<DominatorTree>().Preserve<LoopInfo>();
	}
}
