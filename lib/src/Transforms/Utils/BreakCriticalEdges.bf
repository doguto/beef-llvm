// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/BreakCriticalEdges.cpp and of isCriticalEdge in llvm/lib/Analysis/CFG.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;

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
		return SplitKnown(terminator, index, options);
	}

	/// The same for an edge that is known to be critical, or that needs a block anyway.
	public static BasicBlock SplitKnown(Instruction terminator, int index, CriticalEdgeOptions options)
	{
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

		if (options.mTree != null)
		{
			let updates = scope List<CFGUpdate>() { .Insert(source, block), .Insert(block, dest) };
			if (!source.GetSuccessors(.. scope .()).Contains(dest))
				updates.Add(.Delete(source, dest));
			options.mTree.ApplyUpdates(updates);
		}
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

	/// The only predecessor that ends in an indirectbr, with the others that end in a branch or switch. Null if there are
	/// several or if some end in another way.
	static BasicBlock FindIBRPredecessor(BasicBlock block, List<BasicBlock> otherPreds)
	{
		BasicBlock result = null;
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			switch (pred.Terminator.mOpcode)
			{
			case .IndirectBr:
				if (result != null)
					return null;
				result = pred;
			case .Br, .Switch:
				otherPreds.Add(pred);
			default:
				return null;
			}
		}
		return result;
	}

	/// Splits critical edges where one of the sources is an indirect branch, by a copy of the phi nodes of the target for its
	/// other sources. The analyses for frequencies are updated if both are there.
	public static bool SplitIndirectBr(IRFunction func, bool skipsWithoutPhis = true, BranchProbabilityInfo probabilities = null,
		BlockFrequencyInfo frequencies = null)
	{
		// Check whether the function has any indirectbrs, and collect which blocks
		// they may jump to. Since most functions don't have indirect branches,
		// this lowers the common case's overhead to O(Blocks) instead of O(Edges).
		let targets = scope SetVector<BasicBlock>();
		for (let block in func.Blocks)
		{
			if (block.Terminator.mOpcode != .IndirectBr)
				continue;
			for (let successor in block.GetSuccessors(.. scope .()))
				targets.Add(successor);
		}

		bool changed = false;
		for (let target in targets)
		{
			if (skipsWithoutPhis && !(target.mFirst is PHINode))
				continue;
			let otherPreds = scope List<BasicBlock>();
			var ibrPred = FindIBRPredecessor(target, otherPreds);
			// If we did not found an indirectbr, or the indirectbr is the only
			// incoming edge, this isn't the kind of edge we're looking for.
			if ((ibrPred == null) || otherPreds.IsEmpty)
				continue;
			// Don't even think about ehpads/landingpads.
			if (target.IsEHPad)
				continue;
			let updates = (probabilities != null) && (frequencies != null);
			let edges = scope List<BranchProbability>();
			if (updates)
			{
				for (int i < target.Terminator.NumSuccessors)
					edges.Add(probabilities.GetEdgeProbability(target, i));
				probabilities.EraseBlock(target);
			}
			let bodyBlock = BasicBlockUtils.SplitBasicBlock(target.FirstNonPhi, ".split", true);
			if (updates)
			{
				probabilities.SetEdgeProbabilities(bodyBlock, edges);
				frequencies[bodyBlock] = frequencies[target];
			}
			// It's possible Target was its own successor through an indirectbr.
			// In this case, the indirectbr now comes from BodyBlock.
			if (ibrPred == target)
				ibrPred = bodyBlock;
			// At this point Target only has PHIs, and BodyBlock has the rest of the
			// block's body. Create a copy of Target that will be used by the "direct"
			// preds.
			let map = scope ValueMap();
			let directSucc = Cloning.CloneBasicBlock(target, map, ".clone");
			for (let inst in directSucc.Instructions)
				map.RemapAtom(inst);
			var directFrequency = BlockFrequency(0);
			for (let pred in otherPreds)
			{
				// If the target is a loop to itself, then the terminator of the split
				// block (BodyBlock) needs to be updated.
				let source = (pred != target) ? pred : bodyBlock;
				source.Terminator.ReplaceUsesOfWith(target, directSucc);
				if (updates)
					directFrequency = directFrequency + .(probabilities.GetEdgeProbability(source, directSucc).Scale(frequencies[source].mValue));
			}
			if (updates)
			{
				frequencies[directSucc] = directFrequency;
				frequencies[target] = frequencies[target] - directFrequency;
			}
			// Ok, now fix up the PHIs. We know the two blocks only have PHIs, and that
			// they are clones, so the number of PHIs are the same.
			// (a) Remove the edge coming from IBRPred from the "Direct" PHI
			// (b) Leave that as the only edge in the "Indirect" PHI.
			// (c) Merge the two in the body block.
			var indirect = target.mFirst;
			let end = target.FirstNonPhi;
			var direct = directSucc.mFirst;
			let mergeInsert = bodyBlock.FirstInsertionPoint;
			while (indirect != end)
			{
				let dirPhi = (PHINode)direct;
				let indPhi = (PHINode)indirect;
				// Now, clean up - the direct block shouldn't get the indirect value,
				// and vice versa.
				direct = direct.mNext;
				dirPhi.RemoveIncoming(dirPhi.GetBlockIndex(ibrPred));
				// Advance the pointer here, to avoid invalidation issues when the old
				// PHI is erased.
				indirect = indirect.mNext;
				let newIndPhi = PHINode.Create(indPhi.mType);
				newIndPhi.InsertBefore(indPhi);
				newIndPhi.SetName("ind");
				newIndPhi.AddIncoming(indPhi.GetValueFor(ibrPred), ibrPred);
				newIndPhi.DebugLoc = indPhi.DebugLoc;
				// Create a PHI in the body block, to merge the direct and indirect
				// predecessors.
				let mergePhi = PHINode.Create(indPhi.mType);
				bodyBlock.Insert(mergePhi, mergeInsert, true);
				mergePhi.SetName("merge");
				mergePhi.AddIncoming(newIndPhi, target);
				mergePhi.AddIncoming(dirPhi, directSucc);
				Local.ApplyMergedLocation(mergePhi, dirPhi.DebugLoc, indPhi.DebugLoc);
				indPhi.ReplaceAllUsesWith(mergePhi);
				indPhi.EraseFromParent();
			}
			changed = true;
		}
		return changed;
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
