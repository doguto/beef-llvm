// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/CFG.cpp (reachability)
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// Whether control can get from one place of a function to another. True means "not known to be impossible".
static class Reachability
{
	/// Blocks to look at before giving up.
	const int cMaxBlocks = 32;

	static Loop GetOutermost(LoopInfo loops, BasicBlock block) => (Loop)loops.GetLoop(block)?.Outermost;

	/// Uses up the worklist. Paths do not lead through blocks of the exclusion set. The tree and the loops may be null.
	public static bool FromMany(List<BasicBlock> worklist, BasicBlock stop, HashSet<BasicBlock> exclusion = null, DominatorTree tree = null,
		LoopInfo loops = null)
	{
		var tree;
		// Everything dominates an unreachable block, and a dominator may only reach a block through an excluded one.
		let hasExclusion = (exclusion != null) && !exclusion.IsEmpty;
		if ((tree != null) && (hasExclusion || !tree.IsReachable(stop)))
			tree = null;

		// The blocks of a loop reach each other, as long as none is excluded.
		let loopsWithHoles = scope HashSet<Loop>();
		if ((loops != null) && hasExclusion)
		{
			for (let block in exclusion)
			{
				let loop = GetOutermost(loops, block);
				if (loop != null)
					loopsWithHoles.Add(loop);
			}
		}
		let stopLoop = (loops != null) ? GetOutermost(loops, stop) : null;

		int limit = cMaxBlocks;
		let visited = scope HashSet<BasicBlock>();
		while (!worklist.IsEmpty)
		{
			let block = worklist.PopBack();
			if (!visited.Add(block))
				continue;
			if (block == stop)
				return true;
			if (hasExclusion && exclusion.Contains(block))
				continue;
			if ((tree != null) && tree.Dominates(block, stop))
				return true;
			Loop outer = null;
			if (loops != null)
			{
				outer = GetOutermost(loops, block);
				if ((outer != null) && loopsWithHoles.Contains(outer))
					outer = null;
				if ((outer != null) && (outer == stopLoop))
					return true;
			}
			if (--limit == 0)
				return true;
			if (outer != null)
				outer.GetExitBlocks(worklist);
			else
				block.GetSuccessors(worklist);
		}
		return false;
	}

	public static bool Between(BasicBlock a, BasicBlock b, HashSet<BasicBlock> exclusion = null, DominatorTree tree = null, LoopInfo loops = null)
	{
		if (tree != null)
		{
			let isReachable = tree.IsReachable(b);
			if (!isReachable && tree.IsReachable(a))
				return false;
			if ((exclusion == null) || exclusion.IsEmpty)
			{
				if (a.IsEntry && isReachable)
					return true;
				if (b.IsEntry && tree.IsReachable(a))
					return false;
			}
		}
		return FromMany(scope .() { a }, b, exclusion, tree, loops);
	}

	/// Whether b may run after a. An instruction reaches itself.
	public static bool Between(Instruction a, Instruction b, HashSet<BasicBlock> exclusion = null, DominatorTree tree = null, LoopInfo loops = null)
	{
		let block = a.mParent;
		if (block != b.mParent)
			return Between(block, b.mParent, exclusion, tree, loops);
		if ((loops != null) && (loops.GetLoop(block) != null))
			return true;
		if ((a == b) || a.ComesBefore(b))
			return true;
		if (block.IsEntry)
			return false;
		return FromMany(block.GetSuccessors(.. scope .()), block, exclusion, tree, loops);
	}

	/// Whether control may come back to inst.
	public static bool IsInCycle(Instruction inst, DominatorTree tree = null, LoopInfo loops = null) =>
		FromMany(inst.mParent.GetSuccessors(.. scope .()), inst.mParent, null, tree, loops);
}
