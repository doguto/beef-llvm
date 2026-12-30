// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/LoopUtils.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

static class LoopUtils
{
	/// Makes sure that the exits of a loop are only entered from inside.
	public static bool FormDedicatedExitBlocks(Loop loop, DominatorTree tree, LoopInfo loops, bool preserveLCSSA)
	{
		bool changed = false;
		let visited = scope HashSet<BasicBlock>();
		// A split may add blocks to this loop only if it is around an inner one, never at its exits.
		for (let block in loop.mBlocks)
		{
			for (let exit in block.GetSuccessors(.. scope .()))
			{
				if (!loop.Contains(exit) && visited.Add(exit))
					changed |= DedicateExit(loop, exit, tree, loops, preserveLCSSA);
			}
		}
		return changed;
	}

	static bool DedicateExit(Loop loop, BasicBlock exit, DominatorTree tree, LoopInfo loops, bool preserveLCSSA)
	{
		let inside = scope List<BasicBlock>();
		bool isDedicated = true;
		for (let pred in exit.GetPredecessors(.. scope .()))
		{
			if (!loop.Contains(pred))
			{
				isDedicated = false;
				continue;
			}
			if (pred.Terminator.mOpcode == .IndirectBr)
				return false;
			inside.Add(pred);
		}
		if (isDedicated)
			return false;
		BasicBlockUtils.SplitBlockPredecessors(exit, inside, ".loopexit", tree, loops, preserveLCSSA);
		return true;
	}
}
