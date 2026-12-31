// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the verifier passes in llvm/lib/IR/Dominators.cpp and llvm/lib/Analysis/LoopInfo.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Analysis;

/// verify<domtree>: compares the tree that the passes kept up to date with a new one.
class DominatorTreeVerifierPass : FunctionPass
{
	public override bool IsRequired => true;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let tree = analyses.Get<DominatorTree>(func);
		let wanted = scope DominatorTree(func);
		for (let block in func.Blocks)
		{
			let node = tree.GetNode(block), other = wanted.GetNode(block);
			if (((node == null) != (other == null)) || ((node != null) && (node.mIDom?.mBlock != other.mIDom?.mBlock)))
				Runtime.FatalError(scope $"DominatorTree is different than a freshly computed one at block '{block.Name}'!");
		}
		return .All();
	}
}

/// verify<loops>: compares the loops that the passes kept up to date with new ones.
class LoopVerifierPass : FunctionPass
{
	public override bool IsRequired => true;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let loops = analyses.Get<LoopInfo>(func);
		let wanted = scope LoopInfo(analyses.Get<DominatorTree>(func));
		for (let block in func.Blocks)
		{
			var loop = loops.GetLoop(block), other = wanted.GetLoop(block);
			while ((loop != null) && (other != null) && (loop.Header == other.Header) && (loop.mBlocks.Count == other.mBlocks.Count))
			{
				loop = loop.Parent;
				other = other.Parent;
			}
			if ((loop != null) || (other != null))
				Runtime.FatalError(scope $"LoopInfo is different than a freshly computed one at block '{block.Name}'!");
		}
		return .All();
	}
}
