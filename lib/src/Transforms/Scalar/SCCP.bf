// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/SCCP.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// sccp: finds constants and unreachable blocks together, as each can depend on the other.
class SCCPPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let tree = analyses.Get<DominatorTree>(func);
		let solver = scope SCCPSolver(func.DataLayout, analyses.Get<TargetLibraryInfo>(func));
		solver.AddPredicateInfo(func, tree, analyses.Get<AssumptionCache>(func));
		// Results are tracked only to infer attributes.
		if (SCCPSolver.CanTrackReturns(func))
			solver.AddTrackedFunction(func);
		solver.MarkBlockExecutable(func.mFirst);
		for (let argument in func.mArgs)
			solver.TrackArgument(argument);
		solver.Solve(IRFunction[?](func));

		bool changed = false;
		let dead = scope List<BasicBlock>();
		for (let block in func.Blocks)
		{
			if (solver.IsBlockExecutable(block))
				changed |= solver.SimplifyBlock(block);
			else
				dead.Add(block);
		}
		changed |= !dead.IsEmpty;
		let updater = scope DomTreeUpdater(tree);
		for (let block in dead)
		{
			let updates = scope List<CFGUpdate>();
			for (let successor in block.GetSuccessors(.. scope .()))
			{
				if (!updates.Contains(.Delete(block, successor)))
					updates.Add(.Delete(block, successor));
			}
			Local.ChangeToUnreachable(block.FirstNonPhi);
			updater.ApplyUpdates(updates);
		}
		BasicBlock unreachable = null;
		for (let block in func.Blocks)
			changed |= solver.RemoveNonFeasibleEdges(block, ref unreachable, updater);
		for (let block in dead)
		{
			if (!block.HasAddressTaken)
				BasicBlockUtils.DeleteDeadBlock(block, updater);
		}
		solver.RemoveCopies(func);
		solver.InferReturnAttributes();
		updater.Flush();
		return changed ? PreservedAnalyses.None()..Preserve<DominatorTree>() : .All();
	}
}
