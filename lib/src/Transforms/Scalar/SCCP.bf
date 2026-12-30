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
		let solver = scope SCCPSolver(func.DataLayout, analyses.Get<TargetLibraryInfo>(func));
		solver.AddPredicateInfo(func, analyses.Get<DominatorTree>(func), analyses.Get<AssumptionCache>(func));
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
		for (let block in dead)
			Local.ChangeToUnreachable(block.FirstNonPhi);
		BasicBlock unreachable = null;
		for (let block in func.Blocks)
			changed |= solver.RemoveNonFeasibleEdges(block, ref unreachable);
		let erase = scope List<BasicBlock>();
		for (let block in dead)
		{
			if (!block.HasAddressTaken)
				erase.Add(block);
		}
		BasicBlockUtils.DeleteDeadBlocks(erase);
		solver.RemoveCopies(func);
		solver.InferReturnAttributes();
		return changed ? .None() : .All();
	}
}
