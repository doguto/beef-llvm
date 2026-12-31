// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/CallBrPrepare.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.CodeGen;

/// Gives the results of a callbr a definition in each indirect destination, where registers may have to be copied, too.
class CallBrPreparePass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let calls = scope List<CallBase>();
		for (var block = func.mFirst; block != null; block = block.mNext)
		{
			let call = block.Terminator;
			if ((call.mOpcode == .CallBr) && !call.mType.IsVoid && !call.HasNUses(0))
				calls.Add((CallBase)call);
		}
		if (calls.IsEmpty)
			return PreservedAnalyses.All();
		let tree = analyses.Get<DominatorTree>(func);
		var options = CriticalEdgeOptions(tree, null);
		options.mMergeIdenticalEdges = true;
		for (let call in calls)
		{
			// Successor 0 is the default destination. Its edge stays even if it is one of the others, too.
			for (int i = 1; i < call.NumSuccessors; i++)
			{
				if ((call.GetSuccessor(i) == call.GetSuccessor(0)) || CriticalEdges.IsCritical(call, i, true))
					CriticalEdges.SplitKnown(call, i, options);
			}
		}
		let visited = scope HashSet<BasicBlock>();
		for (let call in calls)
		{
			let updater = scope SSAUpdater();
			updater.Initialize(call.mType, call.Name);
			updater.AddAvailableValue(call.mParent, call);
			updater.AddAvailableValue(call.GetSuccessor(0), call);
			for (int i = 1; i < call.NumSuccessors; i++)
			{
				let dest = call.GetSuccessor(i);
				if (!visited.Add(dest))
					continue;
				let builder = scope FoldingBuilder(dest.mFirst);
				let result = (Instruction)builder.CreateIntrinsic(.CallbrLandingpad, scope IRType[](call.mType), scope Value[](call), .(), "");
				updater.AddAvailableValue(dest, result);
				RewriteUses(call, result, tree, updater);
			}
		}
		return PreservedAnalyses.None();
	}

	static void RewriteUses(CallBase call, Instruction result, DominatorTree tree, SSAUpdater updater)
	{
		let uses = scope List<Use*>();
		for (var use = call.mUseList; use != null; use = use.mNext)
			uses.Add(use);
		for (let use in uses)
		{
			let user = use.mUser as Instruction;
			if ((user as CallBase)?.IntrinsicID == .CallbrLandingpad)
				continue;
			if ((user != null) && (user.mParent == result.mParent))
				use.Set(result);
			else if (!tree.Dominates(call.GetSuccessor(0), use))
				updater.RewriteUse(use);
		}
	}
}
