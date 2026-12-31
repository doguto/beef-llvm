// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/AlwaysInliner.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

/// always-inline: inlines what has to be inlined whatever it costs.
class AlwaysInlinerPass : ModulePass
{
	bool mInsertLifetime;

	public this(bool insertLifetime = true) { mInsertLifetime = insertLifetime; }

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		bool changed = false;
		let summary = analyses.GetProfileSummary(module, true);
		let comdatFunctions = scope List<IRFunction>();
		let funcs = scope List<IRFunction>(module.mFunctions.GetEnumerator());
		for (let func in funcs)
		{
			if (func.IsPresplitCoroutine || func.IsDeclaration || InlineCostAnalyzer.GetObstacle(func).HasValue)
				continue;
			let calls = scope:: SetVector<CallBase>();
			for (let use in func.Uses)
			{
				let call = use.mUser as CallBase;
				if ((call != null) && (call.CalledFunction == func) && call.HasFnAttr(.AlwaysInline) && !call.mAttributes.HasFn(.NoInline))
					calls.Add(call);
			}
			for (let call in calls)
			{
				let caller = call.Func;
				let info = scope InlineFunctionInfo() { mAssumptions = analyses.Get<AssumptionCache>(caller), mSummary = summary };
				if (InlineFunction.Run(call, info, true, analyses.Get<AAResults>(func), mInsertLifetime).HasValue)
					continue;
				changed = true;
				analyses.Invalidate(caller, scope PreservedAnalyses());
			}
			func.RemoveDeadConstantUsers();
			if (!func.HasFnAttribute(.AlwaysInline) || !func.IsDefTriviallyDead)
				continue;
			if (func.mComdat != null)
				comdatFunctions.Add(func);
			else
			{
				Erase(module, func, analyses);
				changed = true;
			}
		}
		if (!comdatFunctions.IsEmpty)
		{
			ModuleUtils.FilterDeadComdatFunctions(comdatFunctions);
			for (let func in comdatFunctions)
			{
				Erase(module, func, analyses);
				changed = true;
			}
		}
		return changed ? .None() : .All();
	}

	static void Erase(Module module, IRFunction func, AnalysisManager analyses)
	{
		analyses.Clear(func);
		func.DeleteBody();
		module.Erase(func);
	}
}
