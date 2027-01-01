// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/Inliner.cpp and the default advisor in llvm/lib/Analysis/InlineAdvisor.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

/// Decides by cost what to inline.
class InlineAdvisor
{
	AnalysisManager mAnalyses;
	InlineParams mParams;
	ProfileSummaryInfo mSummary;
	bool mDefers;
	bool mMarksCalls;

	public this(AnalysisManager analyses, InlineParams params_, ProfileSummaryInfo summary, bool? defers)
	{
		mAnalyses = analyses;
		mParams = params_;
		mSummary = summary;
		mDefers = defers ?? (analyses.HasFlag("inline-deferral") || (analyses.GetOption("inline-deferral", 0) != 0));
		mMarksCalls = analyses.HasFlag("inline-remark-attribute") || (analyses.GetOption("inline-remark-attribute", 0) != 0);
	}

	/// Notes at the call why it stays, if an option asks for it.
	public void Mark(CallBase call, StringView message)
	{
		if (mMarksCalls)
			call.AddFnAttr("inline-remark", message);
	}

	InlineCost GetCost(CallBase call) => InlineCostAnalyzer.GetCost(call, mParams, mAnalyses, mSummary);

	/// Null if the call should stay.
	public InlineCost? GetAdvice(CallBase call)
	{
		let cost = GetCost(call);
		if (cost.IsAlways)
			return cost;
		if (!cost.IsFavorable)
		{
			Mark(call, cost.ToString(.. scope .()));
			return null;
		}
		if (mDefers && ShouldDefer(call.Func, cost, mAnalyses.Get<TargetTransformInfo>(call.CalledFunction)))
		{
			Mark(call, "deferred");
			return null;
		}
		return cost;
	}

	public bool IsMandatory(CallBase call) => (call.Func != call.CalledFunction) &&
		(InlineCostAnalyzer.GetTrivialDecision(call, call.CalledFunction, mAnalyses)?.IsAlways ?? false);

	/// Whether inlining into the caller would keep the caller from being inlined, and that would be better.
	bool ShouldDefer(IRFunction caller, InlineCost cost, TargetTransformInfo target)
	{
		if ((!caller.mLinkage.IsLocal && (caller.mLinkage != .LinkOnceODR)) || (cost.mCost <= 0))
			return false;
		int64 outerCost = 0;
		let candidateCost = cost.mCost - 1;
		bool getsBonus = caller.mLinkage.IsLocal && !caller.HasOneUse;
		int numPrevented = 0;
		for (let use in caller.Uses)
		{
			let call = use.mUser as CallBase;
			if ((call == null) || (call.CalledFunction != caller))
			{
				getsBonus = false;
				continue;
			}
			let outer = GetCost(call);
			if (!outer.IsFavorable)
			{
				getsBonus = false;
				continue;
			}
			if (outer.IsAlways)
				continue;
			if (outer.Delta <= candidateCost)
			{
				outerCost += outer.mCost;
				numPrevented++;
			}
		}
		if (numPrevented == 0)
			return false;
		if (getsBonus)
			outerCost -= target.LastCallToStaticBonus;
		let scale = mAnalyses.GetOption("inline-deferral-scale", 2);
		if (scale < 0)
			return outerCost < cost.mCost;
		return outerCost + cost.mCost * numPrevented < cost.mCost * scale;
	}
}

/// inline: inlines calls in the functions of an SCC.
class InlinerPass : CGSCCPass
{
	bool mOnlyMandatory;
	InlineParams mParams ~ delete _;
	bool? mDefers;
	/// The level of the default pipeline that this is a part of, if any
	int mLevel, mSizeLevel;

	/// Takes the limits, or the default ones if they are null.
	public this(bool onlyMandatory = false, InlineParams params_ = null, bool? defers = null)
	{
		mOnlyMandatory = onlyMandatory;
		mParams = params_;
		mDefers = defers;
	}

	/// For a default pipeline
	public this(int level, int sizeLevel, bool? defers = null)
	{
		mDefers = defers;
		mLevel = level;
		mSizeLevel = sizeLevel;
	}

	public static bool WasInlined(IRFunction func, int history, List<(IRFunction mFunc, int mOuter)> histories)
	{
		for (var index = history; index != -1; index = histories[index].mOuter)
		{
			if (histories[index].mFunc == func)
				return true;
		}
		return false;
	}

	/// The function stays until the call graph is done with it.
	static void Empty(IRFunction func, AnalysisManager analyses)
	{
		analyses.Clear(func);
		func.DeleteBody();
		func.AddBlock().Insert(new Instruction(.Unreachable, func.mModule.mContext.VoidType));
	}

	public override PreservedAnalyses Run(CallSCC scc, AnalysisManager analyses, LazyCallGraph graph, CGSCCUpdateResult update)
	{
		let module = scc.mNodes[0].mFunc.mModule;
		let summary = analyses.GetProfileSummary(module);
		let memProf = scope MemProfOptions(analyses);
		if (mParams == null)
			mParams = (mLevel != 0) ? InlineParams.ForLevel(analyses, mLevel, mSizeLevel) : new .(analyses);
		let advisor = scope InlineAdvisor(analyses, mParams, summary, mDefers);

		// New calls go to the end, so that connected functions grow evenly.
		let calls = scope List<(CallBase mCall, int mHistory)>();
		for (let node in scc.mNodes)
		{
			for (let block in node.mFunc.Blocks)
			{
				for (let inst in block.Instructions)
				{
					let call = inst as CallBase;
					let callee = call?.CalledFunction;
					if (callee == null)
						continue;
					if (!callee.IsDeclaration)
						calls.Add((call, -1));
					else if (!callee.IsIntrinsic)
						advisor.Mark(call, "unavailable definition");
				}
			}
		}
		if (calls.IsEmpty)
			return .All();

		var current = scc;
		bool changed = false;
		let histories = scope List<(IRFunction mFunc, int mOuter)>();
		let deadFunctions = scope List<IRFunction>();
		let deadInComdats = scope List<IRFunction>();
		let sccMultiplier = analyses.GetOption("intra-scc-cost-multiplier", 2);

		for (int i = 0; i < calls.Count;)
		{
			let func = calls[i].mCall.Func;
			let node = graph.Lookup(func);
			if (graph.LookupSCC(node) != current)
			{
				i++;
				continue;
			}
			let inlined = scope:: HashSet<IRFunction>();
			for (; (i < calls.Count) && (calls[i].mCall.Func == func); i++)
			{
				let (call, history) = calls[i];
				let callee = call.CalledFunction;
				if (WasInlined(callee, history, histories))
				{
					advisor.Mark(call, "recursive");
					call.AddFnAttr(.NoInline);
					continue;
				}
				let calleeSCC = graph.LookupSCC(graph.Lookup(callee));
				if ((calleeSCC == current) && update.mInlinedEdges.TryGetValue(node, let split) && split.Contains(current))
				{
					advisor.Mark(call, "recursive SCC split");
					continue;
				}
				InlineCost? cost = null;
				if (mOnlyMandatory)
				{
					if (!advisor.IsMandatory(call))
						continue;
				}
				else
				{
					cost = advisor.GetAdvice(call);
					if (!cost.HasValue)
						continue;
				}
				let multiplier = call.mAttributes.mFn?.Get("function-inline-cost-multiplier") ?? callee.mAttributes.mFn?.Get("function-inline-cost-multiplier");
				let factor = (multiplier != null) ? int.Parse(multiplier.mString).GetValueOrDefault() : 1;

				let info = scope InlineFunctionInfo()
					{
						mAssumptions = analyses.Get<AssumptionCache>(func),
						mSummary = summary,
						mMemProf = memProf,
						mCallerFrequencies = analyses.Get<BlockFrequencyInfo>(func),
						mCalleeFrequencies = analyses.Get<BlockFrequencyInfo>(callee)
					};
				let reason = InlineFunction.Run(call, info, true, analyses.Get<AAResults>(func), true);
				if (reason.HasValue)
				{
					if (cost.HasValue)
						advisor.Mark(call, scope $"{reason.Value}; {cost.Value}");
					continue;
				}
				inlined.Add(callee);

				if (!info.mInlinedCalls.IsEmpty)
				{
					let newHistory = histories.Count;
					histories.Add((callee, history));
					for (int k = info.mInlinedCalls.Count - 1; k >= 0; k--)
					{
						let copy = info.mInlinedCalls[k];
						// This one need not wait for other passes, after which there may be no other round.
						if ((copy.CalledFunction == null) && !CallPromotion.TryPromote(copy))
							continue;
						let target = copy.CalledFunction;
						if (target.IsDeclaration)
							continue;
						calls.Add((copy, newHistory));
						// Going on into another SCC gets more expensive each time.
						if ((calleeSCC != current) && (calleeSCC == graph.LookupSCC(graph.Get(target))))
							copy.AddFnAttr("function-inline-cost-multiplier", scope $"{factor * sccMultiplier}");
					}
				}

				if (callee.mLinkage.IsDiscardableIfUnused && callee.HasZeroLiveUses && !graph.IsLibFunction(callee))
				{
					if (callee.mLinkage.IsLocal || (callee.mComdat == null))
					{
						for (int k = calls.Count - 1; k > i; k--)
						{
							if (calls[k].mCall.Func == callee)
								calls.RemoveAt(k);
						}
						// Frees calls that it has to other functions, which may be the last but one.
						Empty(callee, analyses);
						deadFunctions.Add(callee);
					}
					else
						deadInComdats.Add(callee);
				}
			}
			if (inlined.IsEmpty)
				continue;
			changed = true;

			let old = current;
			current = CallGraphUpdater.Update(graph, current, node, update);
			// Inlining the same call again after SCCs were split and merged might never end.
			if ((current != old) || update.mWorklist.Contains(old))
			{
				for (let callee in inlined)
				{
					if (graph.LookupSCC(graph.Lookup(callee)) != old)
						continue;
					if (update.mInlinedEdges.TryAdd(node, let _, let set))
						*set = new .();
					(*set).Add(old);
					break;
				}
			}
			analyses.Invalidate(func, scope PreservedAnalyses());
		}

		if (!deadInComdats.IsEmpty)
		{
			ModuleUtils.FilterDeadComdatFunctions(deadInComdats);
			for (let func in deadInComdats)
			{
				Empty(func, analyses);
				deadFunctions.Add(func);
			}
		}
		for (let func in deadFunctions)
		{
			graph.MarkDead(func);
			update.mInvalidated.Add(graph.LookupSCC(graph.Lookup(func)));
			update.mDeadFunctions.Add(func);
		}
		return changed ? .AllFunctions(true) : .All();
	}
}
