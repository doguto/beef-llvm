// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/ModuleInliner.cpp and llvm/lib/Analysis/InlineOrder.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

/// The calls that may be inlined, the most desirable ones first. (InlineOrder)
class InlineOrder
{
	enum Mode
	{
		Size,
		Cost,
		CostBenefit
	}

	struct Priority
	{
		public int mCost;
		public int mStaticBonus;
		public InlineCost.Benefit? mBenefit;
	}

	AnalysisManager mAnalyses;
	InlineParams mParams;
	ProfileSummaryInfo mSummary;
	Mode mMode;
	int mTopThreshold;
	/// Ordered like std::push_heap of libstdc++ does, which decides among equals.
	List<CallBase> mHeap = new .() ~ delete _;
	Dictionary<CallBase, int> mHistories = new .() ~ delete _;
	Dictionary<CallBase, Priority> mPriorities = new .() ~ delete _;

	public this(AnalysisManager analyses, InlineParams params_, ProfileSummaryInfo summary)
	{
		mAnalyses = analyses;
		mParams = params_;
		mSummary = summary;
		// The machine learning mode is not different from the cost upstream.
		if (analyses.HasFlag("inline-priority-mode=cost") || analyses.HasFlag("inline-priority-mode=ml"))
			mMode = .Cost;
		else if (analyses.HasFlag("inline-priority-mode=cost-benefit"))
			mMode = .CostBenefit;
		mTopThreshold = analyses.GetOption("module-inliner-top-priority-threshold", 0);
	}

	public bool IsEmpty => mHeap.IsEmpty;

	Priority GetPriority(CallBase call)
	{
		if (mMode == .Size)
		{
			int size = 0;
			for (let block in call.CalledFunction.Blocks)
			{
				for (let _ in block.Instructions)
					size++;
			}
			return .() { mCost = size };
		}
		let cost = InlineCostAnalyzer.GetCost(call, mParams, mAnalyses, mSummary);
		return .() { mCost = cost.mCost, mStaticBonus = cost.mStaticBonus, mBenefit = cost.mBenefit };
	}

	bool IsMoreDesirable(Priority first, Priority second)
	{
		if (mMode == .CostBenefit)
		{
			// We prioritize call sites in the dictionary order of the following priorities:
			//
			// 1. Those call sites that are expected to reduce the caller size when inlined. Within them, we prioritize those call sites with bigger reduction.
			//
			// 2. Those call sites that have gone through the cost-benefit analysis. Currently, they are limited to hot call sites. Within them, we prioritize
			//    those call sites with higher benefit-to-cost ratios.
			//
			// 3. Remaining call sites are prioritized according to their costs.

			// We add back StaticBonusApplied to determine whether we expect the caller to shrink (even if we don't delete the callee).
			let firstReduces = first.mCost + first.mStaticBonus < mTopThreshold, secondReduces = second.mCost + second.mStaticBonus < mTopThreshold;
			if (firstReduces != secondReduces)
				return firstReduces;
			if (!firstReduces)
			{
				if (first.mBenefit.HasValue != second.mBenefit.HasValue)
					return first.mBenefit.HasValue;
				if (first.mBenefit.HasValue)
				{
					let a = first.mBenefit.Value, b = second.mBenefit.Value;
					return (b.mSavings * a.mSize).ULt(a.mSavings * b.mSize);
				}
			}
		}
		return first.mCost < second.mCost;
	}

	bool IsLess(CallBase left, CallBase right) => IsMoreDesirable(mPriorities[right], mPriorities[left]);

	void SiftUp(int start, int top, CallBase call)
	{
		int hole = start;
		while (hole > top)
		{
			let parent = (hole - 1) / 2;
			if (!IsLess(mHeap[parent], call))
				break;
			mHeap[hole] = mHeap[parent];
			hole = parent;
		}
		mHeap[hole] = call;
	}

	/// Moves the hole down to a leaf and the call up from there.
	void Adjust(int top, int count, CallBase call)
	{
		int hole = top, child = top;
		while (child < (count - 1) / 2)
		{
			child = 2 * (child + 1);
			if (IsLess(mHeap[child], mHeap[child - 1]))
				child--;
			mHeap[hole] = mHeap[child];
			hole = child;
		}
		if (((count & 1) == 0) && (child == (count - 2) / 2))
		{
			child = 2 * (child + 1);
			mHeap[hole] = mHeap[child - 1];
			hole = child - 1;
		}
		SiftUp(hole, top, call);
	}

	/// Moves the first one to the end.
	void PopHeap()
	{
		let last = mHeap.Count - 1;
		if (last < 1)
			return;
		let call = mHeap[last];
		mHeap[last] = mHeap[0];
		Adjust(0, last, call);
	}

	public void Push(CallBase call, int history)
	{
		mHeap.Add(call);
		mPriorities[call] = GetPriority(call);
		SiftUp(mHeap.Count - 1, 0, call);
		mHistories[call] = history;
	}

	public (CallBase mCall, int mHistory) Pop()
	{
		// A call site could become less desirable for inlining because of the size growth from prior inlining into the callee. The desirability is only updated
		// here if it is decreasing. For simplicity, those cases where the desirability of a call site increases are ignored here.
		PopHeap();
		while (true)
		{
			let call = mHeap.Back;
			let old = mPriorities[call], current = GetPriority(call);
			mPriorities[call] = current;
			if (!IsMoreDesirable(old, current))
				break;
			SiftUp(mHeap.Count - 1, 0, call);
			PopHeap();
		}
		let call = mHeap.PopBack();
		let history = mHistories[call];
		mHistories.Remove(call);
		return (call, history);
	}

	public void EraseCallsIn(IRFunction caller)
	{
		mHeap.RemoveAll(scope (call) => call.Func == caller);
		let count = mHeap.Count;
		if (count < 2)
			return;
		for (int parent = (count - 2) / 2; parent >= 0; parent--)
			Adjust(parent, count, mHeap[parent]);
	}
}

/// module-inline: inlines the calls of the whole module in the order of their priority instead of bottom up.
class ModuleInlinerPass : ModulePass
{
	static bool IsKnownLibFunction(IRFunction func, TargetLibraryInfo library) => library.GetLibFunc(func, ?);

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let summary = analyses.GetProfileSummary(module);
		let memProf = scope MemProfOptions(analyses);
		let params_ = scope InlineParams(analyses);
		let advisor = scope InlineAdvisor(analyses, params_, summary, null);
		let calls = scope InlineOrder(analyses, params_, summary);

		// Populate the initial list of calls in this module.
		for (let func in module.mFunctions)
		{
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					let call = inst as CallBase;
					let callee = call?.CalledFunction;
					if (callee == null)
						continue;
					if (!callee.IsDeclaration)
						calls.Push(call, -1);
					else if (!callee.IsIntrinsic)
						advisor.Mark(call, "unavailable definition");
				}
			}
		}
		if (calls.IsEmpty)
			return .All();

		// Knows which calls came with which others. This avoids infinite inlining in some obscure cases.
		let histories = scope List<(IRFunction mFunc, int mOuter)>();
		// We defer deleting these to make it easier to handle the updates.
		let deadFunctions = scope List<IRFunction>();
		bool changed = false;
		while (!calls.IsEmpty)
		{
			let (call, history) = calls.Pop();
			let func = call.Func, callee = call.CalledFunction;
			if (InlinerPass.WasInlined(callee, history, histories))
			{
				advisor.Mark(call, "recursive");
				continue;
			}
			let cost = advisor.GetAdvice(call);
			if (!cost.HasValue)
				continue;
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
				advisor.Mark(call, scope $"{reason.Value}; {cost.Value}");
				continue;
			}
			changed = true;

			// Add any new callsites to defined functions to the worklist.
			if (!info.mInlinedCalls.IsEmpty)
			{
				let newHistory = histories.Count;
				histories.Add((callee, history));
				for (int i = info.mInlinedCalls.Count - 1; i >= 0; i--)
				{
					let copy = info.mInlinedCalls[i];
					let target = copy.CalledFunction;
					if ((target != null) && !target.IsDeclaration)
						calls.Push(copy, newHistory);
				}
			}

			// For local functions, check whether this makes the callee trivially dead. In that case, we can drop the body of the function eagerly which may reduce
			// the number of callers of other functions to one, changing inline cost thresholds.
			if (!callee.mLinkage.IsLocal)
				continue;
			// To check this we also need to nuke any dead constant uses (perhaps made dead by this operation on other functions).
			callee.RemoveDeadConstantUsers();
			if (!callee.HasUses && !IsKnownLibFunction(callee, analyses.Get<TargetLibraryInfo>(callee)))
			{
				calls.EraseCallsIn(callee);
				analyses.Clear(callee);
				callee.DeleteBody();
				deadFunctions.Add(callee);
			}
		}
		// Now that we've finished inlining all of the calls across this module, delete all of the trivially dead functions.
		for (let func in deadFunctions)
		{
			analyses.Clear(func);
			module.Erase(func);
		}
		return changed ? .None() : .All();
	}
}
