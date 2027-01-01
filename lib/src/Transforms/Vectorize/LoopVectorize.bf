// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of LoopVectorizePass in llvm/lib/Transforms/Vectorize/LoopVectorize.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Vectorize;

/// loop-vectorize: lets an iteration of an innermost loop do the work of several ones, with vectors or with interleaved copies.
class LoopVectorizePass : FunctionPass
{
	bool mInterleaveOnlyWhenForced, mVectorizeOnlyWhenForced;
	AnalysisManager mAnalyses;
	LoopInfo mLoopInfo;
	DominatorTree mTree;
	ScalarEvolution mEvolution;
	TargetTransformInfo mTarget;
	LoopVectorizeOptions mOptions;

	public this(bool interleaveOnlyWhenForced, bool vectorizeOnlyWhenForced)
	{
		mInterleaveOnlyWhenForced = interleaveOnlyWhenForced;
		mVectorizeOnlyWhenForced = vectorizeOnlyWhenForced;
	}

	/// Innermost loops with reducible control flow
	void CollectLoops(Loop loop, List<Loop> result)
	{
		if (loop.IsInnermost)
		{
			if (!scope LoopBlocksDFS(loop, mLoopInfo).HasIrreducibleCFG(mLoopInfo))
				result.Add(loop);
			return;
		}
		for (let inner in loop.mSubLoops)
			CollectLoops((Loop)inner, result);
	}

	ScalarEpilogueLowering GetEpilogueLowering(IRFunction func, LoopVectorizeHints hints, bool optForSize)
	{
		if (func.HasOptSize || (optForSize && (hints.Force != .Enabled)))
			return .NotAllowedOptSize;
		if (mOptions.mPreferPredicateOverEpilogue != null)
		{
			switch (mOptions.mPreferPredicateOverEpilogue.Value)
			{
			case .ScalarEpilogue: return .Allowed;
			case .PredicateElseScalarEpilogue: return .NotNeededUsePredicate;
			case .PredicateOrDontVectorize: return .NotAllowedUsePredicate;
			}
		}
		// No supported target prefers predicates on its own.
		return (hints.mPredicate == 1) ? .NotNeededUsePredicate : .Allowed;
	}

	/// Whether the work in front of and behind the loop pays off. Also finds out how many iterations that takes.
	bool IsOutsideWorkProfitable(GeneratedRTChecks checks, ref VectorizationFactor factor, Loop loop, VPlan plan, LoopVectorizationCostModel model,
		ScalarEpilogueLowering lowering)
	{
		var total = checks.Cost;
		if (!total.IsValid)
			return false;
		let context = scope VPCostContext(plan, model);
		// Values for early exits are computed in a block of their own.
		let middle = plan.MiddleBlock;
		for (let exit in plan.mExitBlocks)
		{
			for (let pred in exit.mPreds)
			{
				if (pred != middle)
					total += pred.Cost(factor.mWidth, context);
			}
		}
		total += middle.Cost(factor.mWidth, context);
		// Both costs are the same with interleaving only.
		if (factor.mWidth.IsScalar)
			return total <= mOptions.mVectorizeMemoryCheckThreshold;
		// The user chose the factor.
		let scalarCost = (uint64)factor.mScalarCost.mValue;
		if (scalarCost == 0)
			return true;
		// Costs of all iterations: RtC + VecC * (TC / VF) < ScalarC * TC <=> VF * RtC / (ScalarC * VF - VecC) < TC
		static uint64 DivideCeil(uint64 a, uint64 b) => a / b + ((a % b != 0) ? 1 : 0);
		let lanes = factor.mWidth.mCount;
		let outside = (uint64)total.mValue;
		let gain = scalarCost &* lanes &- (uint64)factor.mCost.mValue;
		let forGain = (gain == 0) ? 0 : DivideCeil(outside &* lanes, gain);
		// The checks should also take only a tenth of the time if they fail.
		var minimum = Math.Max(forGain, DivideCeil(outside * 10, scalarCost));
		// The costs of the scalar epilogue are not in there.
		if (lowering == .Allowed)
			minimum = DivideCeil(minimum, lanes) * lanes;
		factor.mMinProfitableTripCount = .GetFixed((uint32)minimum);
		let expected = LoopVectorizationCostModel.GetBestKnownTripCount(model.mEvolution, loop, mOptions);
		return (expected == null) || ((uint64)expected.Value >= factor.mMinProfitableTripCount.mCount);
	}

	bool ProcessLoop(Loop loop, IRFunction func, LoopAccessInfoManager manager)
	{
		let hints = scope LoopVectorizeHints(loop, mInterleaveOnlyWhenForced, mOptions);
		if (!hints.AllowsVectorization(mVectorizeOnlyWhenForced))
			return false;
		let evolution = scope PredicatedScalarEvolution(mEvolution, loop);
		// The profile changes with the loop.
		let summary = mAnalyses.GetProfileSummary(func.mModule);
		let optForSize = func.HasOptSize || ((summary != null) && summary.HasProfileSummary &&
			summary.ShouldOptimizeForSize(loop.Header, mAnalyses.Get<BlockFrequencyInfo>(func)));
		let demandedBits = mAnalyses.Get<DemandedBits>(func);
		let library = mAnalyses.Get<TargetLibraryInfo>(func);
		let legal = scope LoopVectorizationLegality(loop, evolution, mLoopInfo, manager, library, hints, mOptions, demandedBits, mAnalyses.Get<AAResults>(func), !optForSize);
		if (!legal.CanVectorize() || (legal.HasUncountableEarlyExit && !mOptions.mEnableEarlyExitVectorization) || !legal.mPotentiallyFaultingLoads.IsEmpty)
			return false;

		let interleave = scope InterleavedAccessInfo(evolution, loop, mTree, mLoopInfo, legal.mAccess, mAnalyses.GetOption("max-interleave-group-factor", 8));
		if (mOptions.IsGiven("enable-interleaved-mem-accesses") ? mOptions.mEnableInterleavedMemAccesses : mTarget.EnableInterleavedAccessVectorization)
			interleave.Analyze(mOptions.IsGiven("enable-masked-interleaved-mem-accesses") ? mOptions.mEnableMaskedInterleavedMemAccesses :
				mTarget.EnableMaskedInterleavedAccessVectorization);
		if (legal.HasUncountableEarlyExit)
		{
			if (interleave.mRequiresScalarEpilogue)
				return false;
			for (let block in legal.mCountableExitingBlocks)
			{
				if (block != loop.Latch)
					return false;
			}
		}

		var lowering = GetEpilogueLowering(func, hints, optForSize);
		// Loops with few iterations are not worth the overhead of two loops.
		let expected = LoopVectorizationCostModel.GetBestKnownTripCount(evolution, loop, mOptions);
		if ((expected != null) && (expected.Value < mOptions.mVectorizerMinTripCount) && (hints.Force != .Enabled) && (lowering != .NotNeededUsePredicate))
			lowering = .NotAllowedLowTripLoop;
		if (func.HasFnAttribute(.NoImplicitFloat))
			return false;
		// By default, strict reductions stay as they are on all supported targets.
		if (!legal.CanVectorizeFPMath(mOptions.mForceOrderedReductions))
			return false;

		let model = scope LoopVectorizationCostModel(lowering, loop, evolution, mLoopInfo, legal, mTarget, library, demandedBits, manager.mAssumptions, mAnalyses, hints,
			mOptions, interleave, optForSize);
		let planner = scope LoopVectorizationPlanner(model, mLoopInfo, mTree);
		var userInterleave = hints.Interleave;
		if ((userInterleave > 1) && !legal.IsSafeForAnyVectorWidth)
			userInterleave = 1;
		planner.Plan(hints.Width, userInterleave);
		var factor = planner.ComputeBestVF();
		int count = 1;
		let checks = scope GeneratedRTChecks(model, mLoopInfo, mTree);
		if (planner.HasPlanWithVF(factor.mWidth))
		{
			let plan = planner.GetPlanFor(factor.mWidth);
			count = planner.SelectInterleaveCount(plan, factor.mWidth, factor.mCost);
			let selected = Math.Max(count, userInterleave);
			if (factor.mWidth.IsVector || (selected > 1))
			{
				checks.Create(loop, legal.mAccess, factor.mWidth, selected);
				// The vector loop would never be executed if a check always fails.
				static bool IsOne(Value value) => (value is ConstantInt) && ((ConstantInt)value).mValue.IsOne;
				if (IsOne(checks.SCEVChecks.condition) || IsOne(checks.MemChecks.condition))
					return false;
			}
			if ((hints.Force != .Enabled) && !IsOutsideWorkProfitable(checks, ref factor, loop, plan, model, lowering))
				return false;
		}

		let vectorizes = factor.mWidth.IsVector;
		bool interleaves = true;
		if ((userInterleave == 1) && (hints.Interleave > 1))
			interleaves = false;
		else if (!planner.HasPlanWithVF(factor.mWidth) && (userInterleave > 1))
			interleaves = false;
		else if ((count == 1) && (userInterleave <= 1))
			interleaves = false;
		else if ((count > 1) && (userInterleave == 1))
			interleaves = false;
		if (userInterleave > 0)
			count = userInterleave;
		if (!vectorizes && !interleaves)
			return false;

		let best = planner.GetPlanFor(factor.mWidth);
		let epilogueFactor = planner.SelectEpilogueFactor(factor.mWidth, count);
		let expanded = scope Dictionary<SCEV, Value>();
		if (epilogueFactor.mWidth.IsVector)
		{
			let info = scope EpilogueLoopInfo();
			info.mMainVF = factor.mWidth;
			info.mMainUF = count;
			info.mEpilogueVF = epilogueFactor.mWidth;
			// The same plan may be good for both.
			let main = best.Duplicate();
			defer:: delete main;
			let epilogue = planner.GetPlanFor(epilogueFactor.mWidth);
			epilogue.MiddleBlock.mName.Set("vec.epilog.middle.block");
			epilogue.VectorPreheader.mName.Set("vec.epilog.ph");
			EpilogueVectorization.PrepareMainPlan(main, epilogue);
			planner.ExecutePlan(factor.mWidth, count, main, scope MainLoopVectorizer(planner, main, checks, info), false, expanded);

			let toMove = scope List<Instruction>();
			EpilogueVectorization.PrepareEpiloguePlan(epilogue, loop, expanded, info, model, toMove);
			planner.ExecutePlan(info.mEpilogueVF, info.mEpilogueUF, epilogue, scope EpilogueLoopVectorizer(planner, epilogue, checks, info), true, scope .());
			EpilogueVectorization.Connect(epilogue, loop, info, mTree, legal, expanded, checks, toMove);
		}
		else
		{
			VPlanTransforms.MaterializeConstantVectorTripCount(best, factor.mWidth, count, evolution);
			planner.AddMinimumIterationCheck(best, factor.mWidth, count, factor.mMinProfitableTripCount);
			planner.ExecutePlan(factor.mWidth, count, best, scope InnerLoopVectorizer(planner, best, checks), false, expanded);
		}
		return true;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mLoopInfo = analyses.Get<LoopInfo>(func);
		if (mLoopInfo.mTopLevel.IsEmpty)
			return .All();
		mAnalyses = analyses;
		mTree = analyses.Get<DominatorTree>(func);
		mEvolution = analyses.Get<ScalarEvolution>(func);
		mTarget = analyses.Get<TargetTransformInfo>(func);
		mOptions = scope LoopVectorizeOptions(analyses);
		if (mOptions.mEnableVplanNativePath || mOptions.mVplanBuildStressTest)
			analyses.ReportUnsupported("loop-vectorize of outer loops");
		if (mOptions.mEnableWideLaneMask)
			analyses.ReportUnsupported("-enable-wide-lane-mask");
		mInterleaveOnlyWhenForced |= !mOptions.mInterleaveLoops;
		mVectorizeOnlyWhenForced |= !mOptions.mVectorizeLoops;
		// Without vector registers, interleaving may still help.
		if ((mTarget.GetNumberOfRegisters(mTarget.GetRegisterClassForType(true, null)) == 0) && (mTarget.GetMaxInterleaveFactor(.GetFixed(1)) < 2))
			return .All();

		bool changed = false, changedCFG = false;
		let assumptions = analyses.Get<AssumptionCache>(func);
		// This may add inner loops.
		for (int i < mLoopInfo.mTopLevel.Count)
			changedCFG |= scope LoopSimplify(mTree, mLoopInfo, assumptions, false) { mEvolution = mEvolution }.Run(mLoopInfo.mTopLevel[i]);
		changed = changedCFG;
		let loops = scope List<Loop>();
		for (let loop in mLoopInfo.mTopLevel)
			CollectLoops(loop, loops);
		let manager = analyses.Get<LoopAccessInfoManager>(func);
		while (!loops.IsEmpty)
		{
			let loop = loops.PopBack();
			changed |= scope LCSSA(mTree, mLoopInfo) { mEvolution = mEvolution }.Form(loop);
			if (ProcessLoop(loop, func, manager))
			{
				changedCFG = true;
				changed = true;
			}
			if (changed)
				manager.Clear();
		}
		if (!changed)
			return .All();
		if (DebugInfo.IsAssignmentTrackingEnabled(func.mModule))
		{
			let ids = DebugInfo.GetLinkedIDs(func, .. scope .());
			for (let block in func.Blocks)
				BasicBlockUtils.RemoveRedundantDbgRecords(block, ids);
		}
		let preserved = changedCFG ? PreservedAnalyses.None() : PreservedAnalyses.CFG();
		return preserved.Preserve<LoopInfo>().Preserve<DominatorTree>().Preserve<ScalarEvolution>().Preserve<LoopAccessInfoManager>();
	}
}
