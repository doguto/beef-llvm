// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopTermFold.cpp
using System;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// loop-term-fold: lets the last test of a loop use another induction variable, if that was the last use of the one it had.
class LoopTermFoldPass : LoopPass
{
	ScalarEvolution mSE;
	Loop mLoop;
	PHINode mReplacement;
	SCEV mEnd;
	bool mMustDropPoison;

	/// Whether the test of the latch is of an induction variable without other uses, and there is another one to test.
	bool FindReplacement(LoopPassContext context)
	{
		// Only inspect on simple loop structure
		if (!mLoop.mSubLoops.IsEmpty || !mLoop.IsSimplifyForm || !mSE.HasLoopInvariantBackedgeTakenCount(mLoop))
			return false;
		let latch = mLoop.Latch;
		let branch = latch.Terminator;
		if ((branch.mOpcode != .Br) || (branch.NumSuccessors != 2))
			return false;
		let condition = branch.GetOperand(0) as CmpInst;
		if ((condition == null) || !condition.mPredicate.IsInt || !condition.HasOneUse)
			return false;
		// We could pattern match the inverse form of the icmp, but that is non-canonical, and this pass is running *very* late in the
		// pipeline.
		let left = condition.GetOperand(0) as Instruction;
		if ((left == null) || !left.IsBinaryOp || !mLoop.IsInvariant(condition.GetOperand(1)))
			return false;

		// Find the IV used by the current exit condition.
		PHINode old = null;
		Value start = null, step = null;
		if (!ValueTracking.MatchSimpleRecurrence(left, ref old, ref start, ref step))
			return false;
		// Ensure the simple recurrence is a part of the current loop. If that IV isn't dead after we rewrite the exit condition in
		// terms of another IV, there's no point in doing the transform.
		if ((old.mParent != mLoop.Header) || !IndVarSimplifyPass.IsAlmostDead(old, latch, condition))
			return false;

		// Inserting instructions in the preheader has a runtime cost, scale the allowed cost with the loops trip count as best we can.
		// Unknown trip count, assume long running by default.
		int budget = 2 * context.mAnalyses.GetOption("scev-cheap-expansion-budget", InductionUserSimplifier.cCheapExpansionBudget);
		let maxCount = mSE.GetSmallConstantMaxTripCount(mLoop);
		if (maxCount != 0)
			budget = Math.Min(budget, maxCount);
		else if (let estimate = mLoop.EstimatedTripCount)
			budget = Math.Min(budget, (int)estimate);

		let target = context.mAnalyses.Get<TargetTransformInfo>(context.mFunc);
		let backedges = mSE.GetBackedgeTakenCount(mLoop);
		let expander = scope SCEVExpander(mSE, "lsr_fold_term_cond");
		let place = mLoop.Preheader.Terminator;
		mReplacement = null;
		for (let phi in mLoop.Header.Phis)
		{
			if ((phi == old) || !mSE.IsSCEVable(phi.mType))
				continue;
			// Only speculate on affine AddRec
			let recurrence = mSE.GetSCEV(phi) as SCEVAddRecExpr;
			if ((recurrence == null) || !recurrence.IsAffine)
				continue;

			// Check that we can compute the value of AddRec on the exiting iteration without soundness problems. evaluateAtIteration
			// internally needs to multiply the stride of the iteration number - which may wrap around. The issue here is subtle because
			// computing the result accounting for wrap is insufficient. In order to use the result in an exit test, we must also know
			// that AddRec doesn't take the same value on any previous iteration. The simplest case to consider is a candidate IV which
			// is narrower than the trip count (and thus original IV), but this can also happen due to non-unit strides on the candidate
			// IVs.
			if (!recurrence.HasFlag(.NW) || !mSE.IsKnownNonZero(recurrence.GetStepRecurrence(mSE)))
				continue;
			let end = recurrence.GetPostIncExpr(mSE).EvaluateAtIteration(backedges, mSE);
			if (!expander.IsSafeToExpand(end) || expander.IsHighCostExpansion(scope SCEV[](end), mLoop, budget, target, place))
				continue;

			// The candidate IV may have been otherwise dead and poison from the very first iteration. If we can't disprove that, we can't
			// use the IV.
			if (!ValueTracking.MustExecuteUBIfPoisonOnPathTo(phi, branch, context.mTree))
				continue;

			// The candidate IV may become poison on the last iteration. If this value is not branched on, this is a well defined program.
			// We're about to add a new use to this IV, and we have to ensure we don't insert UB which didn't previously exist.
			bool mustDrop = false;
			let next = (Instruction)phi.GetValueFor(latch);
			if (!ValueTracking.MustExecuteUBIfPoisonOnPathTo(next, branch, context.mTree))
			{
				// If this is a complex recurrance with multiple instructions computing the backedge value, we might need to strip poison
				// flags from all of them.
				if (next.GetOperand(0) != phi)
					continue;
				// In order to perform the transform, we need to drop the poison generating flags on this instruction (if any).
				mustDrop = next.HasPoisonGeneratingFlags;
			}

			// We pick the last legal alternate IV. We could expore choosing an optimal alternate IV if we had a decent heuristic to do so.
			mReplacement = phi;
			mEnd = end;
			mMustDropPoison = mustDrop;
		}
		return mReplacement != null;
	}

	public override bool Run(Loop loop, LoopPassContext context)
	{
		mSE = context.mEvolution;
		mLoop = loop;
		if (!FindReplacement(context))
			return false;
		let updater = (context.mMemory != null) ? scope:: MemorySSAUpdater(context.mMemory) : null;
		delegate void(Instruction) aboutToDelete = (updater == null) ? null : scope:: (inst) => { updater.Remove(inst); };
		let next = mReplacement.GetValueFor(loop.Latch);
		if (mMustDropPoison)
			((Instruction)next).DropPoisonGeneratingFlags();

		// Create new terminating value at loop preheader
		let expander = scope SCEVExpander(mSE, "lsr_fold_term_cond");
		let end = expander.ExpandCodeFor(mEnd, mReplacement.mType, loop.Preheader.Terminator);
		// Create new terminating condition at loop latch
		let branch = loop.Latch.Terminator;
		let oldCondition = (Instruction)branch.GetOperand(0);
		let builder = scope FoldingBuilder(branch);
		let condition = builder.CreateICmp(.IEQ, next, end, "lsr_fold_term_cond.replaced_term_cond");
		// Swap successors to exit loop body if IV equals to new TermValue
		if (branch.GetSuccessor(0) == loop.Header)
			branch.SwapSuccessors();
		branch.SetOperand(0, condition);
		expander.Clear();
		oldCondition.EraseFromParent();
		BasicBlockUtils.DeleteDeadPHIs(loop.Header, mSE.mLibrary, aboutToDelete);
		return true;
	}
}
