// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of InnerLoopVectorizer and of LoopVectorizationPlanner::executePlan in llvm/lib/Transforms/Vectorize/LoopVectorize.cpp, and of
// LoopVectorizationPlanner::updateLoopMetadataAndProfileInfo in llvm/lib/Transforms/Vectorize/VPlan.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Vectorize;

/// Makes the blocks around a vector loop.
class InnerLoopVectorizer
{
	public LoopVectorizationPlanner mPlanner;
	public VPlan mPlan;
	public GeneratedRTChecks mChecks;
	public Loop mLoop;
	/// Of the original loop
	public Value mTripCount;

	public this(LoopVectorizationPlanner planner, VPlan plan, GeneratedRTChecks checks)
	{
		mPlanner = planner;
		mPlan = plan;
		mChecks = checks;
		mLoop = planner.mLoop;
	}

	/// A new preheader for the original loop
	protected BasicBlock CreateScalarPreheader(StringView prefix)
	{
		let preheader = mLoop.Preheader;
		return BasicBlockUtils.SplitBlock(preheader, preheader.Terminator, mPlanner.mTree, mPlanner.mLoopInfo, scope $"{prefix}scalar.ph");
	}

	/// Returns the block behind which the plan is put. Its only successor is the new scalar preheader.
	public virtual BasicBlock CreateSkeleton() => CreateScalarPreheader("").SinglePredecessor;

	/// Lets a block of the plan stand for one that exists.
	public static VPIRBasicBlock ReplaceByIRBlock(VPlan plan, VPBasicBlock block, BasicBlock irBlock)
	{
		let result = plan.CreateIRBasicBlock(irBlock);
		let start = result.mFirst;
		let end = block.FirstNonPhi;
		for (var recipe = block.mFirst; recipe != end;)
		{
			let next = recipe.mNext;
			recipe.MoveBefore(result, start);
			recipe = next;
		}
		for (var recipe = end; recipe != null;)
		{
			let next = recipe.mNext;
			recipe.MoveBefore(result, null);
			recipe = next;
		}
		VPBlock.Reassociate(block, result);
		return result;
	}
}

/// Common subexpressions among the instructions that building vectors leaves behind
struct CSEKey : IHashable
{
	public Instruction mInst;

	public static bool CanHandle(Instruction inst) => (inst.mOpcode == .InsertElement) || (inst.mOpcode == .ExtractElement) || (inst.mOpcode == .ShuffleVector) ||
		(inst.mOpcode == .GetElementPtr);

	public int GetHashCode()
	{
		int result = (int)mInst.mOpcode;
		for (int i < mInst.NumOperands)
			result = result * 31 + ((int)Internal.UnsafeCastToPtr(mInst.GetOperand(i)) >> 4);
		return result;
	}

	public static bool operator==(Self a, Self b) => (a.mInst == b.mInst) || a.mInst.IsIdenticalTo(b.mInst);

	/// (legacyCSE)
	public static void Run(BasicBlock block)
	{
		let seen = scope Dictionary<CSEKey, Instruction>();
		for (let inst in block.Instructions)
		{
			if (!CanHandle(inst))
				continue;
			CSEKey key = .();
			key.mInst = inst;
			if (seen.TryGetValue(key, let known))
			{
				inst.ReplaceAllUsesWith(known);
				inst.EraseFromParent();
			}
			else
				seen[key] = inst;
		}
	}
}

extension LoopVectorizationPlanner
{
	void AttachRuntimeChecks(VPlan plan, GeneratedRTChecks checks, bool hasBranchWeights)
	{
		let (scevCondition, scevBlock) = checks.SCEVChecks;
		if ((scevBlock != null) && !scevBlock.HasPredecessors)
			VPlanTransforms.AttachCheckBlock(plan, scevCondition, scevBlock, hasBranchWeights);
		let (memCondition, memBlock) = checks.MemChecks;
		if ((memBlock != null) && !memBlock.HasPredecessors)
			VPlanTransforms.AttachCheckBlock(plan, memCondition, memBlock, hasBranchWeights);
	}

	/// The loop is usually long enough.
	public static readonly uint64[2] cMinItersBypassWeights = .(1, 127);
	public bool HasBranchWeights => ProfData.HasBranchWeights(mLoop.Latch.Terminator);

	public void AddMinimumIterationCheck(VPlan plan, ElementCount count, int parts, ElementCount minProfitableTripCount)
	{
		// The sum of the trip count and a step that is a power of two cannot wrap to anything but 0, so that no check is needed if the tail is folded.
		VPlanTransforms.AddMinimumIterationCheck(plan, count, parts, minProfitableTripCount, mModel.RequiresScalarEpilogue(count.IsVector), mModel.FoldsTail, false, mLoop,
			HasBranchWeights ? scope uint64[](cMinItersBypassWeights[0], cMinItersBypassWeights[1]) : null, mLoop.Preheader.Terminator.DebugLoc, mEvolution);
	}

	/// Lowers the plan for a number of lanes and of parts, and generates the code. Returns the values of expressions from in front of the loop.
	public void ExecutePlan(ElementCount count, int parts, VPlan plan, InnerLoopVectorizer vectorizer, bool isEpilogue, Dictionary<SCEV, Value> expanded)
	{
		VPlanTransforms.UnrollByUF(plan, parts);
		VPlanTransforms.MaterializePacksAndUnpacks(plan);
		VPlanTransforms.MaterializeBroadcasts(plan);
		VPlanTransforms.ReplicateByVF(plan, count);
		let hasBranchWeights = HasBranchWeights;
		if (hasBranchWeights)
			VPlanTransforms.AddBranchWeightToMiddleTerminator(plan, count, null);
		AttachRuntimeChecks(plan, vectorizer.mChecks, hasBranchWeights);

		// Easier to find while there are regions
		let preheader = plan.VectorPreheader;
		VPlanTransforms.OptimizeForVFAndUF(plan, count, parts, mEvolution);
		VPlanTransforms.SimplifyRecipes(plan);
		VPlanTransforms.RemoveBranchOnConst(plan);
		// The vector loop would be dead.
		if (plan.mEntry.SingleSuccessor == plan.ScalarPreheader)
			return;
		VPlanTransforms.NarrowInterleaveGroups(plan, count, (.)mTarget.VectorRegisterBitWidth);
		VPlanTransforms.RemoveDeadRecipes(plan);
		VPlanTransforms.ConvertToConcreteRecipes(plan);
		// Optimizing may have removed the region.
		VPlanTransforms.DissolveLoopRegions(plan);
		// The latch has direct access to its successors now.
		VPlanTransforms.ExpandBranchOnTwoConds(plan);
		VPlanTransforms.MaterializeBackedgeTakenCount(plan, preheader);
		VPlanTransforms.MaterializeVectorTripCount(plan, preheader, mModel.FoldsTail, mModel.RequiresScalarEpilogue(count.IsVector));
		VPlanTransforms.MaterializeVFAndVFxUF(plan, preheader, count);
		VPlanTransforms.CSE(plan);
		VPlanTransforms.SimplifyRecipes(plan);

		// Code for expressions has to be made before the control flow changes.
		VPlanTransforms.ExpandSCEVs(plan, mEvolution.mSE, expanded);
		if (vectorizer.mTripCount == null)
			vectorizer.mTripCount = plan.mTripCount.LiveInIRValue;

		let builder = scope FoldingBuilder(plan.Context);
		let state = scope VPTransformState(mTarget, count, mLoopInfo, mModel.mAssumptions, builder, plan, (Loop)mLoop.Parent);
		state.mPrevBlock = vectorizer.CreateSkeleton();
		InnerLoopVectorizer.ReplaceByIRBlock(plan, plan.ScalarPreheader, state.mPrevBlock.Terminator.GetSuccessor(0));
		VPlanTransforms.RemoveDeadRecipes(plan);

		// The phis in exit blocks get more predecessors.
		let se = mEvolution.mSE;
		for (let exit in plan.mExitBlocks)
		{
			if (!exit.HasPredecessors)
				continue;
			for (let phi in exit.Phis)
				se.ForgetLcssaPhiWithNewPredecessor(mLoop, (PHINode)((VPIRInstruction)phi).mInst);
		}
		se.ForgetLoop(mLoop);
		se.ForgetBlockAndLoopDispositions();

		// The original loop goes if it cannot be reached any more.
		let id = mLoop.LoopID;
		let weight = mLoop.EstimatedInvocationWeight;
		let tripCount = (weight == null) ? null : mLoop.EstimatedTripCount;
		let func = mLoop.Header.mFunc;
		plan.Execute(state);
		mTree.Recalculate(func);

		let header = VPUtils.GetFirstLoopHeader(plan, state.mTree);
		let vectorLoop = (header == null) ? null : mLoopInfo.GetLoop(state.mBlocks[header]);
		// A scalar loop that is rarely used is not worth unrolling.
		UpdateMetadata(vectorLoop, plan, isEpilogue, id, tripCount, weight ?? 0, (.)count.mCount * (.)parts, !vectorizer.mChecks.HasChecks && !count.IsScalar);
		FixPhis(plan, state);
		if (header != null)
			CSEKey.Run(state.mBlocks[header]);
	}

	/// Widened phis that are no inductions or reductions get their operands at the end.
	void FixPhis(VPlan plan, VPTransformState state)
	{
		for (let block in plan.mEntry.DepthFirst<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.Phis)
			{
				if (recipe.mKind != .WidenPHI)
					continue;
				let phi = (PHINode)state.Get(recipe);
				state.mBuilder.SetInsertPoint(phi);
				for (int i < recipe.NumIncoming)
					phi.AddIncoming(state.Get(recipe.GetIncomingValue(i)), state.mBlocks[recipe.GetIncomingBlock(i)]);
			}
		}
	}

	static void AddRuntimeUnrollDisable(Loop loop)
	{
		const String cDisable = "llvm.loop.unroll.runtime.disable";
		let options = scope List<Metadata>();
		bool isDisabled = false;
		loop.GetOptions(options, scope [&] (option) =>
			{
				let name = Loop.GetOptionName(option);
				// Source locations go, too.
				if (name.IsEmpty || name.StartsWith(cDisable))
					return false;
				// Only the last option counts.
				isDisabled = name.StartsWith("llvm.loop.unroll.disable");
				return true;
			});
		if (isDisabled)
			return;
		let context = loop.Header.Context;
		options.Add(context.GetTuple(context.GetMDString(cDisable)));
		loop.SetLoopID(Loop.CreateLoopID(context, options));
	}

	/// Distributes the options and the trip count of the original loop over both loops.
	void UpdateMetadata(Loop vectorLoop, VPlan plan, bool isEpilogue, MDNode id, uint32? tripCount, uint32 invocationWeight, uint32 step, bool disablesRuntimeUnroll)
	{
		let hasScalarLoop = plan.ScalarPreheader.HasPredecessors;
		if (hasScalarLoop && !isEpilogue && !mLoop.SetFollowup(id, "llvm.loop.vectorize.followup_all", "llvm.loop.vectorize.followup_epilogue"))
		{
			if (disablesRuntimeUnroll)
				AddRuntimeUnrollDisable(mLoop);
			mLoop.SetAlreadyVectorized();
		}
		if (vectorLoop == null)
			return;
		if (!vectorLoop.SetFollowup(id, "llvm.loop.vectorize.followup_all", "llvm.loop.vectorize.followup_vectorized"))
		{
			if (id != null)
				vectorLoop.SetLoopID(id);
			if (!isEpilogue)
				vectorLoop.SetAlreadyVectorized();
		}
		// No supported target wants vector loops to be unrolled.
		AddRuntimeUnrollDisable(vectorLoop);
		if (tripCount == null)
			return;
		vectorLoop.SetEstimatedTripCount(tripCount.Value / step, invocationWeight);
		if (hasScalarLoop)
			mLoop.SetEstimatedTripCount(tripCount.Value % step, invocationWeight);
	}
}
