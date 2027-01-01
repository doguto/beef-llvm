// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the vectorization of epilogues in llvm/lib/Transforms/Vectorize/LoopVectorize.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Vectorize;

/// What the two vector loops have to know about each other
class EpilogueLoopInfo
{
	public ElementCount mMainVF;
	public int mMainUF;
	public ElementCount mEpilogueVF;
	public int mEpilogueUF = 1;
	public BasicBlock mMainIterationCheck;
	public BasicBlock mEpilogueIterationCheck;
	public Value mTripCount;
	/// Of the main loop
	public Value mVectorTripCount;
}

/// The first pass over the loop. Checks first whether there are enough iterations for the vectorized epilogue, then whether there are enough for the main loop.
class MainLoopVectorizer : InnerLoopVectorizer
{
	EpilogueLoopInfo mInfo;
	VPBasicBlock mPreheader;

	public this(LoopVectorizationPlanner planner, VPlan plan, GeneratedRTChecks checks, EpilogueLoopInfo info) : base(planner, plan, checks)
	{
		mInfo = info;
		mPreheader = plan.VectorPreheader;
	}

	/// True if there are too few iterations
	Value CreateIterationCheck(BasicBlock block, ElementCount count, int parts)
	{
		let predicate = mPlanner.mModel.RequiresScalarEpilogue(count.IsVector) ? CmpPredicate.IULE : CmpPredicate.IULT;
		let builder = scope InstSimplifyBuilder(block.Context, block.DataLayout);
		builder.SetInsertPoint(block.Terminator);
		let context = block.Context;
		if (mPlanner.mModel.FoldsTail)
			return context.GetInt(context.Int1Type, 0);
		let se = mPlanner.mEvolution.mSE;
		let step = builder.GetInt(mTripCount.mType, count.mCount * (.)parts);
		let tripCount = se.ApplyLoopGuards(se.GetSCEV(mTripCount), mLoop);
		if (se.IsKnownPredicate(predicate, tripCount, se.GetSCEV(step)))
			return context.GetInt(context.Int1Type, 1);
		if (se.IsKnownPredicate(predicate.Inverse, tripCount, se.GetSCEV(step)))
			return context.GetInt(context.Int1Type, 0);
		return builder.CreateICmp(predicate, mTripCount, step, "min.iters.check");
	}

	/// Adds a block with a check to the plan, in front of the preheader of the vector loop.
	void IntroduceCheckBlock(BasicBlock checkBlock)
	{
		let scalarPreheader = mPlan.ScalarPreheader;
		let pred = mPreheader.SinglePredecessor;
		let block = mPlan.CreateIRBasicBlock(checkBlock);
		VPBlock.InsertOnEdge(pred, mPreheader, block);
		VPBlock.Connect(block, scalarPreheader);
		block.SwapSuccessors();
		for (let phi in scalarPreheader.Phis)
			phi.AddOperand(phi.LastOperand);
	}

	BasicBlock EmitIterationCheck(BasicBlock checkBlock, BasicBlock bypass, bool isForEpilogue)
	{
		let check = isForEpilogue ? CreateIterationCheck(checkBlock, mInfo.mEpilogueVF, mInfo.mEpilogueUF) : CreateIterationCheck(checkBlock, mInfo.mMainVF, mInfo.mMainUF);
		if (!isForEpilogue)
			checkBlock.SetName("vector.main.loop.iter.check");
		let preheader = BasicBlockUtils.SplitBlock(checkBlock, checkBlock.Terminator, null, mPlanner.mLoopInfo, "vector.ph");
		// The check of the epilogue uses it again. It comes after this block.
		if (isForEpilogue)
			mInfo.mTripCount = mTripCount;
		else
			mPreheader = ReplaceByIRBlock(mPlan, mPreheader, preheader);
		let old = checkBlock.Terminator;
		let builder = scope FoldingBuilder(old);
		builder.mLocation = old.DebugLoc;
		let branch = builder.CreateCondBr(check, bypass, preheader);
		if (mPlanner.HasBranchWeights)
			branch.SetMetadata((.)MDKind.Prof, ProfData.CreateBranchWeights(checkBlock.Context, scope uint64[](LoopVectorizationPlanner.cMinItersBypassWeights[0],
				LoopVectorizationPlanner.cMinItersBypassWeights[1])));
		old.EraseFromParent();
		// The other one is in the entry of the plan.
		if (!isForEpilogue)
			IntroduceCheckBlock(checkBlock);
		return checkBlock;
	}

	public override BasicBlock CreateSkeleton()
	{
		let scalarPreheader = CreateScalarPreheader("");
		// The path that goes directly to the epilogue is the shorter one.
		mInfo.mEpilogueIterationCheck = EmitIterationCheck(scalarPreheader.SinglePredecessor, scalarPreheader, true);
		mInfo.mEpilogueIterationCheck.SetName("iter.check");
		mInfo.mMainIterationCheck = EmitIterationCheck(mInfo.mEpilogueIterationCheck.Terminator.GetSuccessor(1), scalarPreheader, false);
		return mInfo.mMainIterationCheck.Terminator.GetSuccessor(1);
	}
}

/// The second pass, over the scalar loop that the first one left
class EpilogueLoopVectorizer : InnerLoopVectorizer
{
	public this(LoopVectorizationPlanner planner, VPlan plan, GeneratedRTChecks checks, EpilogueLoopInfo info) : base(planner, plan, checks)
	{
		mTripCount = info.mTripCount;
	}

	public override BasicBlock CreateSkeleton()
	{
		let scalarPreheader = CreateScalarPreheader("vec.epilog.");
		let original = scalarPreheader.SinglePredecessor;
		original.SetName("vec.epilog.iter.check");
		let oldEntry = mPlan.mEntry;
		let newEntry = mPlan.CreateIRBasicBlock(original);
		for (var recipe = oldEntry.mFirst; recipe != null;)
		{
			let next = recipe.mNext;
			if (recipe.mKind != .IRInstruction)
				recipe.MoveBefore(newEntry, null);
			recipe = next;
		}
		VPBlock.Reassociate(oldEntry, newEntry);
		mPlan.mEntry = newEntry;
		return original;
	}
}

static class EpilogueVectorization
{
	static VPRecipe FindRecipe(VPValue start, delegate bool(VPRecipe recipe) condition)
	{
		let worklist = scope List<VPValue>() { start };
		for (int i = 0; i < worklist.Count; i++)
		{
			let recipe = worklist[i].DefiningRecipe;
			if ((recipe != null) && condition(recipe))
				return recipe;
			for (let user in worklist[i].mUsers)
			{
				for (int j < user.NumDefinedValues)
				{
					let value = user.GetDefinedValue(j);
					if (!worklist.Contains(value))
						worklist.Add(value);
				}
			}
		}
		return null;
	}

	static bool IsReductionResult(VPRecipe recipe) => (recipe.mKind == .Instruction) && ((recipe.mOpcode == .ComputeAnyOfResult) ||
		(recipe.mOpcode == .ComputeReductionResult) || (recipe.mOpcode == .ComputeFindIVResult));

	static Value GetStartValue(VPRecipe result)
	{
		var start = result.GetOperand(1);
		if (start.IsInst(.Freeze))
			start = start.DefiningRecipe.GetOperand(0);
		return start.LiveInIRValue;
	}

	/// The start value may not be poison if it is used more than once.
	static void FreezeStartOfFindIV(VPlan plan, bool updatesResumePhis)
	{
		let builder = scope VPBuilder(plan.mEntry);
		for (let recipe in plan.MiddleBlock.Recipes)
		{
			if (!recipe.IsInst(.ComputeFindIVResult))
				continue;
			let start = recipe.GetOperand(1);
			if (ValueTracking.IsGuaranteedNotToBeUndefOrPoison(start.LiveInIRValue))
				continue;
			let freeze = builder.CreateOp(.Freeze, start, null, "fr");
			recipe.SetOperand(1, freeze);
			if (updatesResumePhis)
				start.ReplaceUsesWithIf(freeze, scope (user, index) => (user != freeze) && user.IsInst(.PHI));
		}
	}

	/// Only phis that are vectorized in the epilogue need values from the main loop.
	public static void PrepareMainPlan(VPlan main, VPlan epilogue)
	{
		let widened = scope HashSet<Value>();
		for (let recipe in epilogue.VectorLoopRegion.EntryBasicBlock.Phis)
		{
			if (recipe.mKind != .CanonicalIVPHI)
				widened.Add(recipe.mUnderlying);
		}
		for (let recipe in main.mScalarHeader.Phis)
		{
			if (widened.Contains(((VPIRInstruction)recipe).mInst))
				continue;
			// The values for the scalar loop will come from the plan of the epilogue.
			let resume = recipe.GetOperand(0).DefiningRecipe;
			recipe.EraseFromParent();
			resume.EraseFromParent();
		}
		VPlanTransforms.RemoveDeadRecipes(main);
		FreezeStartOfFindIV(main, true);
		FreezeStartOfFindIV(epilogue, false);

		// The first phi tells where the epilogue starts.
		let preheader = main.ScalarPreheader;
		VPRecipe resumePhi = null;
		for (let recipe in preheader.Phis)
		{
			if (recipe.IsInst(.PHI) && (recipe.NumOperands == 2) && (recipe.GetOperand(0) == main.mVectorTripCount) && recipe.GetOperand(1).IsIntConstant(0))
			{
				resumePhi = recipe;
				break;
			}
		}
		if (resumePhi == null)
			resumePhi = scope VPBuilder(preheader, preheader.mFirst).CreateScalarPhi(.(scope VPValue[](main.mVectorTripCount,
				main.VectorLoopRegion.CanonicalIV.StartValue)), null, "vec.epilog.resume.val");
		else if (preheader.mFirst != resumePhi)
			resumePhi.MoveBefore(preheader, preheader.mFirst);
		// Keeps the phi alive
		scope VPBuilder(preheader).CreateOp(.ResumeForEpilogue, resumePhi);
	}

	static bool IsZero(Value value) => (value is ConstantInt) && ((ConstantInt)value).mValue.IsZero;

	/// Lets the epilogue start with what the main loop, which exists by now, computed. Instructions that have to go to the new preheader are returned.
	public static void PrepareEpiloguePlan(VPlan plan, Loop loop, Dictionary<SCEV, Value> expanded, EpilogueLoopInfo info, LoopVectorizationCostModel model,
		List<Instruction> toMove)
	{
		let region = plan.VectorLoopRegion;
		let header = region.EntryBasicBlock;
		header.mName.Set("vec.epilog.vector.body");
		let iv = region.CanonicalIV;
		let preheader = loop.Preheader;
		// The first phi in the preheader has the number of iterations that were done.
		let resumeValue = (PHINode)preheader.mFirst;
		for (int i < resumeValue.NumIncoming)
		{
			if (!IsZero(resumeValue.GetIncomingValue(i)))
				info.mVectorTripCount = resumeValue.GetIncomingValue(i);
		}
		// The main loop is dead then.
		if (info.mVectorTripCount == null)
			info.mVectorTripCount = resumeValue.GetIncomingValue(0);
		let builder = scope VPBuilder(header, header.FirstNonPhi);
		let add = builder.CreateOp(.Add, iv, plan.GetOrAddLiveIn(resumeValue));
		iv.ReplaceAllUsesWith(add);
		add.SetOperand(0, iv);

		let frozen = scope Dictionary<Value, Value>();
		for (let recipe in header.Phis)
		{
			if (recipe == iv)
				continue;
			let phi = (PHINode)recipe.mUnderlying;
			var resume = phi.GetValueFor(preheader);
			if (let reduction = recipe as VPReductionPHIRecipe)
			{
				let result = FindRecipe(reduction.BackedgeValue, scope (user) => IsReductionResult(user));
				if (reduction.mRecurKind.IsAnyOf)
				{
					// The phi is about whether the value was changed.
					let irBuilder = scope FoldingBuilder(((Instruction)resume).mParent.FirstNonPhi);
					irBuilder.mLocation = null;
					resume = irBuilder.CreateICmpNE(resume, result.GetOperand(1).LiveInIRValue);
					if (let inst = resume as Instruction)
						toMove.Add(inst);
				}
				else if (reduction.mRecurKind.IsFindIV)
				{
					let start = ((PHINode)resume).GetValueFor(info.mMainIterationCheck);
					frozen[GetStartValue(result)] = start;
					// If nothing was found, go on with the sentinel, since the start value need not be out of the range of the induction variable.
					let irBuilder = scope FoldingBuilder(((Instruction)resume).mParent.FirstNonPhi);
					irBuilder.mLocation = null;
					let isStart = irBuilder.CreateICmpEQ(resume, start);
					if (let inst = isStart as Instruction)
						toMove.Add(inst);
					resume = irBuilder.CreateSelect(isStart, result.GetOperand(2).LiveInIRValue, resume);
					if (let inst = resume as Instruction)
						toMove.Add(inst);
				}
				else if (reduction.StartValue.IsInst(.ReductionStartVector))
				{
					reduction.StartValue.DefiningRecipe.SetOperand(0, plan.GetOrAddLiveIn(resume));
					continue;
				}
			}
			((VPHeaderPHIRecipe)recipe).StartValue = plan.GetOrAddLiveIn(resume);
		}

		// Values that the main loop has must be used again.
		for (let recipe in plan.mEntry.Recipes)
		{
			if (recipe.IsInst(.Freeze))
			{
				recipe.ReplaceAllUsesWith(plan.GetOrAddLiveIn(frozen[recipe.GetOperand(0).LiveInIRValue]));
				continue;
			}
			let expand = recipe as VPExpandSCEVRecipe;
			if (expand == null)
				continue;
			let value = plan.GetOrAddLiveIn(expanded[expand.mExpr]);
			expand.ReplaceAllUsesWith(value);
			if (plan.mTripCount == expand)
				plan.mTripCount = value;
			expand.EraseFromParent();
		}
		VPlanTransforms.AddMinimumVectorEpilogueIterationCheck(plan, info.mTripCount, info.mVectorTripCount, model.RequiresScalarEpilogue(info.mEpilogueVF.IsVector),
			info.mEpilogueVF, info.mEpilogueUF, (int)info.mMainVF.mCount * info.mMainUF, (int)info.mEpilogueVF.mCount * info.mEpilogueUF, model.mEvolution.mSE);
	}

	/// start + index * step
	public static Value EmitTransformedIndex(FoldingBuilder builder, Value givenIndex, Value start, Value step, InductionKind kind, Instruction binOp)
	{
		let type = step.mType;
		let index = type.IsInteger ? builder.CreateSExtOrTrunc(givenIndex, type) : builder.CreateCast(.SIToFP, givenIndex, type);
		if ((index != givenIndex) && (index is Instruction))
			((Instruction)index).SetName(scope $"{index.Name}.cast");
		bool IsOne(Value value) => (value is ConstantInt) && ((ConstantInt)value).mValue.IsOne;
		Value Multiply() => IsOne(index) ? step : IsOne(step) ? index : builder.CreateMul(index, step);
		switch (kind)
		{
		case .Integer:
			if ((step is ConstantInt) && ((ConstantInt)step).mValue.IsAllOnes)
				return builder.CreateSub(start, index);
			let offset = Multiply();
			return IsZero(start) ? offset : IsZero(offset) ? start : builder.CreateAdd(start, offset);
		case .Pointer:
			return builder.CreatePtrAdd(start, Multiply());
		default:
			return builder.CreateBinOp(binOp.mOpcode, start, builder.CreateFMul(step, index), "induction");
		}
	}

	/// If the epilogue is skipped after the main loop, the scalar loop goes on with the value of the main loop.
	static void FixReductionResume(VPRecipe resumePhi, PHINode phi, BasicBlock bypass)
	{
		// Nothing is to be done if the middle block does not lead to the scalar loop.
		var incoming = resumePhi.GetOperand(0);
		if (incoming.IsInst(.ZExt) || incoming.IsInst(.SExt) || ((incoming is VPWidenCastRecipe) && ((incoming.DefiningRecipe.mOpcode == .ZExt) ||
			(incoming.DefiningRecipe.mOpcode == .SExt))))
			incoming = incoming.DefiningRecipe.GetOperand(0);
		let result = incoming.DefiningRecipe;
		if ((result == null) || !IsReductionResult(result))
			return;
		var backedge = result.LastOperand;
		var header = FindRecipe(backedge, scope (recipe) => recipe.mKind == .ReductionPHI) as VPReductionPHIRecipe;
		if (header == null)
		{
			if (backedge.DefiningRecipe?.mOpcode == .Select)
				backedge = backedge.DefiningRecipe.GetOperand(1);
			header = (.)FindRecipe(backedge, scope (recipe) => recipe.mKind == .ReductionPHI);
		}
		var resume = (header.StartValue.DefiningRecipe?.mKind == .Instruction) ? header.StartValue.DefiningRecipe.GetOperand(0).mUnderlying : header.StartValue.mUnderlying;
		// Undo what PrepareEpiloguePlan did.
		if (header.mRecurKind.IsAnyOf)
			resume = ((Instruction)resume).GetOperand(0);
		else if (header.mRecurKind.IsFindIV)
			resume = ((Instruction)resume).GetOperand(2);
		SetValueFor(phi, bypass, ((PHINode)resume).GetValueFor(bypass));
	}

	static void FixScalarResumeValues(BasicBlock bypass, Loop loop, VPlan plan, LoopVectorizationLegality legal, Dictionary<SCEV, Value> expanded, Value mainTripCount)
	{
		let preheader = loop.Preheader;
		for (let pred in preheader.GetPredecessors(.. scope .()))
		{
			for (let phi in preheader.Phis)
			{
				if (phi.GetBlockIndex(pred) == -1)
					phi.AddIncoming(phi.GetValueFor(bypass), pred);
			}
		}
		let scalarPreheader = (VPIRBasicBlock)plan.ScalarPreheader;
		if (scalarPreheader.HasPredecessors)
		{
			var phi = scalarPreheader.mBlock.mFirst;
			for (let recipe in scalarPreheader.Phis)
			{
				if (phi.mOpcode != .PHI)
					break;
				FixReductionResume(recipe, (.)phi, bypass);
				phi = phi.mNext;
			}
		}
		let builder = scope FoldingBuilder(bypass.FirstInsertionPoint);
		for (let phi in legal.mInductionPhis)
		{
			let descriptor = legal.mInductions[phi];
			let resume = (PHINode)phi.GetValueFor(preheader);
			Value value = mainTripCount;
			if (phi != legal.mPrimaryInduction)
			{
				Value step = null;
				if (let constant = descriptor.mStep as SCEVConstant)
					step = constant.mValue;
				else if (let unknown = descriptor.mStep as SCEVUnknown)
					step = unknown.mValue;
				else
					step = expanded[descriptor.mStep];
				let binOp = descriptor.mInductionBinOp;
				if ((binOp != null) && binOp.IsFPMathOperator)
					builder.mFastMath = binOp.mFlags & .FastMath;
				value = EmitTransformedIndex(builder, mainTripCount, descriptor.StartValue, step, descriptor.mKind, binOp);
				if (let inst = value as Instruction)
					inst.SetName("ind.end");
			}
			SetValueFor(resume, bypass, value);
		}
	}

	static void SetValueFor(PHINode phi, BasicBlock block, Value value)
	{
		for (int i < phi.NumIncoming)
		{
			if (phi.GetIncomingBlock(i) == block)
				phi.SetIncomingValue(i, value);
		}
	}

	static void RedirectBranch(BasicBlock block, BasicBlock from, BasicBlock to)
	{
		let terminator = block.Terminator;
		for (int i < terminator.NumSuccessors)
		{
			if (terminator.GetSuccessor(i) == from)
				terminator.SetSuccessor(i, to);
		}
	}

	/// The checks of the main loop led to what was the scalar loop at that time.
	public static void Connect(VPlan plan, Loop loop, EpilogueLoopInfo info, DominatorTree tree, LoopVectorizationLegality legal, Dictionary<SCEV, Value> expanded,
		GeneratedRTChecks checks, List<Instruction> toMove)
	{
		let check = ((VPIRBasicBlock)plan.mEntry).mBlock;
		let preheader = check.Terminator.GetSuccessor(1);
		RedirectBranch(info.mMainIterationCheck, check, preheader);
		let scalarPreheader = ((VPIRBasicBlock)plan.ScalarPreheader).mBlock;
		RedirectBranch(info.mEpilogueIterationCheck, check, scalarPreheader);
		let scevBlock = checks.SCEVChecks.block;
		let memBlock = checks.MemChecks.block;
		if (scevBlock != null)
			RedirectBranch(scevBlock, check, scalarPreheader);
		if (memBlock != null)
			RedirectBranch(memBlock, check, scalarPreheader);

		// The phis of inductions and reductions are needed behind the check.
		let phis = scope List<PHINode>();
		for (let phi in check.Phis)
			phis.Add(phi);
		let pred = check.SinglePredecessor;
		for (let phi in phis)
		{
			phi.MoveBefore(preheader.FirstNonPhi);
			for (int i < phi.NumIncoming)
			{
				if (phi.GetIncomingBlock(i) == pred)
					phi.SetIncomingBlock(i, check);
			}
			if (phi.GetBlockIndex(info.mEpilogueIterationCheck) == -1)
				continue;
			phi.RemoveIncoming(phi.GetBlockIndex(info.mEpilogueIterationCheck));
			if (scevBlock != null)
				phi.RemoveIncoming(phi.GetBlockIndex(scevBlock));
			if (memBlock != null)
				phi.RemoveIncoming(phi.GetBlockIndex(memBlock));
		}
		let before = preheader.FirstNonPhi;
		for (let inst in toMove)
			inst.MoveBefore(before);
		FixScalarResumeValues(check, loop, plan, legal, expanded, info.mVectorTripCount);
		tree.Recalculate(check.mFunc);
	}
}
