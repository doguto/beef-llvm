// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/LoopVectorizationPlanner.h, and of LoopVectorizationPlanner in llvm/lib/Transforms/Vectorize/LoopVectorize.cpp: how plans
// are built and the best one is chosen
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Vectorize;

/// A number of lanes with what an iteration costs
struct VectorizationFactor
{
	public ElementCount mWidth;
	public InstructionCost mCost;
	/// Of the scalar loop
	public InstructionCost mScalarCost;
	/// Fewer iterations are left to the scalar loop.
	public ElementCount mMinProfitableTripCount = .GetFixed(0);

	public this(ElementCount width, InstructionCost cost, InstructionCost scalarCost)
	{
		mWidth = width;
		mCost = cost;
		mScalarCost = scalarCost;
	}

	/// The scalar loop
	public static Self Disabled => .(.GetFixed(1), 0, 0);
}

class LoopVectorizationPlanner
{
	public Loop mLoop;
	public LoopInfo mLoopInfo;
	public DominatorTree mTree;
	public LoopVectorizationLegality mLegal;
	public LoopVectorizationCostModel mModel;
	public TargetTransformInfo mTarget;
	public PredicatedScalarEvolution mEvolution;
	public LoopVectorizeHints mHints;
	public LoopVectorizeOptions mOptions;
	List<VPlan> mPlans = new .() ~ DeleteContainerAndItems!(_);
	/// Better than the scalar loop
	List<VectorizationFactor> mProfitable = new .() ~ delete _;
	VPBuilder mBuilder = new .() ~ delete _;

	public this(LoopVectorizationCostModel model, LoopInfo loopInfo, DominatorTree tree)
	{
		mModel = model;
		mLoop = model.mLoop;
		mLoopInfo = loopInfo;
		mTree = tree;
		mLegal = model.mLegal;
		mTarget = model.mTarget;
		mEvolution = model.mEvolution;
		mHints = model.mHints;
		mOptions = model.mOptions;
	}

	public bool HasPlanWithVF(ElementCount count) => FindPlan(count) != null;
	public VPlan GetPlanFor(ElementCount count) => FindPlan(count);

	VPlan FindPlan(ElementCount count)
	{
		for (let plan in mPlans)
		{
			if (plan.HasVF(count))
				return plan;
		}
		return null;
	}

	/// The location of the instruction or else of one of its operands. (getDebugLocFromInstOrOperands)
	static MDNode GetLocation(Instruction inst)
	{
		if (inst == null)
			return null;
		if (inst.DebugLoc != null)
			return inst.DebugLoc;
		for (int i < inst.NumOperands)
		{
			let operand = inst.GetOperand(i) as Instruction;
			if ((operand != null) && (operand.DebugLoc != null))
				return operand.DebugLoc;
		}
		return null;
	}

	// Building plans

	/// Makes the plans for all numbers of lanes that are worth a look, or for the one that the user wants. 0 stands for no wish.
	public void Plan(ElementCount userCount, int userInterleave)
	{
		mModel.CollectValuesToIgnore();
		mModel.CollectElementTypes();
		let max = mModel.ComputeMaxFactor(userCount, userInterleave);
		if (max == 0)
			return;
		// Masked groups may not be possible. Decisions that were based on them have to go as well.
		if (mModel.BlockNeedsPredicationForAnyReason(mLoop.Header) && !mModel.UsesMaskedInterleavedAccesses && mModel.mInterleave.InvalidateGroups())
			mModel.InvalidateDecisions();
		if (mModel.FoldsTail)
			mLegal.PrepareToFoldTailByMasking();
		if (!userCount.IsZero && !userCount.mScalable && (userCount.mCount <= max))
		{
			mModel.CollectInLoopReductions();
			if (mModel.SelectUserFactor(userCount))
			{
				BuildPlans(userCount.mCount, userCount.mCount);
				return;
			}
		}
		else
			mModel.CollectInLoopReductions();
		for (uint64 count = 1; count <= max; count *= 2)
			mModel.CollectDecisions(.GetFixed(count));
		BuildPlans(1, max);
	}

	void BuildPlans(uint64 min, uint64 max)
	{
		let access = mLegal.mAccess;
		let versioning = scope LoopVersioning(access, access.mChecks, mLoopInfo, mTree, mEvolution.mSE);
		// Only checks that guarantee that there is no overlap across all iterations help.
		if (!access.mChecks.IsEmpty && (access.DiffChecks == null))
			versioning.PrepareNoAlias();
		let initial = VPlanTransforms.BuildInitialPlan(mLoop, mLoopInfo, mLegal.mWidestInductionType, GetLocation(mLegal.mPrimaryInduction), mEvolution, versioning);
		defer delete initial;
		VPlanTransforms.CreateHeaderPhiRecipes(initial, mLegal, mModel.mInLoopReductions, mHints.AllowsReordering);
		for (uint64 count = min; count < max * 2;)
		{
			VFRange range = .(.GetFixed(count), .GetFixed(max * 2));
			let plan = initial.Duplicate();
			if (TryToBuildPlan(plan, ref range))
			{
				VPlanTransforms.HoistPredicatedLoads(plan, mEvolution, mLoop);
				VPlanTransforms.SinkPredicatedStores(plan, mEvolution, mLoop);
				VPlanTransforms.TruncateToMinimalBitwidths(plan, mModel.mMinimalBitwidths);
				VPlanTransforms.Optimize(plan);
				mPlans.Add(plan);
			}
			else
				delete plan;
			count = range.mEnd.mCount;
		}
	}

	/// Whether adding the number of elements of an iteration to the trip count surely does not wrap.
	bool IsOverflowCheckKnownFalse(ElementCount count)
	{
		let tripCount = (uint64)mEvolution.GetSmallConstantMaxTripCount();
		if (tripCount == 0)
			return false;
		let bits = mLegal.mWidestInductionType.ScalarSizeInBits;
		let max = (bits >= 64) ? uint64.MaxValue : ((uint64)1 << (int)bits) - 1;
		// The number of parts is not known yet.
		return max - tripCount > count.mCount * (.)mTarget.GetMaxInterleaveFactor(count);
	}

	/// False if the loop cannot be vectorized with these factors. The range gets shorter if decisions differ.
	bool TryToBuildPlan(VPlan plan, ref VFRange range)
	{
		// Build the skeleton
		let needsEpilogueCheck = range.Decide(scope (count) => !mModel.RequiresScalarEpilogue(count.IsVector));
		VPlanTransforms.HandleEarlyExits(plan, mLegal.HasUncountableEarlyExit);
		VPlanTransforms.AddMiddleCheck(plan, needsEpilogueCheck, mModel.FoldsTail);
		VPlanTransforms.CreateLoopRegions(plan);

		// The range is not split here, as the number of parts is not known.
		bool mayOverflow = false;
		for (let count in range)
			mayOverflow |= !IsOverflowCheckKnownFalse(count);
		let style = mModel.GetTailFoldingStyle(mayOverflow);
		let region = plan.VectorLoopRegion;
		if (mayOverflow && (style != .None))
			region.ExitingBasicBlock.Terminator.GetOperand(0).DefiningRecipe.mFlags.DropPoisonGeneratingFlags();

		let groups = scope List<InterleaveGroup>();
		for (let group in mModel.mInterleave.mGroups)
		{
			if (range.Decide(scope (count) => count.IsVector && (mModel.GetWidening(group.mInsertPos, count) == .Interleave)))
				groups.Add(group);
		}

		let blockMasks = scope Dictionary<VPBasicBlock, VPValue>();
		VPlanTransforms.IntroduceMasksAndLinearize(plan, mModel.FoldsTail, blockMasks);

		// Turn the instructions of the loop into recipes
		let recipes = scope VPRecipeBuilder(plan, mLegal, mModel, mBuilder, blockMasks);
		let header = region.EntryBasicBlock;
		let middle = plan.MiddleBlock;
		let middleStart = middle.FirstNonPhi;
		let blocksNeedingPredication = scope HashSet<BasicBlock>();
		for (let block in mLoop.mBlocks)
		{
			if (mModel.BlockNeedsPredicationForAnyReason(block))
				blocksNeedingPredication.Add(block);
		}
		VPlanTransforms.CreateInLoopReductionRecipes(plan, blockMasks, blocksNeedingPredication, range.mStart);

		let replaced = scope Dictionary<VPValue, VPValue>();
		let old = scope List<VPRecipe>();
		for (let block in header.ReversePostOrder<VPBasicBlock>(scope .()))
		{
			for (let recipe in VPBasicBlock.RecipesFrom(block.FirstNonPhi))
			{
				switch (recipe.mKind)
				{
				case .WidenCanonicalIV, .Blend, .Reduction: continue;
				default:
				}
				let instruction = (VPInstruction)recipe;
				if (instruction.mUnderlying == null)
					continue;
				let inst = instruction.UnderlyingInstr;
				mBuilder.SetInsertPoint(instruction);
				// Of the stores to an invariant address, the last one is done after the loop.
				if ((inst.mOpcode == .Store) && mLegal.IsInvariantAddressOfReduction(((MemoryInst)inst).Pointer))
				{
					if (mLegal.IsInvariantStoreOfReduction(inst))
						middle.Insert(new VPReplicateRecipe(inst, instruction.Operands, true, null, instruction.mFlags, instruction.mMetadata, instruction.mLocation), middleStart);
					instruction.EraseFromParent();
					continue;
				}
				let newRecipe = recipes.TryToCreateWidenRecipe(instruction, ref range) ?? recipes.HandleReplication(instruction, ref range);
				recipes.SetRecipe(inst, newRecipe);
				// A truncated induction variable is a phi.
				if ((newRecipe.mKind == .WidenIntOrFpInduction) && (inst.mOpcode == .Trunc))
					header.Insert(newRecipe, header.FirstNonPhi);
				else
					mBuilder.Insert(newRecipe);
				if (newRecipe.NumDefinedValues == 1)
				{
					instruction.ReplaceAllUsesWith(newRecipe);
					replaced[instruction] = newRecipe;
					old.Add(instruction);
				}
				else
					instruction.EraseFromParent();
			}
		}
		recipes.UpdateBlockMasks(replaced);
		for (let recipe in old)
			recipe.EraseFromParent();

		VPlanTransforms.AddExitUsersForFirstOrderRecurrences(plan, ref range);
		let endValues = scope Dictionary<VPValue, VPValue>();
		VPlanTransforms.UpdateScalarResumePhis(plan, endValues);

		AddReductionResults(plan, recipes, range.mStart);
		if (!VPlanTransforms.HandleMultiUseReductions(plan) || !VPlanTransforms.HandleMaxMinNumReductions(plan))
			return false;
		VPlanTransforms.ConvertToAbstractRecipes(plan, scope .(plan, mModel), ref range);
		for (let count in range)
			plan.AddVF(count);
		VPlanTransforms.CreateInterleaveGroups(plan, groups, recipes, mModel.IsScalarEpilogueAllowed);
		VPlanTransforms.ReplaceSymbolicStrides(plan, mEvolution, mLegal.mAccess.SymbolicStrides);
		VPlanTransforms.DropPoisonGeneratingRecipes(plan, scope (block) => mLegal.BlockNeedsPredication(block));
		if (!VPlanTransforms.AdjustFixedOrderRecurrences(plan, mBuilder))
			return false;
		if ((style != .None) && (style != .DataWithoutLaneMask))
			VPlanTransforms.AddActiveLaneMask(plan, style != .Data, style == .DataAndControlFlowWithoutRuntimeCheck);
		VPlanTransforms.OptimizeInductionExitUsers(plan, endValues, mEvolution);
		return true;
	}

	/// Computes the results of reductions after the loop and gives the phis the start values that they need.
	void AddReductionResults(VPlan plan, VPRecipeBuilder recipes, ElementCount minVF)
	{
		let types = scope VPTypeAnalysis(plan);
		let region = plan.VectorLoopRegion;
		let middle = plan.MiddleBlock;
		let toDelete = scope List<VPRecipe>();
		let latch = region.ExitingBasicBlock;
		let builder = scope VPBuilder(latch.mLast.mPrev);
		let middleStart = middle.FirstNonPhi;
		// As if at the end of the loop, so that a debugger does not go back into it.
		let exitLocation = mLoop.Latch.Terminator.DebugLoc;
		for (let recipe in region.EntryBasicBlock.Phis)
		{
			let phi = recipe as VPReductionPHIRecipe;
			if (phi == null)
				continue;
			let reduction = mLegal.mReductions[(PHINode)phi.mUnderlying];
			let type = types.Infer(phi);
			let flags = type.IsFloatingPoint ? VPIRFlags(reduction.mFMF) : VPIRFlags();
			let exiting = phi.BackedgeValue;
			VPValue newExiting = exiting;
			// With a folded tail, lanes that are off keep the value of the phi.
			if (!phi.IsInLoop && mModel.FoldsTail)
			{
				let select = builder.Insert(new VPInstruction(.Select, scope VPValue[](recipes.GetBlockInMask(phi.mParent), exiting, phi), flags));
				newExiting = select;
				exiting.ReplaceUsesWithIf(select, scope (user, index) =>
					{
						let result = user as VPInstruction;
						return (result != null) && ((result.mOpcode == .ComputeAnyOfResult) || (result.mOpcode == .ComputeReductionResult) ||
							(result.mOpcode == .ComputeFindIVResult));
					});
				if (mModel.UsesPredicatedReductionSelect)
					phi.SetOperand(1, newExiting);
			}

			// The resume phis of the scalar loop need this even for reductions in the loop.
			let middleBuilder = scope VPBuilder(middle, middleStart);
			let kind = phi.mRecurKind;
			VPInstruction result;
			if (kind.IsFindIV)
				result = middleBuilder.CreateNaryOp(.ComputeFindIVResult, .(scope VPValue[](phi, phi.StartValue, plan.GetOrAddLiveIn(reduction.SentinelValue), newExiting)),
					exitLocation);
			else if (kind.IsAnyOf)
				result = middleBuilder.CreateNaryOp(.ComputeAnyOfResult, .(scope VPValue[](phi, phi.StartValue, newExiting)), exitLocation);
			else
				result = middleBuilder.CreateNaryOp(.ComputeReductionResult, .(scope VPValue[](phi, newExiting)),
					kind.IsFloatingPoint ? VPIRFlags(reduction.mFMF) : VPIRFlags(), exitLocation);

			// What can be done in a smaller type is made smaller here, which lets instcombine do the rest.
			if (minVF.IsVector && (type != reduction.mType) && !kind.IsAnyOf)
			{
				let extend = reduction.mIsSigned ? VPOpcode.SExt : VPOpcode.ZExt;
				let castBuilder = scope VPBuilder();
				castBuilder.SetInsertPointAfter(newExiting.DefiningRecipe);
				let trunc = castBuilder.CreateWidenCast(.Trunc, newExiting, reduction.mType);
				let extended = castBuilder.CreateWidenCast(extend, trunc, type);
				if (phi.GetOperand(1) == newExiting)
					phi.SetOperand(1, extended);
				result.SetOperand(1, trunc);
				result = middleBuilder.CreateScalarCast(extend, result, type, null);
			}

			// Users after the loop take the result. Extracts from a vector are not needed any more.
			for (let user in scope List<VPRecipe>(exiting.mUsers))
			{
				if ((user == result) || (user.mParent == null) || (user.mParent.mParent != null))
					continue;
				user.ReplaceUsesOfWith(exiting, result);
				var extract = user;
				if (extract.IsInst(.ExtractLastPart))
				{
					extract = extract.SingleUser;
					if (extract == null)
						continue;
				}
				if (extract.IsInst(.ExtractLane) || extract.IsInst(.ExtractLastLane))
					extract.ReplaceAllUsesWith(result);
			}

			if (kind.IsAnyOf)
			{
				// Only whether the condition was true in an iteration is tracked. The value is selected after the loop.
				VPRecipe select = null;
				for (let user in phi.mUsers)
				{
					if (user.IsOp(.Select, 3))
					{
						select = user;
						break;
					}
				}
				var condition = select.GetOperand(0);
				if (condition.DefiningRecipe != null)
					condition.DefiningRecipe.ReplaceUsesOfWith(phi, phi.StartValue);
				let selectBuilder = scope VPBuilder(select);
				if (select.GetOperand(1) == phi)
					condition = selectBuilder.CreateNot(condition);
				select.ReplaceAllUsesWith(selectBuilder.CreateOr(phi, condition));
				// It has invalid types now.
				toDelete.Add(select);
				phi.SetOperand(0, plan.False);
				continue;
			}
			// The phi that resumes the scalar loop has the real start value.
			if (kind.IsFindIV)
				phi.SetOperand(0, plan.GetOrAddLiveIn(reduction.SentinelValue));
			else if (!kind.IsMinMax)
			{
				let identity = plan.GetOrAddLiveIn(ReductionUtils.GetRecurrenceIdentity(kind, type, reduction.mFMF));
				let start = scope VPBuilder(plan.VectorPreheader).CreateNaryOp(.ReductionStartVector,
					.(scope VPValue[](phi.StartValue, identity, plan.GetConstantInt(32, 1))), type.IsFloatingPoint ? VPIRFlags(reduction.mFMF) : VPIRFlags(FastMathFlags()));
				phi.SetOperand(0, start);
			}
		}
		for (let recipe in toDelete)
			recipe.EraseFromParent();
		VPlanTransforms.ClearReductionWrapFlags(plan);
	}

	// Choosing

	/// For a whole number of iterations if that is known
	bool IsMoreProfitable(VectorizationFactor a, VectorizationFactor b, int maxTripCount, bool hasTail)
	{
		let widthA = (int)a.mWidth.mCount, widthB = (int)b.mWidth.mCount;
		if (mModel.mKind == .CodeSize)
			return (a.mCost < b.mCost) || ((a.mCost == b.mCost) && (widthA > widthB));
		if (maxTripCount == 0)
			return a.mCost * widthB < b.mCost * widthA;
		InstructionCost CostOf(int width, InstructionCost vectorCost, InstructionCost scalarCost)
		{
			if (hasTail)
				return vectorCost * (maxTripCount / width) + scalarCost * (maxTripCount % width);
			return vectorCost * ((maxTripCount + width - 1) / width);
		}
		return CostOf(widthA, a.mCost, a.mScalarCost) < CostOf(widthB, b.mCost, b.mScalarCost);
	}

	/// Whether at least two elements share a register somewhere
	bool WillGenerateVectors(VPlan plan, ElementCount count)
	{
		let types = scope VPTypeAnalysis(plan);
		let ephemeral = scope HashSet<VPRecipe>();
		VPlanAnalysis.CollectEphemeralRecipes(plan, ephemeral);
		let visited = scope HashSet<IRType>();
		for (let block in plan.VectorLoopRegion.mEntry.DepthFirst<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.Recipes)
			{
				if (ephemeral.Contains(recipe))
					continue;
				switch (recipe.mKind)
				{
				case .DerivedIV, .ScalarIVSteps, .Replicate, .Instruction, .CanonicalIVPHI, .VectorPointer, .VectorEndPointer, .ExpandSCEV, .PredInstPHI, .BranchOnMask:
					continue;
				default:
				}
				if ((recipe.NumDefinedValues == 0) && (recipe.mKind != .WidenStore) && (recipe.mKind != .Interleave))
					continue;
				// For stores the stored value, and the first one of a group
				let type = types.Infer((recipe.NumDefinedValues >= 1) ? recipe.GetDefinedValue(0) : recipe.GetOperand(1));
				if (!visited.Add(type))
					continue;
				bool IsVector(IRType vector)
				{
					let parts = mTarget.GetNumberOfParts(vector);
					return (parts != 0) && (parts < (int)count.mCount);
				}
				let wide = VectorUtils.ToVectorizedType(type, count);
				if (wide.IsStruct)
				{
					for (let field in wide.mContained)
					{
						if (IsVector(field))
							return true;
					}
				}
				else if (IsVector(wide))
					return true;
			}
		}
		return false;
	}

	static bool HasReplicatorRegion(VPlan plan)
	{
		for (let region in plan.VectorLoopRegion.mEntry.DepthFirst<VPRegionBlock>(scope .()))
		{
			if (region.mIsReplicator)
				return true;
		}
		return false;
	}

	/// The costs that are still taken from the model for instructions, where recipes would give something else.
	InstructionCost PrecomputeCosts(VPlan plan, ElementCount count, VPCostContext context)
	{
		InstructionCost cost = 0;
		let isVector = count.IsVector;
		let skipped = context.mSkipCostComputation;
		for (let phi in mLegal.mInductionPhis)
		{
			let insts = scope List<Instruction>();
			insts.Add((Instruction)phi.GetValueFor(mLoop.Latch));
			for (int i = 0; i < insts.Count; i++)
			{
				let inst = insts[i];
				for (int j < inst.NumOperands)
				{
					let operand = inst.GetOperand(j) as Instruction;
					if ((operand != null) && (operand != phi) && mLoop.Contains(operand.mParent) && operand.HasOneUse)
						insts.Add(operand);
				}
			}
			insts.Add(phi);
			for (let user in phi.Users)
			{
				if (mModel.IsOptimizableIVTruncate((Instruction)user, count))
					insts.Add((.)user);
			}
			// If the vector loop is executed exactly once, its control flow will be simplified away.
			if ((LoopVectorizationCostModel.GetConstantTripCount(mEvolution.mSE, mLoop) == (int)count.mCount) && !mModel.FoldsTail)
				LoopVectorizationCostModel.AddFullyUnrolledInstructions(mLoop, mLegal, skipped);
			for (let inst in insts)
			{
				if (context.SkipsCostComputation(inst, isVector))
					continue;
				cost += context.GetLegacyCost(inst, count);
				skipped.Add(inst);
			}
		}

		// Conditions of exits and what is only computed for them
		let exiting = scope List<BasicBlock>();
		mLoop.GetExitingBlocks(exiting);
		let conditions = scope List<Instruction>();
		void AddCondition(Instruction inst)
		{
			if (!conditions.Contains(inst))
				conditions.Add(inst);
		}
		for (let block in exiting)
		{
			let terminator = block.Terminator;
			if ((terminator.mOpcode != .Br) || context.SkipsCostComputation(terminator, isVector))
				continue;
			if (let condition = terminator.GetOperand(0) as Instruction)
				AddCondition(condition);
		}
		for (int i = 0; i < conditions.Count; i++)
		{
			let condition = conditions[i];
			if (!mLoop.Contains(condition.mParent) || !skipped.Add(condition))
				continue;
			cost += context.GetLegacyCost(condition, count);
			Operands: for (int j < condition.NumOperands)
			{
				let operand = condition.GetOperand(j) as Instruction;
				if ((operand == null) || context.SkipsCostComputation(operand, isVector))
					continue;
				for (let user in operand.Users)
				{
					if (!conditions.Contains((Instruction)user))
						continue Operands;
				}
				AddCondition(operand);
			}
		}

		// The number of replicate regions need not match the number of branches.
		for (let block in mLoop.mBlocks)
		{
			let terminator = block.Terminator;
			if (context.SkipsCostComputation(terminator, isVector))
				continue;
			skipped.Add(terminator);
			if (block != mLoop.Latch)
				cost += context.GetLegacyCost(terminator, count);
		}

		for (let inst in mModel.GetForcedScalars(count))
		{
			if (context.SkipsCostComputation(inst, isVector))
				continue;
			skipped.Add(inst);
			cost += context.GetLegacyCost(inst, count);
		}
		if (let scalarized = mModel.GetInstsToScalarize(count))
		{
			for (let (inst, scalarCost) in scalarized)
			{
				if (context.SkipsCostComputation(inst, isVector))
					continue;
				skipped.Add(inst);
				cost += scalarCost;
			}
		}
		return cost;
	}

	public InstructionCost Cost(VPlan plan, ElementCount count)
	{
		let context = scope VPCostContext(plan, mModel);
		let cost = PrecomputeCosts(plan, count, context);
		return cost + plan.Cost(count, context);
	}

	public VectorizationFactor ComputeBestVF()
	{
		if (mPlans.IsEmpty)
			return .Disabled;
		if ((mPlans.Count == 1) && (mPlans[0].mVFs.Count == 1))
			return .(mPlans[0].mVFs[0], 0, 0);
		let scalarCost = mModel.ExpectedCost(.GetFixed(1));
		let scalarFactor = VectorizationFactor(.GetFixed(1), scalarCost, scalarCost);
		var best = scalarFactor;
		let isForced = mHints.Force == .Enabled;
		if (isForced)
			best.mCost = int.MaxValue >> 20;
		for (let plan in mPlans)
		{
			let usages = scope List<VPRegisterUsage>();
			defer { ClearAndDeleteItems!(usages); }
			for (let count in plan.mVFs)
			{
				if (mModel.ShouldConsiderRegPressure(count))
				{
					VPlanAnalysis.CalculateRegisterUsage(plan, plan.mVFs, mTarget, mModel.mValuesToIgnore, usages);
					break;
				}
			}
			for (int i < plan.mVFs.Count)
			{
				let count = plan.mVFs[i];
				if (count.IsScalar || (!isForced && !WillGenerateVectors(plan, count)) || (mModel.mOptForSize && !isForced && HasReplicatorRegion(plan)))
					continue;
				let current = VectorizationFactor(count, Cost(plan, count), scalarCost);
				if (mModel.ShouldConsiderRegPressure(count) && usages[i].ExceedsMaxNumRegs(mTarget, mOptions.mForceTargetNumVectorRegs))
					continue;
				if (IsMoreProfitable(current, best, (.)mEvolution.GetSmallConstantMaxTripCount(), plan.HasScalarTail))
					best = current;
				if (IsMoreProfitable(current, scalarFactor, (.)mEvolution.GetSmallConstantMaxTripCount(), plan.HasScalarTail))
					mProfitable.Add(current);
			}
		}
		return best;
	}

	// Interleaving

	static int BitFloor(int value) => (value <= 0) ? 0 : (int)LoopVectorizationCostModel.BitFloor((.)value);

	/// How many vectors an iteration should process: more for reductions, whose iterations wait for each other, and for small loops, as long as the registers
	/// suffice.
	public int SelectInterleaveCount(VPlan plan, ElementCount count, InstructionCost givenCost)
	{
		if (!mModel.IsScalarEpilogueAllowed || !mLegal.IsSafeForAnyVectorWidth || plan.HasEarlyExit)
			return 1;
		let region = plan.VectorLoopRegion;
		let reductions = scope List<VPReductionPHIRecipe>();
		for (let recipe in region.EntryBasicBlock.Phis)
		{
			if (let phi = recipe as VPReductionPHIRecipe)
				reductions.Add(phi);
		}
		let hasReductions = !reductions.IsEmpty;
		// It is not known if the user chose the number of lanes.
		var cost = givenCost;
		if (cost == 0)
		{
			cost = count.IsScalar ? mModel.ExpectedCost(count) : Cost(plan, count);
			if (cost == 0)
				return 1;
		}

		let usages = scope List<VPRegisterUsage>();
		defer { ClearAndDeleteItems!(usages); }
		VPlanAnalysis.CalculateRegisterUsage(plan, scope ElementCount[](count), mTarget, mModel.mValuesToIgnore, usages);
		int result = int32.MaxValue;
		for (let (registerClass, givenUsers) in usages[0].mMaxLocalUsers)
		{
			let users = Math.Max(givenUsers, 1);
			int registers = mTarget.GetNumberOfRegisters(registerClass);
			if (count.IsScalar)
			{
				if (mOptions.IsGiven("force-target-num-scalar-regs"))
					registers = mOptions.mForceTargetNumScalarRegs;
			}
			else if (mOptions.IsGiven("force-target-num-vector-regs"))
				registers = mOptions.mForceTargetNumVectorRegs;
			int invariants = usages[0].mLoopInvariantRegs.TryGetValue(registerClass, let known) ? known : 0;
			// Unsigned, as upstream: too few registers look like very many.
			int Divide(int left, int divisor) => (int)LoopVectorizationCostModel.BitFloor((uint32)(int32)left / (uint32)divisor);
			// The induction variable is not interleaved.
			let current = mOptions.mEnableIndVarRegHeur ? Divide(registers - invariants - 1, Math.Max(1, users - 1)) : Divide(registers - invariants, users);
			result = Math.Min(result, current);
		}

		int max = mTarget.GetMaxInterleaveFactor(count);
		if (count.IsScalar)
		{
			if (mOptions.IsGiven("force-target-max-scalar-interleave"))
				max = mOptions.mForceTargetMaxScalarInterleave;
		}
		else if (mOptions.IsGiven("force-target-max-vector-interleave"))
			max = mOptions.mForceTargetMaxVectorInterleave;
		let bestKnown = LoopVectorizationCostModel.GetBestKnownTripCount(mEvolution, mLoop, mOptions);
		if (bestKnown != null)
		{
			int available = bestKnown.Value;
			let lanes = (int)count.mCount;
			if (mModel.RequiresScalarEpilogue(count.IsVector))
				available--;
			// The vector loop should run at least twice.
			let low = BitFloor(Math.Max(1, Math.Min(available / (lanes * 2), max)));
			if (LoopVectorizationCostModel.GetConstantTripCount(mEvolution.mSE, mLoop) != 0)
			{
				// Once is fine if the same number of iterations stays for the scalar loop.
				let high = BitFloor(Math.Max(1, Math.Min(available / lanes, max)));
				max = ((high != low) && (available % (lanes * high) == available % (lanes * low))) ? high : low;
			}
			else
				max = low;
		}
		result = (result > max) ? max : Math.Max(1, result);

		if (count.IsVector && hasReductions)
			return result;
		// Scalar loops that need checks or predicates are left to the unroller.
		bool canInterleaveSmall = true;
		if (count.IsScalar)
		{
			canInterleaveSmall = !mLegal.mAccess.mNeedsChecks;
			for (let block in mLoop.mBlocks)
				canInterleaveSmall &= !mLegal.BlockNeedsPredication(block);
		}
		let isAggressive = mTarget.EnableAggressiveInterleaving(hasReductions);
		if (canInterleaveSmall && (cost < mOptions.mSmallLoopCost))
		{
			// Until the overhead of the loop is about 5% of its cost
			var small = Math.Min(result, BitFloor(mOptions.mSmallLoopCost / cost.mValue));
			// or the ports for loads or stores are busy
			int stores = 0, loads = 0;
			for (let block in region.mEntry.DepthFirstDeep<VPBasicBlock>(scope .()))
			{
				for (let recipe in block.Recipes)
				{
					switch (recipe.mKind)
					{
					case .WidenLoad: loads++;
					case .WidenStore: stores++;
					case .Interleave:
						let interleave = (VPInterleaveRecipe)recipe;
						if (interleave.NumStoreOperands != 0)
							stores += interleave.NumStoreOperands;
						else
							loads += interleave.NumDefinedValues;
					case .Replicate:
						if (recipe.UnderlyingInstr.mOpcode == .Load)
							loads++;
						else if (recipe.UnderlyingInstr.mOpcode == .Store)
							stores++;
					default:
					}
				}
			}
			var forStores = result / Math.Max(stores, 1), forLoads = result / Math.Max(loads, 1);
			bool hasOrdered = false;
			for (let phi in reductions)
			{
				// More overhead than it is worth with one lane
				if (phi.mRecurKind.IsAnyOf || phi.mRecurKind.IsFindIV)
					return 1;
				hasOrdered |= phi.IsOrdered;
			}
			// The critical path of an outer loop may get longer.
			if (hasReductions && (mLoop.Parent != null))
			{
				if (hasOrdered)
					return 1;
				let limit = mOptions.mMaxNestedScalarReductionInterleave;
				small = Math.Min(small, limit);
				forStores = Math.Min(forStores, limit);
				forLoads = Math.Min(forLoads, limit);
			}
			if (mOptions.mEnableLoadstoreRuntimeInterleave && (Math.Max(forStores, forLoads) > small))
				return Math.Max(forStores, forLoads);
			if (count.IsScalar && isAggressive)
				return Math.Max(result / 2, small);
			return small;
		}
		return isAggressive ? result : 1;
	}

	// The epilogue

	bool IsCandidateForEpilogueVectorization
	{
		get
		{
			for (let phi in mLoop.Header.Phis)
			{
				if (mLegal.mReductions.TryGetValue(phi, let reduction))
				{
					if (reduction.mKind.IsFPMinMaxNum)
						return false;
				}
				else if (mLegal.IsFixedOrderRecurrence(phi))
					return false;
			}
			for (let phi in mLegal.mInductionPhis)
			{
				if (LoopVectorizationLegality.HasOutsideUser(mLoop, (Instruction)phi.GetValueFor(mLoop.Latch)) ||
					LoopVectorizationLegality.HasOutsideUser(mLoop, phi))
					return false;
			}
			return mLoop.ExitingBlock == mLoop.Latch;
		}
	}

	/// The number of lanes of a second vector loop, for the iterations that are left. One if there is none.
	public VectorizationFactor SelectEpilogueFactor(ElementCount mainCount, int interleave)
	{
		var result = VectorizationFactor.Disabled;
		if (!mOptions.mEnableEpilogueVectorization || !mModel.IsScalarEpilogueAllowed || !IsCandidateForEpilogueVectorization)
			return result;
		if (mOptions.mEpilogueVectorizationForceVF > 1)
		{
			let forced = ElementCount.GetFixed((.)mOptions.mEpilogueVectorizationForceVF);
			return HasPlanWithVF(forced) ? .(forced, 0, 0) : result;
		}
		if (mLoop.Header.mFunc.HasOptSize)
			return result;
		// Too little is left if the main loop is small.
		let minimum = mOptions.IsGiven("epilogue-vectorization-minimum-VF") ? mOptions.mEpilogueVectorizationMinimumVF : mTarget.EpilogueVectorizationMinVF;
		if (!mTarget.PreferEpilogueVectorization || (mTarget.GetMaxInterleaveFactor(mainCount) <= 1) || ((int)mainCount.mCount * interleave < minimum))
			return result;

		let se = mEvolution.mSE;
		let type = mLegal.mWidestInductionType;
		let tripCount = VPUtils.GetSCEV(GetPlanFor(mainCount).mTripCount, mEvolution);
		let remaining = se.GetURemExpr(tripCount, se.GetElementCount(type, mainCount.Times((.)interleave)));
		if (remaining.IsZero)
			return result;
		var maxTripCount = (int)mainCount.mCount * interleave - 1;
		if (se.IsKnownPredicate(.IULT, remaining, se.GetConstant(type, (.)maxTripCount)))
			maxTripCount = (int)se.GetUnsignedRangeMax(remaining).ZExtValue;
		for (let next in mProfitable)
		{
			if (!HasPlanWithVF(next.mWidth) || (next.mWidth.mCount > mainCount.mCount))
				continue;
			// The loop would be dead.
			if (se.IsKnownPredicate(.IUGT, se.GetElementCount(type, next.mWidth), remaining))
				continue;
			if (result.mWidth.IsScalar || IsMoreProfitable(next, result, maxTripCount, !mModel.FoldsTail))
				result = next;
		}
		return result;
	}
}
