// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VPlanTransforms.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Vectorize;

/// Two objects as the key of a dictionary
struct VPPair : IHashable, this(Object mFirst, Object mSecond)
{
	public int GetHashCode() => ((int)Internal.UnsafeCastToPtr(mFirst) >> 4) * 31 + ((int)Internal.UnsafeCastToPtr(mSecond) >> 4);
	public static bool operator==(Self a, Self b) => (a.mFirst === b.mFirst) && (a.mSecond === b.mSecond);
}

/// Tells which accesses do not matter when a group of stores is sunk to the last one.
class VPSinkStoreInfo
{
	HashSet<VPRecipe> mExcluded;
	VPReplicateRecipe mLeader;
	PredicatedScalarEvolution mEvolution;
	Loop mLoop;
	VPTypeAnalysis mTypes;

	public this(HashSet<VPRecipe> excluded, VPReplicateRecipe leader, PredicatedScalarEvolution evolution, Loop loop, VPTypeAnalysis types)
	{
		mExcluded = excluded;
		mLeader = leader;
		mEvolution = evolution;
		mLoop = loop;
		mTypes = types;
	}

	/// The distance is known to be larger than what the lanes of all factors can touch.
	bool IsNoAliasViaDistance(VPReplicateRecipe a, VPReplicateRecipe b)
	{
		if ((a.mOpcode != .Store) || (b.mOpcode != .Store))
			return false;
		let addressA = VPUtils.GetSCEV(a.GetOperand(1), mEvolution, mLoop);
		let addressB = VPUtils.GetSCEV(b.GetOperand(1), mEvolution, mLoop);
		if ((addressA is SCEVCouldNotCompute) || (addressB is SCEVCouldNotCompute))
			return false;
		let se = mEvolution.mSE;
		let distance = se.GetMinusSCEV(addressA, addressB) as SCEVConstant;
		if (distance == null)
			return false;
		let size = Math.Max(se.mLayout.StoreSize(mTypes.Infer(a.GetOperand(0))), se.mLayout.StoreSize(mTypes.Infer(b.GetOperand(0))));
		uint64 maxCount = 0;
		for (let count in b.mParent.mPlan.mVFs)
		{
			if (count.mScalable)
				return false;
			maxCount = Math.Max(maxCount, count.mCount);
		}
		return distance.mValue.mValue.Abs().ZExtOrTrunc(128).UGe(.(128, maxCount * size));
	}

	public bool ShouldSkip(VPRecipe recipe)
	{
		if (mExcluded.Contains(recipe))
			return true;
		let store = recipe as VPReplicateRecipe;
		return (store != null) && IsNoAliasViaDistance(store, mLeader);
	}
}

extension VPlanTransforms
{
	/// Whether memory can be accessed anywhere from the first to the last block, which follow each other. Reads matter only for stores.
	static bool CanHoistOrSinkWithNoAliasCheck(MemoryLocation location, VPBasicBlock first, VPBasicBlock last, VPSinkStoreInfo sinkInfo = null)
	{
		if (location.mTags.mScope == null)
			return false;
		for (VPBlock block = first; block != null; block = block.SingleSuccessor)
		{
			for (let recipe in ((VPBasicBlock)block).Recipes)
			{
				if ((sinkInfo != null) && sinkInfo.ShouldSkip(recipe))
					continue;
				bool checksRead = (sinkInfo != null) && recipe.MayReadMemory;
				if (!recipe.MayWriteMemory && !checksRead)
					continue;
				MemoryLocation other;
				if (!VPUtils.GetMemoryLocation(recipe, out other))
					return false;
				if (checksRead && !ScopedNoAliasAA.MayAliasInScopes(other.mTags.mScope, location.mTags.mNoAlias))
					continue;
				if (ScopedNoAliasAA.MayAliasInScopes(location.mTags.mScope, other.mTags.mNoAlias))
					return false;
			}
			if (block == last)
				break;
		}
		return true;
	}

	static bool CannotHoistOrSink(VPRecipe recipe)
	{
		// An assumption can move as long as it is executed for sure.
		if (recipe.IsIntrinsic(.Assume))
			return false;
		if (recipe.MayHaveSideEffects || recipe.MayReadMemory || recipe.IsPhi)
			return true;
		return (recipe.mKind == .Replicate) && (recipe.mOpcode == .Alloca);
	}

	/// Moves scalar operands into the predicated blocks that are the only ones to need them.
	static bool SinkScalarOperands(VPlan plan)
	{
		bool isScalarOnly = plan.HasScalarVFOnly;
		bool isChanged = false;
		let worklist = scope List<VPPair>();
		let seen = scope HashSet<VPPair>();
		void Add(VPBasicBlock target, VPValue operand)
		{
			let candidate = operand.DefiningRecipe;
			if ((candidate == null) || ((candidate.mKind != .Replicate) && (candidate.mKind != .ScalarIVSteps)))
				return;
			if ((candidate.mParent == target) || CannotHoistOrSink(candidate))
				return;
			if (!isScalarOnly && (candidate.mKind == .Replicate) && ((VPReplicateRecipe)candidate).mIsSingleScalar)
				return;
			let item = VPPair(target, candidate);
			if (seen.Add(item))
				worklist.Add(item);
		}
		for (let region in plan.mEntry.DepthFirstDeep<VPRegionBlock>(scope .()))
		{
			let entry = region.EntryBasicBlock;
			if (!region.mIsReplicator || (entry.mSuccs.Count != 2))
				continue;
			let block = (VPBasicBlock)entry.mSuccs[0];
			if (block.SingleSuccessor != region.ExitingBasicBlock)
				continue;
			for (let recipe in block.Recipes)
			{
				for (let operand in recipe.Operands)
					Add(block, operand);
			}
		}

		for (int i = 0; i < worklist.Count; i++)
		{
			let target = (VPBasicBlock)worklist[i].mFirst;
			let candidate = (VPRecipe)worklist[i].mSecond;
			// Users elsewhere get a copy for the first lane.
			bool needsDuplicate = false;
			bool canSink = true;
			for (let user in candidate.mUsers)
			{
				if (user.mParent == target)
					continue;
				needsDuplicate = true;
				canSink &= user.UsesFirstLaneOnly(candidate);
			}
			if (!canSink || (needsDuplicate && isScalarOnly))
				continue;
			if (needsDuplicate)
			{
				VPRecipe clone = null;
				if (let replicate = candidate as VPReplicateRecipe)
					clone = new VPReplicateRecipe(candidate.UnderlyingInstr, candidate.Operands, true, null, replicate.mFlags, replicate.mMetadata);
				else
					clone = candidate.Clone();
				clone.InsertBefore(candidate);
				candidate.ReplaceUsesWithIf(clone, scope [&] (user, index) => user.mParent != target);
			}
			candidate.MoveBefore(target, target.FirstNonPhi);
			for (let operand in candidate.Operands)
				Add(target, operand);
			isChanged = true;
		}
		return isChanged;
	}

	static VPValue GetPredicatedMask(VPRegionBlock region)
	{
		let entry = region.mEntry as VPBasicBlock;
		if ((entry == null) || (entry.Count != 1) || (entry.mFirst.mKind != .BranchOnMask))
			return null;
		return entry.mFirst.GetOperand(0);
	}

	/// The block in the middle if the region is a triangle
	static VPBasicBlock GetPredicatedThenBlock(VPRegionBlock region)
	{
		let entry = region.mEntry;
		if (entry.mSuccs.Count != 2)
			return null;
		let a = entry.mSuccs[0] as VPBasicBlock;
		let b = entry.mSuccs[1] as VPBasicBlock;
		if ((a == null) || (b == null) || (a.mSuccs.Count + b.mSuccs.Count != 1))
			return null;
		if (a.SingleSuccessor == b)
			return a;
		return (b.SingleSuccessor == a) ? b : null;
	}

	/// Joins regions with the same mask if nothing but an empty block is between them.
	static bool MergeReplicateRegionsIntoSuccessors(VPlan plan)
	{
		let worklist = scope List<VPRegionBlock>();
		for (let region in plan.mEntry.DepthFirstDeep<VPRegionBlock>(scope .()))
		{
			if (!region.mIsReplicator)
				continue;
			let middle = region.SingleSuccessor as VPBasicBlock;
			if ((middle == null) || !middle.IsEmpty)
				continue;
			let next = middle.SingleSuccessor as VPRegionBlock;
			if ((next == null) || !next.mIsReplicator)
				continue;
			let mask = GetPredicatedMask(region);
			if ((mask != null) && (mask == GetPredicatedMask(next)))
				worklist.Add(region);
		}
		bool isChanged = false;
		for (let region in worklist)
		{
			let middle = (VPBasicBlock)region.SingleSuccessor;
			let next = (VPRegionBlock)middle.SingleSuccessor;
			let then = GetPredicatedThenBlock(region);
			let nextThen = GetPredicatedThenBlock(next);
			if ((then == null) || (nextThen == null))
				continue;
			// Dependences between the two have been checked before: accesses may be reordered.
			for (let recipe in then.ReverseRecipes)
				recipe.MoveBefore(nextThen, nextThen.FirstNonPhi);
			let merge = (VPBasicBlock)then.SingleSuccessor;
			let nextMerge = (VPBasicBlock)nextThen.SingleSuccessor;
			for (let phi in merge.ReverseRecipes)
			{
				phi.ReplaceUsesWithIf(phi.GetOperand(0), scope [&] (user, index) => user.mParent == nextThen);
				if (phi.mUsers.IsEmpty)
					phi.EraseFromParent();
				else
					phi.MoveBefore(nextMerge, nextMerge.mFirst);
			}
			for (let recipe in region.EntryBasicBlock.ReverseRecipes)
				recipe.EraseFromParent();
			let preds = scope List<VPBlock>();
			preds.AddRange(region.mPreds);
			for (let pred in preds)
			{
				VPBlock.Disconnect(pred, region);
				VPBlock.Connect(pred, middle);
			}
			VPBlock.Disconnect(region, middle);
			isChanged = true;
		}
		return isChanged;
	}

	static VPRegionBlock CreateReplicateRegion(VPReplicateRecipe recipe, VPlan plan)
	{
		let inst = recipe.UnderlyingInstr;
		let name = scope String("pred.");
		name.Append(inst.mOpcode.Name);
		let mask = recipe.Mask;
		let entry = plan.CreateBasicBlock(scope $"{name}.entry");
		entry.Append(new VPBranchOnMaskRecipe(mask, mask.DefiningRecipe?.mLocation));
		let unmasked = new VPReplicateRecipe(inst, .(recipe.Operands.Ptr, recipe.NumOperands - 1), recipe.mIsSingleScalar, null, recipe.mFlags, recipe.mMetadata,
			recipe.mLocation);
		let then = plan.CreateBasicBlock(scope $"{name}.if");
		then.Append(unmasked);
		VPPredInstPHIRecipe phi = null;
		if (!recipe.mUsers.IsEmpty)
		{
			phi = new VPPredInstPHIRecipe(unmasked, unmasked.mLocation);
			recipe.ReplaceAllUsesWith(phi);
		}
		recipe.EraseFromParent();
		let exiting = plan.CreateBasicBlock(scope $"{name}.continue");
		if (phi != null)
			exiting.Append(phi);
		let region = plan.CreateReplicateRegion(entry, exiting, name);
		VPBlock.InsertTwoBlocksAfter(then, exiting, entry);
		VPBlock.Connect(then, exiting);
		return region;
	}

	static void AddReplicateRegions(VPlan plan)
	{
		let worklist = scope List<VPReplicateRecipe>();
		for (let block in plan.mEntry.DepthFirstDeep<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.Recipes)
			{
				let replicate = recipe as VPReplicateRecipe;
				if ((replicate != null) && replicate.mIsPredicated)
					worklist.Add(replicate);
			}
		}
		int number = 0;
		for (let replicate in worklist)
		{
			let current = replicate.mParent;
			let original = replicate.UnderlyingInstr.mParent;
			let split = current.SplitAt(replicate);
			split.mName.Clear();
			if (!original.Name.IsEmpty)
				split.mName.AppendF($"{original.Name}.{number++}");
			let region = CreateReplicateRegion(replicate, plan);
			region.mParent = current.mParent;
			VPBlock.InsertOnEdge(current, split, region);
			if ((region.mParent != null) && (region.mParent.mExiting == current))
				region.mParent.SetExiting(split);
		}
	}

	static bool MergeBlocksIntoPredecessors(VPlan plan)
	{
		let worklist = scope List<VPBasicBlock>();
		for (let block in plan.mEntry.DepthFirstDeep<VPBasicBlock>(scope .()))
		{
			// The blocks around the loop stay as they are.
			if (block.mParent == null)
				continue;
			let pred = block.SinglePredecessor as VPBasicBlock;
			if ((pred != null) && (pred.mSuccs.Count == 1) && !(pred is VPIRBasicBlock))
				worklist.Add(block);
		}
		for (let block in worklist)
		{
			let pred = (VPBasicBlock)block.SinglePredecessor;
			for (let recipe in block.Recipes)
				recipe.MoveBefore(pred, null);
			VPBlock.Disconnect(pred, block);
			if ((block.mParent != null) && (block.mParent.mExiting == block))
				block.mParent.SetExiting(pred);
			let succs = scope List<VPBlock>();
			succs.AddRange(block.mSuccs);
			for (let succ in succs)
			{
				VPBlock.Disconnect(block, succ);
				VPBlock.Connect(pred, succ);
			}
		}
		return !worklist.IsEmpty;
	}

	static void CreateAndOptimizeReplicateRegions(VPlan plan)
	{
		AddReplicateRegions(plan);
		bool isChanged = true;
		while (isChanged)
		{
			isChanged = SinkScalarOperands(plan);
			isChanged |= MergeReplicateRegionsIntoSuccessors(plan);
			isChanged |= MergeBlocksIntoPredecessors(plan);
		}
	}

	/// The casts of an induction that are known to do nothing have to be bypassed, as the vector induction has the value after them.
	static void RemoveRedundantInductionCasts(VPlan plan)
	{
		for (let phi in plan.VectorLoopRegion.EntryBasicBlock.Phis)
		{
			let induction = phi as VPWidenIntOrFpInductionRecipe;
			if ((induction == null) || (induction.mTrunc != null))
				continue;
			VPValue current = induction;
			let casts = induction.mDescriptor.mRedundantCasts;
			for (int i = casts.Count - 1; i >= 0; i--)
			{
				VPRecipe found = null;
				for (let user in current.mUsers)
				{
					if (user.IsSingleDefKind && (user.mUnderlying == casts[i]))
					{
						found = user;
						break;
					}
				}
				current = found;
			}
			if (current != induction)
				current.ReplaceAllUsesWith(induction);
		}
	}

	static void RemoveRedundantCanonicalIVs(VPlan plan)
	{
		let region = plan.VectorLoopRegion;
		VPRecipe wide = null;
		for (let user in region.CanonicalIV.mUsers)
		{
			if (user.mKind == .WidenCanonicalIV)
			{
				wide = user;
				break;
			}
		}
		if (wide == null)
			return;
		for (let phi in region.EntryBasicBlock.Phis)
		{
			let original = phi as VPWidenIntOrFpInductionRecipe;
			if ((original == null) || !original.IsCanonical)
				continue;
			if (!VPUtils.OnlyScalarValuesUsed(original) || VPUtils.OnlyFirstLaneUsed(wide))
			{
				// The header mask looks at all lanes, also at those that are never executed.
				original.mFlags.DropPoisonGeneratingFlags();
				wide.ReplaceAllUsesWith(original);
				wide.EraseFromParent();
				return;
			}
		}
	}

	static bool IsDead(VPRecipe recipe)
	{
		// The condition of an assumption may be gone with the branches.
		if ((recipe.mKind == .Replicate) && ((VPReplicateRecipe)recipe).mIsPredicated && recipe.IsIntrinsic(.Assume))
			return true;
		if (recipe.MayHaveSideEffects)
			return false;
		for (int i < recipe.NumDefinedValues)
		{
			if (!recipe.GetDefinedValue(i).mUsers.IsEmpty)
				return false;
		}
		return true;
	}

	public static void RemoveDeadRecipes(VPlan plan)
	{
		for (let block in plan.mEntry.PostOrderDeep<VPBasicBlock>(scope .()))
		{
			var next = block.mLast;
			while (next != null)
			{
				let recipe = next;
				next = recipe.mPrev;
				if (IsDead(recipe))
				{
					recipe.EraseFromParent();
					continue;
				}
				// A phi and its update that only use each other
				if ((recipe.mKind != .Instruction) || (recipe.mOpcode != .PHI) || (recipe.NumOperands != 2))
					continue;
				let user = recipe.SingleUser;
				let incoming = recipe.GetOperand(1);
				if ((user == null) || (incoming.DefiningRecipe != user) || (incoming.mUsers.Count != 1))
					continue;
				recipe.ReplaceAllUsesWith(recipe.GetOperand(0));
				recipe.EraseFromParent();
				if (next == user)
					next = user.mPrev;
				user.EraseFromParent();
			}
		}
	}

	static void RecursivelyDeleteDeadRecipes(VPValue value)
	{
		let worklist = scope List<VPValue>() { value };
		let seen = scope HashSet<VPValue>();
		while (!worklist.IsEmpty)
		{
			let current = worklist.PopBack();
			if (!seen.Add(current))
				continue;
			let recipe = current.DefiningRecipe;
			if ((recipe == null) || !IsDead(recipe))
				continue;
			worklist.AddRange(recipe.Operands);
			recipe.EraseFromParent();
		}
	}

	static VPScalarIVStepsRecipe CreateScalarIVSteps(VPlan plan, InductionKind kind, Opcode? opcode, Instruction fpBinOp, Instruction trunc, VPValue start,
		VPValue step, MDNode location, VPBuilder builder)
	{
		let region = plan.VectorLoopRegion;
		VPValue @base = builder.CreateDerivedIV(kind, fpBinOp, start, region.CanonicalIV, step, "offset.idx");
		let types = scope VPTypeAnalysis(plan);
		var resultType = types.Infer(@base);
		if (trunc != null)
		{
			@base = builder.CreateScalarCast(.Trunc, @base, trunc.mType, location);
			resultType = trunc.mType;
		}
		var step;
		if (resultType != types.Infer(step))
			step = scope VPBuilder(region.Preheader).CreateScalarCast(.Trunc, step, resultType, location);
		return builder.CreateScalarIVSteps(opcode ?? .Add, fpBinOp, @base, step, plan.mVF, location);
	}

	static List<VPRecipe> CollectUsersRecursively(VPValue value, List<VPRecipe> users)
	{
		let seen = scope HashSet<VPRecipe>();
		void AddUsers(VPValue value)
		{
			for (let user in value.mUsers)
			{
				if (seen.Add(user))
					users.Add(user);
			}
		}
		AddUsers(value);
		for (int i = 0; i < users.Count; i++)
		{
			let current = users[i];
			if (current is VPHeaderPHIRecipe)
				continue;
			for (int j < current.NumDefinedValues)
				AddUsers(current.GetDefinedValue(j));
		}
		return users;
	}

	static VPValue ScalarizeWidenPointerInduction(VPWidenPointerInductionRecipe induction, VPlan plan, VPBuilder builder)
	{
		let start = plan.GetConstantInt(induction.mDescriptor.mStep.mType, 0);
		let steps = CreateScalarIVSteps(plan, .Integer, .Add, null, null, start, induction.StepValue, induction.mLocation, builder);
		return builder.CreatePtrAdd(induction.StartValue, steps, induction.mLocation, "next.gep");
	}

	/// Users of an induction that need only scalars get them from scalar steps, without a vector.
	static void LegalizeAndOptimizeInductions(VPlan plan)
	{
		let header = plan.VectorLoopRegion.EntryBasicBlock;
		bool hasOnlyVectors = !plan.HasScalarVFOnly;
		let builder = scope VPBuilder(header, header.FirstNonPhi);
		for (let phi in header.Phis)
		{
			if (!(phi is VPWidenInductionRecipe))
				continue;
			let users = CollectUsersRecursively(phi, scope:: .());
			for (int i = users.Count - 1; i >= 0; i--)
			{
				let recipe = users[i];
				if (((recipe.mKind != .Replicate) && (recipe.mKind != .Widen)) || recipe.mUsers.IsEmpty || (recipe.mUnderlying == null))
					continue;
				let replicate = recipe as VPReplicateRecipe;
				if ((replicate != null) && (replicate.mIsSingleScalar || replicate.mIsPredicated))
					continue;
				if (!VPUtils.IsSingleScalar(recipe) && !VPUtils.OnlyFirstLaneUsed(recipe))
					continue;
				let clone = new VPReplicateRecipe(recipe.UnderlyingInstr, recipe.Operands, true, null, recipe.mFlags);
				clone.InsertAfter(recipe);
				recipe.ReplaceAllUsesWith(clone);
			}

			if (let pointer = phi as VPWidenPointerInductionRecipe)
			{
				if (plan.HasScalarVFOnly || pointer.OnlyScalarsGenerated(plan.HasScalableVF))
					pointer.ReplaceAllUsesWith(ScalarizeWidenPointerInduction(pointer, plan, builder));
				continue;
			}

			let wide = (VPWidenIntOrFpInductionRecipe)phi;
			if (hasOnlyVectors)
			{
				bool isScalarUsed = false;
				for (let user in wide.mUsers)
					isScalarUsed |= user.UsesScalars(wide);
				if (!isScalarUsed)
					continue;
			}
			let descriptor = wide.mDescriptor;
			let steps = CreateScalarIVSteps(plan, descriptor.mKind, descriptor.InductionOpcode, FPOperator(descriptor.mInductionBinOp), wide.mTrunc, wide.StartValue,
				wide.StepValue, wide.mLocation, builder);
			if (!hasOnlyVectors)
				wide.ReplaceAllUsesWith(steps);
			else
			{
				bool isScalable = plan.HasScalableVF;
				wide.ReplaceUsesWithIf(steps, scope [&] (user, index) => isScalable ? user.UsesFirstLaneOnly(wide) : user.UsesScalars(wide));
			}
		}
	}

	/// The operation if it computes with floating-point numbers
	public static Instruction FPOperator(Instruction inst) => ((inst != null) && inst.mType.ScalarType.IsFloatingPoint) ? inst : null;

	/// The induction that the value is, or is the increment of. Truncated ones have no end value.
	static VPWidenInductionRecipe GetOptimizableIVOf(VPValue value, PredicatedScalarEvolution evolution)
	{
		if (let wide = value as VPWidenInductionRecipe)
			return ((wide is VPWidenIntOrFpInductionRecipe) && (((VPWidenIntOrFpInductionRecipe)wide).mTrunc != null)) ? null : wide;
		let recipe = value.DefiningRecipe;
		if ((recipe == null) || (recipe.NumOperands != 2))
			return null;
		let wide = (recipe.GetOperand(0) as VPWidenInductionRecipe) ?? (recipe.GetOperand(1) as VPWidenInductionRecipe);
		if (wide == null)
			return null;
		let step = wide.StepValue;
		VPValue a = null;
		VPValue b = null;
		bool isIncrement;
		switch (wide.mDescriptor.InductionOpcode)
		{
		case .Add: isIncrement = value.MatchOp(.Add, out a, out b) && (((a == wide) && (b == step)) || ((a == step) && (b == wide)));
		case .FAdd: isIncrement = value.MatchOp(.FAdd, out a, out b) && (((a == wide) && (b == step)) || ((a == step) && (b == wide)));
		case .FSub: isIncrement = value.MatchOp(.FSub, out a, out b) && (a == wide) && (b == step);
		case .Sub:
			// The step of the induction is the negated operand.
			if (!value.MatchOp(.Sub, out a, out b))
				return null;
			let stepExpr = VPUtils.GetSCEV(step, evolution);
			let operandExpr = VPUtils.GetSCEV(b, evolution);
			isIncrement = !(stepExpr is SCEVCouldNotCompute) && !(operandExpr is SCEVCouldNotCompute) && (stepExpr == evolution.mSE.GetNegativeSCEV(operandExpr));
		default:
			isIncrement = (wide.mDescriptor.mKind == .Pointer) && value.MatchGEP(out a, out b) && (a == wide) && (b == step);
		}
		return isIncrement ? wide : null;
	}

	static VPValue OptimizeEarlyExitInductionUser(VPlan plan, VPTypeAnalysis types, VPBasicBlock pred, VPValue op, PredicatedScalarEvolution evolution)
	{
		VPValue lane = null;
		VPValue incoming = null;
		VPValue mask = null;
		if (!op.MatchInst(.ExtractLane, out lane, out incoming) || !lane.MatchInst(.FirstActiveLane, out mask))
			return null;
		let wide = GetOptimizableIVOf(incoming, evolution);
		if (wide == null)
			return null;
		let region = plan.VectorLoopRegion;
		let type = region.CanonicalIVType;
		let builder = scope VPBuilder(pred);
		let location = op.DefiningRecipe.mLocation;
		VPValue first = builder.CreateOp(.FirstActiveLane, mask, location);
		first = builder.CreateScalarZExtOrTrunc(first, type, types.Infer(first), location);
		VPValue end = builder.CreateOp(.Add, region.CanonicalIV, first, location);
		if (incoming != wide)
			end = builder.CreateOp(.Add, end, plan.GetConstantInt(type, 1), location);
		if (!(wide is VPWidenIntOrFpInductionRecipe) || !((VPWidenIntOrFpInductionRecipe)wide).IsCanonical)
			end = builder.CreateDerivedIV(wide.mDescriptor.mKind, FPOperator(wide.mDescriptor.mInductionBinOp), wide.StartValue, end, wide.StepValue);
		return end;
	}

	static VPValue OptimizeLatchExitInductionUser(VPlan plan, VPTypeAnalysis types, VPBasicBlock pred, VPValue op, Dictionary<VPValue, VPValue> endValues,
		PredicatedScalarEvolution evolution)
	{
		VPValue part = null;
		VPValue incoming = null;
		if (!op.MatchInst(.ExtractLastLane, out part) || !part.MatchInst(.ExtractLastPart, out incoming))
			return null;
		let wide = GetOptimizableIVOf(incoming, evolution);
		if (wide == null)
			return null;
		let end = endValues[wide];
		if (incoming != wide)
			return end;
		let builder = scope VPBuilder(pred, pred.Terminator);
		let step = wide.StepValue;
		let type = types.Infer(wide);
		if (type.IsInteger)
			return builder.CreateOp(.Sub, end, step, null, "ind.escape");
		if (type.IsPointer)
			return builder.CreatePtrAdd(end, builder.CreateOp(.Sub, plan.GetConstantInt(types.Infer(step), 0), step), null, "ind.escape");
		let binOp = wide.mDescriptor.mInductionBinOp;
		return builder.CreateNaryOp((binOp.mOpcode == .FAdd) ? .FSub : .FAdd, .(scope VPValue[](end, step)), VPIRFlags(FastMathFlags(binOp.mFlags)));
	}

	/// Values of inductions that are needed after the loop are computed instead of extracted.
	public static void OptimizeInductionExitUsers(VPlan plan, Dictionary<VPValue, VPValue> endValues, PredicatedScalarEvolution evolution)
	{
		let middle = plan.MiddleBlock;
		let types = scope VPTypeAnalysis(plan);
		for (let exit in plan.mExitBlocks)
		{
			for (let phi in exit.Phis)
			{
				for (int i < exit.mPreds.Count)
				{
					let pred = (VPBasicBlock)exit.mPreds[i];
					let escape = (pred == middle) ? OptimizeLatchExitInductionUser(plan, types, pred, phi.GetOperand(i), endValues, evolution) :
						OptimizeEarlyExitInductionUser(plan, types, pred, phi.GetOperand(i), evolution);
					if (escape != null)
						phi.SetOperand(i, escape);
				}
			}
		}
	}

	static void RemoveRedundantExpandSCEVRecipes(VPlan plan)
	{
		let known = scope Dictionary<SCEV, VPValue>();
		for (let recipe in plan.mEntry.Recipes)
		{
			let expand = recipe as VPExpandSCEVRecipe;
			if (expand == null)
				continue;
			if (known.TryGetValue(expand.mExpr, let first))
			{
				expand.ReplaceAllUsesWith(first);
				expand.EraseFromParent();
			}
			else
				known[expand.mExpr] = expand;
		}
	}
}
