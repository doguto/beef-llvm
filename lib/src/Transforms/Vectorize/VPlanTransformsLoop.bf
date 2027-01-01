// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VPlanTransforms.cpp: changes that look at the whole loop
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Vectorize;

extension VPlanTransforms
{
	/// The number of iterations of the vector loop, or of the scalar loop if it is not known as an expression
	static SCEV GetVectorTripCountExpr(VPlan plan, PredicatedScalarEvolution evolution)
	{
		let count = VPUtils.GetSCEV(plan.mVectorTripCount, evolution);
		return (count is SCEVCouldNotCompute) ? VPUtils.GetSCEV(plan.mTripCount, evolution) : count;
	}

	static bool IsConditionTrueViaVFAndUF(VPValue condition, VPlan plan, ElementCount bestVF, int bestUF, PredicatedScalarEvolution evolution)
	{
		VPValue a = null;
		VPValue b = null;
		if (condition.MatchOp(.Or, out a, out b))
			return IsConditionTrueViaVFAndUF(a, plan, bestVF, bestUF, evolution) || IsConditionTrueViaVFAndUF(b, plan, bestVF, bestUF, evolution);
		CmpPredicate predicate = default;
		if (!condition.MatchICmp(out predicate, out a, out b) || (predicate != .IEQ) || (a != plan.VectorLoopRegion.CanonicalIV.BackedgeValue) ||
			(b != plan.mVectorTripCount))
			return false;
		// Stricter than necessary: true only if the trip count is that of the vector loop.
		let tripCount = GetVectorTripCountExpr(plan, evolution);
		let se = evolution.mSE;
		return se.IsKnownPredicate(.IEQ, tripCount, se.GetElementCount(tripCount.mType, bestVF.Times((.)bestUF)));
	}

	static bool IsLaneMaskBranch(VPRecipe term)
	{
		VPValue condition = null;
		VPValue mask = null;
		return term.MatchInst(.BranchOnCond, out condition) && condition.MatchNot(out mask) && mask.IsInst(.ActiveLaneMask);
	}

	/// Removes the loop, or at least its branch, if there is only one iteration.
	static bool SimplifyBranchCondition(VPlan plan, ElementCount bestVF, int bestUF, PredicatedScalarEvolution evolution)
	{
		let region = plan.VectorLoopRegion;
		let exiting = region.ExitingBasicBlock;
		let term = exiting.mLast;
		VPValue condition = null;
		VPValue early = null;
		if (term.IsInst(.BranchOnCount) || IsLaneMaskBranch(term))
		{
			let tripCount = GetVectorTripCountExpr(plan, evolution);
			let se = evolution.mSE;
			if (!se.IsKnownPredicate(.IULE, tripCount, se.GetElementCount(tripCount.mType, bestVF.Times((.)bestUF))))
				return false;
		}
		else if (term.MatchInst(.BranchOnCond, out condition) || term.MatchInst(.BranchOnTwoConds, out early, out condition))
		{
			if (!IsConditionTrueViaVFAndUF(condition, plan, bestVF, bestUF, evolution))
				return false;
		}
		else
			return false;

		let header = (VPBasicBlock)region.mEntry;
		bool canRemove = true;
		for (let phi in header.Phis)
		{
			switch (phi.mKind)
			{
			case .WidenIntOrFpInduction: canRemove &= ((VPWidenIntOrFpInductionRecipe)phi).IsCanonical;
			case .CanonicalIVPHI, .FirstOrderRecurrencePHI, .Instruction:
			default: canRemove = false;
			}
		}
		if (!canRemove)
		{
			if (term.IsInst(.BranchOnTwoConds))
			{
				term.SetOperand(1, plan.True);
				return true;
			}
			exiting.Append(new VPInstruction(.BranchOnCond, .(scope VPValue[](plan.True)), VPIRFlags(), .(), term.mLocation));
			term.EraseFromParent();
			return true;
		}

		for (let phi in header.Phis)
		{
			if (let induction = phi as VPWidenIntOrFpInductionRecipe)
				phi.ReplaceAllUsesWith(scope VPBuilder(plan.VectorPreheader).CreateTyped(.StepVector, default, induction.ScalarType));
			else
				phi.ReplaceAllUsesWith(phi.GetIncomingValue(0));
			phi.EraseFromParent();
		}
		let preheader = region.SinglePredecessor;
		let exits = scope List<VPBlock>();
		exits.AddRange(region.mSuccs);
		VPBlock.Disconnect(preheader, region);
		for (let exit in exits)
			VPBlock.Disconnect(region, exit);
		for (let block in region.mEntry.DepthFirst<VPBlock>(scope .()))
			block.mParent = null;
		VPBlock.Connect(preheader, header);
		for (let exit in exits)
			VPBlock.Connect(exiting, exit);
		if (exits.Count != 1)
			scope VPBuilder(term).CreateOp(.BranchOnCond, term.GetOperand(0));
		SimplifyRecipes(plan);
		term.EraseFromParent();
		return true;
	}

	public static void OptimizeForVFAndUF(VPlan plan, ElementCount bestVF, int bestUF, PredicatedScalarEvolution evolution)
	{
		bool isChanged = SimplifyBranchCondition(plan, bestVF, bestUF, evolution);
		isChanged |= OptimizeVectorInductionWidth(plan, bestVF, bestUF);
		// The plan is no longer right for other factors.
		if (isChanged)
			plan.SetVF(bestVF);
	}

	static void SortByDominance(List<VPRecipe> recipes, VPDominatorTree tree)
	{
		for (int i = 1; i < recipes.Count; i++)
		{
			let recipe = recipes[i];
			int j = i;
			if (tree.ProperlyDominates(recipe, recipes[0]))
				j = 0;
			else
			{
				while (tree.ProperlyDominates(recipe, recipes[j - 1]))
					j--;
			}
			recipes.RemoveAt(i);
			recipes.Insert(j, recipe);
		}
	}

	static bool SinkRecurrenceUsersAfterPrevious(VPRecipe phi, VPRecipe previous, VPDominatorTree tree)
	{
		let worklist = scope List<VPRecipe>() { phi };
		let seen = scope HashSet<VPRecipe>() { previous };
		for (int i = 0; i < worklist.Count; i++)
		{
			for (let user in worklist[i].mUsers)
			{
				// It is no recurrence if the previous value depends on the phi.
				if (user == previous)
					return false;
				if ((user is VPHeaderPHIRecipe) || !seen.Add(user) || tree.ProperlyDominates(previous, user))
					continue;
				if (CannotHoistOrSink(user))
					return false;
				worklist.Add(user);
			}
		}
		SortByDominance(worklist, tree);
		var last = previous;
		for (let recipe in worklist)
		{
			if (recipe == phi)
				continue;
			recipe.MoveAfter(last);
			last = recipe;
		}
		return true;
	}

	static bool HoistPreviousBeforeUsers(VPRecipe phi, VPRecipe previous, VPDominatorTree tree)
	{
		if (CannotHoistOrSink(previous))
			return false;
		VPRecipe hoistPoint = null;
		for (let user in phi.mUsers)
		{
			if ((hoistPoint == null) || tree.ProperlyDominates(user, hoistPoint))
				hoistPoint = user;
		}
		let visited = scope HashSet<VPRecipe>();
		bool NeedsHoisting(VPRecipe candidate)
		{
			if ((candidate == null) || !visited.Add(candidate))
				return false;
			if ((candidate.mParent.EnclosingLoopRegion == null) || (candidate is VPHeaderPHIRecipe))
				return false;
			return !tree.ProperlyDominates(candidate, hoistPoint);
		}
		if (!NeedsHoisting(previous))
			return true;
		let candidates = scope List<VPRecipe>() { previous };
		for (int i = 0; i < candidates.Count; i++)
		{
			let current = candidates[i];
			if (CannotHoistOrSink(current))
				return false;
			for (let op in current.Operands)
			{
				// The value depends on another recurrence that depends on this one.
				if (op == phi)
					return false;
				let recipe = op.DefiningRecipe;
				if (!NeedsHoisting(recipe))
					continue;
				if (recipe.NumDefinedValues != 1)
					return false;
				candidates.Add(recipe);
			}
		}
		SortByDominance(candidates, tree);
		for (let recipe in candidates)
			recipe.MoveBefore(hoistPoint);
		return true;
	}

	/// Users of a fixed order recurrence get the last lane of the previous vector followed by the lanes of this one. False if that is impossible.
	public static bool AdjustFixedOrderRecurrences(VPlan plan, VPBuilder builder)
	{
		let tree = scope VPDominatorTree(plan);
		let phis = scope List<VPFirstOrderRecurrencePHIRecipe>();
		for (let phi in plan.VectorLoopRegion.EntryBasicBlock.Phis)
		{
			if (let recurrence = phi as VPFirstOrderRecurrencePHIRecipe)
				phis.Add(recurrence);
		}
		for (let phi in phis)
		{
			var previous = phi.BackedgeRecipe;
			while ((previous != null) && (previous.mKind == .FirstOrderRecurrencePHI))
				previous = ((VPFirstOrderRecurrencePHIRecipe)previous).BackedgeRecipe;
			if (!SinkRecurrenceUsersAfterPrevious(phi, previous, tree) && !HoistPreviousBeforeUsers(phi, previous, tree))
				return false;

			let block = previous.mParent;
			if (previous is VPHeaderPHIRecipe)
				builder.SetInsertPoint(block, block.FirstNonPhi);
			else
				builder.SetInsertPoint(block, previous.mNext);
			let splice = builder.CreateOp(.FirstOrderRecurrenceSplice, phi, phi.BackedgeValue);
			phi.ReplaceAllUsesWith(splice);
			splice.SetOperand(0, phi);

			// If only one lane is active at the end, the one before it is from the previous iteration.
			let users = scope List<VPRecipe>();
			users.AddRange(splice.mUsers);
			for (let user in users)
			{
				VPValue lane = null;
				VPValue value = null;
				if (!user.MatchInst(.ExtractLane, out lane, out value) || (value != splice) || !lane.IsInst(.LastActiveLane))
					continue;
				let userBuilder = scope VPBuilder(user);
				let penultimate = userBuilder.CreateOp(.Sub, lane, plan.GetConstantInt(64, 1));
				let fromThis = userBuilder.CreateOp(.ExtractLane, penultimate, phi.BackedgeValue);
				let fromPrevious = userBuilder.CreateOp(.ExtractLastLane, phi);
				let isFirst = userBuilder.CreateICmp(.IEQ, lane, plan.GetConstantInt(64, 0));
				user.ReplaceAllUsesWith(userBuilder.CreateSelect(isFirst, fromPrevious, fromThis));
			}
		}
		return true;
	}

	/// The order of the operations of a reduction changes, so they may wrap now.
	public static void ClearReductionWrapFlags(VPlan plan)
	{
		for (let phi in plan.VectorLoopRegion.EntryBasicBlock.Phis)
		{
			let reduction = phi as VPReductionPHIRecipe;
			if (reduction == null)
				continue;
			switch (reduction.mRecurKind)
			{
			case .Add, .Mul, .Sub, .AddChainWithSubs:
			default: continue;
			}
			for (let user in CollectUsersRecursively(reduction, scope:: .()))
			{
				if (user.HasIRFlags)
					user.mFlags.DropPoisonGeneratingFlags();
			}
		}
	}

	static bool CanEliminate(VPRecipe recipe)
	{
		switch (recipe.mKind)
		{
		case .Instruction, .Widen, .WidenCast, .WidenGEP, .Replicate:
			// Their indices are no operands.
			if ((recipe.mOpcode == .InsertValue) || (recipe.mOpcode == .ExtractValue))
				return false;
		case .WidenIntrinsic, .VectorPointer, .PredInstPHI:
		default: return false;
		}
		return !recipe.MayReadMemory;
	}

	static IRType GetGEPSourceElementType(VPRecipe recipe)
	{
		switch (recipe.mKind)
		{
		case .Replicate: return (recipe.mUnderlying as GetElementPtrInst)?.mSourceType;
		case .VectorPointer: return ((VPVectorPointerRecipe)recipe).mSourceType;
		case .WidenGEP: return ((VPWidenGEPRecipe)recipe).mSourceType;
		default: return null;
		}
	}

	static bool AreEqual(VPRecipe a, VPRecipe b, VPTypeAnalysis types)
	{
		if ((a.mKind != b.mKind) || (a.mOpcode != b.mOpcode) || (a.NumOperands != b.NumOperands))
			return false;
		if ((a.mKind == .WidenIntrinsic) && (((VPWidenIntrinsicRecipe)a).mIntrinsic != ((VPWidenIntrinsicRecipe)b).mIntrinsic))
			return false;
		for (int i < a.NumOperands)
		{
			if (a.GetOperand(i) != b.GetOperand(i))
				return false;
		}
		if ((GetGEPSourceElementType(a) != GetGEPSourceElementType(b)) || (VPUtils.IsSingleScalar(a) != VPUtils.IsSingleScalar(b)))
			return false;
		if (a.HasIRFlags && a.mFlags.HasPredicate && (a.mFlags.mPredicate != b.mFlags.mPredicate))
			return false;
		// What is in a replicate region depends on its condition.
		if ((((a.Region != null) && a.Region.mIsReplicator) || ((b.Region != null) && b.Region.mIsReplicator)) && (a.mParent != b.mParent))
			return false;
		return types.Infer(a) == types.Infer(b);
	}

	public static void CSE(VPlan plan)
	{
		let tree = scope VPDominatorTree(plan);
		let types = scope VPTypeAnalysis(plan);
		let known = scope Dictionary<int, List<VPRecipe>>();
		defer
		{
			for (let list in known.Values)
				delete list;
		}
		for (let block in plan.mEntry.DepthFirstDeep<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.Recipes)
			{
				if (!recipe.IsSingleDefKind || !CanEliminate(recipe))
					continue;
				int hash = (int)recipe.mKind * 31 + (int)recipe.mOpcode;
				for (let op in recipe.Operands)
					hash = hash &* 31 &+ ((int)Internal.UnsafeCastToPtr(op) >> 4);
				List<VPRecipe> list;
				if (!known.TryGetValue(hash, out list))
				{
					list = new .();
					known[hash] = list;
				}
				VPRecipe first = null;
				for (let other in list)
				{
					if (AreEqual(recipe, other, types))
					{
						first = other;
						break;
					}
				}
				if (first == null)
				{
					list.Add(recipe);
					continue;
				}
				if (!tree.Dominates(first.mParent, block))
					continue;
				if (first.HasIRFlags)
					first.mFlags.Intersect(recipe.mFlags);
				recipe.ReplaceAllUsesWith(first);
			}
		}
	}

	static void LICM(VPlan plan)
	{
		let preheader = plan.VectorPreheader;
		for (let block in plan.VectorLoopRegion.mEntry.DepthFirst<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.Recipes)
			{
				if (CannotHoistOrSink(recipe))
					continue;
				bool isInvariant = true;
				for (let op in recipe.Operands)
					isInvariant &= op.IsDefinedOutsideLoopRegions;
				if (isInvariant)
					recipe.MoveBefore(preheader, null);
			}
		}
	}

	/// Computes with as few bits as the results need, between truncations and extensions.
	public static void TruncateToMinimalBitwidths(VPlan plan, Dictionary<Instruction, uint64> minWidths)
	{
		if (plan.HasScalarVFOnly)
			return;
		let truncs = scope Dictionary<VPValue, VPWidenCastRecipe>();
		let types = scope VPTypeAnalysis(plan);
		for (let block in plan.VectorLoopRegion.DepthFirstDeep<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.Recipes)
			{
				switch (recipe.mKind)
				{
				// Scalars keep their type, and casts are simplified elsewhere.
				case .Widen, .WidenLoad, .WidenIntrinsic:
				default: continue;
				}
				let inst = recipe.mUnderlying as Instruction;
				uint64 width = default;
				if ((inst == null) || !minWidths.TryGetValue(inst, out width) || (width == 0))
					continue;
				let oldType = types.Infer(recipe);
				let newType = plan.Context.GetInt((int)width);
				// Wrapping is no longer undefined.
				if (recipe.HasIRFlags)
					recipe.mFlags.DropPoisonGeneratingFlags();
				if ((oldType.ScalarSizeInBits != (int)width) && !recipe.IsOp(.ICmp, 2))
				{
					let extend = new VPWidenCastRecipe(.ZExt, recipe, oldType);
					extend.InsertAfter(recipe);
					recipe.ReplaceAllUsesWith(extend);
					extend.SetOperand(0, recipe);
				}
				if (recipe.mKind != .Widen)
					continue;
				for (int i = recipe.IsOp(.Select, 3) ? 1 : 0; i < recipe.NumOperands; i++)
				{
					let op = recipe.GetOperand(i);
					if (types.Infer(op).ScalarSizeInBits == (int)width)
						continue;
					VPWidenCastRecipe trunc;
					if (!truncs.TryGetValue(op, out trunc))
					{
						let builder = scope VPBuilder(recipe);
						if (op.mKind == .IRValue)
							builder.SetInsertPoint(plan.VectorPreheader);
						trunc = builder.CreateWidenCast(.Trunc, op, newType);
						truncs[op] = trunc;
					}
					recipe.SetOperand(i, trunc);
				}
			}
		}
	}

	public static void RemoveBranchOnConst(VPlan plan)
	{
		for (let block in plan.mEntry.DepthFirst<VPBasicBlock>(scope .()))
		{
			VPValue condition = null;
			if (block.IsEmpty || !block.mLast.MatchInst(.BranchOnCond, out condition) || (!condition.IsTrue && !condition.IsFalse))
				continue;
			let removed = (VPBasicBlock)block.mSuccs[condition.IsTrue ? 1 : 0];
			for (let phi in removed.Phis)
				phi.RemoveIncomingValueFor(block);
			VPBlock.Disconnect(block, removed);
			block.mLast.EraseFromParent();
		}
	}

	public static void Optimize(VPlan plan)
	{
		RemoveRedundantCanonicalIVs(plan);
		RemoveRedundantInductionCasts(plan);
		SimplifyRecipes(plan);
		RemoveDeadRecipes(plan);
		SimplifyBlends(plan);
		LegalizeAndOptimizeInductions(plan);
		NarrowToSingleScalarRecipes(plan);
		RemoveRedundantExpandSCEVRecipes(plan);
		SimplifyRecipes(plan);
		RemoveBranchOnConst(plan);
		RemoveDeadRecipes(plan);
		CreateAndOptimizeReplicateRegions(plan);
		HoistInvariantLoads(plan);
		MergeBlocksIntoPredecessors(plan);
		LICM(plan);
	}
}
