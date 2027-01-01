// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VPlanUnroll.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Vectorize;

/// Copies the recipes of a plan for each part.
class VPUnroller
{
	VPlan mPlan;
	int mCount;
	VPTypeAnalysis mTypes ~ delete _;
	HashSet<VPRecipe> mSkipped = new .() ~ delete _;
	/// For a value of part 0 those of the parts from 1
	Dictionary<VPValue, List<VPValue>> mParts = new .() ~ DeleteDictionaryAndValues!(_);

	public this(VPlan plan, int count)
	{
		mPlan = plan;
		mCount = count;
		mTypes = new .(plan);
	}

	VPValue PartNumber(int part) => mPlan.GetConstantInt(mPlan.VectorLoopRegion.CanonicalIVType, (uint64)part);

	public bool Contains(VPValue value) => mParts.ContainsKey(value);

	VPValue GetPart(VPValue value, int part) => ((part == 0) || value.IsLiveIn) ? value : mParts[value][part - 1];

	List<VPValue> PartsOf(VPValue value)
	{
		if (!mParts.TryGetValue(value, var list))
		{
			list = new .();
			mParts[value] = list;
		}
		return list;
	}

	void AddPart(VPRecipe original, VPRecipe copy)
	{
		for (int i < original.NumDefinedValues)
			PartsOf(original.GetDefinedValue(i)).Add(copy.GetDefinedValue(i));
	}

	void AddUniform(VPRecipe recipe)
	{
		let list = PartsOf(recipe);
		for (int i < mCount)
			list.Add(recipe);
	}

	public void RemapOperand(VPRecipe recipe, int index, int part) => recipe.SetOperand(index, GetPart(recipe.GetOperand(index), part));

	public void RemapOperands(VPRecipe recipe, int part)
	{
		for (int i < recipe.NumOperands)
			RemapOperand(recipe, i, part);
	}

	void UnrollReplicateRegion(VPRegionBlock region)
	{
		let position = region.SingleSuccessor;
		for (int part = 1; part < mCount; part++)
		{
			let copy = (VPRegionBlock)region.Clone();
			copy.InsertBefore(position);
			let copies = copy.mEntry.DepthFirst<VPBasicBlock>(scope .());
			let originals = region.mEntry.DepthFirst<VPBasicBlock>(scope .());
			for (int i < copies.Count)
			{
				var original = originals[i].mFirst;
				for (let recipe in copies[i].Recipes)
				{
					RemapOperands(recipe, part);
					if (recipe.mKind == .ScalarIVSteps)
						recipe.AddOperand(PartNumber(part));
					AddPart(original, recipe);
					original = original.mNext;
				}
			}
		}
	}

	/// The values of later parts are made by additions, the last of which also gives the value for the next iteration.
	void UnrollInduction(VPWidenInductionRecipe induction, VPRecipe position)
	{
		let type = mTypes.Infer(induction);
		let binOp = VPlanTransforms.FPOperator(induction.mDescriptor.mInductionBinOp);
		VPIRFlags flags = default;
		if (binOp != null)
			flags = VPIRFlags(FastMathFlags(binOp.mFlags));
		let scalarStep = induction.StepValue;
		let builder = scope VPBuilder((VPBasicBlock)induction.mParent.EnclosingLoopRegion.SinglePredecessor);
		let step = builder.CreateTyped(.WideIVStep, .(scope VPValue[](mPlan.mVF, scalarStep)), type.IsPointer ? mTypes.Infer(scalarStep) : type, flags,
			induction.mLocation);
		mSkipped.Add(step);

		VPValue previous = induction;
		builder.SetInsertPoint(induction.mParent, position);
		VPOpcode opcode = .Add;
		if (type.IsPointer)
			opcode = .WidePtrAdd;
		else if (type.IsFloatingPoint)
			opcode = VPOpcode.Of(induction.mDescriptor.InductionOpcode.Value);
		for (int part = 1; part < mCount; part++)
		{
			let name = scope String("step.add");
			if (part > 1)
				name.AppendF($".{part}");
			let add = builder.CreateNaryOp(opcode, .(scope VPValue[](previous, step)), flags, induction.mLocation, name);
			mSkipped.Add(add);
			AddPart(induction, add);
			previous = add;
		}
		induction.AddOperand(step);
		induction.AddOperand(previous);
	}

	void UnrollHeaderPhi(VPHeaderPHIRecipe phi, VPRecipe position)
	{
		// One value goes through the phi of a recurrence regardless of the number of parts.
		if (phi.mKind == .FirstOrderRecurrencePHI)
			return;
		if (let induction = phi as VPWidenInductionRecipe)
		{
			UnrollInduction(induction, position);
			return;
		}
		let reduction = phi as VPReductionPHIRecipe;
		if ((reduction != null) && reduction.IsOrdered)
			return;
		let next = phi.mNext;
		for (int part = 1; part < mCount; part++)
		{
			let copy = phi.Clone();
			copy.InsertBefore(phi.mParent, next);
			AddPart(phi, copy);
			if (reduction == null)
				continue;
			// Later parts start with the identity.
			let start = reduction.StartValue.DefiningRecipe;
			if (start?.mKind == .Instruction)
			{
				if (part != 1)
					continue;
				VPValue identity = null;
				if (start.GetOperand(2).IsIntConstant(1))
					identity = start.GetOperand(1);
				else
				{
					let clone = start.Clone();
					clone.SetOperand(0, clone.GetOperand(1));
					clone.InsertAfter(start);
					identity = clone;
				}
				let parts = mParts[start];
				for (int i < mCount - 1)
					parts[i] = identity;
			}
			copy.AddOperand(PartNumber(part));
		}
	}

	void UnrollRecipe(VPRecipe recipe)
	{
		if (recipe.IsInst(.BranchOnCond) || recipe.IsInst(.BranchOnCount))
			return;
		if ((recipe.mKind == .Instruction) && VPUtils.OnlyFirstPartUsed(recipe))
		{
			AddUniform(recipe);
			return;
		}
		if (recipe.mKind == .Replicate)
		{
			// Only the last part of stores to one address matters.
			if ((recipe.mOpcode == .Store) && recipe.GetOperand(1).IsDefinedOutsideLoopRegions)
			{
				RemapOperands(recipe, mCount - 1);
				return;
			}
			if (recipe.IsIntrinsic(.ExperimentalNoaliasScopeDecl))
			{
				AddUniform(recipe);
				return;
			}
		}
		let next = recipe.mNext;
		for (int part = 1; part < mCount; part++)
		{
			let copy = recipe.Clone();
			copy.InsertBefore(recipe.mParent, next);
			AddPart(recipe, copy);
			VPValue a = null;
			VPValue b = null;
			if (recipe.MatchInst(.FirstOrderRecurrenceSplice, out a, out b))
			{
				copy.SetOperand(0, GetPart(b, part - 1));
				copy.SetOperand(1, GetPart(b, part));
				continue;
			}
			if (recipe.mKind == .VectorPointer)
			{
				let builder = scope VPBuilder(recipe);
				let type = mPlan.mScalarHeader.mBlock.DataLayout.GetIndexType(mTypes.Infer(recipe));
				let lanes = builder.CreateScalarZExtOrTrunc(mPlan.mVF, type, mTypes.Infer(mPlan.mVF), null);
				let offset = builder.CreateOverflowingOp(.Mul, lanes, mPlan.GetConstantInt(type, (uint64)part), true, true);
				copy.SetOperand(0, recipe.GetOperand(0));
				copy.AddOperand(offset);
				continue;
			}
			if (recipe.mKind == .Reduction)
			{
				// The parts of an ordered reduction follow each other.
				let phi = recipe.GetOperand(0) as VPReductionPHIRecipe;
				if ((phi != null) && phi.IsOrdered)
				{
					let parts = PartsOf(phi);
					if (part == 1)
					{
						parts.Clear();
						parts.Add(recipe);
					}
					parts.Add(copy);
					phi.SetOperand(1, copy);
				}
			}
			RemapOperands(copy, part);
			if ((recipe.mKind == .ScalarIVSteps) || (recipe.mKind == .WidenCanonicalIV) || (recipe.mKind == .VectorEndPointer) ||
				recipe.IsInst(.CanonicalIVIncrementForPart))
				copy.AddOperand(PartNumber(part));
			if (recipe.mKind == .VectorEndPointer)
				copy.SetOperand(0, recipe.GetOperand(0));
		}
	}

	/// The operand whose parts are all combined by one recipe
	static bool MatchCombining(VPRecipe recipe, out VPValue value)
	{
		value = null;
		if (recipe.mKind != .Instruction)
			return false;
		int count;
		switch (recipe.mOpcode)
		{
		case .AnyOf, .FirstActiveLane, .LastActiveLane: count = 1;
		case .ComputeReductionResult, .ExtractLane: count = 2;
		case .ComputeAnyOfResult: count = 3;
		case .ComputeFindIVResult: count = 4;
		default: return false;
		}
		if (recipe.NumOperands != count)
			return false;
		value = recipe.LastOperand;
		return true;
	}

	public void UnrollBlock(VPBlock block)
	{
		if (let region = block as VPRegionBlock)
		{
			if (region.mIsReplicator)
			{
				UnrollReplicateRegion(region);
				return;
			}
			for (let inner in region.mEntry.ReversePostOrder<VPBlock>(scope .()))
				UnrollBlock(inner);
			return;
		}
		let basicBlock = (VPBasicBlock)block;
		let position = basicBlock.FirstNonPhi;
		for (let recipe in basicBlock.Recipes)
		{
			if (mSkipped.Contains(recipe) || (recipe.mKind == .IRInstruction))
				continue;
			VPValue op = null;
			if (MatchCombining(recipe, out op))
			{
				AddUniform(recipe);
				for (int part = 1; part < mCount; part++)
					recipe.AddOperand(GetPart(op, part));
				continue;
			}
			if (mPlan.HasScalarVFOnly && (recipe.MatchInst(.ExtractLastPart, out op) || recipe.MatchInst(.ExtractPenultimateElement, out op)))
			{
				recipe.ReplaceAllUsesWith(GetPart(op, recipe.IsInst(.ExtractPenultimateElement) ? mCount - 2 : mCount - 1));
				continue;
			}
			VPValue lastPart = null;
			if ((recipe.MatchInst(.ExtractLastLane, out lastPart) && lastPart.MatchInst(.ExtractLastPart, out op)) ||
				recipe.MatchInst(.ExtractPenultimateElement, out op))
			{
				AddUniform(recipe);
				recipe.SetOperand(0, GetPart(op, mCount - 1));
				continue;
			}
			if (recipe.IsSingleDefKind && VPUtils.IsUniformAcrossVFsAndUFs(recipe))
			{
				AddUniform(recipe);
				continue;
			}
			if (let phi = recipe as VPHeaderPHIRecipe)
				UnrollHeaderPhi(phi, position);
			else
				UnrollRecipe(recipe);
		}
	}
}

extension VPlanTransforms
{
	static void RemoveIncrementsOfFirstPart(VPlan plan)
	{
		for (let block in plan.mEntry.DepthFirstDeep<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.Recipes)
			{
				if (!recipe.IsInst(.CanonicalIVIncrementForPart) || (recipe.NumOperands != 1))
					continue;
				recipe.ReplaceAllUsesWith(recipe.GetOperand(0));
				recipe.EraseFromParent();
			}
		}
	}

	public static void UnrollByUF(VPlan plan, int count)
	{
		plan.SetUF(count);
		defer { RemoveIncrementsOfFirstPart(plan); }
		if (count == 1)
			return;
		let unroller = scope VPUnroller(plan, count);
		for (let block in plan.mEntry.ReversePostOrder<VPBlock>(scope .()))
			unroller.UnrollBlock(block);

		// The copies of a phi are just behind it, and need the values of their part from the latch.
		int part = 1;
		for (let phi in plan.VectorLoopRegion.EntryBasicBlock.Phis)
		{
			if (phi.mKind == .FirstOrderRecurrencePHI)
				unroller.RemapOperand(phi, 1, count - 1);
			else if (unroller.Contains(phi))
				part = 1;
			else
				unroller.RemapOperands(phi, part++);
		}
		RemoveDeadRecipes(plan);
	}

	static VPRecipe CloneForLane(VPlan plan, VPBuilder builder, IRType indexType, VPRecipe recipe, int lane, Dictionary<VPValue, List<VPValue>> lanes)
	{
		let ops = scope List<VPValue>();
		for (let op in recipe.Operands)
		{
			if (lanes.TryGetValue(op, let known))
				ops.Add(known[lane]);
			else if (VPUtils.IsSingleScalar(op))
				ops.Add(op);
			else if (op.IsInst(.BuildVector))
				ops.Add(op.DefiningRecipe.GetOperand(lane));
			else
				ops.Add(builder.CreateOp(.ExtractElement, op, plan.GetConstantInt(indexType, (uint64)lane)));
		}
		VPRecipe result = null;
		if (recipe.mKind == .Replicate)
			result = new VPReplicateRecipe(recipe.UnderlyingInstr, ops, true, null, recipe.mFlags, recipe.mMetadata, recipe.mLocation);
		else
		{
			result = recipe.Clone();
			for (int i < ops.Count)
				result.SetOperand(i, ops[i]);
		}
		result.InsertBefore(recipe);
		return result;
	}

	/// Replaces recipes that compute each lane on its own by one scalar recipe per lane, except for those in replicate regions.
	public static void ReplicateByVF(VPlan plan, ElementCount count)
	{
		let indexType = plan.Context.Int32Type;
		let lanes = scope Dictionary<VPValue, List<VPValue>>();
		defer
		{
			for (let list in lanes.Values)
				delete list;
		}
		let dead = scope List<VPRecipe>();
		let blocks = plan.mEntry.DepthFirst<VPBasicBlock>(scope .());
		blocks.AddRange(plan.VectorLoopRegion.mEntry.DepthFirst<VPBasicBlock>(scope .()));
		for (let block in blocks)
		{
			for (let recipe in block.Recipes)
			{
				bool isUnpack = recipe.IsInst(.Unpack);
				if (let replicate = recipe as VPReplicateRecipe)
				{
					if (replicate.mIsSingleScalar)
						continue;
				}
				else if (let inst = recipe as VPInstruction)
				{
					if (!isUnpack && !inst.DoesGeneratePerAllLanes)
						continue;
				}
				else
					continue;

				let builder = scope VPBuilder(recipe);
				VPValue ForLane(int lane)
				{
					if (!isUnpack)
						return CloneForLane(plan, builder, indexType, recipe, lane, lanes);
					let op = recipe.GetOperand(0);
					if (lanes.TryGetValue(op, let known))
						return known[lane];
					return builder.CreateOp(.ExtractElement, op, plan.GetConstantInt(indexType, (uint64)lane));
				}
				if (recipe.mUsers.IsEmpty)
				{
					for (int lane < (int)count.mCount)
						ForLane(lane);
					recipe.EraseFromParent();
					continue;
				}
				let values = new List<VPValue>();
				for (int lane < (int)count.mCount)
					values.Add(ForLane(lane));
				lanes[recipe] = values;
				recipe.ReplaceUsesWithIf(values[0], scope [&] (user, index) => user.UsesFirstLaneOnly(recipe));
				let users = scope List<VPRecipe>();
				users.AddRange(recipe.mUsers);
				for (let user in users)
				{
					if (!user.IsInst(.BuildVector) && !user.IsInst(.BuildStructVector))
						continue;
					user.SetOperand(0, values[0]);
					for (int i = 1; i < values.Count; i++)
						user.AddOperand(values[i]);
				}
				dead.Add(recipe);
			}
		}
		for (int i = dead.Count - 1; i >= 0; i--)
			dead[i].EraseFromParent();
	}
}
