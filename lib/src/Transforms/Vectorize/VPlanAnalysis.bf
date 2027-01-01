// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VPlanAnalysis.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Vectorize;

/// Finds the types of values, always those of one lane.
class VPTypeAnalysis
{
	Dictionary<VPValue, IRType> mTypes = new .() ~ delete _;
	IRType mCanonicalIVType;
	Context mContext;

	public this(VPlan plan)
	{
		mContext = plan.Context;
		if (let region = plan.VectorLoopRegion)
		{
			if (let canonical = region.EntryBasicBlock.mFirst as VPCanonicalIVPHIRecipe)
			{
				mCanonicalIVType = canonical.ScalarType;
				return;
			}
		}
		if (let count = plan.mTripCount as VPIRValue)
			mCanonicalIVType = count.Type;
		else
			mCanonicalIVType = ((VPExpandSCEVRecipe)plan.mTripCount).mExpr.mType;
	}

	public this(IRType canonicalIVType)
	{
		mContext = canonicalIVType.mContext;
		mCanonicalIVType = canonicalIVType;
	}

	IRType OfInstruction(VPInstruction inst)
	{
		if (inst.IsWithType)
			return inst.mResultType;
		if (inst.mOpcode.IsBinaryOp || inst.mOpcode.IsUnaryOp)
			return Infer(inst.GetOperand(0));
		switch (inst.mOpcode)
		{
		case .ExtractElement, .Freeze, .PHI, .Broadcast, .ComputeFindIVResult, .ComputeReductionResult, .ExtractLastLane, .ExtractPenultimateElement,
			.ExtractLastPart, .PtrAdd, .WidePtrAdd, .ReductionStartVector, .ResumeForEpilogue, .Reverse, .FirstOrderRecurrenceSplice, .Not,
			.CalculateTripCountMinusVF, .CanonicalIVIncrementForPart, .AnyOf, .BuildStructVector, .BuildVector, .Unpack:
			return Infer(inst.GetOperand(0));
		case .Select, .ComputeAnyOfResult, .ExtractLane: return Infer(inst.GetOperand(1));
		case .ICmp, .FCmp, .ActiveLaneMask, .LogicalAnd: return mContext.Int1Type;
		case .ExplicitVectorLength: return mContext.Int32Type;
		case .FirstActiveLane, .LastActiveLane: return mContext.Int64Type;
		case .BranchOnCond, .BranchOnTwoConds, .BranchOnCount: return mContext.VoidType;
		default: Runtime.FatalError(scope $"loop-vectorize: no type for the plan instruction {inst.mOpcode}");
		}
	}

	IRType OfWiden(VPRecipe recipe)
	{
		if (recipe.mOpcode.IsBinaryOp)
			return Infer(recipe.GetOperand(0));
		switch (recipe.mOpcode)
		{
		case .ICmp, .FCmp: return mContext.Int1Type;
		case .FNeg, .Freeze: return Infer(recipe.GetOperand(0));
		case .ExtractValue: return Infer(recipe.GetOperand(0)).mContained[(int)((ConstantInt)recipe.GetOperand(1).LiveInIRValue).ZExtValue];
		case .Select: return Infer(recipe.GetOperand(1));
		default: Runtime.FatalError(scope $"loop-vectorize: no type for the widened {recipe.mOpcode}");
		}
	}

	IRType OfReplicate(VPReplicateRecipe recipe)
	{
		if (recipe.mOpcode.IsBinaryOp)
			return Infer(recipe.GetOperand(0));
		if (recipe.mOpcode.IsCast)
			return recipe.UnderlyingInstr.mType;
		switch (recipe.mOpcode)
		{
		case .Call: return ((IRFunction)recipe.GetOperand(recipe.NumOperands - (recipe.mIsPredicated ? 2 : 1)).LiveInIRValue).ReturnType;
		case .Select: return Infer(recipe.GetOperand(1));
		case .ICmp, .FCmp: return mContext.Int1Type;
		case .Alloca, .ExtractValue, .Load: return recipe.UnderlyingInstr.mType;
		case .Freeze, .FNeg, .GetElementPtr: return Infer(recipe.GetOperand(0));
		case .Store: return mContext.VoidType;
		default: Runtime.FatalError(scope $"loop-vectorize: no type for the replicated {recipe.mOpcode}");
		}
	}

	public IRType Infer(VPValue value)
	{
		if (let type = value as VPIRValue)
			return type.Type;
		// The trip counts and the like
		if (value.mKind == .Symbolic)
			return mCanonicalIVType;
		if (mTypes.TryGetValue(value, let known))
			return known;
		IRType type = null;
		switch (value.mKind)
		{
		case .Member: type = value.mUnderlying.mType;
		case .WidenIntOrFpInduction: type = ((VPWidenIntOrFpInductionRecipe)value).ScalarType;
		case .DerivedIV: type = ((VPDerivedIVRecipe)value).ScalarType;
		case .Instruction: type = OfInstruction((VPInstruction)value);
		case .WidenIntrinsic: type = ((VPWidenIntrinsicRecipe)value).mResultType;
		case .WidenCast: type = ((VPWidenCastRecipe)value).mResultType;
		case .Widen: type = OfWiden((VPRecipe)value);
		case .Replicate: type = OfReplicate((VPReplicateRecipe)value);
		case .WidenCall: type = value.mUnderlying.mType;
		case .WidenLoad: type = ((VPWidenLoadRecipe)value).mIngredient.mType;
		case .ExpandSCEV: type = ((VPExpandSCEVRecipe)value).mExpr.mType;
		case .Expression: type = Infer(((VPExpressionRecipe)value).OperandOfResultType);
		default: type = Infer(((VPRecipe)value).GetOperand(0));
		}
		mTypes[value] = type;
		return type;
	}
}

/// How many registers of each class a loop needs
class VPRegisterUsage
{
	/// Values from outside
	public Dictionary<int, int> mLoopInvariantRegs = new .() ~ delete _;
	/// The most that are live at the same time
	public Dictionary<int, int> mMaxLocalUsers = new .() ~ delete _;

	public bool ExceedsMaxNumRegs(TargetTransformInfo target, int overrideMaxNumRegs)
	{
		for (let (registerClass, count) in mMaxLocalUsers)
		{
			if (count > ((overrideMaxNumRegs > 0) ? overrideMaxNumRegs : target.GetNumberOfRegisters(registerClass)))
				return true;
		}
		return false;
	}
}

static class VPlanAnalysis
{
	/// Recipes that are only there for assumptions
	public static void CollectEphemeralRecipes(VPlan plan, HashSet<VPRecipe> ephemeral)
	{
		let worklist = scope List<VPRecipe>();
		for (let block in plan.VectorLoopRegion.mEntry.DepthFirstDeep<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.Recipes)
			{
				if ((recipe.mKind != .Replicate) || !recipe.IsIntrinsic(.Assume))
					continue;
				worklist.Add(recipe);
				ephemeral.Add(recipe);
			}
		}
		while (!worklist.IsEmpty)
		{
			let current = worklist.PopBack();
			Operands: for (let operand in current.Operands)
			{
				let recipe = operand.DefiningRecipe;
				if ((recipe == null) || recipe.MayHaveSideEffects || ephemeral.Contains(recipe))
					continue;
				for (let user in operand.mUsers)
				{
					if (!ephemeral.Contains(user))
						continue Operands;
				}
				ephemeral.Add(recipe);
				worklist.Add(recipe);
			}
		}
	}

	/// For each of the numbers of lanes, by looking at the recipes as a sequence. The caller owns the results.
	public static void CalculateRegisterUsage(VPlan plan, Span<ElementCount> counts, TargetTransformInfo target, HashSet<Value> valuesToIgnore,
		List<VPRegisterUsage> results)
	{
		let recipes = scope List<VPRecipe>();
		// After which recipe a value is not used any more
		let endPoints = scope Dictionary<VPValue, int>();
		let invariants = scope List<VPValue>() { plan.mVectorTripCount };
		let region = plan.VectorLoopRegion;
		for (let block in region.ReversePostOrderDeep<VPBasicBlock>(scope .()))
		{
			if (block.mParent == null)
				break;
			for (let recipe in block.Recipes)
			{
				recipes.Add(recipe);
				for (let operand in recipe.Operands)
				{
					if (operand.DefiningRecipe != null)
						endPoints[operand] = recipes.Count;
					else if ((operand.mKind == .IRValue) && (operand.mUnderlying is Instruction) && !invariants.Contains(operand))
						invariants.Add(operand);
				}
			}
			if (block == region.mExiting)
			{
				// Their increment will be here.
				for (let phi in region.EntryBasicBlock.Phis)
				{
					if (phi.mKind == .WidenIntOrFpInduction)
						endPoints[phi] = recipes.Count;
				}
			}
		}
		let ends = scope List<VPValue>[recipes.Count + 1];
		for (let (value, end) in endPoints)
		{
			if (ends[end] == null)
				ends[end] = scope:: .();
			ends[end].Add(value);
		}

		let open = scope List<VPValue>();
		let types = scope VPTypeAnalysis(plan);
		int GetRegUsage(IRType type, ElementCount count) =>
			VectorUtils.IsValidElementType(type) ? target.GetRegUsageForType(type.mContext.GetVector(type, count.mCount, count.mScalable)) : 0;
		for (let count in counts)
			results.Add(new .());
		let usage = scope Dictionary<int, int>();
		void Add(Dictionary<int, int> map, int key, int number)
		{
			map.TryGetValue(key, var before);
			map[key] = before + number;
		}
		for (int index < recipes.Count)
		{
			let recipe = recipes[index];
			if (ends[index] != null)
			{
				for (let value in ends[index])
					open.Remove(value);
			}
			bool isUsed = false;
			for (int i < recipe.NumDefinedValues)
				isUsed |= endPoints.ContainsKey(recipe.GetDefinedValue(i));
			if (!isUsed && !recipe.MayHaveSideEffects)
				continue;
			if (recipe.IsSingleDefKind && (recipe.mUnderlying != null) && valuesToIgnore.Contains(recipe.mUnderlying))
				continue;
			for (int i < counts.Length)
			{
				let count = counts[i];
				usage.Clear();
				for (let value in open)
				{
					switch (value.mKind)
					{
					case .VectorPointer, .VectorEndPointer, .BranchOnMask: continue;
					default:
					}
					if (value.IsInst(.ExtractLastPart))
						continue;
					bool isScalar = count.IsScalar;
					switch (value.mKind)
					{
					case .CanonicalIVPHI, .Replicate, .DerivedIV, .ScalarIVSteps: isScalar = true;
					case .Instruction: isScalar |= VPUtils.OnlyScalarValuesUsed(value);
					case .ReductionPHI: isScalar |= ((VPReductionPHIRecipe)value).IsInLoop;
					default:
					}
					let type = types.Infer(value);
					if (isScalar)
						Add(usage, target.GetRegisterClassForType(false, type), 1);
					else
					{
						let scale = VPUtils.GetVFScaleFactor(value.DefiningRecipe);
						Add(usage, target.GetRegisterClassForType(true, type), GetRegUsage(type, (scale > 1) ? count.DividedBy(scale) : count));
					}
				}
				let max = results[i].mMaxLocalUsers;
				for (let (registerClass, number) in usage)
				{
					max.TryGetValue(registerClass, var before);
					max[registerClass] = Math.Max(before, number);
				}
			}
			for (int i < recipe.NumDefinedValues)
			{
				let value = recipe.GetDefinedValue(i);
				if (endPoints.ContainsKey(value))
					open.Add(value);
			}
		}

		// Unrolling does not multiply the values from outside.
		for (int i < counts.Length)
		{
			for (let value in invariants)
			{
				let count = VPUtils.OnlyScalarValuesUsed(value) ? ElementCount.GetFixed(1) : counts[i];
				let type = types.Infer(value);
				Add(results[i].mLoopInvariantRegs, target.GetRegisterClassForType(count.IsVector, type), GetRegUsage(type, count));
			}
		}
	}
}
