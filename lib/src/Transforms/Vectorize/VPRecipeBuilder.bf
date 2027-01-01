// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VPRecipeBuilder.h and of VPRecipeBuilder in llvm/lib/Transforms/Vectorize/LoopVectorize.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Vectorize;

/// Turns the instructions of a plan into recipes that do the work of several iterations, as the cost model decided. Partial reductions are never made, since no
/// supported target has them.
class VPRecipeBuilder
{
	VPlan mPlan;
	LoopVectorizationLegality mLegal;
	LoopVectorizationCostModel mModel;
	VPBuilder mBuilder;
	Dictionary<VPBasicBlock, VPValue> mBlockMasks;
	Dictionary<Instruction, VPRecipe> mRecipes = new .() ~ delete _;

	public this(VPlan plan, LoopVectorizationLegality legal, LoopVectorizationCostModel model, VPBuilder builder, Dictionary<VPBasicBlock, VPValue> blockMasks)
	{
		mPlan = plan;
		mLegal = legal;
		mModel = model;
		mBuilder = builder;
		mBlockMasks = blockMasks;
	}

	public void SetRecipe(Instruction inst, VPRecipe recipe) => mRecipes[inst] = recipe;
	public VPRecipe GetRecipe(Instruction inst) => mRecipes[inst];

	/// Null if all lanes are active.
	public VPValue GetBlockInMask(VPBasicBlock block) => mBlockMasks.TryGetValue(block, let mask) ? mask : null;

	public void UpdateBlockMasks(Dictionary<VPValue, VPValue> replaced)
	{
		for (let block in scope List<VPBasicBlock>(mBlockMasks.Keys))
		{
			let mask = mBlockMasks[block];
			if (mask == null)
				continue;
			if (!replaced.TryGetValue(mask, let replacement))
				continue;
			mask.ReplaceAllUsesWith(replacement);
			mBlockMasks[block] = replacement;
		}
	}

	VPRecipe TryToWidenMemory(VPInstruction recipe, ref VFRange range)
	{
		let inst = (MemoryInst)recipe.UnderlyingInstr;
		let isWidened = range.Decide(scope (count) =>
			{
				let decision = mModel.GetWidening(inst, count);
				if (decision == .Interleave)
					return true;
				if (mModel.IsScalarAfterVectorization(inst, count) || mModel.IsProfitableToScalarize(inst, count))
					return false;
				return decision != .Scalarize;
			});
		if (!isWidened)
			return null;
		let mask = mLegal.IsMaskRequired(inst) ? GetBlockInMask(mBuilder.mBlock) : null;
		let decision = mModel.GetWidening(inst, range.mStart);
		let isReverse = decision == .WidenReverse;
		let isConsecutive = isReverse || (decision == .Widen);
		let isLoad = inst.mOpcode == .Load;
		var pointer = recipe.GetOperand(isLoad ? 0 : 1);
		if (isConsecutive)
		{
			let gep = pointer.mUnderlying.StripPointerCasts() as GetElementPtrInst;
			GEPNoWrapFlags flags = (gep != null) ? .(gep.mFlags) : .();
			if (isReverse)
			{
				// With a folded tail, there may be an address that the scalar loop does not compute.
				flags = mModel.FoldsTail ? .() : flags.WithoutNoUnsignedWrap();
				pointer = mBuilder.Insert(new VPVectorEndPointerRecipe(pointer, mPlan.mVF, inst.AccessType, -1, flags, recipe.mLocation));
			}
			else
				pointer = mBuilder.Insert(new VPVectorPointerRecipe(pointer, inst.AccessType, flags, recipe.mLocation));
		}
		if (isLoad)
		{
			let load = new VPWidenLoadRecipe(inst, pointer, mask, isConsecutive, isReverse, recipe.mMetadata, inst.DebugLoc);
			if (!isReverse)
				return load;
			mBuilder.Insert(load);
			return new VPInstruction(.Reverse, scope VPValue[](load), .(), .(), load.mLocation);
		}
		var stored = recipe.GetOperand(0);
		if (isReverse)
			stored = mBuilder.CreateOp(.Reverse, stored, inst.DebugLoc);
		return new VPWidenStoreRecipe(inst, pointer, stored, mask, isConsecutive, isReverse, recipe.mMetadata, inst.DebugLoc);
	}

	/// An induction variable of the smaller type
	VPRecipe TryToOptimizeInductionTruncate(VPInstruction recipe, ref VFRange range)
	{
		let trunc = recipe.UnderlyingInstr;
		if (!range.Decide(scope (count) => mModel.IsOptimizableIVTruncate(trunc, count)))
			return null;
		let wide = (VPWidenIntOrFpInductionRecipe)recipe.GetOperand(0).DefiningRecipe;
		let descriptor = wide.mDescriptor;
		// It is safe to keep the flags even with a folded tail, as masked lanes are never used.
		return new VPWidenIntOrFpInductionRecipe(wide.Phi, wide.StartValue, VPUtils.GetOrCreateForSCEV(mPlan, descriptor.mStep), mPlan.mVF, descriptor, trunc,
			VPUtils.FlagsOf(descriptor), recipe.mLocation);
	}

	VPRecipe TryToWidenCall(VPInstruction recipe, ref VFRange range)
	{
		let call = (CallBase)recipe.UnderlyingInstr;
		if (range.Decide(scope (count) => mModel.IsScalarWithPredication(call, count)))
			return null;
		let id = VectorUtils.GetVectorIntrinsicIDForCall(call, mModel.mLibrary);
		switch (id)
		{
		case .Assume, .LifetimeStart, .LifetimeEnd, .Sideeffect, .Pseudoprobe, .ExperimentalNoaliasScopeDecl: return null;
		default:
		}
		let arguments = scope List<VPValue>();
		for (int i < call.mNumArgs)
			arguments.Add(recipe.GetOperand(i));
		if ((id != .None) && range.Decide(scope (count) => mModel.GetCallWidening(call, count).mKind == .IntrinsicCall))
			return new VPWidenIntrinsicRecipe(call, id, arguments, call.mType, recipe.mFlags, recipe.mMetadata, recipe.mLocation);

		// A variant is only good for one number of lanes, which makes a plan of its own.
		IRFunction variant = null;
		int maskPosition = -1;
		let usesVariant = range.Decide(scope [&] (count) =>
			{
				if (variant != null)
					return false;
				let decision = mModel.GetCallWidening(call, count);
				if (decision.mKind != .VectorCall)
					return false;
				variant = decision.mVariant;
				maskPosition = decision.mMaskPosition;
				return true;
			});
		if (!usesVariant)
			return null;
		// There may only be a variant with a mask although none is needed.
		if (maskPosition >= 0)
			arguments.Insert(maskPosition, mLegal.IsMaskRequired(call) ? GetBlockInMask(mBuilder.mBlock) : mPlan.True);
		arguments.Add(recipe.LastOperand);
		return new VPWidenCallRecipe(call, variant, arguments, recipe.mFlags, recipe.mMetadata, recipe.mLocation);
	}

	bool ShouldWiden(Instruction inst, ref VFRange range) => !range.Decide(scope (count) =>
		mModel.IsScalarAfterVectorization(inst, count) || mModel.IsProfitableToScalarize(inst, count) || mModel.IsScalarWithPredication(inst, count));

	VPRecipe TryToWiden(VPInstruction recipe)
	{
		let inst = recipe.UnderlyingInstr;
		let operands = scope List<VPValue>();
		operands.AddRange(recipe.Operands);
		switch (inst.mOpcode)
		{
		case .SDiv, .UDiv, .SRem, .URem:
			// Inactive lanes divide by one.
			if (mModel.IsPredicatedInst(inst))
				operands[1] = mBuilder.CreateSelect(GetBlockInMask(mBuilder.mBlock), operands[1], mPlan.GetConstantInt(inst.mType, 1), recipe.mLocation);
		case .ExtractValue:
			operands.Add(mPlan.GetConstantInt(32, (.)((ValueIndexInst)inst).mIndices[0]));
		case .Add, .And, .AShr, .FAdd, .FCmp, .FDiv, .FMul, .FNeg, .FRem, .FSub, .ICmp, .LShr, .Mul, .Or, .Select, .Shl, .Sub, .Xor, .Freeze:
		default: return null;
		}
		return new VPWidenRecipe(inst, operands, recipe.mFlags, recipe.mMetadata, recipe.mLocation);
	}

	/// Null if the instruction has to be replicated.
	public VPRecipe TryToCreateWidenRecipe(VPInstruction recipe, ref VFRange range)
	{
		if (recipe.mOpcode == .Trunc)
		{
			if (let induction = TryToOptimizeInductionTruncate(recipe, ref range))
				return induction;
		}
		// Everything below is only for vectors.
		if (range.Decide(scope (count) => count.IsScalar))
			return null;
		let inst = recipe.UnderlyingInstr;
		switch (inst.mOpcode)
		{
		case .Call: return TryToWidenCall(recipe, ref range);
		case .Load, .Store: return TryToWidenMemory(recipe, ref range);
		default:
		}
		if (!ShouldWiden(inst, ref range))
			return null;
		if (let gep = inst as GetElementPtrInst)
			return new VPWidenGEPRecipe(gep, recipe.Operands, recipe.mFlags, recipe.mLocation);
		if (recipe.mOpcode.IsCast)
			return new VPWidenCastRecipe(recipe.mOpcode, recipe.GetOperand(0), recipe.mResultType, inst, recipe.mFlags, recipe.mMetadata, recipe.mLocation);
		return TryToWiden(recipe);
	}

	/// One copy for each lane, or one for all of them. Copies with a mask are put under conditions later.
	public VPReplicateRecipe HandleReplication(VPInstruction recipe, ref VFRange range)
	{
		let inst = recipe.UnderlyingInstr;
		let isUniform = range.Decide(scope (count) => mModel.IsUniformAfterVectorization(inst, count));
		let mask = mModel.IsPredicatedInst(inst) ? GetBlockInMask(mBuilder.mBlock) : null;
		Runtime.Assert(range.mStart.IsScalar || !isUniform || (mask == null), "Should not predicate a uniform recipe");
		return new VPReplicateRecipe(inst, recipe.Operands, isUniform, mask, recipe.mFlags, recipe.mMetadata, recipe.mLocation);
	}
}
