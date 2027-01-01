// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VPlanUtils.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Vectorize;

static class VPUtils
{
	public static bool OnlyFirstLaneUsed(VPValue value)
	{
		for (let user in value.mUsers)
		{
			if (!user.UsesFirstLaneOnly(value))
				return false;
		}
		return true;
	}

	public static bool OnlyFirstPartUsed(VPValue value)
	{
		for (let user in value.mUsers)
		{
			if (!user.UsesFirstPartOnly(value))
				return false;
		}
		return true;
	}

	public static bool OnlyScalarValuesUsed(VPValue value)
	{
		for (let user in value.mUsers)
		{
			if (!user.UsesScalars(value))
				return false;
		}
		return true;
	}

	public static VPValue GetOrCreateForSCEV(VPlan plan, SCEV expr)
	{
		if (let constant = expr as SCEVConstant)
			return plan.GetOrAddLiveIn(constant.mValue);
		// An instruction may be in another loop; expanding it keeps LCSSA form.
		let unknown = expr as SCEVUnknown;
		if ((unknown != null) && !(unknown.mValue is Instruction))
			return plan.GetOrAddLiveIn(unknown.mValue);
		let expanded = new VPExpandSCEVRecipe(expr);
		plan.mEntry.Append(expanded);
		return expanded;
	}

	public static bool IsHeaderMask(VPValue value, VPlan plan)
	{
		if (value.mKind == .ActiveLaneMaskPHI)
			return true;
		bool IsWideCanonicalIV(VPValue v) => (v.mKind == .WidenCanonicalIV) ||
			((v.mKind == .WidenIntOrFpInduction) && ((VPWidenIntOrFpInductionRecipe)v).IsCanonical);
		bool IsCanonicalScalarIVSteps(VPValue v)
		{
			let steps = v as VPScalarIVStepsRecipe;
			return (steps != null) && (steps.NumOperands == 3) && (steps.GetOperand(0) == plan.VectorLoopRegion.CanonicalIV) &&
				steps.GetOperand(1).IsIntConstant(1) && (steps.GetOperand(2) == plan.mVF);
		}
		VPValue a = null;
		VPValue b = null;
		VPValue c = null;
		if (value.MatchInst(.ActiveLaneMask, out a, out b, out c) && c.IsIntConstant(1))
			return (b == plan.mTripCount) && (IsCanonicalScalarIVSteps(a) || IsWideCanonicalIV(a));
		CmpPredicate predicate = default;
		// The backedge-taken count is only there if something has asked for it.
		return value.MatchICmp(out predicate, out a, out b) && (b == plan.mBackedgeTakenCount) && (IsCanonicalScalarIVSteps(a) || IsWideCanonicalIV(a));
	}

	static bool PropagatesPoison(VPRecipe recipe)
	{
		switch (recipe.mKind)
		{
		case .WidenGEP, .WidenCast: return true;
		case .Replicate: return (recipe.mOpcode == .GetElementPtr) || recipe.mOpcode.IsCast;
		default: return false;
		}
	}

	static bool PoisonGuaranteesUB(VPValue value)
	{
		let seen = scope HashSet<VPValue>();
		let worklist = scope List<VPValue>() { value };
		while (!worklist.IsEmpty)
		{
			let current = worklist.PopBack();
			if (!seen.Add(current))
				continue;
			for (let user in current.mUsers)
			{
				if (let memory = user as VPWidenMemoryRecipe)
				{
					if (memory.Address == current)
						return true;
					continue;
				}
				if ((user.mKind == .Replicate) && (((user.mOpcode == .Load) && (user.GetOperand(0) == current)) ||
					((user.mOpcode == .Store) && (user.GetOperand(1) == current))))
					return true;
				if (PropagatesPoison(user))
					worklist.Add(user);
			}
		}
		return false;
	}

	/// The value as a function of the original loop. CouldNotCompute if there is no such expression.
	public static SCEV GetSCEV(VPValue value, PredicatedScalarEvolution evolution, Loop loop = null)
	{
		let se = evolution.mSE;
		if (value.IsLiveIn)
		{
			let liveIn = value.mUnderlying;
			return ((liveIn != null) && se.IsSCEVable(liveIn.mType)) ? se.GetSCEV(liveIn) : se.CouldNotCompute;
		}
		VPValue a = null;
		VPValue b = null;
		SCEV x = null;
		SCEV y = null;
		bool One(VPValue a, out SCEV x)
		{
			x = GetSCEV(a, evolution, loop);
			return !(x is SCEVCouldNotCompute);
		}
		bool Two(VPValue a, VPValue b, out SCEV x, out SCEV y)
		{
			y = null;
			if (!One(a, out x))
				return false;
			return One(b, out y);
		}
		IRType ResultType() => scope VPTypeAnalysis(value.DefiningRecipe.mParent.mPlan).Infer(value);
		if (value.MatchOp(.Add, out a, out b))
			return Two(a, b, out x, out y) ? se.GetAddExpr(x, y) : se.CouldNotCompute;
		if (value.MatchOp(.Sub, out a, out b))
			return Two(a, b, out x, out y) ? se.GetMinusSCEV(x, y) : se.CouldNotCompute;
		if (value.MatchNot(out a))
			return One(a, out x) ? se.GetMinusSCEV(se.GetMinusOne(x.mType), x) : se.CouldNotCompute;
		if (value.MatchOp(.Trunc, out a))
			return One(a, out x) ? se.GetTruncateExpr(x, ResultType()) : se.CouldNotCompute;
		if (value.MatchOp(.ZExt, out a))
			return One(a, out x) ? se.GetZeroExtendExpr(x, ResultType()) : se.CouldNotCompute;
		if (value.MatchOp(.SExt, out a))
		{
			let type = ResultType();
			// Like the analysis does it for sext(sub nsw)
			VPValue c = null;
			if (a.MatchOp(.Sub, out b, out c) && a.DefiningRecipe.mFlags.HasNSW && PoisonGuaranteesUB(a) && Two(b, c, out x, out y))
				return se.GetMinusSCEV(se.GetSignExtendExpr(x, type), se.GetSignExtendExpr(y, type), .NSW);
			return One(a, out x) ? se.GetSignExtendExpr(x, type) : se.CouldNotCompute;
		}
		if (value.MatchIntrinsic(.Umax, out a, out b))
			return Two(a, b, out x, out y) ? se.GetUMaxExpr(x, y) : se.CouldNotCompute;
		if (value.MatchIntrinsic(.Smax, out a, out b))
			return Two(a, b, out x, out y) ? se.GetSMaxExpr(x, y) : se.CouldNotCompute;
		if (value.MatchIntrinsic(.Umin, out a, out b))
			return Two(a, b, out x, out y) ? se.GetUMinExpr(x, y) : se.CouldNotCompute;
		if (value.MatchIntrinsic(.Smin, out a, out b))
			return Two(a, b, out x, out y) ? se.GetSMinExpr(x, y) : se.CouldNotCompute;

		SCEV OfRecipe(VPRecipe recipe)
		{
			SCEV x = null;
			SCEV y = null;
			switch (recipe.mKind)
			{
			case .ExpandSCEV: return ((VPExpandSCEVRecipe)recipe).mExpr;
			case .CanonicalIVPHI:
				if (loop == null)
					return se.CouldNotCompute;
				let start = GetSCEV(recipe.GetOperand(0), evolution, loop);
				return se.GetAddRecExpr(start, se.GetOne(start.mType), loop, .AnyWrap);
			case .WidenIntOrFpInduction:
				let induction = (VPWidenIntOrFpInductionRecipe)recipe;
				if ((loop == null) || !One(induction.StepValue, out y))
					return se.CouldNotCompute;
				let addRec = se.GetAddRecExpr(GetSCEV(induction.StartValue, evolution, loop), y, loop, .AnyWrap);
				return (induction.mTrunc != null) ? se.GetTruncateExpr(addRec, induction.ScalarType) : addRec;
			case .DerivedIV:
				SCEV scale = null;
				if (!Two(recipe.GetOperand(0), recipe.GetOperand(1), out x, out y) || !One(recipe.GetOperand(2), out scale))
					return se.CouldNotCompute;
				return se.GetAddExpr(se.GetTruncateOrSignExtend(x, y.mType), se.GetMulExpr(y, se.GetTruncateOrSignExtend(scale, y.mType)));
			case .ScalarIVSteps:
				if (!Two(recipe.GetOperand(0), recipe.GetOperand(1), out x, out y) || !y.IsOne)
					return se.CouldNotCompute;
				return se.GetMulExpr(se.GetTruncateOrSignExtend(x, y.mType), y);
			case .Replicate:
				if ((recipe.mOpcode != .GetElementPtr) || !One(recipe.GetOperand(0), out x))
					return se.CouldNotCompute;
				let indices = scope List<SCEV>();
				for (int i = 1; i < recipe.NumOperands; i++)
				{
					if (!One(recipe.GetOperand(i), out y))
						return se.CouldNotCompute;
					indices.Add(y);
				}
				return se.GetGEPExpr(x, indices, ((GetElementPtrInst)recipe.mUnderlying).mSourceType);
			default: return se.CouldNotCompute;
			}
		}
		return evolution.GetPredicatedSCEV(OfRecipe(value.DefiningRecipe));
	}

	/// Whether the address is regular enough for its costs to depend on it
	public static bool IsAddressForCost(SCEV address, ScalarEvolution se, Loop loop)
	{
		bool IsAffine(SCEV s)
		{
			let recurrence = s as SCEVAddRecExpr;
			return (recurrence != null) && recurrence.IsAffine;
		}
		if (let add = address as SCEVAddExpr)
		{
			for (let operand in add.mOperands)
			{
				let extend = operand as SCEVSignExtendExpr;
				if (!se.IsLoopInvariant(operand, loop) && !IsAffine(operand) && ((extend == null) || !IsAffine(extend.mOperands[0])))
					return false;
			}
			return true;
		}
		return se.IsLoopInvariant(address, loop) || IsAffine(address);
	}

	static bool PreservesUniformity(VPOpcode opcode)
	{
		if (opcode.IsBinaryOp || opcode.IsCast)
			return true;
		switch (opcode)
		{
		case .GetElementPtr, .ICmp, .FCmp, .Select, .Not, .Broadcast, .PtrAdd: return true;
		default: return false;
		}
	}

	static bool AllSingleScalars(VPRecipe recipe)
	{
		for (let operand in recipe.Operands)
		{
			if (!IsSingleScalar(operand))
				return false;
		}
		return true;
	}

	/// Whether one scalar stands for all lanes
	public static bool IsSingleScalar(VPValue value)
	{
		let recipe = value.DefiningRecipe;
		switch (value.mKind)
		{
		case .IRValue, .Symbolic: return true;
		case .Replicate:
			// In a replicate region the first lane cannot be accessed from the others.
			if ((recipe.Region != null) && recipe.Region.mIsReplicator)
				return false;
			return ((VPReplicateRecipe)recipe).mIsSingleScalar || (PreservesUniformity(recipe.mOpcode) && AllSingleScalars(recipe));
		case .WidenGEP, .DerivedIV, .Blend: return AllSingleScalars(recipe);
		case .Widen: return PreservesUniformity(recipe.mOpcode) && AllSingleScalars(recipe);
		case .Instruction:
			let inst = (VPInstruction)recipe;
			return inst.IsSingleScalar || inst.IsVectorToScalar || (PreservesUniformity(inst.mOpcode) && AllSingleScalars(recipe));
		case .Reduction: return !((VPReductionRecipe)recipe).IsPartialReduction;
		case .CanonicalIVPHI, .VectorPointer, .VectorEndPointer, .ExpandSCEV: return true;
		case .Expression: return ((VPExpressionRecipe)recipe).IsSingleScalar;
		default: return false;
		}
	}

	static bool AllUniform(VPRecipe recipe)
	{
		for (let operand in recipe.Operands)
		{
			if (!IsUniformAcrossVFsAndUFs(operand))
				return false;
		}
		return true;
	}

	public static bool IsUniformAcrossVFsAndUFs(VPValue value)
	{
		if (value.IsLiveIn)
			return true;
		let recipe = value.DefiningRecipe;
		if (value.IsDefinedOutsideLoopRegions)
			return !value.IsInst(.CanonicalIVIncrementForPart) && AllUniform(recipe);
		let canonical = recipe.mParent.EnclosingLoopRegion.CanonicalIV;
		if ((value == canonical) || (value == canonical.BackedgeValue))
			return true;
		switch (recipe.mKind)
		{
		case .DerivedIV: return true;
		case .Replicate:
			let inst = recipe.UnderlyingInstr;
			return ((VPReplicateRecipe)recipe).mIsSingleScalar &&
				(!recipe.MayHaveSideEffects || (inst.mOpcode == .Store) || recipe.IsIntrinsic(.Assume)) && AllUniform(recipe);
		case .Widen: return PreservesUniformity(recipe.mOpcode) && AllUniform(recipe);
		case .Instruction:
			return (recipe.IsScalarCast && IsUniformAcrossVFsAndUFs(recipe.GetOperand(0))) || (PreservesUniformity(recipe.mOpcode) && AllUniform(recipe));
		case .WidenCast: return IsUniformAcrossVFsAndUFs(recipe.GetOperand(0));
		default: return false;
		}
	}

	public static VPBasicBlock GetFirstLoopHeader(VPlan plan, VPDominatorTree tree)
	{
		for (let block in plan.mEntry.DepthFirst<VPBlock>(scope .()))
		{
			if (VPBlock.IsHeader(block, tree))
				return (VPBasicBlock)block;
		}
		return null;
	}

	public static uint32 GetVFScaleFactor(VPRecipe recipe)
	{
		if (let phi = recipe as VPReductionPHIRecipe)
			return phi.VFScaleFactor;
		if (let reduction = recipe as VPReductionRecipe)
			return reduction.VFScaleFactor;
		if (let expression = recipe as VPExpressionRecipe)
			return expression.VFScaleFactor;
		return 1;
	}

	/// What the condition of an exit with an unknown count is computed from: compares, loads and their addresses. Null if it is not that simple.
	public static VPValue GetRecipesForUncountableExit(VPlan plan, List<VPRecipe> recipes, List<VPRecipe> geps)
	{
		VPValue any = null;
		VPValue other = null;
		VPValue condition = null;
		if (!plan.VectorLoopRegion.ExitingBasicBlock.Terminator.MatchInst(.BranchOnTwoConds, out any, out other) || !any.MatchInst(.AnyOf, out condition))
			return null;
		let worklist = scope List<VPValue>() { condition };
		while (!worklist.IsEmpty)
		{
			let value = worklist.PopBack();
			if (value.IsDefinedOutsideLoopRegions)
				continue;
			if (value.NumUsers > 1)
				return null;
			CmpPredicate predicate = default;
			VPValue a = null;
			VPValue b = null;
			if (value.MatchICmp(out predicate, out a, out b))
			{
				worklist.Add(a);
				worklist.Add(b);
				recipes.Add(value.DefiningRecipe);
			}
			else if (let load = value as VPWidenLoadRecipe)
			{
				if (load.mIsMasked || !load.Address.MatchGEP(out a, out b) || (a.mKind != .IRValue))
					return null;
				recipes.Add(load);
				recipes.Add(load.Address.DefiningRecipe);
				geps.Add(load.Address.DefiningRecipe);
			}
			else
				return null;
		}
		return condition;
	}

	/// What the alias metadata of the recipe says; false for recipes that cannot have any
	public static bool GetMemoryLocation(VPRecipe recipe, out MemoryLocation location)
	{
		location = default;
		if (!recipe.HasIRMetadata)
			return false;
		AAMDNodes tags = default;
		tags.mNoAlias = recipe.mMetadata.Get((.)MDKind.NoAlias);
		tags.mScope = recipe.mMetadata.Get((.)MDKind.AliasScope);
		location = MemoryLocation(null, .BeforeOrAfterPointer, tags);
		return true;
	}

	public static VPIRFlags FlagsOf(InductionDescriptor descriptor)
	{
		let binOp = descriptor.mInductionBinOp;
		if (descriptor.mKind == .FloatingPoint)
			return VPIRFlags(FastMathFlags(binOp.mFlags));
		if (binOp != null)
		{
			switch (binOp.mOpcode)
			{
			case .Add, .Sub, .Mul, .Shl: return .(.OverflowingBinOp, binOp.mFlags);
			default:
			}
		}
		return VPIRFlags.Wrap(false, false);
	}
}
