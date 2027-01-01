// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VPlanRecipes.cpp: the costs of recipes
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Vectorize;

extension VPCostContext
{
	public InstructionCost GetLegacyCost(Instruction inst, ElementCount count)
	{
		let cost = mModel.GetInstructionCost(inst, count);
		if (cost.IsValid && mOptions.IsGiven("force-target-instruction-cost"))
			return mOptions.mForceTargetInstructionCost;
		return cost;
	}

	public bool SkipsCostComputation(Instruction inst, bool isVector) =>
		mModel.mValuesToIgnore.Contains(inst) || (isVector && mModel.mVecValuesToIgnore.Contains(inst)) || mSkipCostComputation.Contains(inst);

	public int GetPredBlockCostDivisor(BasicBlock block) => mModel.GetPredBlockCostDivisor(mKind, block);
}

extension VPRecipe
{
	public InstructionCost Cost(ElementCount count, VPCostContext context)
	{
		Instruction inst = null;
		if (let interleave = this as VPInterleaveRecipe)
			inst = interleave.mGroup.mInsertPos;
		else if (let memory = this as VPWidenMemoryRecipe)
			inst = memory.mIngredient;
		else
			inst = mUnderlying as Instruction;
		if ((inst != null) && context.SkipsCostComputation(inst, count.IsVector))
			return 0;
		let cost = ComputeCost(count, context);
		if (cost.IsValid && context.mOptions.IsGiven("force-target-instruction-cost"))
			return (inst != null) ? context.mOptions.mForceTargetInstructionCost : 0;
		return cost;
	}

	protected static IRType Widen(IRType type, ElementCount count) => (count.IsVector && !type.IsVoid) ? VectorUtils.ToVectorizedType(type, count) : type;
	protected static IRType CompareType(IRType type) => type.IsVector ? type.WithScalarType(type.mContext.Int1Type) : type.mContext.Int1Type;

	static CastContextHint ContextHint(VPRecipe recipe, ElementCount count)
	{
		if (recipe.mKind == .Interleave)
			return .Interleave;
		if (let replicate = recipe as VPReplicateRecipe)
		{
			if ((replicate.mOpcode != .Load) && (replicate.mOpcode != .Store))
				return .None;
			return replicate.mIsPredicated ? .Masked : .Normal;
		}
		let memory = recipe as VPWidenMemoryRecipe;
		if (memory == null)
			return .None;
		if (count.IsScalar)
			return .Normal;
		if (!memory.mIsConsecutive)
			return .GatherScatter;
		if (memory.mIsReverse)
			return .Reversed;
		return memory.mIsMasked ? .Masked : .Normal;
	}

	protected InstructionCost CostWithOpcode(VPOpcode opcode, ElementCount count, VPCostContext context)
	{
		let target = context.mTarget;
		let kind = context.mKind;
		let types = context.mTypes;
		let scalarType = types.Infer(this);
		let resultType = Widen(scalarType, count);
		let inst = mUnderlying as Instruction;
		if (opcode.IsBinaryOp)
		{
			OperandValueInfo info = default;
			if (count.IsVector)
			{
				info = context.GetOperandInfo(mOperands[1]);
				if ((info.mKind == .AnyValue) && mOperands[1].IsDefinedOutsideLoopRegions)
					info.mKind = .UniformValue;
			}
			let operands = scope List<Value>();
			if (inst != null)
			{
				for (int i < inst.NumOperands)
					operands.Add(inst.GetOperand(i));
			}
			return target.GetArithmeticInstrCost(opcode.IR, resultType, kind, default, info, operands, inst);
		}
		if (opcode.IsCast)
		{
			if ((opcode == .BitCast) && scalarType.IsPointer)
				return 0;
			var hint = CastContextHint.None;
			VPRecipe OnlyUser(VPRecipe recipe) => ((recipe.NumUsers == 0) || recipe.HasMoreThanOneUniqueUser) ? null : recipe.mUsers[0];
			VPRecipe recipe = null;
			if ((opcode == .Trunc) || (opcode == .FPTrunc))
			{
				recipe = OnlyUser(this);
				if ((recipe != null) && recipe.IsInst(.Reverse))
					recipe = OnlyUser(recipe);
			}
			else if ((opcode == .ZExt) || (opcode == .SExt) || (opcode == .FPExt))
			{
				recipe = mOperands[0].DefiningRecipe;
				if ((recipe != null) && recipe.IsInst(.Reverse))
					recipe = recipe.GetOperand(0).DefiningRecipe;
			}
			if (recipe != null)
				hint = ContextHint(recipe, count);
			return target.GetCastInstrCost(opcode.IR, resultType, Widen(types.Infer(mOperands[0]), count), hint, kind, inst);
		}
		switch (opcode)
		{
		case .FNeg: return target.GetArithmeticInstrCost(.FNeg, resultType, kind);
		// An unknown one; upstream assumes that it is like a multiplication.
		case .Freeze: return target.GetArithmeticInstrCost(.Mul, resultType, kind);
		case .ExtractValue: return target.GetInsertExtractValueCost(.ExtractValue, kind);
		case .ICmp, .FCmp:
			let type = Widen(types.Infer(mOperands[0]), count);
			return target.GetCmpSelInstrCost(opcode.IR, type, CompareType(type), mFlags.mPredicate, kind, default, default, inst);
		case .Select:
			let isScalarCondition = mOperands[0].IsDefinedOutsideLoopRegions;
			VPValue a = null;
			VPValue b = null;
			let isAnd = MatchLogicalAnd(out a, out b);
			bool isOr = false;
			if (!isAnd)
				isOr = MatchLogicalOr(out a, out b);
			if (!isScalarCondition && (scalarType.ScalarSizeInBits == 1) && (isAnd || isOr))
			{
				let operands = scope List<Value>();
				bool haveUnderlying = inst != null;
				for (let operand in mOperands)
					haveUnderlying &= operand.mUnderlying != null;
				if (haveUnderlying)
				{
					for (int i < inst.NumOperands)
						operands.Add(inst.GetOperand(i));
				}
				return target.GetArithmeticInstrCost(isOr ? .Or : .And, resultType, kind, context.GetOperandInfo(a), context.GetOperandInfo(b), operands, inst);
			}
			var conditionType = types.Infer(mOperands[0]);
			if (!isScalarCondition)
				conditionType = conditionType.mContext.GetVector(conditionType, count.mCount, count.mScalable);
			var predicate = PredicateOf(mOperands[0]);
			if (!predicate.HasValue)
			{
				if (let compare = mOperands[0].mUnderlying as CmpInst)
				{
					if (mOperands[0].mKind == .IRValue)
						predicate = compare.mPredicate;
				}
			}
			return target.GetCmpSelInstrCost(.Select, resultType, conditionType, predicate, kind, default, default, inst);
		default: Runtime.FatalError(scope $"loop-vectorize: no costs for {opcode}");
		}
	}

	protected static CmpPredicate? PredicateOf(VPValue value)
	{
		if (value.IsOp(.ICmp, 2) || value.IsOp(.FCmp, 2))
			return value.DefiningRecipe.mFlags.mPredicate;
		return null;
	}

	protected InstructionCost IntrinsicCost(IntrinsicID id, Span<VPValue> operands, ElementCount count, VPCostContext context)
	{
		let call = mUnderlying as CallBase;
		// Some costs depend on the arguments.
		let arguments = scope List<Value>();
		for (int i < operands.Length)
		{
			if (let value = operands[i].mUnderlying)
				arguments.Add(value);
			else if (call != null)
				arguments.Add(call.GetOperand(i));
			else
			{
				arguments.Clear();
				break;
			}
		}
		let types = scope List<IRType>();
		for (let operand in operands)
			types.Add(Widen(context.mTypes.Infer(operand), count));
		return context.mTarget.GetIntrinsicCost(id, Widen(context.mTypes.Infer(this), count), arguments, types,
			mFlags.HasFastMathFlags ? mFlags.mFlags : .None, call, context.mKind);
	}
}

extension VPInstruction
{
	public override InstructionCost ComputeCost(ElementCount count, VPCostContext context)
	{
		let target = context.mTarget;
		let kind = context.mKind;
		let types = context.mTypes;
		let int64 = context.mContext.Int64Type;
		if (IsWithType || IsPhiOp)
			return 0;
		if (mOpcode.IsBinaryOp)
		{
			// Only what the older cost model knows about too
			if ((mUnderlying == null) && (mOpcode != .FMul))
				return 0;
			return CostWithOpcode(mOpcode, VPUtils.OnlyFirstLaneUsed(this) ? .GetFixed(1) : count, context);
		}
		switch (mOpcode)
		{
		case .Select:
			let lanes = VPUtils.OnlyFirstLaneUsed(this) ? ElementCount.GetFixed(1) : count;
			return target.GetCmpSelInstrCost(.Select, Widen(types.Infer(mOperands[1]), lanes), Widen(types.Infer(mOperands[0]), lanes),
				PredicateOf(mOperands[0]), kind);
		case .ExtractElement, .ExtractLane:
			if (count.IsScalar)
				return 0;
			return target.GetVectorInstrCost(.ExtractElement, Widen(types.Infer(mOperands[0]), count), kind, null);
		case .AnyOf:
			return target.GetArithmeticReductionCost(.Or, context.mContext.GetVector(types.Infer(this), count.mCount, count.mScalable), kind);
		case .FirstActiveLane, .LastActiveLane:
			let type = types.Infer(mOperands[0]);
			if (count.IsScalar)
				return target.GetCmpSelInstrCost(.ICmp, type, CompareType(type), .IEQ, kind);
			let maskType = Widen(type, count);
			var cost = target.GetIntrinsicCost(.ExperimentalCttzElts, int64, default, scope IRType[](maskType, context.mContext.Int1Type), .None, null, kind);
			if (mOpcode == .LastActiveLane)
			{
				cost += target.GetArithmeticInstrCost(.Xor, maskType, kind, default, .(.UniformConstant, .None));
				cost += target.GetArithmeticInstrCost(.Sub, int64, kind);
			}
			return cost;
		case .FirstOrderRecurrenceSplice:
			let lanes = (int)count.mCount;
			let mask = scope int32[lanes];
			for (int i < lanes)
				mask[i] = (.)(lanes - 1 + i);
			let type = Widen(types.Infer(this), count);
			return target.GetShuffleCost(.Splice, type, type, mask, kind, lanes - 1, null);
		case .ActiveLaneMask:
			let type = types.Infer(mOperands[0]);
			let lanes = count.Times(((ConstantInt)mOperands[2].LiveInIRValue).ZExtValue);
			return target.GetIntrinsicCost(.GetActiveLaneMask, Widen(context.mContext.Int1Type, lanes), default, scope IRType[](type, type), .None, null, kind);
		case .Reverse:
			let type = Widen(types.Infer(mOperands[0]), count);
			return target.GetShuffleCost(.Reverse, type, type, default, kind, 0, null);
		case .ExtractLastLane:
			return target.GetIndexedVectorInstrCostFromEnd(.ExtractElement, Widen(types.Infer(mOperands[0]), count), kind, 0);
		case .ExtractPenultimateElement: return (count.mScalable && (count.mCount == 1)) ? .Invalid : 0;
		default: return 0;
		}
	}
}

extension VPWidenCallRecipe
{
	public override InstructionCost ComputeCost(ElementCount count, VPCostContext context)
	{
		let type = mVariant.mValueType;
		let parameters = scope List<IRType>();
		for (let arg in mVariant.mArgs)
			parameters.Add(arg.mType);
		return context.mTarget.GetCallInstrCost(null, mVariant.ReturnType, parameters, context.mKind);
	}
}

extension VPWidenIntrinsicRecipe
{
	public override InstructionCost ComputeCost(ElementCount count, VPCostContext context) => IntrinsicCost(mIntrinsic, mOperands, count, context);
}

extension VPWidenRecipe
{
	public override InstructionCost ComputeCost(ElementCount count, VPCostContext context) => CostWithOpcode(mOpcode, count, context);
}

extension VPWidenCastRecipe
{
	/// Casts without an instruction are unknown to the older cost model.
	public override InstructionCost ComputeCost(ElementCount count, VPCostContext context) =>
		(mUnderlying == null) ? 0 : CostWithOpcode(mOpcode, count, context);
}

extension VPHeaderPHIRecipe
{
	public override InstructionCost ComputeCost(ElementCount count, VPCostContext context) => context.mTarget.GetCFInstrCost(.PHI, context.mKind);
}

extension VPCanonicalIVPHIRecipe
{
	public override InstructionCost ComputeCost(ElementCount count, VPCostContext context) => 0;
}

extension VPFirstOrderRecurrencePHIRecipe
{
	public override InstructionCost ComputeCost(ElementCount count, VPCostContext context) =>
		count.IsScalar ? context.mTarget.GetCFInstrCost(.PHI, context.mKind) : 0;
}

extension VPBlendRecipe
{
	public override InstructionCost ComputeCost(ElementCount count, VPCostContext context)
	{
		// Will be a scalar select if only the first lane is used
		let lanes = VPUtils.OnlyFirstLaneUsed(this) ? ElementCount.GetFixed(1) : count;
		return context.mTarget.GetCmpSelInstrCost(.Select, Widen(context.mTypes.Infer(this), lanes), Widen(context.mContext.Int1Type, lanes), null,
			context.mKind) * (NumIncomingValues - 1);
	}
}

extension VPReductionRecipe
{
	public override InstructionCost ComputeCost(ElementCount count, VPCostContext context)
	{
		let type = Widen(context.mTypes.Infer(this), count);
		if (IsPartialReduction)
			return .Invalid;
		if (mRecurKind.IsMinMax)
			return context.mTarget.GetMinMaxReductionCost(ReductionUtils.GetMinMaxIntrinsicID(mRecurKind), type, mFlags.mFlags, context.mKind);
		InstFlags? flags = null;
		if (type.ScalarType.IsFloatingPoint)
			flags = mFlags.mFlags;
		return context.mTarget.GetArithmeticReductionCost(mRecurKind.Opcode, type, context.mKind, flags);
	}
}

extension VPExpressionRecipe
{
	public override InstructionCost ComputeCost(ElementCount count, VPCostContext context)
	{
		let target = context.mTarget;
		let resultType = context.mTypes.Infer(this);
		let type = Widen(context.mTypes.Infer(mOperands[0]), count);
		let reduction = (VPReductionRecipe)mRecipes.Back;
		if (reduction.IsPartialReduction)
			return .Invalid;
		var opcode = reduction.mRecurKind.Opcode;
		switch (mExpressionKind)
		{
		case .ExtendedReduction: return target.GetExtendedReductionCost(opcode, mRecipes[0].mOpcode == .ZExt, resultType, type, context.mKind);
		case .MulAccReduction: return target.GetMulAccReductionCost(false, opcode, resultType, type, context.mKind);
		case .ExtNegatedMulAccReduction: opcode = .Sub;
		case .ExtMulAccReduction:
		}
		return target.GetMulAccReductionCost(mRecipes[0].mOpcode == .ZExt, opcode, resultType, type, context.mKind);
	}
}

extension VPReplicateRecipe
{
	/// The address as an expression if the target looks at it, else null
	static SCEV GetAddressSCEV(VPValue pointer, VPCostContext context)
	{
		let address = VPUtils.GetSCEV(pointer, context.mEvolution, context.mLoop);
		if (address is SCEVCouldNotCompute)
			return address;
		return VPUtils.IsAddressForCost(address, context.mEvolution.mSE, context.mLoop) ? address : null;
	}

	static bool IsUsedByLoadStoreAddress(VPRecipe recipe)
	{
		let seen = scope HashSet<VPRecipe>();
		let worklist = scope List<VPRecipe>() { recipe };
		while (!worklist.IsEmpty)
		{
			let current = worklist.PopBack();
			if (!current.IsSingleDef || !seen.Add(current))
				continue;
			let blend = current as VPBlendRecipe;
			if (blend != null)
			{
				// Not if only one of the masks depends on it
				bool isReached = false;
				for (int i < blend.NumIncomingValues)
				{
					let definition = blend.GetBlendValue(i).DefiningRecipe;
					isReached |= (definition != null) && seen.Contains(definition);
				}
				if (!isReached)
					continue;
			}
			for (let user in current.mUsers)
			{
				switch (user.mKind)
				{
				case .Interleave:
					if (((VPInterleaveRecipe)user).Address == current)
						return true;
				case .Replicate:
					if (((user.mOpcode == .Load) && (user.GetOperand(0) == current)) || ((user.mOpcode == .Store) && (user.GetOperand(1) == current)))
						return true;
				case .WidenLoad, .WidenStore:
					let memory = (VPWidenMemoryRecipe)user;
					if ((memory.Address == current) && memory.mIsConsecutive)
						return true;
				default:
				}
			}
			// The older cost model looks at phis only if they are the address themselves.
			if (blend == null)
				worklist.AddRange(current.mUsers);
		}
		return false;
	}

	InstructionCost CallCost(ElementCount count, VPCostContext context)
	{
		let target = context.mTarget;
		let func = (IRFunction)mOperands.Back.LiveInIRValue;
		let arguments = scope List<VPValue>();
		let types = scope List<IRType>();
		for (int i < NumOperands - 1)
		{
			arguments.Add(mOperands[i]);
			types.Add(context.mTypes.Infer(mOperands[i]));
		}
		let id = func.IntrinsicID;
		switch (id)
		{
		case .Assume, .LifetimeEnd, .LifetimeStart, .Sideeffect, .Pseudoprobe, .ExperimentalNoaliasScopeDecl: return 0;
		default:
		}
		let type = context.mTypes.Infer(this);
		var scalarCost = target.GetCallInstrCost(func, type, types, context.mKind);
		if (mIsSingleScalar)
		{
			if (func.IsIntrinsic)
			{
				let intrinsicCost = IntrinsicCost(id, arguments, .GetFixed(1), context);
				if (intrinsicCost < scalarCost)
					scalarCost = intrinsicCost;
			}
			return scalarCost;
		}
		return scalarCost * (int)count.mCount + context.GetScalarizationOverhead(type, arguments, count);
	}

	InstructionCost MemoryCost(ElementCount count, VPCostContext context)
	{
		let target = context.mTarget;
		let isLoad = mOpcode == .Load;
		let pointer = mOperands[isLoad ? 0 : 1];
		let address = GetAddressSCEV(pointer, context);
		if (address is SCEVCouldNotCompute)
			return context.GetLegacyCost(UnderlyingInstr, count);
		let type = context.mTypes.Infer(isLoad ? this : mOperands[0]);
		let pointerType = context.mTypes.Infer(pointer);
		let inst = (MemoryInst)UnderlyingInstr;
		let memoryCost = target.GetMemoryOpCost(mOpcode.IR, type, inst.mAlign, pointerType.AddressSpace, context.mKind,
			TargetTransformInfo.GetOperandInfo(inst.GetOperand(0)));
		let prefersVectorAddresses = target.PrefersVectorizedAddressing;
		let isAddress = !prefersVectorAddresses && IsUsedByLoadStoreAddress(this);
		let scalarCost = memoryCost + target.GetAddressComputationCost(mIsSingleScalar ? pointerType : Widen(pointerType, count),
			isAddress ? null : context.mEvolution.mSE, address, context.mKind);
		if (mIsSingleScalar)
			return scalarCost;
		let operands = scope List<VPValue>();
		var resultType = context.mContext.VoidType;
		if (!isAddress)
		{
			let isEfficient = target.SupportsEfficientVectorElementLoadStore;
			if (isLoad ? prefersVectorAddresses : !isEfficient)
				operands.AddRange(mOperands);
			if (!isEfficient)
				resultType = context.mTypes.Infer(this);
		}
		return scalarCost * (int)count.mCount + context.GetScalarizationOverhead(resultType, operands, count, true);
	}

	public override InstructionCost ComputeCost(ElementCount count, VPCostContext context)
	{
		let target = context.mTarget;
		let inst = UnderlyingInstr;
		// Transformations may have copied the recipe.
		context.mSkipCostComputation.Add(inst);
		if (count.mScalable && !mIsSingleScalar)
			return .Invalid;
		let isReplicated = (Region != null) && Region.mIsReplicator;
		int lanes = mIsSingleScalar ? 1 : (int)count.mCount;
		switch (mOpcode)
		{
		case .Alloca: return count.mScalable ? .Invalid : target.GetArithmeticInstrCost(.Mul, context.mTypes.Infer(this), context.mKind);
		// Part of the cost of the memory access
		case .GetElementPtr: return 0;
		case .Call: return CallCost(count, context);
		case .SDiv, .UDiv, .SRem, .URem:
			var cost = CostWithOpcode(mOpcode, .GetFixed(1), context);
			if (mIsSingleScalar)
				return cost;
			cost = cost * lanes + context.GetScalarizationOverhead(context.mTypes.Infer(this), mOperands, count);
			if (!isReplicated)
				return cost;
			cost += target.GetCFInstrCost(.PHI, context.mKind) * lanes;
			return cost / context.GetPredBlockCostDivisor(inst.mParent);
		case .Load, .Store:
			if (!isReplicated)
				return MemoryCost(count, context);
		case .ExtractValue, .InsertValue: return target.GetInsertExtractValueCost(mOpcode.IR, context.mKind);
		case .ICmp, .FCmp: return CostWithOpcode(mOpcode, .GetFixed(1), context) * lanes;
		default:
			if (mOpcode.IsBinaryOp || (mOpcode.IsCast && (mOpcode != .BitCast)))
				return CostWithOpcode(mOpcode, .GetFixed(1), context) * lanes;
		}
		return context.GetLegacyCost(inst, count);
	}
}

extension VPWidenMemoryRecipe
{
	public override InstructionCost ComputeCost(ElementCount count, VPCostContext context)
	{
		let target = context.mTarget;
		let isLoad = mKind == .WidenLoad;
		let type = Widen(isLoad ? mIngredient.mType : mIngredient.GetOperand(0).mType, count);
		let addressSpace = context.mTypes.Infer(Address).AddressSpace;
		if (!mIsConsecutive)
		{
			let pointer = mIngredient.Pointer;
			let pointerType = VPUtils.IsSingleScalar(Address) ? pointer.mType : Widen(pointer.mType, count);
			return target.GetAddressComputationCost(pointerType, null, null, context.mKind) +
				target.GetMemIntrinsicInstrCost(isLoad ? .MaskedGather : .MaskedScatter, type, pointer, mIsMasked, mAlign, addressSpace, context.mKind);
		}
		if (mIsMasked)
			return target.GetMemIntrinsicInstrCost(isLoad ? .MaskedLoad : .MaskedStore, type, null, true, mAlign, addressSpace, context.mKind);
		return target.GetMemoryOpCost(isLoad ? .Load : .Store, type, mAlign, addressSpace, context.mKind, context.GetOperandInfo(mOperands[isLoad ? 0 : 1]),
			mIngredient);
	}
}

extension VPInterleaveRecipe
{
	public override InstructionCost ComputeCost(ElementCount count, VPCostContext context)
	{
		let target = context.mTarget;
		let insertPos = (Instruction)mGroup.mInsertPos;
		let indices = scope List<int>();
		int insertIndex = 0;
		for (int i < (int)mGroup.mFactor)
		{
			let member = mGroup.GetMember((.)i);
			if (member == null)
				continue;
			if (member == insertPos)
				insertIndex = indices.Count;
			indices.Add(i);
		}
		let type = context.mTypes.Infer((NumDefinedValues > 0) ? GetDefinedValue(insertIndex) : StoredValues[insertIndex]);
		let cost = target.GetInterleavedMemoryOpCost(insertPos.mOpcode, Widen(type, count.Times((.)mGroup.mFactor)), (int)mGroup.mFactor, indices, (.)mGroup.mAlign,
			context.mTypes.Infer(Address).AddressSpace, context.mKind, Mask != null, mNeedsMaskForGaps);
		if (!mGroup.mIsReverse)
			return cost;
		let vectorType = Widen(type, count);
		return cost + target.GetShuffleCost(.Reverse, vectorType, vectorType, default, context.mKind, 0, null) * indices.Count;
	}
}

extension VPlan
{
	/// Generates the code. The blocks of the state must be connected to the original loop; its dominator tree has to be computed again afterwards.
	public void Execute(VPTransformState state)
	{
		let preheader = state.mPrevBlock;
		state.mExitBlock = preheader.SingleSuccessor;
		state.mTree.Recalculate(this);
		// The edge to the scalar preheader goes. The real target will be set when it exists.
		preheader.Terminator.SetSuccessor(0, preheader);
		let scalarPreheader = ScalarPreheader;
		for (let block in mEntry.ReversePostOrder<VPBlock>(scope .()))
			block.Execute(state);

		if (!scalarPreheader.HasPredecessors)
		{
			// The original loop is never executed. Phis with one value go when blocks are deleted.
			for (let exit in mExitBlocks)
			{
				for (let phi in exit.Phis)
				{
					if (phi.NumOperands == 1)
						phi.EraseFromParent();
				}
			}
			let loop = state.mLoopInfo.GetLoop(mScalarHeader.mBlock);
			let dead = scope List<BasicBlock>();
			dead.AddRange(loop.mBlocks);
			dead.Add(((VPIRBasicBlock)scalarPreheader).mBlock);
			for (let block in dead)
				state.mLoopInfo.RemoveBlock(block);
			BasicBlockUtils.DeleteDeadBlocks(dead);
			state.mLoopInfo.Delete(loop);
		}

		let header = VPUtils.GetFirstLoopHeader(this, state.mTree);
		if (header == null)
			return;
		let latch = state.mBlocks[(VPBasicBlock)header.mPreds[1]];
		for (let recipe in header.Phis)
		{
			if (recipe.mKind == .WidenPHI)
				continue;
			let needsScalar = (recipe.mKind == .Instruction) || ((recipe.mKind == .ReductionPHI) && ((VPReductionPHIRecipe)recipe).IsInLoop);
			let phi = (PHINode)state.Get(recipe, needsScalar);
			phi.AddIncoming(state.Get(recipe.GetOperand(1), needsScalar), latch);
		}
	}
}
