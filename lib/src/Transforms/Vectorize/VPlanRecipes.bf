// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VPlanRecipes.cpp: what recipes do and the code that is generated for them
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Vectorize;

extension VPRecipe
{
	public bool IsPhi => (mKind >= .WidenPHI) || ((mKind == .Instruction) && (mOpcode == .PHI)) ||
		((mKind == .IRInstruction) && ((VPIRInstruction)this).IsPhiNode);

	public bool IsScalarCast => (mKind == .Instruction) && mOpcode.IsCast;

	public bool MayWriteMemory
	{
		get
		{
			switch (mKind)
			{
			case .Expression: return ((VPExpressionRecipe)this).MayReadOrWriteMemory;
			case .Instruction: return (mOpcode != .Load) && ((VPInstruction)this).OpcodeMayAccessMemory;
			case .Interleave: return ((VPInterleaveRecipe)this).NumStoreOperands > 0;
			case .WidenStore: return true;
			case .Replicate: return UnderlyingInstr.MayWriteMemory;
			case .WidenCall: return !((VPWidenCallRecipe)this).CalledScalarFunction.OnlyReadsMemory;
			case .WidenIntrinsic: return ((VPWidenIntrinsicRecipe)this).mMayWrite;
			case .CanonicalIVPHI, .BranchOnMask, .DerivedIV, .FirstOrderRecurrencePHI, .ReductionPHI, .ScalarIVSteps, .PredInstPHI, .Blend, .Reduction,
				.VectorPointer, .WidenCanonicalIV, .WidenCast, .WidenGEP, .WidenIntOrFpInduction, .WidenLoad, .WidenPHI, .WidenPointerInduction, .Widen:
				return false;
			default: return true;
			}
		}
	}

	public bool MayReadMemory
	{
		get
		{
			switch (mKind)
			{
			case .Expression: return ((VPExpressionRecipe)this).MayReadOrWriteMemory;
			case .Instruction: return ((VPInstruction)this).OpcodeMayAccessMemory;
			case .WidenLoad: return true;
			case .Replicate: return UnderlyingInstr.MayReadMemory;
			case .WidenCall: return !((VPWidenCallRecipe)this).CalledScalarFunction.OnlyWritesMemory;
			case .WidenIntrinsic: return ((VPWidenIntrinsicRecipe)this).mMayRead;
			case .BranchOnMask, .DerivedIV, .FirstOrderRecurrencePHI, .PredInstPHI, .ScalarIVSteps, .WidenStore, .Blend, .Reduction, .VectorPointer,
				.WidenCanonicalIV, .WidenCast, .WidenGEP, .WidenIntOrFpInduction, .WidenPHI, .WidenPointerInduction, .Widen:
				return false;
			default: return true;
			}
		}
	}

	public bool MayReadOrWriteMemory => MayReadMemory || MayWriteMemory;

	public bool MayHaveSideEffects
	{
		get
		{
			switch (mKind)
			{
			case .Instruction: return MayWriteMemory || (mOpcode == .BranchOnCount) || (mOpcode == .BranchOnCond) || (mOpcode == .BranchOnTwoConds);
			case .WidenCall:
				let func = ((VPWidenCallRecipe)this).CalledScalarFunction;
				return MayWriteMemory || !func.HasFnAttribute(.NoUnwind) || !func.WillReturn;
			case .WidenIntrinsic: return ((VPWidenIntrinsicRecipe)this).mHasSideEffects;
			case .Expression, .DerivedIV, .FirstOrderRecurrencePHI, .PredInstPHI, .VectorEndPointer, .Blend, .Reduction, .ScalarIVSteps, .VectorPointer,
				.WidenCanonicalIV, .WidenCast, .WidenGEP, .WidenIntOrFpInduction, .WidenPHI, .WidenPointerInduction, .Widen:
				return false;
			case .Interleave, .WidenLoad, .WidenStore: return MayWriteMemory;
			case .Replicate: return UnderlyingInstr.MayHaveSideEffects;
			default: return true;
			}
		}
	}

	protected static Value StepForVF(FoldingBuilder builder, IRType type, ElementCount count, int step) =>
		builder.CreateElementCount(type, count.Times((.)step));

	protected void ApplyFlagsAndMetadata(Value value)
	{
		if (let inst = value as Instruction)
		{
			mFlags.Apply(inst);
			mMetadata.Apply(inst);
		}
	}
}

extension VPInstruction
{
	public bool OpcodeMayAccessMemory
	{
		get
		{
			if (mOpcode.IsBinaryOp || mOpcode.IsCast)
				return false;
			switch (mOpcode)
			{
			case .GetElementPtr, .ExtractElement, .Freeze, .FCmp, .ICmp, .Select, .PHI, .AnyOf, .BranchOnCond, .BranchOnTwoConds, .BranchOnCount, .Broadcast,
				.BuildStructVector, .BuildVector, .CalculateTripCountMinusVF, .CanonicalIVIncrementForPart, .ExtractLane, .ExtractLastLane, .ExtractLastPart,
				.ExtractPenultimateElement, .ActiveLaneMask, .ExplicitVectorLength, .FirstActiveLane, .LastActiveLane, .FirstOrderRecurrenceSplice,
				.LogicalAnd, .Not, .PtrAdd, .WideIVStep, .WidePtrAdd, .StepVector, .ReductionStartVector, .Reverse, .VScale, .Unpack:
				return false;
			default: return true;
			}
		}
	}

	public bool IsVectorToScalar
	{
		get
		{
			switch (mOpcode)
			{
			case .ExtractLastLane, .ExtractPenultimateElement, .ExtractElement, .ExtractLane, .FirstActiveLane, .LastActiveLane, .ComputeAnyOfResult,
				.ComputeFindIVResult, .ComputeReductionResult, .AnyOf:
				return true;
			default: return false;
			}
		}
	}

	public bool IsSingleScalar
	{
		get
		{
			switch (mOpcode)
			{
			case .PHI, .ExplicitVectorLength, .ResumeForEpilogue, .VScale: return true;
			default: return mOpcode.IsCast;
			}
		}
	}

	public bool DoesGeneratePerAllLanes => (mOpcode == .PtrAdd) && !VPUtils.OnlyFirstLaneUsed(this);

	bool CanGenerateScalarForFirstLane
	{
		get
		{
			if (mOpcode.IsBinaryOp || IsSingleScalar || IsVectorToScalar)
				return true;
			switch (mOpcode)
			{
			case .Freeze, .ICmp, .Select, .BranchOnCond, .BranchOnTwoConds, .BranchOnCount, .CalculateTripCountMinusVF, .CanonicalIVIncrementForPart, .PtrAdd,
				.Not:
				return true;
			default: return false;
			}
		}
	}

	public override bool UsesFirstLaneOnly(VPValue operand)
	{
		if (mOpcode.IsBinaryOp || mOpcode.IsCast)
			return VPUtils.OnlyFirstLaneUsed(this);
		switch (mOpcode)
		{
		case .ExtractElement: return operand == mOperands[1];
		case .FCmp, .ICmp, .Select, .Freeze, .Not: return VPUtils.OnlyFirstLaneUsed(this);
		case .PHI, .ActiveLaneMask, .ExplicitVectorLength, .CalculateTripCountMinusVF, .CanonicalIVIncrementForPart, .BranchOnCount, .BranchOnCond, .Broadcast,
			.ReductionStartVector:
			return true;
		// Before there is an operand for each lane, all lanes of the only one are used.
		case .BuildStructVector, .BuildVector: return NumOperands > 1;
		case .PtrAdd: return (operand == mOperands[0]) || VPUtils.OnlyFirstLaneUsed(this);
		case .ComputeAnyOfResult, .ComputeFindIVResult: return operand == mOperands[1];
		case .ExtractLane: return operand == mOperands[0];
		default: return false;
		}
	}

	public override bool UsesFirstPartOnly(VPValue operand)
	{
		if (mOpcode.IsBinaryOp)
			return VPUtils.OnlyFirstPartUsed(this);
		switch (mOpcode)
		{
		case .FCmp, .ICmp, .Select: return VPUtils.OnlyFirstPartUsed(this);
		case .BranchOnCount, .BranchOnCond, .BranchOnTwoConds, .CanonicalIVIncrementForPart: return true;
		default: return false;
		}
	}

	void ExecutePhi(VPTransformState state)
	{
		let phi = state.mBuilder.CreatePHI(state.mTypes.Infer(this), 2, mName);
		// The values from latches are added when everything is there.
		let count = (mParent != mParent.mPlan.ScalarPreheader) ? 1 : NumIncoming;
		for (int i < count)
		{
			let value = state.GetLane(GetIncomingValue(i), 0);
			phi.AddIncoming(value, state.mBlocks[GetIncomingBlock(i)]);
		}
		state.Set(this, phi, (int)0);
	}

	public override void Execute(VPTransformState state)
	{
		let builder = state.mBuilder;
		if (mOpcode == .PHI)
		{
			ExecutePhi(state);
			return;
		}
		if (mOpcode.IsCast)
		{
			state.Set(this, builder.CreateCast(mOpcode.IR, state.GetLane(mOperands[0], 0), mResultType), (int)0);
			return;
		}
		if (mOpcode == .StepVector)
		{
			state.SetVector(this, VPBuilderUtils.StepVector(builder, mResultType.mContext.GetVector(mResultType, state.mVF.mCount, state.mVF.mScalable)));
			return;
		}
		if (mOpcode == .VScale)
		{
			state.Set(this, builder.CreateVScale(mResultType), true);
			return;
		}
		scope FastMathFlagGuard(builder);
		if (mFlags.HasFastMathFlags)
			builder.mFastMath = mFlags.mFlags;
		let value = Generate(state);
		if (HasResult)
			state.Set(this, value, CanGenerateScalarForFirstLane && (IsVectorToScalar || IsSingleScalar || VPUtils.OnlyFirstLaneUsed(this)));
	}

	Value Generate(VPTransformState state)
	{
		let builder = state.mBuilder;
		bool isScalar = false;
		if (mOpcode.IsBinaryOp)
		{
			isScalar = VPUtils.OnlyFirstLaneUsed(this);
			let a = state.Get(mOperands[0], isScalar);
			let b = state.Get(mOperands[1], isScalar);
			let result = builder.CreateBinOp(mOpcode.IR, a, b, mName);
			if (let inst = result as Instruction)
				mFlags.Apply(inst);
			return result;
		}
		switch (mOpcode)
		{
		case .Not: return builder.CreateNot(state.Get(mOperands[0], VPUtils.OnlyFirstLaneUsed(this)), mName);
		case .ExtractElement:
			if (mOperands[1].mKind == .IRValue)
				return state.GetLane(mOperands[0], (int)((ConstantInt)mOperands[1].mUnderlying).ZExtValue);
			let vector = state.Get(mOperands[0]);
			return builder.CreateExtractElement(vector, state.Get(mOperands[1], true), mName);
		case .Freeze: return builder.CreateFreeze(state.Get(mOperands[0], VPUtils.OnlyFirstLaneUsed(this)), mName);
		case .FCmp, .ICmp:
			isScalar = VPUtils.OnlyFirstLaneUsed(this);
			let a = state.Get(mOperands[0], isScalar);
			let b = state.Get(mOperands[1], isScalar);
			return builder.CreateCmp(mFlags.mPredicate, a, b, mName);
		case .Select:
			isScalar = VPUtils.OnlyFirstLaneUsed(this);
			let condition = state.Get(mOperands[0], isScalar || VPUtils.IsSingleScalar(mOperands[0]));
			let ifTrue = state.Get(mOperands[1], isScalar);
			let ifFalse = state.Get(mOperands[2], isScalar);
			return builder.CreateSelect(condition, ifTrue, ifFalse, mName);
		case .ActiveLaneMask:
			let first = state.GetLane(mOperands[0], 0);
			let tripCount = state.GetLane(mOperands[1], 0);
			if (state.mVF.IsScalar)
				return builder.CreateCmp(.IULT, first, tripCount, mName);
			let lanes = state.mVF.Times(((ConstantInt)mOperands[2].LiveInIRValue).ZExtValue);
			let context = first.mType.mContext;
			return builder.CreateIntrinsic(.GetActiveLaneMask, scope IRType[](context.GetVector(context.Int1Type, lanes.mCount, lanes.mScalable), tripCount.mType),
				scope Value[](first, tripCount), .(), mName);
		case .FirstOrderRecurrenceSplice:
			let previous = state.Get(mOperands[0]);
			if (!previous.mType.IsVector)
				return previous;
			return VPBuilderUtils.Splice(builder, previous, state.Get(mOperands[1]), -1, mName);
		case .CalculateTripCountMinusVF:
			let tripCount = state.GetLane(mOperands[0], 0);
			let step = StepForVF(builder, tripCount.mType, state.mVF, mParent.mPlan.UF);
			let difference = builder.CreateSub(tripCount, step);
			let isMore = builder.CreateICmp(.IUGT, tripCount, step);
			return builder.CreateSelect(isMore, difference, builder.GetInt(tripCount.mType, 0));
		case .CanonicalIVIncrementForPart:
			let iv = state.GetLane(mOperands[0], 0);
			let step = StepForVF(builder, iv.mType, state.mVF, GetUnrollPartAt(1));
			return builder.CreateAdd(iv, step, mName, mFlags.HasNUW, mFlags.HasNSW);
		case .BranchOnCond:
			let condition = state.GetLane(mOperands[0], 0);
			let block = state.mBlocks[mParent];
			// The first successor always follows later, the second is there already for latches.
			state.mBlocks.TryGetValue((VPBasicBlock)mParent.mSuccs[1], var second);
			let branch = builder.CreateCondBr(condition, block, second ?? block);
			block.Terminator.EraseFromParent();
			mMetadata.Apply(branch);
			return branch;
		case .Broadcast: return builder.CreateVectorSplat(state.mVF, state.Get(mOperands[0], true), "broadcast");
		case .BuildStructVector:
			let type = state.mTypes.Infer(mOperands[0]);
			Value result = type.mContext.GetPoison(VectorUtils.ToVectorizedType(type, state.mVF));
			for (int lane < NumOperands)
			{
				for (int field < type.mContained.Count)
				{
					let scalar = builder.CreateExtractValue(state.Get(mOperands[lane], true), field);
					let vector = builder.CreateInsertElement(builder.CreateExtractValue(result, field), scalar, builder.GetInt64(lane));
					result = builder.CreateInsertValue(result, vector, field);
				}
			}
			return result;
		case .BuildVector:
			let type = state.mTypes.Infer(mOperands[0]);
			Value result = type.mContext.GetPoison(VectorUtils.ToVectorizedType(type, .GetFixed((.)NumOperands)));
			for (int i < NumOperands)
				result = builder.CreateInsertElement(result, state.Get(mOperands[i], true), builder.GetInt32(i));
			return result;
		case .ReductionStartVector:
			if (state.mVF.IsScalar)
				return state.Get(mOperands[0], true);
			let lanes = state.mVF.DividedBy(((ConstantInt)mOperands[2].LiveInIRValue).ZExtValue);
			let identity = builder.CreateVectorSplat(lanes, state.Get(mOperands[1], true));
			return builder.CreateInsertElement(identity, state.Get(mOperands[0], true), builder.GetInt32(0));
		case .ComputeAnyOfResult:
			var reduced = state.Get(mOperands[2]);
			for (int i = 3; i < NumOperands; i++)
				reduced = builder.CreateBinOp(.Or, state.Get(mOperands[i]), reduced, "bin.rdx");
			return ReductionUtils.CreateAnyOfReduction(builder, reduced, state.GetLane(mOperands[1], 0), (PHINode)mOperands[0].mUnderlying);
		case .ComputeFindIVResult:
			let kind = ((VPReductionPHIRecipe)mOperands[0]).mRecurKind;
			let isLast = kind.IsFindLastIV;
			let isSigned = kind.IsSigned;
			RecurKind minMax = isLast ? (isSigned ? .SMax : .UMax) : (isSigned ? .SMin : .UMin);
			var reduced = state.Get(mOperands[3]);
			for (int i = 4; i < NumOperands; i++)
				reduced = ReductionUtils.CreateMinMaxOp(builder, minMax, reduced, state.Get(mOperands[i]));
			let start = state.Get(mOperands[1], true);
			let sentinel = mOperands[2].LiveInIRValue;
			if (reduced.mType.IsVector)
				reduced = builder.CreateUnaryIntrinsic(isLast ? (isSigned ? .VectorReduceSmax : .VectorReduceUmax) :
					(isSigned ? .VectorReduceSmin : .VectorReduceUmin), reduced);
			let isFound = builder.CreateICmpNE(reduced, sentinel, "rdx.select.cmp");
			return builder.CreateSelect(isFound, reduced, start, "rdx.select");
		case .ComputeReductionResult: return GenerateReductionResult(state);
		case .ExtractLastLane, .ExtractPenultimateElement:
			let offset = (mOpcode == .ExtractPenultimateElement) ? 2 : 1;
			let result = state.mVF.IsVector ? state.GetLane(mOperands[0], (int)state.mVF.mCount - offset) : state.Get(mOperands[0]);
			if (let inst = result as Instruction)
			{
				if (inst.mOpcode == .ExtractElement)
					inst.SetName(mName);
			}
			return result;
		case .LogicalAnd:
			let a = state.Get(mOperands[0]);
			return builder.CreateLogicalAnd(a, state.Get(mOperands[1]), mName);
		case .PtrAdd:
			let pointer = state.GetLane(mOperands[0], 0);
			return builder.CreatePtrAdd(pointer, state.GetLane(mOperands[1], 0), mName, mFlags.mFlags);
		case .WidePtrAdd:
			let pointer = state.Get(mOperands[0], VPUtils.IsSingleScalar(mOperands[0]));
			return builder.CreatePtrAdd(pointer, state.Get(mOperands[1]), mName, mFlags.mFlags);
		case .AnyOf:
			var result = builder.CreateFreeze(state.Get(mOperands[0]));
			for (int i = 1; i < NumOperands; i++)
				result = builder.CreateOr(result, builder.CreateFreeze(state.Get(mOperands[i])));
			return state.mVF.IsScalar ? result : builder.CreateOrReduce(result);
		case .ExtractLane:
			let lane = state.Get(mOperands[0], true);
			let type = state.mTypes.Infer(mOperands[0]);
			let lanes = builder.CreateElementCount(type, state.mVF);
			Value result = null;
			for (int i = 1; i < NumOperands; i++)
			{
				let start = builder.CreateMul(lanes, builder.GetInt(type, (.)(i - 1)));
				let index = (i == 1) ? lane : builder.CreateSub(lane, start);
				let element = state.mVF.IsScalar ? state.Get(mOperands[i]) : builder.CreateExtractElement(state.Get(mOperands[i]), index);
				result = (result == null) ? element : builder.CreateSelect(builder.CreateICmpUGE(lane, start), element, result);
			}
			return result;
		case .FirstActiveLane:
			let int64 = builder.mContext.Int64Type;
			Value CountTrailingZeroElements(Value mask) =>
				builder.CreateIntrinsic(.ExperimentalCttzElts, scope IRType[](int64, mask.mType), scope Value[](mask, builder.GetInt(builder.mContext.Int1Type, 0)),
					.(), mName);
			if (NumOperands == 1)
				return CountTrailingZeroElements(state.Get(mOperands[0]));
			// The first part with an active lane counts.
			let lanes = builder.CreateElementCount(int64, state.mVF);
			Value result = null;
			for (int i = NumOperands - 1; i >= 0; i--)
			{
				let mask = state.Get(mOperands[i]);
				let zeros = state.mVF.IsScalar ? builder.CreateZExt(builder.CreateICmpEQ(mask, builder.GetInt(mask.mType, 0)), int64) :
					CountTrailingZeroElements(mask);
				let current = builder.CreateAdd(builder.CreateMul(lanes, builder.GetInt64(i)), zeros);
				result = (result == null) ? current : builder.CreateSelect(builder.CreateICmpNE(zeros, lanes), current, result);
			}
			return result;
		case .ResumeForEpilogue: return state.Get(mOperands[0], true);
		case .Reverse: return builder.CreateVectorReverse(state.Get(mOperands[0]), "reverse");
		default: Runtime.FatalError(scope $"loop-vectorize: no code for the plan instruction {mOpcode}");
		}
	}

	Value GenerateReductionResult(VPTransformState state)
	{
		let builder = state.mBuilder;
		let phi = (VPReductionPHIRecipe)mOperands[0];
		let kind = phi.mRecurKind;
		let parts = scope List<Value>();
		for (int i = 1; i < NumOperands; i++)
			parts.Add(state.Get(mOperands[i], phi.IsInLoop));
		var reduced = parts[0];
		if (phi.IsOrdered)
			reduced = parts.Back;
		else
		{
			for (int i = 1; i < parts.Count; i++)
			{
				if (kind.IsMinMax)
					reduced = ReductionUtils.CreateMinMaxOp(builder, kind, reduced, parts[i]);
				else
					// The parts of a subtraction are negative already.
					reduced = builder.CreateBinOp((kind == .Sub) ? .Add : kind.Opcode, parts[i], reduced, "bin.rdx");
			}
		}
		if (state.mVF.IsVector && !phi.IsInLoop)
			reduced = ReductionUtils.CreateSimpleReduction(builder, reduced, kind);
		return reduced;
	}
}

/// What upstream's IRBuilder can do beyond ours
static class VPBuilderUtils
{
	public static Value StepVector(FoldingBuilder builder, IRType type)
	{
		if (type.IsScalableVector)
			return builder.CreateIntrinsic(.Stepvector, scope IRType[](type), default);
		let elements = scope List<Constant>();
		for (int i < (int)type.NumElements)
			elements.Add(builder.GetInt(type.ScalarType, (.)i));
		return ConstantAggregate.Get(elements);
	}

	/// The lanes of both vectors from the given one on, which counts from the end of the first if it is negative
	public static Value Splice(FoldingBuilder builder, Value a, Value b, int first, StringView name)
	{
		if (a.mType.IsScalableVector)
			Runtime.FatalError("loop-vectorize: splice of scalable vectors");
		let count = (int)a.mType.NumElements;
		let start = (count + first) % count;
		let mask = scope int32[count];
		for (int i < count)
			mask[i] = (.)(start + i);
		return builder.CreateShuffleVector(a, b, mask, name);
	}

	public static CallBase MaskedGather(FoldingBuilder builder, IRType type, Value pointers, uint64 alignment, Value mask, StringView name)
	{
		let context = builder.mContext;
		let allLanes = mask ?? builder.mContext.GetAllOnes(context.GetVector(context.Int1Type, type.NumElements, type.IsScalableVector));
		let call = builder.CreateIntrinsic(.MaskedGather, scope IRType[](type, pointers.mType), scope Value[](pointers, allLanes, context.GetPoison(type)), .(), name);
		call.SetParamAlign(0, alignment);
		return call;
	}

	public static CallBase MaskedScatter(FoldingBuilder builder, Value value, Value pointers, uint64 alignment, Value mask)
	{
		let context = builder.mContext;
		let type = value.mType;
		let allLanes = mask ?? context.GetAllOnes(context.GetVector(context.Int1Type, type.NumElements, type.IsScalableVector));
		let call = builder.CreateIntrinsic(.MaskedScatter, scope IRType[](type, pointers.mType), scope Value[](value, pointers, allLanes));
		call.SetParamAlign(1, alignment);
		return call;
	}

	/// Also between pointers and floating-point numbers, by way of integers
	public static Value BitOrPointerCast(FoldingBuilder builder, Value value, IRType type, DataLayout layout)
	{
		let from = value.mType.ScalarType;
		let to = type.ScalarType;
		if ((from.IsPointer && to.IsFloatingPoint) || (from.IsFloatingPoint && to.IsPointer))
		{
			let integer = type.WithScalarType(type.mContext.GetInt((int)layout.SizeInBits(from)));
			return builder.CreateBitOrPointerCast(builder.CreateBitOrPointerCast(value, integer), type);
		}
		return builder.CreateBitOrPointerCast(value, type);
	}
}

extension VPIRInstruction
{
	/// Lets a phi of an exit block use the value of the last iteration.
	public void ExtractLastLaneOfLastPartOfFirstOperand(VPBuilder builder)
	{
		let exiting = mOperands[0];
		if (exiting.mKind == .IRValue)
			return;
		SetOperand(0, builder.CreateOp(.ExtractLastLane, builder.CreateOp(.ExtractLastPart, exiting)));
	}

	public override void Execute(VPTransformState state)
	{
		let builder = state.mBuilder;
		if (let phi = mInst as PHINode)
		{
			for (int i < NumOperands)
			{
				let lane = VPUtils.IsSingleScalar(mOperands[i]) ? 0 : (int)state.mVF.mCount - 1;
				let pred = state.mBlocks[mParent.mPreds[i].ExitingBasicBlock];
				// For an extraction
				builder.SetInsertPoint(pred.FirstNonPhi);
				let value = state.GetLane(mOperands[i], lane);
				int index = -1;
				for (int j < phi.NumIncoming)
				{
					if (phi.GetIncomingBlock(j) == pred)
						index = j;
				}
				if (index < 0)
					phi.AddIncoming(value, pred);
				else
					phi.SetIncomingValue(index, value);
			}
		}
		// Recipes may stand between instructions.
		builder.SetInsertPoint(mInst.mNext);
	}
}

extension VPWidenCallRecipe
{
	public override void Execute(VPTransformState state)
	{
		let type = mVariant.mValueType;
		let args = scope List<Value>();
		for (int i < NumArgs)
			args.Add(type.GetParam(i).IsVector ? state.Get(mOperands[i], UsesFirstLaneOnly(mOperands[i])) : state.GetLane(mOperands[i], 0));
		scope OperandBundlesGuard(state.mBuilder);
		state.mBuilder.mBundleSource = mUnderlying as CallBase;
		let call = state.mBuilder.CreateCall(mVariant, args);
		ApplyFlagsAndMetadata(call);
		call.mCallingConv = mVariant.mCallingConv;
		if (!call.mType.IsVoid)
			state.SetVector(this, call);
	}
}

extension VPWidenIntrinsicRecipe
{
	void InitEffects()
	{
		let attributes = Intrinsic.Get(mIntrinsic);
		mMayRead = !attributes.Effects.OnlyWritesMemory;
		mMayWrite = !attributes.Effects.OnlyReadsMemory;
		mHasSideEffects = mMayWrite || !attributes.DoesNotThrow || !attributes.WillReturn;
	}

	public override bool UsesFirstLaneOnly(VPValue operand)
	{
		for (int i < NumOperands)
		{
			if ((mOperands[i] == operand) && !VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(mIntrinsic, i))
				return false;
		}
		return true;
	}

	public override void Execute(VPTransformState state)
	{
		let overloads = scope List<IRType>();
		if (VectorUtils.IsVectorIntrinsicWithOverloadTypeAtArg(mIntrinsic, -1))
		{
			let type = VectorUtils.ToVectorizedType(mResultType, state.mVF);
			if (type.IsStruct)
				overloads.AddRange(type.mContained);
			else
				overloads.Add(type);
		}
		let args = scope List<Value>();
		for (int i < NumOperands)
		{
			let arg = VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(mIntrinsic, i) ? state.GetLane(mOperands[i], 0) :
				state.Get(mOperands[i], UsesFirstLaneOnly(mOperands[i]));
			if (VectorUtils.IsVectorIntrinsicWithOverloadTypeAtArg(mIntrinsic, i))
				overloads.Add(arg.mType);
			args.Add(arg);
		}
		let func = Intrinsic.Get(mIntrinsic).Declare(state.mBuilder.Module, params overloads);
		scope OperandBundlesGuard(state.mBuilder);
		state.mBuilder.mBundleSource = mUnderlying as CallBase;
		let call = state.mBuilder.CreateCall(func, args);
		ApplyFlagsAndMetadata(call);
		if (!call.mType.IsVoid)
			state.SetVector(this, call);
	}
}

extension VPWidenRecipe
{
	public override void Execute(VPTransformState state)
	{
		let builder = state.mBuilder;
		Value result = null;
		if (mOpcode.IsBinaryOp || mOpcode.IsUnaryOp)
		{
			let operands = scope List<Value>();
			for (let operand in mOperands)
				operands.Add(state.Get(operand));
			result = builder.CreateNAryOp(mOpcode.IR, operands);
			ApplyFlagsAndMetadata(result);
			state.SetVector(this, result);
			return;
		}
		switch (mOpcode)
		{
		case .ExtractValue:
			result = builder.CreateExtractValue(state.Get(mOperands[0]), (int)((ConstantInt)mOperands[1].LiveInIRValue).ZExtValue);
		case .Freeze: result = builder.CreateFreeze(state.Get(mOperands[0]));
		case .ICmp, .FCmp:
			let a = state.Get(mOperands[0]);
			let b = state.Get(mOperands[1]);
			result = builder.CreateCmp(mFlags.mPredicate, a, b);
			ApplyFlagsAndMetadata(result);
		case .Select:
			let condition = state.Get(mOperands[0], VPUtils.IsSingleScalar(mOperands[0]));
			let a = state.Get(mOperands[1]);
			let b = state.Get(mOperands[2]);
			result = builder.CreateSelect(condition, a, b);
			if (let inst = result as Instruction)
			{
				if (inst.IsFPMathOperator)
					mFlags.Apply(inst);
				mMetadata.Apply(inst);
			}
		default: Runtime.FatalError(scope $"loop-vectorize: no vector code for {mOpcode}");
		}
		state.SetVector(this, result);
	}
}

extension VPWidenCastRecipe
{
	public override void Execute(VPTransformState state)
	{
		let type = VectorUtils.ToVectorizedType(mResultType, state.mVF);
		let result = state.mBuilder.CreateCast(mOpcode.IR, state.Get(mOperands[0]), type);
		state.SetVector(this, result);
		ApplyFlagsAndMetadata(result);
	}
}

extension VPWidenIntOrFpInductionRecipe
{
	/// Counts from 0 in steps of 1 with the type of the canonical induction variable.
	public bool IsCanonical
	{
		get
		{
			return (StepValue.mKind == .IRValue) && StepValue.IsIntConstant(1) && StartValue.IsIntConstant(0) && (ScalarType == Region.CanonicalIVType);
		}
	}

	public override void Execute(VPTransformState state) => Runtime.FatalError("loop-vectorize: induction that was not expanded");
}

extension VPWidenPointerInductionRecipe
{
	public override void Execute(VPTransformState state) => Runtime.FatalError("loop-vectorize: induction that was not expanded");
}

extension VPDerivedIVRecipe
{
	public override void Execute(VPTransformState state)
	{
		let builder = state.mBuilder;
		let guard = scope FastMathFlagGuard(builder);
		if (mFPBinOp != null)
			builder.mFastMath = mFPBinOp.mFlags & .FastMath;
		let step = state.GetLane(StepValue, 0);
		let index = state.GetLane(mOperands[1], 0);
		let result = EpilogueVectorization.EmitTransformedIndex(builder, index, StartValue.LiveInIRValue, step, mInductionKind, mFPBinOp);
		if (let inst = result as Instruction)
			inst.SetName(mName);
		state.Set(this, result, 0);
	}
}

extension VPCanonicalIVPHIRecipe
{
	public override void Execute(VPTransformState state) => Runtime.FatalError("loop-vectorize: induction that was not expanded");
}

extension VPExpressionRecipe
{
	public override void Execute(VPTransformState state) => Runtime.FatalError("loop-vectorize: expression that was not taken apart");
}

extension VPExpandSCEVRecipe
{
	public override void Execute(VPTransformState state) => Runtime.FatalError("loop-vectorize: SCEV expression that was not expanded");
}

extension VPBlendRecipe
{
	public override void Execute(VPTransformState state) => Runtime.FatalError("loop-vectorize: blend that was not expanded");
}

extension VPScalarIVStepsRecipe
{
	public override void Execute(VPTransformState state)
	{
		let builder = state.mBuilder;
		scope FastMathFlagGuard(builder);
		builder.mFastMath = mFlags.mFlags;
		let first = state.GetLane(mOperands[0], 0);
		let step = state.GetLane(StepValue, 0);
		let type = first.mType;
		Opcode add = .Add;
		Opcode multiply = .Mul;
		if (!type.IsInteger)
		{
			add = mInductionOpcode;
			multiply = .FMul;
		}
		int startLane = 0;
		int endLane = VPUtils.OnlyFirstLaneUsed(this) ? 1 : (int)state.mVF.mCount;
		if (state.mLane.HasValue)
		{
			startLane = state.mLane.Value;
			endLane = startLane + 1;
		}
		let stepType = type.mContext.GetInt(type.ScalarSizeInBits);
		Value start = null;
		if (UnrollPart == 0)
			start = builder.GetInt(stepType, 0);
		else
		{
			start = state.Get(mOperands[2], true);
			if (UnrollPart != 1)
				start = builder.CreateMul(start, builder.GetInt(start.mType, (.)UnrollPart));
			start = builder.CreateSExtOrTrunc(start, stepType);
		}
		if (!type.IsInteger)
			start = builder.CreateSIToFP(start, type);
		for (int lane = startLane; lane < endLane; lane++)
		{
			let number = type.IsInteger ? (Constant)builder.GetInt(type, (.)lane) : type.mContext.GetFP(type, .FromValue(type.FloatKind, (double)lane));
			let index = builder.CreateBinOp(add, start, number);
			let offset = builder.CreateBinOp(multiply, index, step);
			state.Set(this, builder.CreateBinOp(add, first, offset), lane);
		}
	}
}

extension VPWidenGEPRecipe
{
	public override bool UsesFirstLaneOnly(VPValue operand) => VPUtils.IsSingleScalar(operand);

	public override void Execute(VPTransformState state)
	{
		let builder = state.mBuilder;
		bool isInvariant = true;
		for (let operand in mOperands)
			isInvariant &= operand.IsDefinedOutsideLoopRegions;
		let indices = scope List<Value>();
		if (isInvariant)
		{
			let pointer = state.GetLane(mOperands[0], 0);
			for (int i = 1; i < NumOperands; i++)
				indices.Add(state.GetLane(mOperands[i], 0));
			state.SetVector(this, builder.CreateVectorSplat(state.mVF, builder.CreateGEP(mSourceType, pointer, indices, default, mFlags.mFlags)));
			return;
		}
		// What does not change in the loop stays a scalar.
		let pointer = state.Get(mOperands[0], IsPointerLoopInvariant);
		for (int i = 1; i < NumOperands; i++)
			indices.Add(state.Get(mOperands[i], IsIndexLoopInvariant(i - 1)));
		state.SetVector(this, builder.CreateGEP(mSourceType, pointer, indices, default, mFlags.mFlags));
	}
}

extension VPVectorEndPointerRecipe
{
	public override void Execute(VPTransformState state)
	{
		let builder = state.mBuilder;
		let type = state.mPrevBlock.DataLayout.GetIndexType(state.mTypes.Infer(this));
		var lanes = state.GetLane(VFValue, 0);
		if (lanes.mType != type)
			lanes = builder.CreateZExtOrTrunc(lanes, type);
		let offset = builder.CreateMul(type.mContext.GetInt(type, APInt(type.BitWidth, (.)(mStride * UnrollPart), true)), lanes);
		var lastLane = builder.CreateSub(lanes, builder.GetInt(type, 1));
		if (mStride != 1)
			lastLane = builder.CreateMul(type.mContext.GetInt(type, APInt(type.BitWidth, (.)mStride, true)), lastLane);
		let pointer = state.GetLane(mOperands[0], 0);
		let part = builder.CreateGEP(mIndexedType, pointer, scope Value[](offset), default, mFlags.mFlags);
		state.Set(this, builder.CreateGEP(mIndexedType, part, scope Value[](lastLane), default, mFlags.mFlags), true);
	}
}

extension VPVectorPointerRecipe
{
	public override void Execute(VPTransformState state)
	{
		let pointer = state.GetLane(mOperands[0], 0);
		let offset = state.Get(Offset, true);
		state.Set(this, state.mBuilder.CreateGEP(mSourceType, pointer, scope Value[](offset), default, mFlags.mFlags), true);
	}
}

extension VPReductionRecipe
{
	public override void Execute(VPTransformState state)
	{
		let builder = state.mBuilder;
		scope FastMathFlagGuard(builder);
		builder.mFastMath = mFlags.mFlags;
		var vector = state.Get(VecOp);
		if (let condition = CondOp)
		{
			let mask = state.Get(condition, state.mVF.IsScalar);
			Value identity = ReductionUtils.GetRecurrenceIdentity(mRecurKind, vector.mType.ScalarType, mFlags.FastMathFlags);
			if (state.mVF.IsVector)
				identity = builder.CreateVectorSplat(state.mVF, identity);
			vector = builder.CreateSelect(mask, vector, identity);
		}
		Value next = null;
		if (IsOrdered)
		{
			let previous = state.Get(ChainOp, true);
			next = state.mVF.IsVector ? ReductionUtils.CreateOrderedReduction(builder, mRecurKind, vector, previous) :
				builder.CreateBinOp(mRecurKind.Opcode, previous, vector);
		}
		else
		{
			Runtime.Assert(IsInLoop, "partial reductions are not supported");
			let previous = state.Get(ChainOp, true);
			let reduced = ReductionUtils.CreateSimpleReduction(builder, vector, mRecurKind);
			next = mRecurKind.IsMinMax ? ReductionUtils.CreateMinMaxOp(builder, mRecurKind, reduced, previous) :
				builder.CreateBinOp(mRecurKind.Opcode, previous, reduced);
		}
		state.Set(this, next, true);
	}
}

extension VPExpressionRecipe
{
	public bool MayReadOrWriteMemory
	{
		get
		{
			for (let recipe in mRecipes)
			{
				if (((VPRecipe)recipe).MayReadMemory || recipe.MayWriteMemory)
					return true;
			}
			return false;
		}
	}

	public bool IsSingleScalar => !((VPReductionRecipe)mRecipes.Back).IsPartialReduction;

	void Init(Span<VPRecipe> recipes)
	{
		mRecipes.AddRange(recipes);
		// Users elsewhere get a copy of what is needed in here.
		for (int i = mRecipes.Count - 1; i >= 0; i--)
		{
			let recipe = mRecipes[i];
			if (recipe != mRecipes.Back)
			{
				bool isUsedOutside = false;
				for (let user in recipe.mUsers)
					isUsedOutside |= !mRecipes.Contains(user);
				if (isUsedOutside)
				{
					let copy = recipe.Clone();
					recipe.ReplaceUsesWithIf(copy, scope (user, index) => !mRecipes.Contains(user));
					copy.InsertBefore(recipe);
				}
			}
			if (recipe.mParent != null)
				recipe.RemoveFromParent();
		}
		for (let recipe in mRecipes)
		{
			for (let operand in recipe.Operands)
			{
				let definition = operand.DefiningRecipe;
				if ((definition != null) && mRecipes.Contains(definition))
					continue;
				AddOperand(operand);
				mPlaceholders.Add(new VPSymbolicValue());
			}
		}
		for (let recipe in mRecipes)
		{
			for (int i < NumOperands)
				recipe.ReplaceUsesOfWith(mOperands[i], mPlaceholders[i]);
		}
	}

	/// Puts the recipes in front of this one and lets the last one take its place.
	public void Decompose()
	{
		for (let recipe in mRecipes)
		{
			// The same one may be there twice.
			if (recipe.mParent == null)
				recipe.InsertBefore(this);
		}
		for (int i < NumOperands)
			mPlaceholders[i].ReplaceAllUsesWith(mOperands[i]);
		ReplaceAllUsesWith(mRecipes.Back);
		mRecipes.Clear();
	}
}

extension VPReplicateRecipe
{
	/// Whether the lanes are needed as a vector behind the phi of a replicate region
	public bool ShouldPack
	{
		get
		{
			for (let user in mUsers)
			{
				if ((user.mKind == .PredInstPHI) && !VPUtils.OnlyScalarValuesUsed(user))
					return true;
			}
			return false;
		}
	}

	void Scalarize(VPTransformState state, int lane)
	{
		let inst = UnderlyingInstr;
		let copy = inst.Clone();
		if (!inst.mType.IsVoid)
			// Operands may have become narrower.
			copy.mType = state.mTypes.Infer(this);
		mFlags.Apply(copy);
		mMetadata.Apply(copy);
		if (mFlags.HasPredicate)
			((CmpInst)copy).mPredicate = mFlags.mPredicate;
		for (int i < NumOperands)
			copy.SetOperand(i, state.GetLane(mOperands[i], VPUtils.IsSingleScalar(mOperands[i]) ? 0 : lane));
		// Upstream gives it a name that ends in ".cloned", but inserting it takes that away again.
		state.mBuilder.Insert(copy);
		state.Set(this, copy, lane);
		if (let call = copy as CallBase)
		{
			if (call.IntrinsicID == .Assume)
				state.mAssumptions?.Register(call);
		}
	}

	public override void Execute(VPTransformState state)
	{
		if (!state.mLane.HasValue)
		{
			Scalarize(state, 0);
			return;
		}
		let lane = state.mLane.Value;
		Scalarize(state, lane);
		if (state.mVF.IsVector && ShouldPack)
		{
			let type = UnderlyingInstr.mType;
			let vector = (lane == 0) ? (Value)type.mContext.GetPoison(VectorUtils.ToVectorizedType(type, state.mVF)) : state.Get(this);
			state.SetVector(this, state.PackScalar(this, vector, lane));
		}
	}
}

extension VPBranchOnMaskRecipe
{
	public override void Execute(VPTransformState state)
	{
		let condition = state.GetLane(mOperands[0], state.mLane.Value);
		let block = state.mPrevBlock;
		let terminator = block.Terminator;
		// The targets follow later.
		state.mBuilder.CreateCondBr(condition, block, block);
		terminator.EraseFromParent();
	}
}

extension VPPredInstPHIRecipe
{
	public override void Execute(VPTransformState state)
	{
		let lane = state.mLane.Value;
		let operand = mOperands[0];
		let scalar = (Instruction)state.GetLane(operand, lane);
		let predicated = scalar.mParent;
		let predicating = predicated.SinglePredecessor;
		// A vector means that the scalar has been put into it, and that only the vector is needed.
		if (state.HasVector(operand))
		{
			var inserted = (Instruction)state.Get(operand);
			if (inserted.mType.IsStruct)
			{
				for (int i < inserted.mType.mContained.Count - 1)
					inserted = (Instruction)inserted.GetOperand(0);
			}
			let phi = state.mBuilder.CreatePHI(inserted.mType, 2);
			phi.AddIncoming(inserted.GetOperand(0), predicating);
			phi.AddIncoming(inserted, predicated);
			state.SetVector(this, phi);
			// The next lane goes on with this vector.
			state.SetVector(operand, phi);
			return;
		}
		if (VPUtils.OnlyFirstLaneUsed(this) && (lane != 0))
			return;
		let phi = state.mBuilder.CreatePHI(state.mTypes.Infer(operand), 2);
		phi.AddIncoming(scalar.mType.mContext.GetPoison(scalar.mType), predicating);
		phi.AddIncoming(scalar, predicated);
		state.Set(this, phi, lane);
		state.Set(operand, phi, lane);
	}
}

extension VPWidenMemoryRecipe
{
	protected Value GenerateMask(VPTransformState state)
	{
		if (!mIsMasked)
			return null;
		let mask = state.Get(Mask);
		return mIsReverse ? state.mBuilder.CreateVectorReverse(mask, "reverse") : mask;
	}
}

extension VPWidenLoadRecipe
{
	public override void Execute(VPTransformState state)
	{
		let type = VectorUtils.ToVectorizedType(mIngredient.mType, state.mVF);
		let builder = state.mBuilder;
		let mask = GenerateMask(state);
		let address = state.Get(Address, mIsConsecutive);
		Instruction load = null;
		if (!mIsConsecutive)
			load = VPBuilderUtils.MaskedGather(builder, type, address, mAlign, mask, "wide.masked.gather");
		else if (mask != null)
			load = builder.CreateMaskedLoad(type, address, mAlign, mask, null, "wide.masked.load");
		else
			load = builder.CreateAlignedLoad(type, address, mAlign, "wide.load");
		mMetadata.Apply(load);
		state.SetVector(this, load);
	}
}

extension VPWidenStoreRecipe
{
	public override void Execute(VPTransformState state)
	{
		let builder = state.mBuilder;
		let mask = GenerateMask(state);
		let value = state.Get(StoredValue);
		let address = state.Get(Address, mIsConsecutive);
		Instruction store = null;
		if (!mIsConsecutive)
			store = VPBuilderUtils.MaskedScatter(builder, value, address, mAlign, mask);
		else if (mask != null)
			store = builder.CreateMaskedStore(value, address, mAlign, mask);
		else
			store = builder.CreateAlignedStore(value, address, mAlign);
		mMetadata.Apply(store);
	}
}

extension VPInterleaveRecipe
{
	public override void Execute(VPTransformState state)
	{
		if (state.mVF.mScalable)
			Runtime.FatalError("loop-vectorize: interleaved access with scalable vectors");
		let builder = state.mBuilder;
		let insertPos = (MemoryInst)mGroup.mInsertPos;
		let isLoad = insertPos.mOpcode == .Load;
		let scalarType = isLoad ? insertPos.mType : insertPos.GetOperand(0).mType;
		let factor = (int)mGroup.mFactor;
		let lanes = (int)state.mVF.mCount;
		let layout = state.mPrevBlock.DataLayout;
		let address = state.GetLane(Address, 0);
		let shuffle = scope List<int32>();

		Value GroupMask(Value maskForGaps)
		{
			if (Mask == null)
				return maskForGaps;
			VectorUtils.CreateReplicatedMask(factor, lanes, shuffle..Clear());
			let mask = builder.CreateShuffleVector(state.Get(Mask), shuffle, "interleaved.mask");
			return (maskForGaps != null) ? builder.CreateBinOp(.And, mask, maskForGaps) : mask;
		}

		if (isLoad)
		{
			let type = VectorUtils.ToVectorizedType(scalarType, state.mVF.Times((.)factor));
			let maskForGaps = mNeedsMaskForGaps ? VectorUtils.CreateBitMaskForGaps(builder.mContext, lanes, mGroup) : null;
			Instruction load = null;
			if ((Mask != null) || (maskForGaps != null))
			{
				let mask = GroupMask(maskForGaps);
				load = builder.CreateMaskedLoad(type, address, mGroup.mAlign, mask, null, "wide.masked.vec");
			}
			else
				load = builder.CreateAlignedLoad(type, address, mGroup.mAlign, "wide.vec");
			mMetadata.Apply(load);
			mGroup.AddMetadata(load);
			int number = 0;
			for (int i < factor)
			{
				let member = mGroup.GetMember((.)i);
				if (member == null)
					continue;
				VectorUtils.CreateStrideMask(i, factor, lanes, shuffle..Clear());
				var vector = builder.CreateShuffleVector(load, shuffle, "strided.vec");
				if (member.mType != scalarType)
					vector = VPBuilderUtils.BitOrPointerCast(builder, vector, VectorUtils.ToVectorizedType(member.mType, state.mVF), layout);
				if (mGroup.mIsReverse)
					vector = builder.CreateVectorReverse(vector, "reverse");
				state.SetVector(mValues[number++], vector);
			}
			return;
		}

		let type = VectorUtils.ToVectorizedType(scalarType, state.mVF);
		let maskForGaps = VectorUtils.CreateBitMaskForGaps(builder.mContext, lanes, mGroup);
		let vectors = scope List<Value>();
		int number = 0;
		for (int i < factor)
		{
			if (mGroup.GetMember((.)i) == null)
			{
				vectors.Add(builder.mContext.GetPoison(type));
				continue;
			}
			var vector = state.Get(StoredValues[number++]);
			if (mGroup.mIsReverse)
				vector = builder.CreateVectorReverse(vector, "reverse");
			if (vector.mType != type)
				vector = VPBuilderUtils.BitOrPointerCast(builder, vector, type, layout);
			vectors.Add(vector);
		}
		let wide = VectorUtils.ConcatenateVectors(builder, vectors);
		VectorUtils.CreateInterleaveMask(lanes, factor, shuffle..Clear());
		let interleaved = builder.CreateShuffleVector(wide, shuffle, "interleaved.vec");
		Instruction store = null;
		if ((Mask != null) || (maskForGaps != null))
		{
			let mask = GroupMask(maskForGaps);
			store = builder.CreateMaskedStore(interleaved, address, mGroup.mAlign, mask);
		}
		else
			store = builder.CreateAlignedStore(interleaved, address, mGroup.mAlign);
		mMetadata.Apply(store);
		mGroup.AddMetadata(store);
	}
}

extension VPWidenCanonicalIVRecipe
{
	public override void Execute(VPTransformState state)
	{
		let canonical = state.Get(mOperands[0], true);
		let type = canonical.mType;
		// Upstream uses a builder of its own here, which does not simplify.
		let builder = scope FoldingBuilder(state.mPrevBlock.Terminator);
		let isVector = state.mVF.IsVector;
		let start = isVector ? builder.CreateVectorSplat(state.mVF, canonical, "broadcast") : canonical;
		var step = StepForVF(builder, type, state.mVF, UnrollPart);
		if (isVector)
		{
			step = builder.CreateVectorSplat(state.mVF, step);
			step = builder.CreateAdd(step, VPBuilderUtils.StepVector(builder, step.mType));
		}
		state.SetVector(this, builder.CreateAdd(start, step, "vec.iv"));
	}
}

extension VPHeaderPHIRecipe
{
	protected BasicBlock PreheaderOf(VPTransformState state) => state.mBlocks[mParent.GetCFGPredecessor(0)];

	/// Behind the phis that are there
	protected PHINode InsertPhi(VPTransformState state, IRType type, StringView name)
	{
		let phi = PHINode.Create(type);
		let block = state.mPrevBlock;
		block.Insert(phi, block.FirstNonPhi);
		phi.SetName(name);
		return phi;
	}
}

extension VPFirstOrderRecurrencePHIRecipe
{
	public override void Execute(VPTransformState state)
	{
		let builder = state.mBuilder;
		var start = StartValue.LiveInIRValue;
		let preheader = PreheaderOf(state);
		if (state.mVF.IsVector)
		{
			scope InsertPointGuard(builder);
			builder.SetInsertPoint(preheader.Terminator);
			let int32 = builder.mContext.Int32Type;
			let last = builder.CreateSub(builder.CreateElementCount(int32, state.mVF), builder.GetInt32(1));
			let type = VectorUtils.ToVectorizedType(start.mType, state.mVF);
			start = builder.CreateInsertElement(builder.mContext.GetPoison(type), start, last, "vector.recur.init");
		}
		let phi = InsertPhi(state, start.mType, "vector.recur");
		phi.AddIncoming(start, preheader);
		state.SetVector(this, phi);
	}
}

extension VPReductionPHIRecipe
{
	public override void Execute(VPTransformState state)
	{
		let start = state.Get(StartValue, state.mVF.IsScalar || IsInLoop);
		let phi = InsertPhi(state, start.mType, "vec.phi");
		state.Set(this, phi, IsInLoop);
		phi.AddIncoming(start, PreheaderOf(state));
	}
}

extension VPWidenPHIRecipe
{
	public override void Execute(VPTransformState state)
	{
		let first = state.Get(mOperands[0]);
		state.SetVector(this, state.mBuilder.CreatePHI(first.mType, 2, mName));
	}
}

extension VPActiveLaneMaskPHIRecipe
{
	public override void Execute(VPTransformState state)
	{
		let start = state.Get(mOperands[0]);
		let phi = state.mBuilder.CreatePHI(start.mType, 2, "active.lane.mask");
		phi.AddIncoming(start, PreheaderOf(state));
		state.SetVector(this, phi);
	}
}
