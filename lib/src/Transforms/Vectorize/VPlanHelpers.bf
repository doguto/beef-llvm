// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VPlanHelpers.h, of VPBuilder in llvm/lib/Transforms/Vectorize/LoopVectorizationPlanner.h, and of the
// execution and the costs of blocks in llvm/lib/Transforms/Vectorize/VPlan.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Vectorize;

/// Powers of two from the start, without the end
struct VFRange
{
	public ElementCount mStart;
	public ElementCount mEnd;

	public this(ElementCount start, ElementCount end)
	{
		mStart = start;
		mEnd = end;
	}

	public bool IsEmpty => mEnd.mCount <= mStart.mCount;

	public Enumerator GetEnumerator() => .(mStart, mEnd);

	public struct Enumerator : IEnumerator<ElementCount>
	{
		ElementCount mCurrent;
		ElementCount mEnd;

		public this(ElementCount start, ElementCount end)
		{
			mCurrent = start;
			mEnd = end;
		}

		public Result<ElementCount> GetNext() mut
		{
			if (mCurrent.mCount >= mEnd.mCount)
				return .Err;
			let result = mCurrent;
			mCurrent = mCurrent.Times(2);
			return result;
		}
	}
}

/// What is known while the code of a plan is generated
class VPTransformState
{
	public TargetTransformInfo mTarget;
	public ElementCount mVF;
	/// The lane that is generated in a replicate region
	public int? mLane;
	Dictionary<VPValue, Value> mVectors = new .() ~ delete _;
	Dictionary<VPValue, List<Value>> mScalars = new .() ~ DeleteDictionaryAndValues!(_);

	/// The block that new ones are connected to
	public BasicBlock mPrevBlock;
	public BasicBlock mExitBlock;
	public Dictionary<VPBasicBlock, BasicBlock> mBlocks = new .() ~ delete _;

	public LoopInfo mLoopInfo;
	public AssumptionCache mAssumptions;
	public FoldingBuilder mBuilder;
	public VPlan mPlan;
	public Loop mCurrentParentLoop;
	public VPTypeAnalysis mTypes ~ delete _;
	public VPDominatorTree mTree ~ delete _;
	/// Locations tell the profiler how often their code stands for the original.
	bool mCountsCopies;

	public this(TargetTransformInfo target, ElementCount count, LoopInfo loopInfo, AssumptionCache assumptions, FoldingBuilder builder, VPlan plan,
		Loop parentLoop)
	{
		mTarget = target;
		mVF = count;
		mLoopInfo = loopInfo;
		mAssumptions = assumptions;
		mBuilder = builder;
		mPlan = plan;
		mCurrentParentLoop = parentLoop;
		mTypes = new .(plan);
		mTree = new .(plan);
		mCountsCopies = Discriminators.IsForProfiling(((VPIRBasicBlock)plan.mEntry).mBlock.mFunc) && !Discriminators.sIsFlowSensitive;
	}

	public void SetLocation(MDNode location)
	{
		var result = location;
		if (mCountsCopies && (location != null))
		{
			result = Discriminators.TryMultiplyDuplicationFactor(location, (uint32)mPlan.UF * (uint32)mVF.mCount);
			if (result == null)
				return;
		}
		mBuilder.mLocation = result;
	}

	public bool HasVector(VPValue value) => mVectors.ContainsKey(value);

	Value FindScalar(VPValue value, int lane)
	{
		if (mScalars.TryGetValue(value, let scalars))
			return (lane < scalars.Count) ? scalars[lane] : null;
		return null;
	}

	public void SetVector(VPValue value, Value vector) => mVectors[value] = vector;

	public void Set(VPValue value, Value scalar, int lane)
	{
		if (mScalars.TryAdd(value, ?, let list))
			*list = new .();
		let lanes = *list;
		while (lanes.Count <= lane)
			lanes.Add(null);
		lanes[lane] = scalar;
	}

	public void Set(VPValue value, Value result, bool isScalar)
	{
		if (isScalar)
			Set(value, result, (int)0);
		else
			SetVector(value, result);
	}

	public Value GetLane(VPValue value, int lane)
	{
		if (value.IsLiveIn)
			return value.mUnderlying;
		if (let scalar = FindScalar(value, lane))
			return scalar;
		if ((lane != 0) && VPUtils.IsSingleScalar(value))
		{
			if (let scalar = FindScalar(value, 0))
				return scalar;
		}
		// Spares an extraction.
		if (value.IsInst(.BuildVector))
			return Get(value.DefiningRecipe.GetOperand(lane), true);
		let vector = mVectors[value];
		if (!vector.mType.IsVector)
			return vector;
		return mBuilder.CreateExtractElement(vector, mBuilder.GetInt32(lane));
	}

	public Value Get(VPValue value, bool needsScalar = false)
	{
		if (needsScalar)
			return GetLane(value, 0);
		if (mVectors.TryGetValue(value, let known))
			return known;
		if (FindScalar(value, 0) == null)
		{
			let result = Broadcast(value.mUnderlying);
			SetVector(value, result);
			return result;
		}
		let scalar = GetLane(value, 0);
		if (mVF.IsScalar)
		{
			SetVector(value, scalar);
			return scalar;
		}
		// The vector is useful for all users if it follows the scalar at once.
		let block = mBuilder.mBlock;
		let before = mBuilder.mBefore;
		let inst = (Instruction)scalar;
		if (inst is PHINode)
			mBuilder.SetInsertPoint(inst.mParent.FirstNonPhi);
		else
		{
			mBuilder.mBlock = inst.mParent;
			mBuilder.mBefore = inst.mNext;
		}
		let vector = Broadcast(scalar);
		SetVector(value, vector);
		mBuilder.mBlock = block;
		mBuilder.mBefore = before;
		return vector;
	}

	Value Broadcast(Value value) => mVF.IsScalar ? value : mBuilder.CreateVectorSplat(mVF, value, "broadcast");

	/// Puts the scalar of a lane into a vector, or into the vectors of a struct.
	public Value PackScalar(VPValue value, Value vector, int lane)
	{
		let scalar = GetLane(value, lane);
		if (!vector.mType.IsStruct)
			return mBuilder.CreateInsertElement(vector, scalar, mBuilder.GetInt32(lane));
		var result = vector;
		for (int i < vector.mType.mContained.Count)
		{
			let element = mBuilder.CreateExtractValue(scalar, i);
			let field = mBuilder.CreateInsertElement(mBuilder.CreateExtractValue(result, i), element, mBuilder.GetInt32(lane));
			result = mBuilder.CreateInsertValue(result, field, i);
		}
		return result;
	}
}

/// What the costs of recipes depend on
class VPCostContext
{
	public TargetTransformInfo mTarget;
	public TargetLibraryInfo mLibrary;
	public VPTypeAnalysis mTypes ~ delete _;
	public Context mContext;
	public LoopVectorizationCostModel mModel;
	public HashSet<Instruction> mSkipCostComputation = new .() ~ delete _;
	public TargetCostKind mKind;
	public PredicatedScalarEvolution mEvolution;
	public Loop mLoop;
	public LoopVectorizeOptions mOptions;

	public this(VPlan plan, LoopVectorizationCostModel model)
	{
		mTarget = model.mTarget;
		mLibrary = model.mLibrary;
		mTypes = new .(plan);
		mContext = plan.Context;
		mModel = model;
		mKind = model.mKind;
		mEvolution = model.mEvolution;
		mLoop = model.mLoop;
		mOptions = model.mOptions;
	}

	public OperandValueInfo GetOperandInfo(VPValue value) =>
		(value.mKind == .IRValue) ? TargetTransformInfo.GetOperandInfo(value.mUnderlying) : default;

	/// Takes the results apart into lanes or puts them together, where that is necessary.
	public InstructionCost GetScalarizationOverhead(IRType resultType, Span<VPValue> operands, ElementCount count, bool alwaysIncludesReplicating = false)
	{
		if (count.IsScalar)
			return 0;
		InstructionCost cost = 0;
		if (!resultType.IsVoid)
		{
			let type = VectorUtils.ToVectorizedType(resultType, count);
			void Add(IRType vector)
			{
				cost += mTarget.GetScalarizationOverhead(vector, .AllOnes((int)count.mCount), true, false, mKind);
			}
			if (type.IsStruct)
			{
				for (let field in type.mContained)
					Add(field);
			}
			else
				Add(type);
		}
		let seen = scope HashSet<VPValue>();
		let types = scope List<IRType>();
		for (let operand in operands)
		{
			if ((operand.mKind == .IRValue) || (!alwaysIncludesReplicating && ((operand.mKind == .Replicate) || (operand.mKind == .PredInstPHI))) ||
				((operand.mKind == .Replicate) && (operand.DefiningRecipe.mOpcode == .Load)) || !seen.Add(operand))
				continue;
			types.Add(VectorUtils.ToVectorizedType(mTypes.Infer(operand), count));
		}
		return cost + mTarget.GetOperandsScalarizationOverhead(types, mKind);
	}
}

/// Creates recipes at a place.
class VPBuilder
{
	public VPBasicBlock mBlock;
	/// The end of the block for null
	public VPRecipe mBefore;

	public this()
	{
	}

	public this(VPBasicBlock block, VPRecipe before = null)
	{
		mBlock = block;
		mBefore = before;
	}

	public this(VPRecipe before)
	{
		SetInsertPoint(before);
	}

	public void SetInsertPoint(VPBasicBlock block, VPRecipe before = null)
	{
		mBlock = block;
		mBefore = before;
	}

	public void SetInsertPoint(VPRecipe before)
	{
		mBlock = before.mParent;
		mBefore = before;
	}

	public void SetInsertPointAfter(VPRecipe recipe)
	{
		mBlock = recipe.mParent;
		mBefore = recipe.mNext;
	}

	public T Insert<T>(T recipe) where T : VPRecipe
	{
		if (mBlock != null)
			mBlock.Insert(recipe, mBefore);
		return recipe;
	}

	public VPInstruction CreateNaryOp(VPOpcode opcode, Span<VPValue> operands, MDNode location = null, StringView name = default) =>
		Insert(new VPInstruction(opcode, operands, VPIRFlags(), VPIRMetadata(), location, name));

	public VPInstruction CreateNaryOp(VPOpcode opcode, Span<VPValue> operands, VPIRFlags flags, MDNode location = null, StringView name = default) =>
		Insert(new VPInstruction(opcode, operands, flags, VPIRMetadata(), location, name));

	/// With everything that the instruction has besides its operands
	public VPInstruction CreateNaryOp(VPOpcode opcode, Span<VPValue> operands, Instruction inst, VPIRFlags flags, VPIRMetadata metadata, MDNode location,
		StringView name = default)
	{
		let result = Insert(new VPInstruction(opcode, operands, flags, metadata, location, name));
		result.mUnderlying = inst;
		return result;
	}

	public VPInstruction CreateTyped(VPOpcode opcode, Span<VPValue> operands, IRType type, VPIRFlags flags = default, MDNode location = null,
		StringView name = default) => Insert(new VPInstruction(opcode, operands, type, flags, VPIRMetadata(), location, name));

	public VPInstruction CreateOp(VPOpcode opcode, VPValue a, MDNode location = null, StringView name = default) =>
		CreateNaryOp(opcode, .(scope VPValue[](a)), location, name);
	public VPInstruction CreateOp(VPOpcode opcode, VPValue a, VPValue b, MDNode location = null, StringView name = default) =>
		CreateNaryOp(opcode, .(scope VPValue[](a, b)), location, name);
	public VPInstruction CreateOverflowingOp(VPOpcode opcode, VPValue a, VPValue b, bool nuw = false, bool nsw = false, MDNode location = null,
		StringView name = default) => CreateNaryOp(opcode, .(scope VPValue[](a, b)), VPIRFlags.Wrap(nuw, nsw), location, name);
	public VPInstruction CreateNot(VPValue value, MDNode location = null, StringView name = default) => CreateOp(.Not, value, location, name);
	public VPInstruction CreateAnd(VPValue a, VPValue b, MDNode location = null, StringView name = default) => CreateOp(.And, a, b, location, name);
	public VPInstruction CreateOr(VPValue a, VPValue b, MDNode location = null, StringView name = default) =>
		CreateNaryOp(.Or, .(scope VPValue[](a, b)), VPIRFlags(.DisjointOp, .None), location, name);
	public VPInstruction CreateLogicalAnd(VPValue a, VPValue b, MDNode location = null, StringView name = default) =>
		CreateOp(.LogicalAnd, a, b, location, name);
	public VPInstruction CreateSelect(VPValue condition, VPValue ifTrue, VPValue ifFalse, MDNode location = null, StringView name = default,
		FastMathFlags? flags = null) =>
		CreateNaryOp(.Select, .(scope VPValue[](condition, ifTrue, ifFalse)), flags.HasValue ? VPIRFlags(flags.Value) : VPIRFlags(), location, name);
	public VPInstruction CreateICmp(CmpPredicate predicate, VPValue a, VPValue b, MDNode location = null, StringView name = default) =>
		CreateNaryOp(.ICmp, .(scope VPValue[](a, b)), VPIRFlags(predicate), location, name);
	public VPInstruction CreateFCmp(CmpPredicate predicate, VPValue a, VPValue b, MDNode location = null, StringView name = default) =>
		CreateNaryOp(.FCmp, .(scope VPValue[](a, b)), VPIRFlags(predicate), location, name);
	public VPInstruction CreatePtrAdd(VPValue pointer, VPValue offset, MDNode location = null, StringView name = default) =>
		CreateNoWrapPtrAdd(pointer, offset, .None(), location, name);
	public VPInstruction CreateNoWrapPtrAdd(VPValue pointer, VPValue offset, GEPNoWrapFlags flags, MDNode location = null, StringView name = default) =>
		CreateNaryOp(.PtrAdd, .(scope VPValue[](pointer, offset)), VPIRFlags(flags), location, name);
	public VPInstruction CreateWidePtrAdd(VPValue pointer, VPValue offset, MDNode location = null, StringView name = default) =>
		CreateNaryOp(.WidePtrAdd, .(scope VPValue[](pointer, offset)), VPIRFlags(GEPNoWrapFlags.None()), location, name);
	public VPInstruction CreateScalarPhi(Span<VPValue> incoming, MDNode location, StringView name = default) =>
		Insert(VPInstruction.NewPhi(incoming, location, name));

	public VPValue CreateElementCount(IRType type, ElementCount count)
	{
		let number = mBlock.mPlan.GetConstantInt(type, count.mCount);
		if (!count.mScalable)
			return number;
		let scale = CreateTyped(.VScale, default, type);
		return (count.mCount == 1) ? scale : CreateOverflowingOp(.Mul, scale, number, true, false);
	}

	public VPDerivedIVRecipe CreateDerivedIV(InductionKind kind, Instruction fpBinOp, VPValue start, VPValue current, VPValue step, StringView name = default) =>
		Insert(new VPDerivedIVRecipe(kind, fpBinOp, start, current, step, name));

	public VPInstruction CreateScalarCast(VPOpcode opcode, VPValue value, IRType type, MDNode location, VPIRFlags flags = default, VPIRMetadata metadata = default) =>
		Insert(new VPInstruction(opcode, .(scope VPValue[](value)), type, flags, metadata, location));

	public VPValue CreateScalarZExtOrTrunc(VPValue value, IRType type, IRType sourceType, MDNode location)
	{
		if (type == sourceType)
			return value;
		return CreateScalarCast((type.ScalarSizeInBits < sourceType.ScalarSizeInBits) ? .Trunc : .ZExt, value, type, location);
	}

	public VPWidenCastRecipe CreateWidenCast(VPOpcode opcode, VPValue value, IRType type)
	{
		VPIRFlags flags = default;
		if (opcode == .Trunc)
			flags.mKind = .Trunc;
		else if (opcode == .ZExt)
			flags.mKind = .NonNegOp;
		return Insert(new VPWidenCastRecipe(opcode, value, type, null, flags));
	}

	public VPScalarIVStepsRecipe CreateScalarIVSteps(Opcode opcode, Instruction fpBinOp, VPValue iv, VPValue step, VPValue count, MDNode location) =>
		Insert(new VPScalarIVStepsRecipe(iv, step, count, opcode, (fpBinOp != null) ? FastMathFlags(fpBinOp.mFlags) : FastMathFlags(), location));

	public VPExpandSCEVRecipe CreateExpandSCEV(SCEV expr) => Insert(new VPExpandSCEVRecipe(expr));
}

extension VPBasicBlock
{
	protected void ExecuteRecipes(VPTransformState state)
	{
		for (let recipe in Recipes)
		{
			state.SetLocation(recipe.mLocation);
			recipe.Execute(state);
		}
	}

	/// Registers the block in its loop and lets the predecessors branch to it.
	protected void ConnectToPredecessors(VPTransformState state)
	{
		let newBlock = state.mBlocks[this];
		var loop = state.mCurrentParentLoop;
		// An exit block is in the loop that it was in, and so are blocks that only lead there.
		let exit = SingleSuccessor ?? this;
		if (state.mPlan.IsExitBlock(exit))
			loop = state.mLoopInfo.GetLoop(((VPIRBasicBlock)exit).mBlock);
		if ((loop != null) && (state.mLoopInfo.GetLoop(newBlock) == null))
			state.mLoopInfo.AddBlock(newBlock, loop);

		// There is no block for the latch yet.
		let count = VPBlock.IsHeader(this, state.mTree) ? 1 : mPreds.Count;
		for (int i < count)
		{
			let pred = mPreds[i].ExitingBasicBlock;
			let predBlock = state.mBlocks[pred];
			let terminator = predBlock.Terminator;
			if (terminator.mOpcode == .Unreachable)
			{
				let branch = new Instruction(.Br, newBlock.Context.VoidType, newBlock);
				branch.DebugLoc = terminator.DebugLoc;
				terminator.EraseFromParent();
				predBlock.Insert(branch);
			}
			else if (terminator.NumSuccessors == 1)
				terminator.SetSuccessor(0, newBlock);
			else
				terminator.SetSuccessor((pred.HierarchicalSuccessors[0] == this) ? 0 : 1, newBlock);
		}
	}

	public override void Execute(VPTransformState state)
	{
		if (VPBlock.IsHeader(this, state.mTree))
		{
			let loop = new Loop();
			if (state.mCurrentParentLoop != null)
				state.mCurrentParentLoop.AddChild(loop);
			else
				state.mLoopInfo.mTopLevel.Add(loop);
			state.mCurrentParentLoop = loop;
		}

		// The entry and the exit of a replicate region go on with the block that is there.
		if ((state.mLane.HasValue && (this == mParent.mEntry)) || (SingleHierarchicalPredecessor is VPRegionBlock))
			state.mBlocks[this] = state.mPrevBlock;
		else
		{
			let newBlock = new BasicBlock(state.mPrevBlock.Context);
			state.mPrevBlock.mFunc.Insert(newBlock, state.mExitBlock);
			newBlock.SetName(mName);
			state.mBuilder.SetInsertPoint(newBlock);
			// Until the successors are there
			state.mBuilder.SetInsertPoint(state.mBuilder.CreateUnreachable());
			state.mPrevBlock = newBlock;
			state.mBlocks[this] = newBlock;
			ConnectToPredecessors(state);
		}
		ExecuteRecipes(state);
		if (VPBlock.IsLatch(this, state.mTree))
			state.mCurrentParentLoop = state.mCurrentParentLoop.Parent;
	}
}

extension VPIRBasicBlock
{
	public override void Execute(VPTransformState state)
	{
		// Goes to its final position unless it is connected.
		if (!mBlock.HasPredecessors && (mBlock.Terminator.NumSuccessors == 0))
			BasicBlockUtils.MoveAfter(mBlock, state.mPrevBlock);
		state.mBuilder.SetInsertPoint(mBlock.Terminator);
		state.mPrevBlock = mBlock;
		state.mBlocks[this] = mBlock;
		ExecuteRecipes(state);
		let terminator = mBlock.Terminator;
		if ((SingleSuccessor != null) && (terminator.mOpcode == .Unreachable))
		{
			state.mBuilder.SetInsertPoint(terminator);
			// The target is not known yet.
			state.mBuilder.CreateBr(mBlock);
			terminator.EraseFromParent();
		}
		ConnectToPredecessors(state);
	}
}

extension VPRegionBlock
{
	/// Only for replicate regions; those of loops have been dissolved.
	public override void Execute(VPTransformState state)
	{
		Runtime.Assert(mIsReplicator);
		let blocks = mEntry.ReversePostOrder<VPBlock>(scope .());
		for (int lane < (int)state.mVF.mCount)
		{
			state.mLane = lane;
			for (let block in blocks)
				block.Execute(state);
		}
		state.mLane = null;
	}

	public override InstructionCost Cost(ElementCount count, VPCostContext context)
	{
		if (!mIsReplicator)
		{
			InstructionCost cost = 0;
			for (let block in mEntry.DepthFirst<VPBlock>(scope .()))
				cost += block.Cost(count, context);
			// Upstream takes the number of times that the option was given.
			return cost + (context.mOptions.IsGiven("force-target-instruction-cost") ? 1 : context.mTarget.GetCFInstrCost(.Br, context.mKind));
		}
		if (count.mScalable)
			return .Invalid;
		return ((VPBasicBlock)mEntry.mSuccs[0]).Cost(count, context);
	}
}
