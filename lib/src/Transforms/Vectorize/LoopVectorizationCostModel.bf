// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/LoopVectorize.cpp: LoopVectorizationCostModel
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Vectorize;

enum ScalarEpilogueLowering
{
	Allowed,
	NotAllowedOptSize,
	/// The trip count is so small that the cost of the body dominates; without checks at run time.
	NotAllowedLowTripLoop,
	NotNeededUsePredicate,
	/// The tail must be folded, or nothing is vectorized.
	NotAllowedUsePredicate
}

enum InstWidening
{
	case Unknown, Widen, WidenReverse, Interleave, GatherScatter, Scalarize, VectorCall, IntrinsicCall;
}

struct CallWideningDecision
{
	public InstWidening mKind;
	public IRFunction mVariant;
	public IntrinsicID mIntrinsic;
	/// -1 if there is no mask
	public int mMaskPosition;
	public InstructionCost mCost;

	public this(InstWidening kind, IRFunction variant, IntrinsicID intrinsic, int maskPosition, InstructionCost cost)
	{
		mKind = kind;
		mVariant = variant;
		mIntrinsic = intrinsic;
		mMaskPosition = maskPosition;
		mCost = cost;
	}
}

/// Decides how each instruction of the loop is vectorized, and what that costs. Scalable vectors are not supported by it.
class LoopVectorizationCostModel
{
	/// What was decided for one vectorization factor
	class Decisions
	{
		public Dictionary<Instruction, (InstWidening kind, InstructionCost cost)> mWidening = new .() ~ delete _;
		public Dictionary<Instruction, CallWideningDecision> mCalls = new .() ~ delete _;
		public HashSet<Instruction> mUniforms ~ delete _;
		public HashSet<Instruction> mScalars ~ delete _;
		public HashSet<Instruction> mForcedScalars = new .() ~ delete _;
		public Dictionary<Instruction, InstructionCost> mInstsToScalarize ~ delete _;
		public HashSet<BasicBlock> mPredicatedBlocks = new .() ~ delete _;
	}

	public Loop mLoop;
	public PredicatedScalarEvolution mEvolution;
	public LoopInfo mLoopInfo;
	public LoopVectorizationLegality mLegal;
	public TargetTransformInfo mTarget;
	public TargetLibraryInfo mLibrary;
	public DemandedBits mDemandedBits;
	public AssumptionCache mAssumptions;
	public AnalysisManager mAnalyses;
	public IRFunction mFunc;
	public LoopVectorizeHints mHints;
	public LoopVectorizeOptions mOptions;
	public InterleavedAccessInfo mInterleave;
	public bool mOptForSize;
	public TargetCostKind mKind;

	public HashSet<Value> mValuesToIgnore = new .() ~ delete _;
	public HashSet<Value> mVecValuesToIgnore = new .() ~ delete _;
	public HashSet<IRType> mElementTypes = new .() ~ delete _;
	Dictionary<int, Decisions> mDecisions = new .() ~ DeleteDictionaryAndValues!(_);
	/// The smallest widths that operations can be done in
	public Dictionary<Instruction, uint64> mMinimalBitwidths = new .() ~ delete _;
	public ScalarEpilogueLowering mScalarEpilogue;
	TailFoldingStyle? mTailFolding;
	TailFoldingStyle? mTailFoldingWithoutOverflow;
	public int? mMaxSafeElements;
	public HashSet<PHINode> mInLoopReductions = new .() ~ delete _;
	Dictionary<Instruction, Instruction> mInLoopChains = new .() ~ delete _;
	int mNumPredStores;
	public ElementCount mMaxFactorWithoutMaxBandwidth = .GetFixed(0);

	public this(ScalarEpilogueLowering scalarEpilogue, Loop loop, PredicatedScalarEvolution evolution, LoopInfo loopInfo, LoopVectorizationLegality legal,
		TargetTransformInfo target, TargetLibraryInfo library, DemandedBits demandedBits, AssumptionCache assumptions, AnalysisManager analyses,
		LoopVectorizeHints hints, LoopVectorizeOptions options, InterleavedAccessInfo interleave, bool optForSize)
	{
		mScalarEpilogue = scalarEpilogue;
		mLoop = loop;
		mEvolution = evolution;
		mLoopInfo = loopInfo;
		mLegal = legal;
		mTarget = target;
		mLibrary = library;
		mDemandedBits = demandedBits;
		mAssumptions = assumptions;
		mAnalyses = analyses;
		mHints = hints;
		mOptions = options;
		mInterleave = interleave;
		mOptForSize = optForSize;
		mFunc = loop.Header.mFunc;
		mKind = mFunc.HasMinSize ? .CodeSize : .RecipThroughput;
	}

	Decisions For(ElementCount count)
	{
		if (!mDecisions.TryGetValue((.)count.mCount, var decisions))
		{
			decisions = new .();
			mDecisions[(.)count.mCount] = decisions;
		}
		return decisions;
	}

	public void InvalidateDecisions()
	{
		for (let decisions in mDecisions.Values)
		{
			decisions.mWidening.Clear();
			decisions.mCalls.Clear();
			DeleteAndNullify!(decisions.mUniforms);
			DeleteAndNullify!(decisions.mScalars);
		}
	}

	// Trip counts

	/// 0 if it is not known
	public static int GetConstantTripCount(ScalarEvolution evolution, Loop loop) => evolution.GetSmallConstantTripCount(loop);

	public static int? GetBestKnownTripCount(PredicatedScalarEvolution evolution, Loop loop, LoopVectorizeOptions options, bool canUseConstantMax = true)
	{
		let exact = GetConstantTripCount(evolution.mSE, loop);
		if (exact != 0)
			return exact;
		if (options.mLoopVectorizeWithBlockFrequency)
		{
			let estimate = loop.EstimatedTripCount;
			if (estimate != null)
				return (int)estimate.Value;
		}
		if (!canUseConstantMax)
			return null;
		let max = evolution.GetSmallConstantMaxTripCount();
		return (max != 0) ? (int)max : null;
	}

	// Simple questions

	public bool UsesOrderedReductions(RecurrenceDescriptor reduction) => !mHints.AllowsReordering && reduction.mIsOrdered;
	public bool IsInLoopReduction(PHINode phi) => mInLoopReductions.Contains(phi);
	public bool HasPredStores => mNumPredStores > 0;

	public bool IsProfitableToScalarize(Instruction inst, ElementCount count) => For(count).mInstsToScalarize.ContainsKey(inst);

	public HashSet<Instruction> GetForcedScalars(ElementCount count) => For(count).mForcedScalars;
	/// With their costs. May be null.
	public Dictionary<Instruction, InstructionCost> GetInstsToScalarize(ElementCount count) => For(count).mInstsToScalarize;

	public bool IsUniformAfterVectorization(Instruction inst, ElementCount count)
	{
		// A probe is counted once for each iteration.
		if (inst.IntrinsicID == .Pseudoprobe)
			return false;
		return count.IsScalar || For(count).mUniforms.Contains(inst);
	}

	public bool IsScalarAfterVectorization(Instruction inst, ElementCount count) => count.IsScalar || For(count).mScalars.Contains(inst);

	public bool CanTruncateToMinimalBitwidth(Instruction inst, ElementCount count)
	{
		if (inst == null)
			return false;
		if (!mMinimalBitwidths.TryGetValue(inst, let width))
			return false;
		if ((inst.mOpcode == .Trunc) && ((uint64)inst.mType.ScalarSizeInBits < width))
			return false;
		return count.IsVector && !IsProfitableToScalarize(inst, count) && !IsScalarAfterVectorization(inst, count);
	}

	void SetWidening(Instruction inst, ElementCount count, InstWidening kind, InstructionCost cost)
	{
		For(count).mWidening[inst] = (kind, cost);
	}

	void SetWidening(InterleaveGroup group, ElementCount count, InstWidening kind, InstructionCost cost)
	{
		var insertCost = cost;
		InstructionCost otherCost = 0;
		if (kind != .Interleave)
		{
			insertCost = cost / group.NumMembers;
			otherCost = insertCost;
		}
		for (int i < group.mFactor)
		{
			let member = group.GetMember(i);
			if (member != null)
				SetWidening(member, count, kind, (group.mInsertPos == member) ? insertCost : otherCost);
		}
	}

	public InstWidening GetWidening(Instruction inst, ElementCount count) =>
		For(count).mWidening.TryGetValue(inst, let decision) ? decision.kind : .Unknown;
	public InstructionCost GetWideningCost(Instruction inst, ElementCount count) => For(count).mWidening[inst].cost;

	public CallWideningDecision GetCallWidening(CallBase call, ElementCount count) =>
		For(count).mCalls.TryGetValue(call, let decision) ? decision : .(.Unknown, null, .None, -1, 0);

	public bool IsOptimizableIVTruncate(Instruction inst, ElementCount count)
	{
		if (inst.mOpcode != .Trunc)
			return false;
		let op = inst.GetOperand(0);
		// A truncation that is free does not need an induction variable of its own.
		if ((op != mLegal.mPrimaryInduction) && mTarget.IsTruncateFree(Widen(op.mType, count), Widen(inst.mType, count)))
			return false;
		return mLegal.IsInductionPhi(op);
	}

	static IRType Widen(IRType type, ElementCount count) =>
		(count.IsScalar || type.IsVoid || !VectorUtils.CanVectorizeType(type)) ? type : VectorUtils.ToVectorizedType(type, count);
	static IRType VectorOf(IRType element, IRType shape) => element.mContext.GetVector(element, (.)shape.NumElements, shape.IsScalableVector);

	/// Of the vectors in a widened type
	InstructionCost GetElementsCost(IRType wide, ElementCount count, bool isInsert, bool isExtract)
	{
		let all = APInt.AllOnes((.)count.mCount);
		if (!wide.IsStruct)
			return mTarget.GetScalarizationOverhead(wide, all, isInsert, isExtract, mKind);
		InstructionCost cost = 0;
		for (let type in wide.mContained)
			cost += mTarget.GetScalarizationOverhead(type, all, isInsert, isExtract, mKind);
		return cost;
	}

	public void CollectDecisions(ElementCount count)
	{
		if (count.IsScalar || (For(count).mUniforms != null))
			return;
		SetCostBasedWidening(count);
		CollectLoopUniforms(count);
		SetVectorizedCallDecisions(count);
		CollectLoopScalars(count);
		CollectInstsToScalarize(count);
	}

	public bool SelectUserFactor(ElementCount count)
	{
		CollectDecisions(count);
		return ExpectedCost(count).IsValid;
	}

	bool IsLegalMaskedAccess(MemoryInst inst)
	{
		let type = inst.AccessType;
		if (mLegal.IsConsecutivePtr(type, inst.Pointer) == 0)
			return false;
		return (inst.mOpcode == .Load) ? mTarget.IsLegalMaskedLoad(type, inst.mAlign) : mTarget.IsLegalMaskedStore(type, inst.mAlign);
	}

	public bool IsLegalGatherOrScatter(Instruction inst, ElementCount count)
	{
		if ((inst.mOpcode != .Load) && (inst.mOpcode != .Store))
			return false;
		let memory = (MemoryInst)inst;
		let type = count.IsVector ? VectorUtils.ToVectorizedType(memory.AccessType, count) : memory.AccessType;
		return (inst.mOpcode == .Load) ? mTarget.IsLegalMaskedGather(type, memory.mAlign) : mTarget.IsLegalMaskedScatter(type, memory.mAlign);
	}

	bool IsDivRemScalarWithPredication(InstructionCost scalar, InstructionCost safeDivisor)
	{
		if (mOptions.IsGiven("force-widen-divrem-via-safe-divisor"))
			return !mOptions.mForceWidenDivremViaSafeDivisor;
		return scalar < safeDivisor;
	}

	static bool IsIrregular(IRType type, DataLayout layout) => layout.AllocSize(type) * 8 != layout.SizeInBits(type);

	/// A scalar iteration must follow even if the trip count is a multiple of the factor.
	public bool RequiresScalarEpilogue(bool isVectorizing)
	{
		if (!IsScalarEpilogueAllowed)
			return false;
		if ((mLoop.ExitingBlock != mLoop.Latch) && !(mOptions.mEnableEarlyExitVectorization && mLegal.HasUncountableEarlyExit))
			return true;
		return isVectorizing && mInterleave.mRequiresScalarEpilogue;
	}

	public bool IsScalarEpilogueAllowed => mScalarEpilogue == .Allowed;
	public bool PrefersPredicatedLoop => (mScalarEpilogue == .NotNeededUsePredicate) || (mScalarEpilogue == .NotAllowedUsePredicate);

	public TailFoldingStyle GetTailFoldingStyle(bool incrementMayOverflow = true) => (incrementMayOverflow ? mTailFolding : mTailFoldingWithoutOverflow) ?? .None;
	public bool FoldsTail => GetTailFoldingStyle() != .None;

	void SetTailFoldingStyles()
	{
		if (!mLegal.CanFoldTailByMasking())
		{
			mTailFolding = .None;
			mTailFoldingWithoutOverflow = .None;
			return;
		}
		// What all targets without predicates prefer
		let style = mOptions.mForceTailFoldingStyle ?? .DataWithoutLaneMask;
		mTailFolding = style;
		mTailFoldingWithoutOverflow = style;
	}

	public bool BlockNeedsPredicationForAnyReason(BasicBlock block) => FoldsTail || mLegal.BlockNeedsPredication(block);
	public bool UsesPredicatedReductionSelect => mOptions.mPreferPredicatedReductionSelect || mTarget.PreferPredicatedReductionSelect;

	public bool UsesMaskedInterleavedAccesses => mOptions.IsGiven("enable-masked-interleaved-mem-accesses") ?
		mOptions.mEnableMaskedInterleavedMemAccesses : mTarget.EnableMaskedInterleavedAccessVectorization;

	bool NeedsExtract(Value value, ElementCount count)
	{
		let inst = value as Instruction;
		if (count.IsScalar || (inst == null) || !mLoop.Contains(inst.mParent) || mLoop.IsInvariant(inst) || (GetWidening(inst, count) == .Scalarize))
			return false;
		if ((inst.mOpcode == .Call) && (GetCallWidening((.)inst, count).mKind == .Scalarize))
			return false;
		// The scalars may not be known yet; then this is assumed to be a vector.
		return (For(count).mScalars == null) || !IsScalarAfterVectorization(inst, count);
	}

	// Predication

	public bool IsScalarWithPredication(Instruction inst, ElementCount count)
	{
		if (!IsPredicatedInst(inst))
			return false;
		switch (inst.mOpcode)
		{
		case .Call: return count.IsScalar || (GetCallWidening((.)inst, count).mKind == .Scalarize);
		case .Load, .Store: return !IsLegalMaskedAccess((.)inst) && !IsLegalGatherOrScatter(inst, count);
		case .UDiv, .SDiv, .URem, .SRem:
			let (scalar, safeDivisor) = GetDivRemSpeculationCost(inst, count);
			return IsDivRemScalarWithPredication(scalar, safeDivisor);
		default: return true;
		}
	}

	public bool IsPredicatedInst(Instruction inst)
	{
		if (ValueTracking.IsSafeToSpeculativelyExecute(inst))
			return false;
		switch (inst.mOpcode)
		{
		case .Load, .Store, .Call:
			if (!mLegal.IsMaskRequired(inst))
				return false;
		case .Br, .Switch, .PHI, .Alloca: return false;
		default:
		}
		if (mLegal.BlockNeedsPredication(inst.mParent))
			return true;
		if (!FoldsTail)
			return false;
		// Executed in every iteration, now below a mask of which the first lane is set. What does the same in all lanes needs no mask.
		switch (inst.mOpcode)
		{
		case .Load: return !mLegal.IsInvariant(((MemoryInst)inst).Pointer);
		case .Store: return !(mLegal.IsInvariant(((MemoryInst)inst).Pointer) && mLoop.IsInvariant(inst.GetOperand(0)));
		case .UDiv, .URem: return !mLegal.IsInvariant(inst.GetOperand(1));
		// Calls, and signed divisions, which can overflow for the lanes that are off
		default: return true;
		}
	}

	BlockFrequencyInfo mFrequencies;

	public int GetPredBlockCostDivisor(TargetCostKind kind, BasicBlock block)
	{
		if ((kind == .CodeSize) || !mLegal.BlockNeedsPredication(block))
			return 1;
		if (mFrequencies == null)
			mFrequencies = mAnalyses.Get<BlockFrequencyInfo>(mFunc);
		return (int)Math.Round((double)mFrequencies[mLoop.Header].mValue / (double)mFrequencies[block].mValue);
	}

	/// A division below a mask can be done for each lane on its own, or with a divisor that is made safe.
	public (InstructionCost scalar, InstructionCost safeDivisor) GetDivRemSpeculationCost(Instruction inst, ElementCount count)
	{
		let lanes = (int)count.mCount;
		InstructionCost scalar = mTarget.GetCFInstrCost(.PHI, mKind) * lanes;
		scalar += mTarget.GetArithmeticInstrCost(inst.mOpcode, inst.mType, mKind) * lanes;
		scalar += GetScalarizationOverhead(inst, count);
		scalar = scalar / GetPredBlockCostDivisor(mKind, inst.mParent);

		let type = Widen(inst.mType, count);
		InstructionCost safe = mTarget.GetCmpSelInstrCost(.Select, type, Widen(inst.mType.mContext.Int1Type, count), null, mKind);
		safe += mTarget.GetArithmeticInstrCost(inst.mOpcode, type, mKind, default, default, scope Value[](inst.GetOperand(0), inst.GetOperand(1)), inst);
		return (scalar, safe);
	}

	// Memory accesses

	bool CanWidenInterleavedAccess(MemoryInst inst, ElementCount count)
	{
		let group = mInterleave.GetGroup(inst);
		let layout = inst.mParent.DataLayout;
		let type = inst.AccessType;
		if (IsIrregular(type, layout))
			return false;
		bool IsNonIntegral(IRType type) => type.IsPointer && layout.IsNonIntegralPointerType(type);
		let isNonIntegral = IsNonIntegral(type);
		for (int i < group.mFactor)
		{
			let member = (MemoryInst)group.GetMember(i);
			if (member == null)
				continue;
			let memberType = member.AccessType;
			if (IsNonIntegral(memberType) != isNonIntegral)
				return false;
			if (isNonIntegral && (type.AddressSpace != memberType.AddressSpace))
				return false;
		}
		// A mask is needed if the block is predicated, or for the gaps.
		let isLoad = inst.mOpcode == .Load;
		let needsPredicate = BlockNeedsPredicationForAnyReason(inst.mParent) && mLegal.IsMaskRequired(inst);
		let needsMaskForGaps = isLoad ? (group.RequiresScalarEpilogue && !IsScalarEpilogueAllowed) : !group.IsFull;
		if (!needsPredicate && !needsMaskForGaps)
			return true;
		if (group.mIsReverse)
			return false;
		return isLoad ? mTarget.IsLegalMaskedLoad(type, inst.mAlign) : mTarget.IsLegalMaskedStore(type, inst.mAlign);
	}

	bool CanWidenMemoryInst(MemoryInst inst, ElementCount count) => (mLegal.IsConsecutivePtr(inst.AccessType, inst.Pointer) != 0) &&
		!IsScalarWithPredication(inst, count) && !IsIrregular(inst.AccessType, inst.mParent.DataLayout);

	static MemoryInst LoadOrStore(Instruction inst) => ((inst.mOpcode == .Load) || (inst.mOpcode == .Store)) ? (MemoryInst)inst : null;

	void CollectLoopUniforms(ElementCount count)
	{
		let decisions = For(count);
		let uniforms = new HashSet<Instruction>();
		decisions.mUniforms = uniforms;
		bool IsOutOfScope(Value value)
		{
			let inst = value as Instruction;
			return (inst == null) || !mLoop.Contains(inst.mParent);
		}
		// Instructions of which only the first lane is demanded
		let worklist = scope List<Instruction>();
		let listed = scope HashSet<Instruction>();
		void AddIfAllowed(Instruction inst)
		{
			if (!IsOutOfScope(inst) && !IsPredicatedInst(inst) && listed.Add(inst))
				worklist.Add(inst);
		}

		// Conditions of branches that leave the loop
		let exiting = scope List<BasicBlock>();
		mLoop.GetExitingBlocks(exiting);
		for (let block in exiting)
		{
			if (mLegal.HasUncountableEarlyExit && (mLoop.Latch != block))
				continue;
			let condition = block.Terminator.GetOperand(0) as Instruction;
			if ((condition != null) && mLoop.Contains(condition.mParent) && condition.HasOneUse)
				AddIfAllowed(condition);
		}

		let previous = count.DividedBy(2);
		HashSet<Instruction> previousUniforms = null;
		if (previous.IsVector && mDecisions.TryGetValue((.)previous.mCount, let previousDecisions))
			previousUniforms = previousDecisions.mUniforms;
		bool IsUniformMemOpUse(Instruction inst)
		{
			if ((previousUniforms != null) && !previousUniforms.Contains(inst))
				return false;
			if (!mLegal.IsUniformMemOp(inst, count))
				return false;
			return (inst.mOpcode == .Load) || mLoop.IsInvariant(inst.GetOperand(0));
		}
		bool IsUniformDecision(Instruction inst)
		{
			if (IsUniformMemOpUse(inst))
				return true;
			let widening = GetWidening(inst, count);
			return (widening == .Widen) || (widening == .WidenReverse) || (widening == .Interleave);
		}
		bool IsVectorizedMemAccessUse(Instruction inst, Value pointer)
		{
			let memory = LoadOrStore(inst);
			if ((memory == null) || ((inst.mOpcode == .Store) && (inst.GetOperand(0) == pointer)))
				return false;
			return (memory.Pointer == pointer) && (IsUniformDecision(inst) || mLegal.IsInvariant(pointer));
		}

		// Addresses of which one use at least demands the first lane only
		let withUniformUse = scope List<Value>();
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				switch (inst.IntrinsicID)
				{
				case .Sideeffect, .ExperimentalNoaliasScopeDecl, .Assume, .LifetimeStart, .LifetimeEnd:
					if (mLoop.HasInvariantOperands(inst))
						AddIfAllowed(inst);
				default:
				}
				if ((inst.mOpcode == .ExtractValue) && IsOutOfScope(inst.GetOperand(0)))
				{
					AddIfAllowed(inst);
					continue;
				}
				let memory = LoadOrStore(inst);
				if (memory == null)
					continue;
				let pointer = memory.Pointer;
				if ((pointer is Instruction) && mLegal.IsUniform(pointer, count))
					AddIfAllowed((.)pointer);
				if (IsUniformMemOpUse(inst))
					AddIfAllowed(inst);
				if (IsVectorizedMemAccessUse(inst, pointer) && !withUniformUse.Contains(pointer))
					withUniformUse.Add(pointer);
			}
		}
		for (let value in withUniformUse)
		{
			if (IsOutOfScope(value))
				continue;
			bool areAll = true;
			for (let use in value.Uses)
			{
				let user = (Instruction)use.mUser;
				if (!mLoop.Contains(user.mParent) || !IsVectorizedMemAccessUse(user, value))
					areAll = false;
			}
			if (areAll)
				AddIfAllowed((.)value);
		}

		// Operands all of whose users are uniform
		for (int i = 0; i < worklist.Count; i++)
		{
			let inst = worklist[i];
			for (int index < inst.NumOperands)
			{
				let op = inst.GetOperand(index) as Instruction;
				if ((op == null) || IsOutOfScope(op) || ((op.mOpcode == .PHI) && mLegal.IsFixedOrderRecurrence((.)op)))
					continue;
				bool areAll = true;
				for (let use in op.Uses)
				{
					let user = (Instruction)use.mUser;
					if (!listed.Contains(user) && !IsVectorizedMemAccessUse(user, op))
					{
						areAll = false;
						break;
					}
				}
				if (areAll)
					AddIfAllowed(op);
			}
		}

		// Phis are in cycles, where each needs the other to be uniform.
		let latch = mLoop.Latch;
		for (let phi in mLegal.mInductionPhis)
		{
			let update = (Instruction)phi.GetValueFor(latch);
			bool isUniform = true;
			for (let use in phi.Uses)
			{
				let user = (Instruction)use.mUser;
				isUniform &= (user == update) || !mLoop.Contains(user.mParent) || listed.Contains(user) || IsVectorizedMemAccessUse(user, phi);
			}
			if (!isUniform)
				continue;
			for (let use in update.Uses)
			{
				let user = (Instruction)use.mUser;
				isUniform &= (user == phi) || listed.Contains(user) || IsVectorizedMemAccessUse(user, update);
			}
			if (!isUniform)
				continue;
			AddIfAllowed(phi);
			AddIfAllowed(update);
		}
		for (let inst in worklist)
			uniforms.Add(inst);
	}

	void CollectLoopScalars(ElementCount count)
	{
		let decisions = For(count);
		let worklist = scope List<Instruction>();
		let listed = scope HashSet<Instruction>();
		void Add(Instruction inst)
		{
			if (listed.Add(inst))
				worklist.Add(inst);
		}
		let scalarPointers = scope List<Instruction>();
		let possibleNonScalar = scope HashSet<Instruction>();
		let latch = mLoop.Latch;

		bool IsScalarUse(Instruction access, Value pointer)
		{
			let widening = GetWidening(access, count);
			if ((access.mOpcode == .Store) && (access.GetOperand(0) == pointer))
				return widening == .Scalarize;
			return widening != .GatherScatter;
		}
		bool IsVaryingGEP(Value value) => (value is GetElementPtrInst) && !mLoop.IsInvariant(value);
		void EvaluatePointerUse(Instruction access, Value pointer)
		{
			if (!IsVaryingGEP(pointer))
				return;
			let inst = (Instruction)pointer;
			if (listed.Contains(inst))
				return;
			bool isScalar = IsScalarUse(access, pointer);
			for (let use in inst.Uses)
				isScalar &= LoadOrStore((Instruction)use.mUser) != null;
			if (isScalar)
				scalarPointers.Add(inst);
			else
				possibleNonScalar.Add(inst);
		}

		for (let inst in decisions.mUniforms)
			Add(inst);
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				let memory = LoadOrStore(inst);
				if (memory == null)
					continue;
				EvaluatePointerUse(inst, memory.Pointer);
				if (inst.mOpcode == .Store)
					EvaluatePointerUse(inst, inst.GetOperand(0));
			}
		}
		for (let inst in scalarPointers)
		{
			if (!possibleNonScalar.Contains(inst))
				Add(inst);
		}
		for (let inst in decisions.mForcedScalars)
			Add(inst);

		for (int i = 0; i < worklist.Count; i++)
		{
			if ((worklist[i].NumOperands == 0) || !IsVaryingGEP(worklist[i].GetOperand(0)))
				continue;
			let source = (Instruction)worklist[i].GetOperand(0);
			bool isScalar = true;
			for (let use in source.Uses)
			{
				let user = (Instruction)use.mUser;
				isScalar &= !mLoop.Contains(user.mParent) || listed.Contains(user) || ((LoadOrStore(user) != null) && IsScalarUse(user, source));
			}
			if (isScalar)
				Add(source);
		}

		for (let phi in mLegal.mInductionPhis)
		{
			let update = (Instruction)phi.GetValueFor(latch);
			// The mask of the tail is made from a vector of it.
			if ((phi == mLegal.mPrimaryInduction) && FoldsTail)
				continue;
			let isPointer = mLegal.mInductions[phi].mKind == .Pointer;
			bool IsDirectAccess(Instruction value, Instruction user)
			{
				let memory = LoadOrStore(user);
				return isPointer && (memory != null) && (memory.Pointer == value) && IsScalarUse(user, value);
			}
			bool isScalar = true;
			for (let use in phi.Uses)
			{
				let user = (Instruction)use.mUser;
				isScalar &= (user == update) || !mLoop.Contains(user.mParent) || listed.Contains(user) || IsDirectAccess(phi, user);
			}
			if (!isScalar || ((update.mOpcode == .PHI) && mLegal.IsFixedOrderRecurrence((.)update)))
				continue;
			for (let use in update.Uses)
			{
				let user = (Instruction)use.mUser;
				isScalar &= (user == phi) || !mLoop.Contains(user.mParent) || listed.Contains(user) || IsDirectAccess(update, user);
			}
			if (!isScalar)
				continue;
			Add(phi);
			Add(update);
		}
		decisions.mScalars = new .();
		for (let inst in worklist)
			decisions.mScalars.Add(inst);
	}

	/// The cost is made so high that masked accesses are not emulated, except for few stores.
	bool UsesEmulatedMaskHack(Instruction inst) => (inst.mOpcode == .Load) || ((inst.mOpcode == .Store) && (mNumPredStores > mOptions.mVectorizeNumStoresPred));

	void CollectInstsToScalarize(ElementCount count)
	{
		let decisions = For(count);
		if ((decisions.mInstsToScalarize != null) || !decisions.mPredicatedBlocks.IsEmpty)
			return;
		decisions.mInstsToScalarize = new .();
		for (let block in mLoop.mBlocks)
		{
			if (!BlockNeedsPredicationForAnyReason(block))
				continue;
			for (let inst in block.Instructions)
			{
				if (!IsScalarWithPredication(inst, count))
					continue;
				let costs = scope List<(Instruction inst, InstructionCost cost)>();
				if (!IsScalarAfterVectorization(inst, count) && !UsesEmulatedMaskHack(inst) && (ComputePredInstDiscount(inst, costs, count) >= 0))
				{
					for (let (scalar, cost) in costs)
					{
						decisions.mInstsToScalarize.TryAdd(scalar, cost);
						if ((scalar.mOpcode == .Call) && decisions.mCalls.TryGetValue(scalar, var call))
						{
							call.mKind = .Scalarize;
							call.mCost = cost;
							decisions.mCalls[scalar] = call;
						}
					}
				}
				decisions.mPredicatedBlocks.Add(block);
				for (let pred in block.GetPredecessors(.. scope .()))
				{
					if (pred.SingleSuccessor == block)
						decisions.mPredicatedBlocks.Add(pred);
				}
			}
		}
	}

	/// What is gained if the chain of instructions with one use each that ends in the given one is not vectorized
	InstructionCost ComputePredInstDiscount(Instruction pred, List<(Instruction inst, InstructionCost cost)> costs, ElementCount count)
	{
		InstructionCost discount = 0;
		let known = scope HashSet<Instruction>();
		bool CanBeScalarized(Instruction inst)
		{
			if (!inst.HasOneUse || (pred.mParent != inst.mParent) || IsScalarAfterVectorization(inst, count) || IsScalarWithPredication(inst, count))
				return false;
			// Of a uniform value there is no more than the first lane.
			for (int i < inst.NumOperands)
			{
				let op = inst.GetOperand(i) as Instruction;
				if ((op != null) && IsUniformAfterVectorization(op, count))
					return false;
			}
			return true;
		}
		let lanes = (int)count.mCount;
		let worklist = scope List<Instruction>() { pred };
		while (!worklist.IsEmpty)
		{
			let inst = worklist.PopBack();
			if (known.Contains(inst) || ((inst.mOpcode == .PHI) && mLegal.IsFixedOrderRecurrence((.)inst)))
				continue;
			let vectorCost = GetInstructionCost(inst, count);
			InstructionCost scalarCost = GetInstructionCost(inst, .GetFixed(1)) * lanes;
			if (IsScalarWithPredication(inst, count) && !inst.mType.IsVoid)
			{
				scalarCost += GetElementsCost(Widen(inst.mType, count), count, true, false);
				scalarCost += mTarget.GetCFInstrCost(.PHI, mKind) * lanes;
			}
			for (int i < inst.NumOperands)
			{
				let op = inst.GetOperand(i) as Instruction;
				if (op == null)
					continue;
				if (CanBeScalarized(op))
					worklist.Add(op);
				else if (NeedsExtract(op, count))
					scalarCost += GetElementsCost(Widen(op.mType, count), count, false, true);
			}
			scalarCost = scalarCost / GetPredBlockCostDivisor(mKind, inst.mParent);
			discount += vectorCost - scalarCost;
			known.Add(inst);
			costs.Add((inst, scalarCost));
		}
		return discount;
	}

	/// The comparison and the increments of inductions go away if the vector loop is executed once.
	public static void AddFullyUnrolledInstructions(Loop loop, LoopVectorizationLegality legal, HashSet<Instruction> result)
	{
		let latch = loop.Latch;
		let terminator = latch.Terminator;
		Instruction compare = null;
		if ((terminator.mOpcode == .Br) && (terminator.NumSuccessors == 2))
			compare = terminator.GetOperand(0) as CmpInst;
		if (compare != null)
			result.Add(compare);
		for (let phi in legal.mInductionPhis)
		{
			let increment = (Instruction)phi.GetValueFor(latch);
			bool isOnlyUsedHere = true;
			for (let use in increment.Uses)
				isOnlyUsedHere &= (use.mUser == phi) || (use.mUser == compare);
			if (isOnlyUsedHere)
				result.Add(increment);
		}
	}

	public InstructionCost ExpectedCost(ElementCount count)
	{
		InstructionCost cost = 0;
		let ignored = scope HashSet<Instruction>();
		if ((GetConstantTripCount(mEvolution.mSE, mLoop) == (int)count.mCount) && !FoldsTail)
			AddFullyUnrolledInstructions(mLoop, mLegal, ignored);
		for (let block in mLoop.mBlocks)
		{
			InstructionCost blockCost = 0;
			for (let inst in block.Instructions)
			{
				if (inst.IsDebugOrPseudoInst || mValuesToIgnore.Contains(inst) || ignored.Contains(inst) || (count.IsVector && mVecValuesToIgnore.Contains(inst)))
					continue;
				var instCost = GetInstructionCost(inst, count);
				if (instCost.IsValid && mOptions.IsGiven("force-target-instruction-cost"))
				{
					// Once for a whole group
					instCost = mOptions.mForceTargetInstructionCost;
					if (count.IsVector && (GetWidening(inst, count) == .Interleave) && (mInterleave.GetGroup(inst).mInsertPos != inst))
						instCost = 0;
				}
				blockCost += instCost;
			}
			// The vector loop executes predicated blocks always.
			if (count.IsScalar)
				blockCost = blockCost / GetPredBlockCostDivisor(mKind, block);
			cost += blockCost;
		}
		return cost;
	}

	// Costs of memory accesses

	InstructionCost GetMemInstScalarizationCost(MemoryInst inst, ElementCount count)
	{
		let lanes = (int)count.mCount;
		let type = inst.AccessType;
		let pointer = inst.Pointer;
		SCEV address = null;
		if (pointer is GetElementPtrInst)
		{
			address = mEvolution.GetSCEV(pointer);
			if (!VPUtils.IsAddressForCost(address, mEvolution.mSE, mLoop))
				address = null;
		}
		// The type is a vector to show that the question comes from here.
		InstructionCost cost = mTarget.GetAddressComputationCost(Widen(pointer.mType, count), mEvolution.mSE, address, mKind) * lanes;
		cost += mTarget.GetMemoryOpCost(inst.mOpcode, type.ScalarType, inst.mAlign, pointer.mType.AddressSpace, mKind,
			TargetTransformInfo.GetOperandInfo(inst.GetOperand(0))) * lanes;
		cost += GetScalarizationOverhead(inst, count);
		if (IsPredicatedInst(inst))
		{
			cost = cost / GetPredBlockCostDivisor(mKind, inst.mParent);
			cost += GetElementsCost(Widen(type.mContext.Int1Type, count), count, false, true);
			cost += mTarget.GetCFInstrCost(.Br, mKind);
			if (UsesEmulatedMaskHack(inst))
				cost = 3000000;
		}
		return cost;
	}

	InstructionCost GetConsecutiveMemOpCost(MemoryInst inst, ElementCount count)
	{
		let type = Widen(inst.AccessType, count);
		let addressSpace = inst.Pointer.mType.AddressSpace;
		InstructionCost cost;
		if (mLegal.IsMaskRequired(inst))
			cost = mTarget.GetMemIntrinsicInstrCost((inst.mOpcode == .Load) ? .MaskedLoad : .MaskedStore, type, null, true, inst.mAlign, addressSpace, mKind);
		else
			cost = mTarget.GetMemoryOpCost(inst.mOpcode, type, inst.mAlign, addressSpace, mKind, TargetTransformInfo.GetOperandInfo(inst.GetOperand(0)), inst);
		if (mLegal.IsConsecutivePtr(inst.AccessType, inst.Pointer) < 0)
			cost += mTarget.GetShuffleCost(.Reverse, type, type, default, mKind, 0, null);
		return cost;
	}

	InstructionCost GetUniformMemOpCost(MemoryInst inst, ElementCount count)
	{
		let type = inst.AccessType;
		let pointerType = inst.Pointer.mType;
		let wide = Widen(type, count);
		InstructionCost cost = mTarget.GetAddressComputationCost(pointerType, null, null, mKind) +
			mTarget.GetMemoryOpCost(inst.mOpcode, type, inst.mAlign, pointerType.AddressSpace, mKind);
		if (inst.mOpcode == .Load)
			return cost + mTarget.GetShuffleCost(.Broadcast, wide, wide, default, mKind, 0, null);
		if (!mLegal.IsInvariant(inst.GetOperand(0)))
			cost += mTarget.GetIndexedVectorInstrCostFromEnd(.ExtractElement, wide, mKind, 0);
		return cost;
	}

	InstructionCost GetGatherScatterCost(MemoryInst inst, ElementCount count)
	{
		let pointer = inst.Pointer;
		let pointerType = mLegal.IsUniform(pointer, count) ? pointer.mType : Widen(pointer.mType, count);
		return mTarget.GetAddressComputationCost(pointerType, null, null, mKind) + mTarget.GetMemIntrinsicInstrCost(
			(inst.mOpcode == .Load) ? .MaskedGather : .MaskedScatter, Widen(inst.AccessType, count), pointer, mLegal.IsMaskRequired(inst), inst.mAlign,
			pointer.mType.AddressSpace, mKind);
	}

	InstructionCost GetInterleaveGroupCost(MemoryInst inst, ElementCount count)
	{
		let group = mInterleave.GetGroup(inst);
		let insertPos = (MemoryInst)group.mInsertPos;
		let type = insertPos.AccessType;
		let indices = scope List<int>();
		for (int i < group.mFactor)
		{
			if (group.GetMember(i) != null)
				indices.Add(i);
		}
		let usesMaskForGaps = (group.RequiresScalarEpilogue && !IsScalarEpilogueAllowed) || ((inst.mOpcode == .Store) && !group.IsFull);
		InstructionCost cost = mTarget.GetInterleavedMemoryOpCost(insertPos.mOpcode, type.mContext.GetVector(type, count.mCount * (.)group.mFactor),
			group.mFactor, indices, group.mAlign, insertPos.Pointer.mType.AddressSpace, mKind, mLegal.IsMaskRequired(inst), usesMaskForGaps);
		if (group.mIsReverse)
		{
			let wide = Widen(type, count);
			cost += mTarget.GetShuffleCost(.Reverse, wide, wide, default, mKind, 0, null) * group.NumMembers;
		}
		return cost;
	}

	static bool IsExtend(Value value) => (value is Instruction) && ((((Instruction)value).mOpcode == .ZExt) || (((Instruction)value).mOpcode == .SExt));

	/// The cost of a reduction in the loop together with the multiplication and extension before it. The other instructions of the pattern
	/// then are free. Null if the instruction is not part of one.
	InstructionCost? GetReductionPatternCost(Instruction inst, ElementCount count, IRType type)
	{
		if (mInLoopReductions.IsEmpty || count.IsScalar || !type.IsVector)
			return null;
		var vectorType = type;
		Instruction result = inst;
		if (IsExtend(result))
		{
			let user = (Instruction)result.mUseList?.mUser;
			for (let use in result.Uses)
			{
				if (use.mUser != user)
					return null;
			}
			if (user == null)
				return null;
			result = user;
		}
		if ((result.mOpcode == .Mul) && result.HasOneUse && (((Instruction)result.mUseList.mUser).mOpcode == .Add))
			result = (.)result.mUseList.mUser;
		if (!mInLoopChains.TryGetValue(result, let lastChain))
			return null;
		Instruction phi = lastChain;
		while (phi.mOpcode != .PHI)
			phi = mInLoopChains[phi];
		let reduction = mLegal.mReductions[(.)phi];
		let opcode = reduction.Opcode;
		let recurrenceType = reduction.mType;
		let flags = reduction.mFMF.mFlags;
		InstructionCost baseCost;
		if (reduction.mKind.IsMinMax)
			baseCost = mTarget.GetMinMaxReductionCost(ReductionUtils.GetMinMaxIntrinsicID(reduction.mKind), vectorType, flags, mKind);
		else
			baseCost = mTarget.GetArithmeticReductionCost(opcode, vectorType, mKind, recurrenceType.IsFloatingPoint ? (InstFlags?)flags : null);
		if (reduction.mKind == .FMulAdd)
			baseCost += mTarget.GetArithmeticInstrCost(.FMul, vectorType, mKind);
		if (UsesOrderedReductions(reduction))
			return baseCost;

		let operand = result.GetOperand((result.GetOperand(1) == lastChain) ? 0 : 1) as Instruction;
		vectorType = VectorOf(inst.GetOperand(0).mType, vectorType);
		InstructionCost CastCost(Instruction cast, IRType to, IRType from) => mTarget.GetCastInstrCost(cast.mOpcode, to, from, .None, mKind, cast);
		let isAdd = opcode == .Add;
		if (operand != null)
		{
			bool MatchMul(Value value, out Instruction a, out Instruction b)
			{
				a = null;
				b = null;
				let mul = value as Instruction;
				if (mul?.mOpcode != .Mul)
					return false;
				a = mul.GetOperand(0) as Instruction;
				b = mul.GetOperand(1) as Instruction;
				return (a != null) && (b != null);
			}
			Instruction a = null;
			Instruction b = null;
			if (isAdd && IsExtend(operand) && MatchMul(operand.GetOperand(0), out a, out b) && IsExtend(a) && (a.mOpcode == b.mOpcode) &&
				(a.GetOperand(0).mType == b.GetOperand(0).mType) && !mLoop.IsInvariant(a) && !mLoop.IsInvariant(b) &&
				((a.mOpcode == operand.mOpcode) || (a == b)))
			{
				// reduce.add(ext(mul(ext(a), ext(b))))
				let extType = VectorOf(a.GetOperand(0).mType, vectorType);
				let mulType = VectorOf(a.mType, vectorType);
				let extCost = CastCost(a, mulType, extType);
				let mulCost = mTarget.GetArithmeticInstrCost(.Mul, mulType, mKind);
				let outerCost = CastCost(operand, vectorType, mulType);
				let cost = mTarget.GetMulAccReductionCost(a.mOpcode == .ZExt, opcode, recurrenceType, extType, mKind);
				if (cost.IsValid && (cost < extCost * 2 + mulCost + outerCost + baseCost))
					return (inst == result) ? cost : 0;
			}
			else if (IsExtend(operand) && !mLoop.IsInvariant(operand))
			{
				// reduce(ext(a))
				let extType = VectorOf(operand.GetOperand(0).mType, vectorType);
				let cost = mTarget.GetExtendedReductionCost(opcode, operand.mOpcode == .ZExt, recurrenceType, extType, mKind);
				let extCost = CastCost(operand, vectorType, extType);
				if (cost.IsValid && (cost < baseCost + extCost))
					return (inst == result) ? cost : 0;
			}
			else if (isAdd && MatchMul(operand, out a, out b))
			{
				if (IsExtend(a) && (a.mOpcode == b.mOpcode) && !mLoop.IsInvariant(a) && !mLoop.IsInvariant(b))
				{
					// reduce.add(mul(ext(a), ext(b))), where the smaller one is extended first to the type of the larger one
					let typeA = a.GetOperand(0).mType;
					let typeB = b.GetOperand(0).mType;
					let largest = (typeA.ScalarSizeInBits < typeB.ScalarSizeInBits) ? typeB : typeA;
					let extType = VectorOf(largest, vectorType);
					let extCostA = CastCost(a, vectorType, VectorOf(typeA, vectorType));
					let extCostB = CastCost(b, vectorType, VectorOf(typeB, vectorType));
					let mulCost = mTarget.GetArithmeticInstrCost(.Mul, vectorType, mKind);
					let cost = mTarget.GetMulAccReductionCost(a.mOpcode == .ZExt, opcode, recurrenceType, extType, mKind);
					InstructionCost extraCost = 0;
					if ((typeA != largest) || (typeB != largest))
					{
						let extra = (typeA != largest) ? a : b;
						extraCost = CastCost(extra, extType, VectorOf(extra.GetOperand(0).mType, vectorType));
					}
					if (cost.IsValid && (cost + extraCost < extCostA + extCostB + mulCost + baseCost))
						return (inst == result) ? cost : 0;
				}
				else if (!IsExtend(inst))
				{
					// reduce.add(mul(a, b))
					let mulCost = mTarget.GetArithmeticInstrCost(.Mul, vectorType, mKind);
					let cost = mTarget.GetMulAccReductionCost(true, opcode, recurrenceType, vectorType, mKind);
					if (cost.IsValid && (cost < mulCost + baseCost))
						return (inst == result) ? cost : 0;
				}
			}
		}
		return (inst == result) ? baseCost : null;
	}

	InstructionCost GetMemoryInstructionCost(MemoryInst inst, ElementCount count)
	{
		if (!count.IsScalar)
			return GetWideningCost(inst, count);
		let pointerType = inst.Pointer.mType;
		return mTarget.GetAddressComputationCost(pointerType, null, null, mKind) + mTarget.GetMemoryOpCost(inst.mOpcode, inst.AccessType, inst.mAlign,
			pointerType.AddressSpace, mKind, TargetTransformInfo.GetOperandInfo(inst.GetOperand(0)), inst);
	}

	/// Of taking operands apart and putting results together
	InstructionCost GetScalarizationOverhead(Instruction inst, ElementCount count)
	{
		if (count.IsScalar)
			return 0;
		InstructionCost cost = 0;
		let isLoad = inst.mOpcode == .Load;
		if (!inst.mType.IsVoid && (!isLoad || !mTarget.SupportsEfficientVectorElementLoadStore))
			cost += GetElementsCost(Widen(inst.mType, count), count, true, false);
		// Some targets keep addresses scalar.
		if (isLoad && !mTarget.PrefersVectorizedAddressing)
			return cost;
		if ((inst.mOpcode == .Store) && mTarget.SupportsEfficientVectorElementLoadStore)
			return cost;
		let numOperands = (inst.mOpcode == .Call) ? ((CallBase)inst).mNumArgs : inst.NumOperands;
		let types = scope List<IRType>();
		let seen = scope HashSet<Value>();
		for (int i < numOperands)
		{
			let op = inst.GetOperand(i);
			if ((op is Constant) || !seen.Add(op) || !NeedsExtract(op, count))
				continue;
			types.Add(Widen(op.mType, count));
		}
		return cost + mTarget.GetOperandsScalarizationOverhead(types, mKind);
	}

	void SetCostBasedWidening(ElementCount count)
	{
		mNumPredStores = 0;
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				let memory = LoadOrStore(inst);
				if (memory == null)
					continue;
				if ((inst.mOpcode == .Store) && IsScalarWithPredication(inst, count))
					mNumPredStores++;
				if (mLegal.IsUniformMemOp(inst, count))
				{
					let gather = IsLegalGatherOrScatter(inst, count) ? GetGatherScatterCost(memory, count) : InstructionCost.Invalid;
					let scalar = GetUniformMemOpCost(memory, count);
					if (gather < scalar)
						SetWidening(inst, count, .GatherScatter, gather);
					else
						SetWidening(inst, count, .Scalarize, scalar);
					continue;
				}
				if (CanWidenMemoryInst(memory, count))
				{
					let isReverse = mLegal.IsConsecutivePtr(memory.AccessType, memory.Pointer) < 0;
					SetWidening(inst, count, isReverse ? .WidenReverse : .Widen, GetConsecutiveMemOpCost(memory, count));
					continue;
				}
				InstructionCost interleave = .Invalid;
				int numAccesses = 1;
				let group = mInterleave.GetGroup(inst);
				if (group != null)
				{
					// One decision for the whole group
					if (GetWidening(inst, count) != .Unknown)
						continue;
					numAccesses = group.NumMembers;
					if (CanWidenInterleavedAccess(memory, count))
						interleave = GetInterleaveGroupCost(memory, count);
				}
				let gather = IsLegalGatherOrScatter(inst, count) ? GetGatherScatterCost(memory, count) * numAccesses : InstructionCost.Invalid;
				let scalar = GetMemInstScalarizationCost(memory, count) * numAccesses;
				var cost = scalar;
				var decision = InstWidening.Scalarize;
				if ((interleave <= gather) && (interleave < scalar))
				{
					decision = .Interleave;
					cost = interleave;
				}
				else if (gather < scalar)
				{
					decision = .GatherScatter;
					cost = gather;
				}
				if (group == null)
					SetWidening(inst, count, decision, cost);
				else if (decision != .Scalarize)
					SetWidening(group, count, decision, cost);
				else
				{
					for (int i < group.mFactor)
					{
						let member = (MemoryInst)group.GetMember(i);
						if (member != null)
							SetWidening(member, count, decision, GetMemInstScalarizationCost(member, count));
					}
				}
			}
		}
		if (mTarget.PrefersVectorizedAddressing)
			return;

		// What computes addresses stays scalar, which avoids moves from vectors to address registers.
		let addressDefs = scope List<Instruction>();
		let isAddressDef = scope HashSet<Instruction>();
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				let pointer = LoadOrStore(inst)?.Pointer as Instruction;
				if ((pointer != null) && mLoop.Contains(pointer.mParent) && (GetWidening(inst, count) != .GatherScatter) && isAddressDef.Add(pointer))
					addressDefs.Add(pointer);
			}
		}
		let worklist = scope List<Instruction>();
		worklist.AddRange(addressDefs);
		while (!worklist.IsEmpty)
		{
			let inst = worklist.PopBack();
			for (int i < inst.NumOperands)
			{
				let op = inst.GetOperand(i) as Instruction;
				if ((op == null) || !mLoop.Contains(op.mParent) || (op.mOpcode == .PHI) || !isAddressDef.Add(op))
					continue;
				addressDefs.Add(op);
				worklist.Add(op);
			}
		}
		// They need no extraction of the address any more.
		void UpdateUsers(Instruction load)
		{
			for (let use in load.Uses)
			{
				let user = LoadOrStore((Instruction)use.mUser);
				if ((user != null) && (GetWidening(user, count) == .Scalarize))
					SetWidening(user, count, .Scalarize, GetMemInstScalarizationCost(user, count));
			}
		}
		InstructionCost ScalarCost(MemoryInst inst) => GetMemoryInstructionCost(inst, .GetFixed(1)) * (int)count.mCount;
		for (let inst in addressDefs)
		{
			if (inst.mOpcode != .Load)
			{
				if ((inst.mOpcode != .PHI) || !mLegal.IsFixedOrderRecurrence((.)inst))
					For(count).mForcedScalars.Add(inst);
				continue;
			}
			let decision = GetWidening(inst, count);
			if ((decision == .Widen) || (decision == .WidenReverse) ||
				(!IsPredicatedInst(inst) && !mLegal.IsUniformMemOp(inst, count) && (decision == .Scalarize)))
			{
				SetWidening(inst, count, .Scalarize, ScalarCost((.)inst));
				UpdateUsers(inst);
				continue;
			}
			let group = mInterleave.GetGroup(inst);
			if (group == null)
				continue;
			for (int i < group.mFactor)
			{
				let member = (MemoryInst)group.GetMember(i);
				if (member == null)
					continue;
				SetWidening(member, count, .Scalarize, isAddressDef.Contains(member) ? ScalarCost(member) : GetMemInstScalarizationCost(member, count));
				UpdateUsers(member);
			}
		}
	}

	// Calls

	InstructionCost GetVectorIntrinsicCost(CallBase call, ElementCount count)
	{
		let id = VectorUtils.GetVectorIntrinsicIDForCall(call, mLibrary);
		let arguments = scope List<Value>();
		let types = scope List<IRType>();
		for (int i < call.mNumArgs)
		{
			arguments.Add(call.GetOperand(i));
			types.Add(Widen(call.GetOperand(i).mType, count));
		}
		let flags = (call.mType.IsFPOrFPVector || call.mType.IsStruct) ? FastMathFlags(call.mFlags).mFlags : InstFlags.None;
		return mTarget.GetIntrinsicCost(id, Widen(call.mType, count), arguments, types, flags, (call.IntrinsicID != .None) ? call : null, mKind);
	}

	InstructionCost GetVectorCallCost(CallBase call, ElementCount count)
	{
		if (!count.IsScalar)
			return GetCallWidening(call, count).mCost;
		let types = scope List<IRType>();
		for (int i < call.mNumArgs)
			types.Add(call.GetOperand(i).mType);
		let scalar = mTarget.GetCallInstrCost(call.CalledFunction, call.mType, types, mKind);
		if (VectorUtils.GetVectorIntrinsicIDForCall(call, mLibrary) != .None)
			return InstructionCost.Min(scalar, GetVectorIntrinsicCost(call, count));
		return scalar;
	}

	/// The first variant that can replace the call
	VFInfo FindVariant(VFDatabase variants, CallBase call, ElementCount count, bool maskRequired)
	{
		for (let info in variants.mMappings)
		{
			if (info.mScalable || (info.mLanes != count.mCount) || (maskRequired && !info.IsMasked))
				continue;
			bool isUsable = true;
			for (int i < info.mParameters.Count)
			{
				let parameter = info.mParameters[i];
				switch (parameter.mKind)
				{
				case .Vector, .GlobalPredicate:
				case .Uniform: isUsable &= mEvolution.mSE.IsLoopInvariant(mEvolution.GetSCEV(call.GetOperand(i)), mLoop);
				case .Linear:
					let recurrence = mEvolution.mSE.GetSCEV(call.GetOperand(i)) as SCEVAddRecExpr;
					SCEVConstant step = null;
					if ((recurrence != null) && (recurrence.mLoop == mLoop) && recurrence.IsAffine)
						step = recurrence.GetStepRecurrence(mEvolution.mSE) as SCEVConstant;
					isUsable &= (step != null) && (step.mValue.mValue.SignificantBits <= 64) && (step.mValue.mValue.SExtValue == parameter.mStepOrPos);
				default: isUsable = false;
				}
			}
			if (isUsable)
				return info;
		}
		return null;
	}

	void SetVectorizedCallDecisions(ElementCount count)
	{
		let decisions = For(count);
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.mOpcode != .Call)
					continue;
				let call = (CallBase)inst;
				let scalarTypes = scope List<IRType>();
				for (int i < call.mNumArgs)
					scalarTypes.Add(call.GetOperand(i).mType);
				let scalarCost = mTarget.GetCallInstrCost(call.CalledFunction, call.mType, scalarTypes, mKind) * (int)count.mCount +
					GetScalarizationOverhead(call, count);
				if (decisions.mForcedScalars.Contains(call) || IsUniformAfterVectorization(call, count))
				{
					decisions.mCalls[call] = .(.Scalarize, null, .None, -1, scalarCost);
					continue;
				}
				let type = Widen(call.mType, count);
				if (RecurrenceDescriptor.IsFMulAdd(call))
				{
					let reduction = GetReductionPatternCost(call, count, type);
					if (reduction != null)
					{
						decisions.mCalls[call] = .(.IntrinsicCall, null, VectorUtils.GetVectorIntrinsicIDForCall(call, mLibrary), -1, reduction.Value);
						continue;
					}
				}
				let variants = scope VFDatabase(call);
				let info = FindVariant(variants, call, count, mLegal.IsMaskRequired(call));
				let variant = (info != null) ? variants.GetFunction(info) : null;
				InstructionCost vectorCost = .Invalid;
				if ((mLibrary != null) && (variant != null) && !call.IsNoBuiltin)
				{
					let types = scope List<IRType>();
					for (let scalar in scalarTypes)
						types.Add(Widen(scalar, count));
					vectorCost = mTarget.GetCallInstrCost(null, type, types, mKind);
				}
				InstructionCost intrinsicCost = .Invalid;
				let id = VectorUtils.GetVectorIntrinsicIDForCall(call, mLibrary);
				if (id != .None)
					intrinsicCost = GetVectorIntrinsicCost(call, count);
				var cost = scalarCost;
				var decision = InstWidening.Scalarize;
				if (vectorCost <= cost)
				{
					cost = vectorCost;
					decision = .VectorCall;
				}
				if (intrinsicCost <= cost)
				{
					cost = intrinsicCost;
					decision = .IntrinsicCall;
				}
				decisions.mCalls[call] = .(decision, variant, id, (info != null) ? info.MaskPosition : -1, cost);
			}
		}
	}

	/// Invariant, and easily moved out of the loop
	bool ShouldConsiderInvariant(Value op)
	{
		if (!mLegal.IsInvariant(op))
			return false;
		let inst = op as Instruction;
		if ((inst == null) || !mLoop.Contains(inst.mParent))
			return true;
		if (IsPredicatedInst(inst) || ((inst.mOpcode == .PHI) && (inst.mParent == mLoop.Header)))
			return false;
		for (int i < inst.NumOperands)
		{
			if (!ShouldConsiderInvariant(inst.GetOperand(i)))
				return false;
		}
		return true;
	}

	CastContextHint GetContextHint(Instruction memory, ElementCount count)
	{
		if (count.IsScalar || !mLoop.Contains(memory.mParent))
			return .Normal;
		switch (GetWidening(memory, count))
		{
		case .GatherScatter: return .GatherScatter;
		case .Interleave: return .Interleave;
		case .WidenReverse: return .Reversed;
		default: return IsPredicatedInst(memory) ? .Masked : .Normal;
		}
	}

	IRType MinimalType(Instruction inst, IRType type) => type.mContext.GetInt((.)mMinimalBitwidths[inst]);

	public InstructionCost GetInstructionCost(Instruction inst, ElementCount givenCount)
	{
		var count = givenCount;
		if (IsUniformAfterVectorization(inst, count))
			count = .GetFixed(1);
		let one = ElementCount.GetFixed(1);
		let lanes = (int)count.mCount;
		if (count.IsVector)
		{
			let decisions = For(count);
			if (decisions.mInstsToScalarize.TryGetValue(inst, let cost))
				return cost;
			if (decisions.mForcedScalars.Contains(inst))
				return GetInstructionCost(inst, one) * lanes;
		}
		let context = inst.mType.mContext;
		var resultType = inst.mType;
		let isNarrowed = CanTruncateToMinimalBitwidth(inst, count);
		if (isNarrowed)
			resultType = MinimalType(inst, resultType);
		let type = IsScalarAfterVectorization(inst, count) ? resultType : Widen(resultType, count);
		if (count.IsVector && type.IsVector && (mTarget.GetNumberOfParts(type) == 0))
			return .Invalid;

		switch (inst.mOpcode)
		{
		// Counted with the memory accesses
		case .GetElementPtr: return 0;
		case .Br:
			let isLatch = inst.mParent == mLoop.Latch;
			if (count.IsVector && (inst.NumSuccessors == 2) && !isLatch)
			{
				let predicated = For(count).mPredicatedBlocks;
				if (predicated.Contains(inst.GetSuccessor(0)) || predicated.Contains(inst.GetSuccessor(1)))
					return GetElementsCost(Widen(context.Int1Type, count), count, false, true) + mTarget.GetCFInstrCost(.Br, mKind) * lanes;
			}
			// Others are gone after if-conversion.
			return (isLatch || count.IsScalar) ? mTarget.GetCFInstrCost(.Br, mKind) : 0;
		case .Switch:
			if (count.IsScalar)
				return mTarget.GetCFInstrCost(.Switch, mKind);
			return mTarget.GetCmpSelInstrCost(.ICmp, Widen(inst.GetOperand(0).mType, count), Widen(context.Int1Type, count), .IEQ, mKind) *
				inst.NumCases;
		case .PHI:
			let phi = (PHINode)inst;
			if (count.IsVector && mLegal.IsFixedOrderRecurrence(phi))
			{
				let mask = scope List<int32>();
				for (int i < lanes)
					mask.Add((.)(lanes - 1 + i));
				return mTarget.GetShuffleCost(.Splice, type, type, mask, mKind, lanes - 1, null);
			}
			if (count.IsVector && (phi.mParent != mLoop.Header))
			{
				// This becomes selects. Any-of reductions are of booleans.
				var selectType = phi.mType;
				PHINode headerUser = null;
				bool isUnique = true;
				for (let use in phi.Uses)
				{
					let user = use.mUser as PHINode;
					if ((user == null) || (user.mParent != mLoop.Header))
						continue;
					if ((headerUser != null) && (headerUser != user))
						isUnique = false;
					headerUser = user;
				}
				if ((headerUser != null) && isUnique && mLegal.mReductions.TryGetValue(headerUser, let reduction) && reduction.mKind.IsAnyOf)
					selectType = context.Int1Type;
				return mTarget.GetCmpSelInstrCost(.Select, Widen(selectType, count), Widen(context.Int1Type, count), null, mKind) * (phi.NumIncoming - 1);
			}
			return mTarget.GetCFInstrCost(.PHI, mKind);
		case .UDiv, .SDiv, .URem, .SRem, .Add, .Sub, .FAdd, .FSub, .Mul, .FMul, .FDiv, .FRem, .Shl, .LShr, .AShr, .And, .Or, .Xor:
			let isDivision = (inst.mOpcode == .UDiv) || (inst.mOpcode == .SDiv) || (inst.mOpcode == .URem) || (inst.mOpcode == .SRem);
			if (isDivision && count.IsVector && IsPredicatedInst(inst))
			{
				let (scalar, safeDivisor) = GetDivRemSpeculationCost(inst, count);
				return IsDivRemScalarWithPredication(scalar, safeDivisor) ? scalar : safeDivisor;
			}
			// A stride may have been assumed to be 1.
			if (inst.mOpcode == .Mul)
			{
				for (int i < 2)
				{
					if (mLoop.IsInvariant(inst.GetOperand(i)) && mEvolution.GetSCEV(inst.GetOperand(i)).IsOne)
						return 0;
				}
			}
			let reduction = GetReductionPatternCost(inst, count, type);
			if (reduction != null)
				return reduction.Value;
			var second = inst.GetOperand(1);
			if (!(second is Constant) && mLoop.IsInvariant(second) && mEvolution.mSE.IsSCEVable(second.mType))
			{
				let constant = mEvolution.GetSCEV(second) as SCEVConstant;
				if (constant != null)
					second = constant.mValue;
			}
			var info = TargetTransformInfo.GetOperandInfo(second);
			if ((info.mKind == .AnyValue) && ShouldConsiderInvariant(second))
				info.mKind = .UniformValue;
			return mTarget.GetArithmeticInstrCost(inst.mOpcode, type, mKind, default, info, scope Value[](inst.GetOperand(0), inst.GetOperand(1)), inst);
		case .FNeg: return mTarget.GetArithmeticInstrCost(.FNeg, type, mKind, default, default, scope Value[](inst.GetOperand(0)), inst);
		case .Select:
			let condition = inst.GetOperand(0);
			let isScalarCondition = mEvolution.mSE.IsLoopInvariant(mEvolution.mSE.GetSCEV(condition), mLoop);
			if (!isScalarCondition)
			{
				Value a = null;
				Value b = null;
				bool isOr = false;
				bool isLogical = PatternMatch.Match(inst, PatternMatch.m_LogicalAnd(PatternMatch.m_Value(ref a), PatternMatch.m_Value(ref b)));
				if (!isLogical)
				{
					isOr = PatternMatch.Match(inst, PatternMatch.m_LogicalOr(PatternMatch.m_Value(ref a), PatternMatch.m_Value(ref b)));
					isLogical = isOr;
				}
				if (isLogical)
					return mTarget.GetArithmeticInstrCost(isOr ? .Or : .And, type, mKind, TargetTransformInfo.GetOperandInfo(a),
						TargetTransformInfo.GetOperandInfo(b), scope Value[](a, b), inst);
			}
			CmpPredicate? predicate = null;
			if (let compare = condition as CmpInst)
				predicate = compare.mPredicate;
			return mTarget.GetCmpSelInstrCost(.Select, type, isScalarCondition ? condition.mType : Widen(condition.mType, count), predicate, mKind,
				default, default, inst);
		case .ICmp, .FCmp:
			var valueType = inst.GetOperand(0).mType;
			if (isNarrowed)
				valueType = MinimalType(inst, valueType);
			valueType = Widen(valueType, count);
			return mTarget.GetCmpSelInstrCost(inst.mOpcode, valueType, valueType.IsVector ? VectorOf(context.Int1Type, valueType) : context.Int1Type,
				((CmpInst)inst).mPredicate, mKind, default, default, inst);
		case .Load, .Store: return GetMemoryInstructionCost((.)inst, count);
		case .BitCast, .ZExt, .SExt, .FPToUI, .FPToSI, .FPExt, .PtrToInt, .IntToPtr, .SIToFP, .UIToFP, .Trunc, .FPTrunc:
			if ((inst.mOpcode == .BitCast) && inst.mType.IsPointer)
				return 0;
			var hint = CastContextHint.None;
			Instruction memory = null;
			if ((inst.mOpcode == .Trunc) || (inst.mOpcode == .FPTrunc))
			{
				if (inst.HasOneUse)
					memory = (Instruction)inst.mUseList.mUser;
				if (memory?.mOpcode == .Store)
					hint = GetContextHint(memory, count);
			}
			else if (IsExtend(inst) || (inst.mOpcode == .FPExt))
			{
				memory = inst.GetOperand(0) as Instruction;
				if (memory?.mOpcode == .Load)
					hint = GetContextHint(memory, count);
			}
			// The truncation of an induction with a constant step becomes another induction.
			if (IsOptimizableIVTruncate(inst, count))
				return mTarget.GetCastInstrCost(.Trunc, inst.mType, inst.GetOperand(0).mType, hint, mKind, inst);
			let castReduction = GetReductionPatternCost(inst, count, type);
			if (castReduction != null)
				return castReduction.Value;
			var source = inst.GetOperand(0).mType;
			let sourceInst = inst.GetOperand(0) as Instruction;
			if (CanTruncateToMinimalBitwidth(sourceInst, count))
				source = MinimalType(sourceInst, source);
			if (type.IsVector)
				source = Widen(source, count);
			if (isNarrowed && IsExtend(inst) && (type.ScalarSizeInBits <= source.ScalarSizeInBits))
				return 0;
			return mTarget.GetCastInstrCost(inst.mOpcode, type, source, hint, mKind, inst);
		case .Call: return GetVectorCallCost((.)inst, count);
		case .ExtractValue: return mTarget.GetInstructionCost(inst, mKind);
		case .Alloca: return mTarget.GetArithmeticInstrCost(.Mul, resultType, mKind);
		// An unknown one; upstream assumes that it is like a multiplication.
		default: return mTarget.GetArithmeticInstrCost(.Mul, type, mKind);
		}
	}

	// Preparation

	/// Values that only assumptions use
	void CollectEphemeralValues()
	{
		let visited = scope HashSet<Value>();
		let worklist = scope List<Instruction>();
		void AddOperands(Instruction inst)
		{
			for (int i < inst.NumOperands)
			{
				let op = inst.GetOperand(i);
				let opInst = op as Instruction;
				if (visited.Add(op) && (opInst != null) && !opInst.MayHaveSideEffects && !opInst.IsTerminator)
					worklist.Add(opInst);
			}
		}
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if ((inst.IntrinsicID == .Assume) && mValuesToIgnore.Add(inst))
					AddOperands(inst);
			}
		}
		for (int i = 0; i < worklist.Count; i++)
		{
			let inst = worklist[i];
			if (!AreAllUsers(inst, scope (user) => mValuesToIgnore.Contains(user)))
				continue;
			mValuesToIgnore.Add(inst);
			AddOperands(inst);
		}
	}

	static bool AreAllUsers(Instruction inst, delegate bool(Instruction) condition)
	{
		for (let use in inst.Uses)
		{
			if (!condition((.)use.mUser))
				return false;
		}
		return true;
	}

	public void CollectValuesToIgnore()
	{
		CollectEphemeralValues();
		let pointerOps = scope List<Value>();
		let deadOps = scope List<Value>();
		let requiresEpilogue = RequiresScalarEpilogue(true);
		bool IsDeadUser(Instruction user) => mVecValuesToIgnore.Contains(user) || mValuesToIgnore.Contains(user) ||
			(requiresEpilogue && !mLoop.Contains(user.mParent));
		for (let block in scope LoopBlocksDFS(mLoop, mLoopInfo).mPostOrder)
		{
			for (var inst = block.mLast; inst != null; inst = inst.mPrev)
			{
				if (mVecValuesToIgnore.Contains(inst) || mValuesToIgnore.Contains(inst))
					continue;
				if (Local.WouldBeTriviallyDead(inst, mLibrary) && AreAllUsers(inst, scope => IsDeadUser))
					deadOps.Add(inst);
				// Only the address of the insert position is computed for a group.
				let group = mInterleave.GetGroup(inst);
				if (group != null)
				{
					if (group.mInsertPos == inst)
						continue;
					pointerOps.Add(((MemoryInst)inst).Pointer);
				}
				if ((inst.mOpcode == .Br) && (inst.NumSuccessors == 2))
					deadOps.Add(inst);
			}
		}
		for (int i = 0; i < pointerOps.Count; i++)
		{
			let op = pointerOps[i] as Instruction;
			if ((op == null) || !mLoop.Contains(op.mParent))
				continue;
			bool isDead = true;
			for (let use in op.Uses)
			{
				let user = (Instruction)use.mUser;
				let group = mInterleave.GetGroup(user);
				if (!mVecValuesToIgnore.Contains(user) && ((group == null) || (group.mInsertPos == user)))
					isDead = false;
			}
			if (!isDead)
				continue;
			mVecValuesToIgnore.Add(op);
			for (int index < op.NumOperands)
				pointerOps.Add(op.GetOperand(index));
		}

		bool IsEmptyBlock(BasicBlock block)
		{
			for (let inst in block.Instructions)
			{
				if (!mValuesToIgnore.Contains(inst) && !mVecValuesToIgnore.Contains(inst) && !((inst.mOpcode == .Br) && (inst.NumSuccessors == 1)))
					return false;
			}
			return true;
		}
		for (int i = 0; i < deadOps.Count; i++)
		{
			let op = deadOps[i] as Instruction;
			if (op == null)
				continue;
			if (op.mOpcode == .Br)
			{
				if (op.NumSuccessors != 2)
					continue;
				let thenBlock = op.GetSuccessor(0);
				let elseBlock = op.GetSuccessor(1);
				if (!mLoop.Contains(thenBlock) || !mLoop.Contains(elseBlock))
					continue;
				let isThenEmpty = IsEmptyBlock(thenBlock);
				let isElseEmpty = IsEmptyBlock(elseBlock);
				bool HasPhis(BasicBlock block) => block.mFirst.mOpcode == .PHI;
				if ((isThenEmpty && isElseEmpty) || (isThenEmpty && (thenBlock.SingleSuccessor == elseBlock) && !HasPhis(elseBlock)) ||
					(isElseEmpty && (elseBlock.SingleSuccessor == thenBlock) && !HasPhis(thenBlock)))
				{
					mVecValuesToIgnore.Add(op);
					deadOps.Add(op.GetOperand(0));
				}
				continue;
			}
			if (!mLoop.Contains(op.mParent) || ((op.mOpcode == .PHI) && (op.mParent == mLoop.Header)) || !Local.WouldBeTriviallyDead(op, mLibrary) ||
				!AreAllUsers(op, scope => IsDeadUser))
				continue;
			// Dead in the scalar loop as well
			if (AreAllUsers(op, scope (user) => mValuesToIgnore.Contains(user)))
				mValuesToIgnore.Add(op);
			mVecValuesToIgnore.Add(op);
			for (int index < op.NumOperands)
				deadOps.Add(op.GetOperand(index));
		}
		// Casts that go away with the phi
		for (let reduction in mLegal.mReductions.Values)
		{
			for (let inst in reduction.mCastInsts)
				mVecValuesToIgnore.Add(inst);
		}
		for (let induction in mLegal.mInductions.Values)
		{
			for (let inst in induction.mRedundantCasts)
				mVecValuesToIgnore.Add(inst);
		}
	}

	public void CollectElementTypes()
	{
		mElementTypes.Clear();
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if (mValuesToIgnore.Contains(inst))
					continue;
				switch (inst.mOpcode)
				{
				case .Load: mElementTypes.Add(inst.mType);
				case .Store: mElementTypes.Add(inst.GetOperand(0).mType);
				case .PHI:
					if (mLegal.mReductions.TryGetValue((.)inst, let reduction) && !mOptions.mPreferInloopReductions && !UsesOrderedReductions(reduction))
						mElementTypes.Add(reduction.mType);
				default:
				}
			}
		}
	}

	public (int smallest, int widest) GetSmallestAndWidestTypes()
	{
		int min = uint32.MaxValue;
		int max = 8;
		if (mElementTypes.IsEmpty && !mLegal.mReductions.IsEmpty)
		{
			for (let reduction in mLegal.mReductions.Values)
			{
				let size = reduction.mType.ScalarSizeInBits;
				min = Math.Min(min, Math.Min(reduction.mMinWidthCastToRecurrenceType, size));
				max = Math.Max(max, size);
			}
		}
		else
		{
			let layout = mLoop.Header.DataLayout;
			for (let type in mElementTypes)
			{
				let size = (int)layout.SizeInBits(type.ScalarType);
				min = Math.Min(min, size);
				max = Math.Max(max, size);
			}
		}
		return (min, max);
	}

	public void CollectInLoopReductions()
	{
		if (!mInLoopReductions.IsEmpty)
			return;
		for (let phi in mLegal.mReductionPhis)
		{
			let reduction = mLegal.mReductions[phi];
			if (reduction.mPhiHasUsesOutsideReductionChain || (reduction.mType != phi.mType) || reduction.mKind.IsAnyOf || reduction.mKind.IsFindIV)
				continue;
			if (!mOptions.mPreferInloopReductions && !UsesOrderedReductions(reduction))
				continue;
			let operations = reduction.GetOperationChain(phi, mLoop, .. scope .());
			if (operations.IsEmpty)
				continue;
			mInLoopReductions.Add(phi);
			Instruction last = phi;
			for (let operation in operations)
			{
				mInLoopChains[operation] = last;
				last = operation;
			}
		}
	}

	// The largest factor

	public bool RequiresRuntimeChecks => mLegal.mAccess.mNeedsChecks || !mEvolution.Predicate.IsAlwaysTrue || !mLegal.mAccess.SymbolicStrides.IsEmpty;

	public static uint64 BitFloor(uint64 value) => (value == 0) ? 0 : ((uint64)1 << (63 - (int)MathExtras.CountLeadingZeros(value)));
	static bool IsPowerOf2(int value) => (value > 0) && ((value & (value - 1)) == 0);

	public bool UsesMaxBandwidth => mOptions.mVectorizerMaximizeBandwidth || (!mOptions.IsGiven("vectorizer-maximize-bandwidth") &&
		(mTarget.ShouldMaximizeVectorBandwidth || (mOptions.mVectorizerMaximizeBandwidthForVectorCalls && mLegal.mHasVectorCallVariants)));

	public bool ShouldConsiderRegPressure(ElementCount count)
	{
		if (mOptions.IsGiven("vectorizer-consider-reg-pressure"))
			return mOptions.mVectorizerConsiderRegPressure;
		if (mTarget.ShouldConsiderVectorizationRegPressure)
			return true;
		return UsesMaxBandwidth && (count.mCount > mMaxFactorWithoutMaxBandwidth.mCount);
	}

	/// A factor above the trip count makes no sense.
	uint64 ClampByMaxTripCount(uint64 count, int givenMaxTripCount, bool foldsTail)
	{
		int maxTripCount = givenMaxTripCount;
		if ((maxTripCount > 0) && RequiresScalarEpilogue(true))
			maxTripCount--;
		if ((maxTripCount != 0) && ((uint64)maxTripCount <= count) && (!foldsTail || IsPowerOf2(maxTripCount)))
			return BitFloor((.)maxTripCount);
		return count;
	}

	uint64 GetMaximizedFactor(int maxTripCount, int smallest, int widest, uint64 maxSafe, bool foldsTail)
	{
		let registerWidth = mTarget.VectorRegisterBitWidth;
		let maxElements = Math.Min(BitFloor((.)(registerWidth / widest)), maxSafe);
		if (maxElements == 0)
			return 1;
		var result = ClampByMaxTripCount(maxElements, maxTripCount, foldsTail);
		if (result != maxElements)
			return result;
		mMaxFactorWithoutMaxBandwidth = .GetFixed(result);
		if (!UsesMaxBandwidth)
			return result;
		result = ClampByMaxTripCount(Math.Min(BitFloor((.)(registerWidth / smallest)), maxSafe), maxTripCount, foldsTail);
		if (result != maxElements)
			InvalidateDecisions();
		return result;
	}

	uint64 ComputeFeasibleMaxFactor(int maxTripCount, ElementCount userCount, bool foldsTail)
	{
		mMinimalBitwidths.Clear();
		for (let (inst, width) in VectorUtils.ComputeMinimumValueSizes(mLoop.mBlocks, mDemandedBits, mTarget, .. scope .()))
			mMinimalBitwidths[inst] = (.)width;
		let (smallest, widest) = GetSmallestAndWidestTypes();
		let access = mLegal.mAccess;
		// The dependence distance is a number of bits that was computed with the types of the accesses.
		uint64 maxSafe = BitFloor(Math.Min((uint64)access.MaxSafeWidthInBits, (uint64)uint32.MaxValue) / (.)widest);
		if (!access.IsSafeForAnyForwardDistance)
			maxSafe = Math.Min(maxSafe, (uint64)access.ForwardSafeDistanceInBits / (.)widest);
		if (!mLegal.IsSafeForAnyVectorWidth)
			mMaxSafeElements = (int)maxSafe;
		// A scalable factor asked for is ignored, since no supported target has such vectors.
		if (!userCount.IsZero && !userCount.mScalable)
			return Math.Min(userCount.mCount, maxSafe);
		// 0 if there are no types to go by
		return Math.Max(GetMaximizedFactor(maxTripCount, smallest, widest, maxSafe, foldsTail), 1);
	}

	/// 0 if the loop should not be vectorized
	public uint64 ComputeMaxFactor(ElementCount userCount, int userInterleave)
	{
		let se = mEvolution.mSE;
		let tripCount = GetConstantTripCount(se, mLoop);
		let maxTripCount = (int)mEvolution.GetSmallConstantMaxTripCount();
		if (tripCount == 1)
			return 0;
		// The trip count would wrap to 0, and nothing would be vectorized.
		let taken = se.GetBackedgeTakenCount(mLoop);
		if (!(taken is SCEVCouldNotCompute) && (taken.mType.ScalarSizeInBits >= mLegal.mWidestInductionType.ScalarSizeInBits) &&
			se.IsKnownPredicate(.IEQ, taken, se.GetMinusOne(taken.mType)))
			return 0;
		switch (mScalarEpilogue)
		{
		case .Allowed: return ComputeFeasibleMaxFactor(maxTripCount, userCount, false);
		case .NotAllowedUsePredicate, .NotNeededUsePredicate:
		case .NotAllowedLowTripLoop, .NotAllowedOptSize:
			if (RequiresRuntimeChecks)
				return 0;
		}

		if (!UsesMaskedInterleavedAccesses)
			mInterleave.InvalidateGroupsRequiringScalarEpilogue();
		let result = ComputeFeasibleMaxFactor(maxTripCount, userCount, true);
		// Nothing is to be folded if the trip count is a multiple of the factor.
		bool NeedsNoEpilogue()
		{
			if ((mLoop.ExitingBlock != mLoop.Latch) && !mLegal.HasUncountableEarlyExit)
				return false;
			let count = (userInterleave != 0) ? result * (.)userInterleave : result;
			let max = mEvolution.GetSymbolicMaxBackedgeTakenCount();
			let exitCount = se.GetAddExpr(max, se.GetOne(max.mType));
			return se.GetURemExpr(se.ApplyLoopGuards(exitCount, mLoop), se.GetConstant(max.mType, count)).IsZero;
		}
		if ((result > 0) && NeedsNoEpilogue())
			return result;
		let expected = GetBestKnownTripCount(mEvolution, mLoop, mOptions);
		if ((expected != null) && (expected.Value <= mTarget.MinTripCountTailFoldingThreshold))
			return 0;
		SetTailFoldingStyles();
		if (FoldsTail)
			return result;
		if (mScalarEpilogue == .NotNeededUsePredicate)
		{
			mScalarEpilogue = .Allowed;
			return result;
		}
		return 0;
	}
}
