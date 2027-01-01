// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/LoopVectorizationLegality.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Vectorize;

enum ForceKind
{
	case Undefined = -1;
	case Disabled = 0;
	case Enabled = 1;
}

/// What the metadata of a loop and the options ask for
class LoopVectorizeHints
{
	const int cMaxInterleaveFactor = 16;
	const int cMaxVectorWidth = 64;

	Loop mLoop;
	LoopVectorizeOptions mOptions;
	int mWidth;
	int mInterleave;
	int mForce = -1;
	public bool mIsVectorized;
	/// -1 if not given
	public int mPredicate = -1;
	bool mIsPotentiallyUnsafe;

	public this(Loop loop, bool interleaveOnlyWhenForced, LoopVectorizeOptions options)
	{
		mLoop = loop;
		mOptions = options;
		mWidth = options.mForceVectorWidth;
		mInterleave = interleaveOnlyWhenForced ? 1 : 0;
		ReadMetadata();
		if (options.IsGiven("force-vector-interleave"))
			mInterleave = options.mForceVectorInterleave;
		// If both are 1, there is nothing more that we can do.
		if (!mIsVectorized)
			mIsVectorized = (mWidth == 1) && (Interleave == 1);
	}

	void ReadMetadata()
	{
		let id = mLoop.LoopID;
		if (id == null)
			return;
		for (int i = 1; i < id.mOperands.Count; i++)
		{
			let option = id.mOperands[i] as MDNode;
			if ((option == null) || (option.mOperands.Count != 2))
				continue;
			let name = option.mOperands[0] as MDString;
			let value = (option.mOperands[1] as ValueAsMetadata)?.mValue as ConstantInt;
			if ((name == null) || (value == null))
				continue;
			let number = (int)(uint32)value.mValue.ZExtOrTrunc(64).ZExtValue;
			let isPowerOf2 = (number > 0) && ((number & (number - 1)) == 0);
			switch (name.mString)
			{
			case "llvm.loop.vectorize.width":
				if (isPowerOf2 && (number <= cMaxVectorWidth))
					mWidth = number;
			case "llvm.loop.interleave.count":
				if (isPowerOf2 && (number <= cMaxInterleaveFactor))
					mInterleave = number;
			case "llvm.loop.vectorize.enable":
				if (number <= 1)
					mForce = number;
			case "llvm.loop.isvectorized":
				if (number <= 1)
					mIsVectorized = number == 1;
			case "llvm.loop.vectorize.predicate.enable":
				if (number <= 1)
					mPredicate = number;
			case "llvm.loop.vectorize.scalable.enable":
				if (number == 1)
					mPrefersScalable = true;
			}
		}
	}

	bool mPrefersScalable;
	public ElementCount Width => mPrefersScalable ? .GetScalable((.)mWidth) : .GetFixed((.)mWidth);

	public int Interleave
	{
		get
		{
			if (mInterleave != 0)
				return mInterleave;
			// If interleaving is not explicitly set, assume that if we do not want unrolling, we also don't want any interleaving.
			let mode = mLoop.UnrollMode;
			return ((mode == .Disabled) || (mode == .SuppressedByUser)) ? 1 : 0;
		}
	}

	public ForceKind Force
	{
		get
		{
			if ((mForce == -1) && mLoop.DisablesUnforcedTransforms)
				return .Disabled;
			return (mForce == -1) ? .Undefined : (mForce == 0) ? .Disabled : .Enabled;
		}
	}

	public void SetAlreadyVectorized()
	{
		mLoop.SetAlreadyVectorized();
		mIsVectorized = true;
	}

	public bool AllowsVectorization(bool onlyWhenForced) => (Force != .Disabled) && (!onlyWhenForced || (Force == .Enabled)) && !mIsVectorized;
	public bool AllowsReordering => mOptions.mHintsAllowReordering && ((Force == .Enabled) || (mWidth > 1));
	/// Avoid FP vectorization if the target is unsure about proper support.
	public bool IsPotentiallyUnsafe => (Force != .Enabled) && mIsPotentiallyUnsafe;
	public void SetPotentiallyUnsafe() { mIsPotentiallyUnsafe = true; }
}

/// Takes the recurrences of a loop as steps of the vectorized loop, at the given lane.
class AddRecForUniformityRewriter : SCEVRewriteVisitor
{
	uint64 mStepMultiplier;
	uint64 mOffset;
	Loop mLoop;
	bool mCannotAnalyze;

	this(ScalarEvolution evolution, uint64 stepMultiplier, uint64 offset, Loop loop) : base(evolution)
	{
		mStepMultiplier = stepMultiplier;
		mOffset = offset;
		mLoop = loop;
	}

	public override SCEV Visit(SCEV expr) => (mCannotAnalyze || mSE.IsLoopInvariant(expr, mLoop)) ? expr : base.Visit(expr);

	protected override SCEV VisitAddRecExpr(SCEVAddRecExpr expr)
	{
		let step = expr.GetStepRecurrence(mSE);
		if (!mSE.IsLoopInvariant(step, mLoop))
		{
			mCannotAnalyze = true;
			return expr;
		}
		let newStep = mSE.GetMulExpr(step, mSE.GetConstant(expr.mType, mStepMultiplier));
		let scaledOffset = mSE.GetMulExpr(step, mSE.GetConstant(expr.mType, mOffset));
		return mSE.GetAddRecExpr(mSE.GetAddExpr(expr.mOperands[0], scaledOffset), newStep, mLoop, .AnyWrap);
	}

	protected override SCEV VisitUnknown(SCEVUnknown expr)
	{
		mCannotAnalyze |= !mSE.IsLoopInvariant(expr, mLoop);
		return expr;
	}

	protected override SCEV VisitCouldNotCompute(SCEVCouldNotCompute expr)
	{
		mCannotAnalyze = true;
		return expr;
	}

	static bool ContainsDivision(SCEV expr, HashSet<SCEV> seen)
	{
		if (expr is SCEVUDivExpr)
			return true;
		if (!seen.Add(expr))
			return false;
		for (let operand in expr.mOperands)
		{
			if (ContainsDivision(operand, seen))
				return true;
		}
		return false;
	}

	/// Null if the expression cannot be analyzed
	public static SCEV Rewrite(SCEV expr, ScalarEvolution evolution, uint64 stepMultiplier, uint64 offset, Loop loop)
	{
		if (!ContainsDivision(expr, scope .()))
			return null;
		let rewriter = scope Self(evolution, stepMultiplier, offset, loop);
		let result = rewriter.Visit(expr);
		return rewriter.mCannotAnalyze ? null : result;
	}
}

/// Whether a loop can be vectorized at all, and what was found out about it
class LoopVectorizationLegality
{
	public Loop mLoop;
	public LoopInfo mLoopInfo;
	public PredicatedScalarEvolution mEvolution;
	public TargetTransformInfo mTarget;
	public TargetLibraryInfo mLibrary;
	public DominatorTree mTree;
	public LoopAccessInfoManager mManager;
	public LoopAccessInfo mAccess;
	public LoopVectorizeHints mHints;
	public LoopVectorizeOptions mOptions;
	public DemandedBits mDemandedBits;
	public AssumptionCache mAssumptions;
	public AAResults mAliases;
	bool mAllowRuntimeChecks;

	public PHINode mPrimaryInduction;
	/// In the order they were found
	public List<PHINode> mReductionPhis = new .() ~ delete _;
	public Dictionary<PHINode, RecurrenceDescriptor> mReductions = new .() ~ DeleteDictionaryAndValues!(_);
	public List<PHINode> mInductionPhis = new .() ~ delete _;
	public Dictionary<PHINode, InductionDescriptor> mInductions = new .() ~ DeleteDictionaryAndValues!(_);
	HashSet<Instruction> mInductionCastsToIgnore = new .() ~ delete _;
	public HashSet<PHINode> mFixedOrderRecurrences = new .() ~ delete _;
	public IRType mWidestInductionType;
	HashSet<Value> mAllowedExit = new .() ~ delete _;
	/// The first FP operation that must not be reordered
	public Instruction mExactFPMathInst;
	HashSet<Instruction> mMaskedOps = new .() ~ delete _;
	public HashSet<Instruction> mPotentiallyFaultingLoads = new .() ~ delete _;
	public bool mHasVectorCallVariants;
	public List<BasicBlock> mCountableExitingBlocks = new .() ~ delete _;
	public BasicBlock mUncountableExitingBlock;
	public bool mHasUncountableExitWithSideEffects;

	public this(Loop loop, PredicatedScalarEvolution evolution, LoopInfo loopInfo, LoopAccessInfoManager manager, TargetLibraryInfo library,
		LoopVectorizeHints hints, LoopVectorizeOptions options, DemandedBits demandedBits, AAResults aliases, bool allowRuntimeChecks)
	{
		mLoop = loop;
		mEvolution = evolution;
		mLoopInfo = loopInfo;
		mManager = manager;
		mTarget = manager.mTarget;
		mLibrary = library;
		mTree = manager.mTree;
		mHints = hints;
		mOptions = options;
		mDemandedBits = demandedBits;
		mAssumptions = manager.mAssumptions;
		mAliases = aliases;
		mAllowRuntimeChecks = allowRuntimeChecks;
	}

	ScalarEvolution SE => mEvolution.mSE;
	public bool HasUncountableEarlyExit => mUncountableExitingBlock != null;
	public bool IsSafeForAnyVectorWidth => mAccess.IsSafeForAnyWidth && mAccess.IsSafeForAnyForwardDistance;
	public bool IsMaskRequired(Instruction inst) => mMaskedOps.Contains(inst);
	public bool IsReductionVariable(PHINode phi) => mReductions.ContainsKey(phi);
	public bool IsFixedOrderRecurrence(PHINode phi) => mFixedOrderRecurrences.Contains(phi);

	public static bool HasOutsideUser(Loop loop, Instruction inst)
	{
		for (var use = inst.mUseList; use != null; use = use.mNext)
		{
			if (!loop.Contains(((Instruction)use.mUser).mParent))
				return true;
		}
		return false;
	}

	/// 1, -1 or 0
	public int IsConsecutivePtr(IRType accessType, Value pointer)
	{
		let stride = LoopAccessInfo.GetPtrStride(mEvolution, accessType, pointer, mLoop, mTree, mAccess?.SymbolicStrides, mAllowRuntimeChecks, false) ?? 0;
		return ((stride == 1) || (stride == -1)) ? (int)stride : 0;
	}

	public bool IsInvariant(Value value) => mAccess.IsInvariant(value);

	public bool IsUniform(Value value, ElementCount count)
	{
		if (IsInvariant(value))
			return true;
		if (count.mScalable)
			return false;
		if (count.IsScalar)
			return true;
		if (!SE.IsSCEVable(value.mType))
			return false;
		// The expressions of all lanes must be the same.
		let expr = SE.GetSCEV(value);
		let first = AddRecForUniformityRewriter.Rewrite(expr, SE, count.mCount, 0, mLoop);
		if (first == null)
			return false;
		for (uint64 i = count.mCount - 1; i > 0; i--)
		{
			if (AddRecForUniformityRewriter.Rewrite(expr, SE, count.mCount, i, mLoop) != first)
				return false;
		}
		return true;
	}

	public bool IsUniformMemOp(Instruction inst, ElementCount count)
	{
		let memory = inst as MemoryInst;
		if ((memory == null) || ((inst.mOpcode != .Load) && (inst.mOpcode != .Store)))
			return false;
		return IsUniform(memory.Pointer, count) && !BlockNeedsPredication(inst.mParent);
	}

	static IRType GetInductionIntegerType(DataLayout layout, IRType type)
	{
		if (type.IsPointer)
			return layout.GetIntPtrType(type);
		// The trip count of a narrow type may overflow.
		return (type.ScalarSizeInBits < 32) ? type.mContext.Int32Type : type;
	}

	void AddInduction(PHINode phi, InductionDescriptor induction)
	{
		mInductionPhis.Add(phi);
		mInductions[phi] = induction;
		// Only the first cast may be used outside the sequence.
		if (!induction.mRedundantCasts.IsEmpty)
			mInductionCastsToIgnore.Add(induction.mRedundantCasts[0]);
		let type = phi.mType;
		if (type.IsInteger || type.IsPointer)
		{
			let layout = mLoop.Header.DataLayout;
			let integerType = GetInductionIntegerType(layout, type);
			if (mWidestInductionType == null)
				mWidestInductionType = integerType;
			else
			{
				let widest = GetInductionIntegerType(layout, mWidestInductionType);
				mWidestInductionType = (integerType.ScalarSizeInBits > widest.ScalarSizeInBits) ? integerType : widest;
			}
		}
		// The last one of the widest type that starts at zero and steps by one
		if ((induction.mKind == .Integer) && (induction.ConstIntStepValue?.mValue.IsOne == true))
		{
			let start = induction.StartValue as Constant;
			if ((start != null) && start.IsNullValue && ((mPrimaryInduction == null) || (type == mWidestInductionType)))
				mPrimaryInduction = phi;
		}
		// Both the phi and the value of the next iteration may have external users, except if the SCEVs rely on predicates that only hold within the loop.
		if (mEvolution.Predicate.IsAlwaysTrue)
		{
			mAllowedExit.Add(phi);
			mAllowedExit.Add(phi.GetValueFor(mLoop.Latch));
		}
	}

	bool CanVectorizeInstrs()
	{
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if (!CanVectorizeInstr(inst))
					return false;
			}
		}
		if ((mPrimaryInduction == null) && (mInductions.IsEmpty || (mWidestInductionType == null)))
			return false;
		// A new one will be made then.
		if ((mPrimaryInduction != null) && (mWidestInductionType != mPrimaryInduction.mType))
			mPrimaryInduction = null;
		return true;
	}

	bool CanVectorizePhi(PHINode phi)
	{
		let type = phi.mType;
		if (!type.IsInteger && !type.IsFloatingPoint && !type.IsPointer)
			return false;
		// Will be a select
		if (phi.mParent != mLoop.Header)
		{
			mAllowedExit.Add(phi);
			return true;
		}
		if (phi.NumIncoming != 2)
			return false;
		if (let reduction = RecurrenceDescriptor.Get(phi, mLoop, mDemandedBits, mAssumptions, mTree, SE))
		{
			AddExactFPMathInst(reduction.mExactFPMathInst);
			mAllowedExit.Add(reduction.mLoopExitInstr);
			mReductionPhis.Add(phi);
			mReductions[phi] = reduction;
			return true;
		}
		bool IsAllowed(InductionDescriptor induction) =>
			mOptions.mLvStridedPointerIvs || (induction.mKind != .Pointer) || (induction.ConstIntStepValue != null);
		if (let induction = InductionDescriptor.Get(phi, mLoop, mEvolution))
		{
			if (IsAllowed(induction))
			{
				AddInduction(phi, induction);
				AddExactFPMathInst(induction.ExactFPMathInst);
				return true;
			}
			delete induction;
		}
		if (RecurrenceDescriptor.IsFixedOrderRecurrence(phi, mLoop, mTree))
		{
			mAllowedExit.Add(phi);
			mFixedOrderRecurrences.Add(phi);
			return true;
		}
		// As a last resort, coerce the PHI to a AddRec expression
		if (let induction = InductionDescriptor.Get(phi, mLoop, mEvolution, true))
		{
			if (IsAllowed(induction))
			{
				AddInduction(phi, induction);
				return true;
			}
			delete induction;
		}
		return false;
	}

	void AddExactFPMathInst(Instruction inst)
	{
		if (mExactFPMathInst == null)
			mExactFPMathInst = inst;
	}

	/// Whether the tables of vector functions name the function without one for any number of lanes
	bool IsScalarizedByTable(CallBase call)
	{
		let name = call.CalledFunction.Name;
		if (!mLibrary.IsFunctionVectorizable(name))
			return false;
		let widest = mLibrary.GetWidestLanes(name);
		for (int lanes = 2; lanes <= widest; lanes *= 2)
		{
			if (mLibrary.IsFunctionVectorizable(name, lanes))
				return false;
		}
		return true;
	}

	static bool CanWidenResult(Instruction inst)
	{
		if (!inst.mType.IsStruct)
			return VectorUtils.CanVectorizeType(inst.mType);
		if ((inst.mOpcode != .Call) || !VectorUtils.CanVectorizeType(inst.mType))
			return false;
		for (var use = inst.mUseList; use != null; use = use.mNext)
		{
			if ((use.mUser as Instruction)?.mOpcode != .ExtractValue)
				return false;
		}
		return true;
	}

	bool CanVectorizeInstr(Instruction inst)
	{
		if (let phi = inst as PHINode)
			return CanVectorizePhi(phi);
		let call = (inst.mOpcode == .Call) ? inst as CallBase : null;
		if (call != null)
		{
			let id = VectorUtils.GetVectorIntrinsicIDForCall(call, mLibrary);
			let hasMappings = VFDatabase.HasMappings(call);
			if ((id == .None) && !((call.CalledFunction != null) && (hasMappings || IsScalarizedByTable(call))))
				return false;
			// Scalar arguments of intrinsics must be the same for all lanes.
			if (id != .None)
			{
				for (int i < call.mNumArgs)
				{
					if (VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(id, i) && !SE.IsLoopInvariant(mEvolution.GetSCEV(call.GetOperand(i)), mLoop))
						return false;
				}
			}
			mHasVectorCallVariants |= hasMappings;
		}
		if (!CanWidenResult(inst) || (inst.mOpcode == .ExtractElement) || (inst.mOpcode.IsCast && !VectorUtils.IsValidElementType(inst.GetOperand(0).mType)))
			return false;
		if (inst.mOpcode == .Store)
		{
			let type = inst.GetOperand(0).mType;
			if (!VectorUtils.IsValidElementType(type))
				return false;
			if ((inst.GetMetadata((.)MDKind.NonTemporal) != null) && !mTarget.IsLegalNTStore(type.mContext.GetVector(type, 2), ((MemoryInst)inst).mAlign))
				return false;
		}
		else if (inst.mOpcode == .Load)
		{
			if ((inst.GetMetadata((.)MDKind.NonTemporal) != null) && !mTarget.IsLegalNTLoad(inst.mType.mContext.GetVector(inst.mType, 2), ((MemoryInst)inst).mAlign))
				return false;
		}
		// FP instructions can allow unsafe algebra, thus vectorizable by non-IEEE-754 compliant SIMD units.
		else if (inst.mType.IsFloatingPoint && ((call != null) || inst.mOpcode.IsBinaryOp) && !FastMathFlags(inst.mFlags).IsFast)
			mHints.SetPotentiallyUnsafe();

		if (mAllowedExit.Contains(inst) || !HasOutsideUser(mLoop, inst))
			return true;
		// Users outside mean that the SCEV is used there, too, where the predicates may not hold.
		if (!mEvolution.Predicate.IsAlwaysTrue)
			return false;
		mAllowedExit.Add(inst);
		return true;
	}

	bool CanVectorizeMemory()
	{
		mAccess = mManager.GetInfo(mLoop);
		if (!mAccess.mCanVectorizeMemory || mAccess.HasLoadStoreDependenceOnInvariantAddress)
			return false;
		// Stores to an invariant address are fine if they store the final value of a reduction.
		for (let store in mAccess.mInvariantStores)
		{
			if (!IsInvariantStoreOfReduction(store))
				continue;
			if (BlockNeedsPredication(store.mParent))
				return false;
			if (let pointer = store.Pointer as Instruction)
			{
				if (mLoop.Contains(pointer.mParent))
					return false;
			}
		}
		if (mAccess.HasStoreStoreDependenceOnInvariantAddress)
		{
			let unhandled = scope List<MemoryInst>();
			for (let store in mAccess.mInvariantStores)
			{
				if (!IsInvariantStoreOfReduction(store))
				{
					unhandled.Add(store);
					continue;
				}
				// Earlier stores of the same type to this address are dead.
				for (int i = unhandled.Count - 1; i >= 0; i--)
				{
					let other = unhandled[i];
					let isSame = (other.Pointer == store.Pointer) || (SE.GetSCEV(other.Pointer) == SE.GetSCEV(store.Pointer));
					if (isSame && (other.GetOperand(0).mType == store.GetOperand(0).mType))
						unhandled.RemoveAt(i);
				}
			}
			if (!unhandled.IsEmpty)
				return false;
		}
		mEvolution.AddPredicate(mAccess.mPredicated.Predicate);
		return true;
	}

	public bool CanVectorizeFPMath(bool enableStrictReductions)
	{
		if ((mExactFPMathInst == null) || mHints.AllowsReordering)
			return true;
		if (!enableStrictReductions)
			return false;
		for (let phi in mInductionPhis)
		{
			if (mInductions[phi].ExactFPMathInst != null)
				return false;
		}
		// Reductions that must stay in order are done in the loop.
		for (let phi in mReductionPhis)
		{
			let reduction = mReductions[phi];
			if (reduction.HasExactFPMath && !reduction.mIsOrdered)
				return false;
		}
		return true;
	}

	public bool IsInvariantStoreOfReduction(Instruction store)
	{
		for (let phi in mReductionPhis)
		{
			if (mReductions[phi].mIntermediateStore == store)
				return true;
		}
		return false;
	}

	public bool IsInvariantAddressOfReduction(Value value)
	{
		for (let phi in mReductionPhis)
		{
			let store = mReductions[phi].mIntermediateStore as MemoryInst;
			if (store == null)
				continue;
			if ((value == store.Pointer) || (SE.GetSCEV(value) == SE.GetSCEV(store.Pointer)))
				return true;
		}
		return false;
	}

	public bool IsInductionPhi(Value value) => (value is PHINode) && mInductions.ContainsKey((.)value);
	public bool IsCastedInductionVariable(Value value) => (value is Instruction) && mInductionCastsToIgnore.Contains((.)value);
	public bool IsInductionVariable(Value value) => IsInductionPhi(value) || IsCastedInductionVariable(value);

	public InductionDescriptor GetIntOrFpInduction(PHINode phi)
	{
		if (!mInductions.TryGetValue(phi, let induction))
			return null;
		return ((induction.mKind == .Integer) || (induction.mKind == .FloatingPoint)) ? induction : null;
	}

	public InductionDescriptor GetPointerInduction(PHINode phi)
	{
		if (!mInductions.TryGetValue(phi, let induction))
			return null;
		return (induction.mKind == .Pointer) ? induction : null;
	}

	public bool BlockNeedsPredication(BasicBlock block)
	{
		// With early exits, only the latch gets a predicate. The exiting block is right before it.
		if (HasUncountableEarlyExit)
			return block == mLoop.Latch;
		return LoopAccessInfo.BlockNeedsPredication(block, mLoop, mTree);
	}

	bool BlockCanBePredicated(BasicBlock block, HashSet<Value> safePointers, HashSet<Instruction> maskedOps)
	{
		for (let inst in block.Instructions)
		{
			let call = (inst.mOpcode == .Call) ? inst as CallBase : null;
			let id = call?.IntrinsicID ?? .None;
			// Assumptions are dropped if we flatten the CFG.
			if (id == .Assume)
			{
				maskedOps.Add(inst);
				continue;
			}
			if (id == .ExperimentalNoaliasScopeDecl)
				continue;
			if ((call != null) && VFDatabase.HasMaskedVariant(call))
			{
				maskedOps.Add(inst);
				continue;
			}
			if (inst.mOpcode == .Load)
			{
				if (!safePointers.Contains(((MemoryInst)inst).Pointer))
					maskedOps.Add(inst);
				continue;
			}
			if (inst.mOpcode == .Store)
			{
				maskedOps.Add(inst);
				continue;
			}
			if (inst.MayReadMemory || inst.MayWriteMemory || inst.MayThrow)
				return false;
		}
		return true;
	}

	/// Whether the computation of the pointer can be executed in each iteration without undefined behavior or poison. Flags of operations in the loop will be
	/// dropped.
	bool CanSpeculatePointer(Value pointer)
	{
		let worklist = scope List<Value>() { pointer };
		let seen = scope HashSet<Value>();
		while (!worklist.IsEmpty)
		{
			let value = worklist.PopBack();
			if (!seen.Add(value))
				continue;
			let inst = value as Instruction;
			if ((inst == null) || !mLoop.Contains(inst.mParent))
			{
				if (!ValueTracking.IsGuaranteedNotToBePoison(value, mAssumptions, mLoop.Predecessor.Terminator, mTree))
					return false;
				continue;
			}
			if ((inst.mOpcode == .Load) && !ValueTracking.IsGuaranteedNotToBePoison(value, mAssumptions))
				return false;
			if ((inst.mOpcode != .PHI) && !ValueTracking.IsSafeToSpeculativelyExecute(inst))
				return false;
			for (int i < inst.NumOperands)
			{
				if (!(inst.GetOperand(i) is BasicBlock))
					worklist.Add(inst.GetOperand(i));
			}
		}
		return true;
	}

	bool CanVectorizeWithIfConvert()
	{
		if (!mOptions.mEnableIfConversion)
			return false;
		// Pointers that are known to be dereferenceable in each iteration
		let safePointers = scope HashSet<Value>();
		// Not analyzed yet, since the flags of expressions depend on the order in which they are made.
		let access = scope LoopAccessInfo(mLoop, mManager, false, false);
		for (let block in mLoop.mBlocks)
		{
			let needsPredication = BlockNeedsPredication(block);
			for (let inst in block.Instructions)
			{
				let memory = inst as MemoryInst;
				if ((memory == null) || ((inst.mOpcode != .Load) && (inst.mOpcode != .Store)))
					continue;
				if (!needsPredication)
					safePointers.Add(memory.Pointer);
				else if ((inst.mOpcode == .Load) && !inst.mType.IsVector && !Loads.MustSuppressSpeculation(memory) && CanSpeculatePointer(memory.Pointer) &&
					access.IsDereferenceableInLoop(memory))
					safePointers.Add(memory.Pointer);
			}
		}
		for (let block in mLoop.mBlocks)
		{
			let opcode = block.Terminator.mOpcode;
			if (opcode == .Switch)
			{
				if (mLoop.IsExiting(block))
					return false;
			}
			else if (opcode != .Br)
				return false;
			if (BlockNeedsPredication(block) && !BlockCanBePredicated(block, safePointers, mMaskedOps))
				return false;
		}
		return true;
	}

	bool CanVectorizeCFG()
	{
		if ((mLoop.Preheader == null) || (mLoop.NumBackEdges != 1))
			return false;
		return (mLoop.Latch == null) || (mLoop.Latch.Terminator.mOpcode == .Br);
	}

	bool IsVectorizableEarlyExitLoop()
	{
		let latch = mLoop.Latch;
		if ((latch == null) || !mReductions.IsEmpty || !mFixedOrderRecurrences.IsEmpty)
			return false;
		let predicates = scope List<SCEVPredicate>();
		BasicBlock uncountable = null;
		for (let block in mLoop.GetExitingBlocks(.. scope .()))
		{
			if (SE.GetPredicatedExitCount(mLoop, block, predicates) is SCEVCouldNotCompute)
			{
				if ((block.Terminator.NumSuccessors != 2) || (uncountable != null))
					return false;
				uncountable = block;
			}
			else
				mCountableExitingBlocks.Add(block);
		}
		predicates.Clear();
		if ((uncountable == null) || (latch.UniquePredecessor != uncountable))
			return false;
		// The latch block must have a countable exit.
		if (SE.GetPredicatedExitCount(mLoop, latch, predicates) is SCEVCouldNotCompute)
			return false;
		bool hasSideEffects = false;
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.MayWriteMemory)
				{
					if ((inst.mOpcode != .Store) || !inst.IsSimpleAccess)
						return false;
					hasSideEffects = true;
					continue;
				}
				switch (inst.mOpcode)
				{
				case .Load, .Store, .PHI, .Br:
				default:
					if (!ValueTracking.IsSafeToSpeculativelyExecute(inst))
						return false;
				}
			}
		}
		// Upstream looks at more here, and then gives up on all such loops.
		if (hasSideEffects)
			return false;
		let access = scope LoopAccessInfo(mLoop, mManager, false, false);
		let faulting = scope List<MemoryInst>();
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.mOpcode == .Load)
				{
					if (!access.IsDereferenceableInLoop((.)inst))
						faulting.Add((.)inst);
				}
				else if (inst.MayReadMemory || inst.MayWriteMemory || inst.MayThrow)
					return false;
			}
		}
		for (let load in faulting)
		{
			// Only support unit-stride access for now.
			if (IsConsecutivePtr(load.mType, load.Pointer) != 1)
				return false;
			mPotentiallyFaultingLoads.Add(load);
		}
		mEvolution.GetSymbolicMaxBackedgeTakenCount();
		mUncountableExitingBlock = uncountable;
		return true;
	}

	/// For innermost loops only
	public bool CanVectorize()
	{
		if (!CanVectorizeCFG())
			return false;
		if ((mLoop.mBlocks.Count != 1) && !CanVectorizeWithIfConvert())
			return false;
		if (!CanVectorizeInstrs())
			return false;
		if (mEvolution.GetBackedgeTakenCount() is SCEVCouldNotCompute)
		{
			if ((mLoop.ExitingBlock != null) || !IsVectorizableEarlyExitLoop())
				return false;
		}
		if (!CanVectorizeMemory())
			return false;
		let threshold = (mHints.Force == .Enabled) ? mOptions.mPragmaVectorizeScevCheckThreshold : mOptions.mVectorizeScevCheckThreshold;
		return mEvolution.Predicate.Complexity <= threshold;
	}

	public bool CanFoldTailByMasking()
	{
		// Only loops with a bottom-test and a single exiting block
		if (mLoop.ExitingBlock != mLoop.Latch)
			return false;
		for (let phi in mInductionPhis)
		{
			if (HasOutsideUser(mLoop, phi))
				return false;
		}
		let maskedOps = scope HashSet<Instruction>();
		for (let block in mLoop.mBlocks)
		{
			if (!BlockCanBePredicated(block, scope .(), maskedOps))
				return false;
		}
		return true;
	}

	/// Marks all blocks for predication, including those that ordinarily do not need it such as the header.
	public void PrepareToFoldTailByMasking()
	{
		for (let block in mLoop.mBlocks)
			BlockCanBePredicated(block, scope .(), mMaskedOps);
	}
}
