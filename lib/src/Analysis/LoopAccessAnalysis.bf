// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/LoopAccessAnalysis.h and llvm/lib/Analysis/LoopAccessAnalysis.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using static BeefLLVM.Analysis.SCEVPatternMatch;

namespace BeefLLVM.Analysis;

/// A pointer that is read or written.
struct MemAccess : IHashable
{
	public Value mPointer;
	public bool mIsWrite;

	public this(Value pointer, bool isWrite)
	{
		mPointer = pointer;
		mIsWrite = isWrite;
	}

	public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mPointer) / 16 * 2 + (mIsWrite ? 1 : 0);
	public static bool operator==(Self a, Self b) => (a.mPointer == b.mPointer) && (a.mIsWrite == b.mIsWrite);
}

/// Sets of elements that depend on each other. The members of a set are listed in the order in which sets were joined.
/// (EquivalenceClasses)
class EquivalenceClasses<T> where T : IHashable
{
	Dictionary<T, List<T>> mSets = new .() ~ delete _;
	List<List<T>> mAllSets = new .() ~ DeleteContainerAndItems!(_);

	public bool IsEmpty => mSets.IsEmpty;
	public bool Contains(T element) => mSets.ContainsKey(element);

	/// The set with the element, which is made if there is none.
	public List<T> Insert(T element)
	{
		if (mSets.TryGetValue(element, let known))
			return known;
		let result = new List<T>()..Add(element);
		mAllSets.Add(result);
		mSets[element] = result;
		return result;
	}

	public List<T> GetMembers(T element) => mSets[element];
	public T GetLeader(T element) => mSets[element][0];

	public void Union(T a, T b)
	{
		let first = Insert(a), second = Insert(b);
		if (first == second)
			return;
		for (let element in second)
		{
			first.Add(element);
			mSets[element] = first;
		}
		second.Clear();
	}

	/// All sets, by the time their leader was added.
	public void GetSets(List<List<T>> result)
	{
		for (let set in mAllSets)
		{
			if (!set.IsEmpty)
				result.Add(set);
		}
	}
}

/// How two accesses depend on each other.
enum MemoryDependenceType
{
	case NoDep;
	case Unknown;
	/// The addresses are not known to move steadily.
	case IndirectUnsafe;
	case Forward;
	case ForwardButPreventsForwarding;
	case Backward;
	case BackwardVectorizable;
	case BackwardVectorizableButPreventsForwarding;

	public VectorizationSafety Safety
	{
		get
		{
			switch (this)
			{
			case .NoDep, .Forward, .BackwardVectorizable: return .Safe;
			case .Unknown: return .PossiblySafeWithChecks;
			default: return .Unsafe;
			}
		}
	}

	public bool IsBackward => (this == .BackwardVectorizable) || (this == .Backward) || (this == .BackwardVectorizableButPreventsForwarding);
	public bool IsPossiblyBackward => IsBackward || (this == .Unknown) || (this == .IndirectUnsafe);
	public bool IsForward => (this == .Forward) || (this == .ForwardButPreventsForwarding);
}

enum VectorizationSafety { Safe, PossiblySafeWithChecks, Unsafe }

struct AccessDependence
{
	/// Numbers of accesses, in program order.
	public int mSource, mDestination;
	public MemoryDependenceType mType;

	public this(int source, int destination, MemoryDependenceType type)
	{
		mSource = source;
		mDestination = destination;
		mType = type;
	}
}

/// The range that a pointer covers in the loop. (RuntimePointerChecking::PointerInfo)
struct CheckedPointer
{
	public Value mPointer;
	public SCEV mStart, mEnd;
	public bool mIsWrite;
	public int mDependencySet, mAliasSet;
	public SCEV mExpr;
	public bool mNeedsFreeze;
}

/// Pointers whose common range is checked at once. (RuntimeCheckingPtrGroup)
class PointerGroup
{
	public SCEV mLow, mHigh;
	/// Indices of the pointers
	public List<int> mMembers = new .() ~ delete _;
	public int mAddressSpace;
	public bool mNeedsFreeze;

	public this(int index, CheckedPointer pointer)
	{
		mLow = pointer.mStart;
		mHigh = pointer.mEnd;
		mAddressSpace = pointer.mPointer.mType.AddressSpace;
		mNeedsFreeze = pointer.mNeedsFreeze;
		mMembers.Add(index);
	}

	/// The smaller of two values with a constant difference, or null.
	static SCEV GetMin(SCEV a, SCEV b, ScalarEvolution evolution)
	{
		let difference = evolution.ComputeConstantDifference(b, a);
		if (!difference.HasValue)
			return null;
		return difference.Value.IsNegative ? b : a;
	}

	/// Fails if the bounds cannot be compared.
	public bool Add(int index, CheckedPointer pointer, ScalarEvolution evolution)
	{
		// Compare the starts and ends with the known minimum and maximum of this set. We need to know how we compare against the min/max of the
		// set in order to be able to emit memchecks.
		let low = GetMin(pointer.mStart, mLow, evolution);
		if (low == null)
			return false;
		let high = GetMin(pointer.mEnd, mHigh, evolution);
		if (high == null)
			return false;
		// Update the low bound expression if we've found a new min value.
		if (low == pointer.mStart)
			mLow = pointer.mStart;
		// Update the high bound expression if we've found a new max value.
		if (high != pointer.mEnd)
			mHigh = pointer.mEnd;
		mMembers.Add(index);
		mNeedsFreeze |= pointer.mNeedsFreeze;
		return true;
	}
}

/// Two groups that must not overlap at run time.
struct PointerCheck
{
	public PointerGroup mFirst, mSecond;

	public this(PointerGroup first, PointerGroup second)
	{
		mFirst = first;
		mSecond = second;
	}
}

/// What the accesses in an innermost loop have to do with each other.
class LoopAccessInfo
{
	/// Runtime checks are merged until this many comparisons were made.
	const int cMergeThreshold = 100;
	int mMaxDependences, mMaxForkDepth;
	bool mUsesStrides, mHoistsChecks;
	/// Iterations of the vector loop that have to be independent, at least 2
	uint64 mMinIterations;
	const uint64 cMaxVectorWidth = 64;

	/// An expression a pointer may stand for, and whether it may be undef or poison.
	struct ForkedExpr
	{
		public SCEV mExpr;
		public bool mNeedsFreeze;

		public this(SCEV expr, bool needsFreeze)
		{
			mExpr = expr;
			mNeedsFreeze = needsFreeze;
		}
	}

	struct BoundsKey : IHashable
	{
		public SCEV mExpr;
		public IRType mType;
		public int GetHashCode() => mExpr.mId * 31 + (int)Internal.UnsafeCastToPtr(mType) / 16;
		public static bool operator==(Self a, Self b) => (a.mExpr == b.mExpr) && (a.mType == b.mType);
	}

	struct ObjectKey : IHashable
	{
		public Value mObject;
		public int mAddressSpace;
		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mObject) / 16 * 31 + mAddressSpace;
		public static bool operator==(Self a, Self b) => (a.mObject == b.mObject) && (a.mAddressSpace == b.mAddressSpace);
	}

	public Loop mLoop;
	public PredicatedScalarEvolution mPredicated ~ delete _;
	ScalarEvolution mEvolution;
	AAResults mAliases;
	DominatorTree mTree;
	LoopInfo mLoops;
	AssumptionCache mAssumptions;
	TargetLibraryInfo mLibrary;
	DataLayout mLayout;
	IRFunction mFunc;
	LoopGuards mGuards ~ delete _;
	/// Checks are kept if some pointers could not be analyzed.
	public bool mAllowPartial;
	/// Set for what cannot be analyzed as upstream does.
	public String mUnsupported ~ delete _;

	public int mNumLoads, mNumStores;
	public bool mCanVectorizeMemory, mHasConvergentOp, mHasCompleteChecks;
	bool mHasStoreStoreDependence, mHasLoadStoreDependence;
	public String mReport ~ delete _;
	/// Strides that are variables: the predicate that they are one was added for those pointers.
	Dictionary<Value, SCEV> mSymbolicStrides = new .() ~ delete _;
	public Dictionary<Value, SCEV> SymbolicStrides => mSymbolicStrides;

	// The accesses of the loop (MemoryDepChecker)

	Dictionary<MemAccess, List<int>> mOrder = new .() ~ DeleteDictionaryAndValues!(_);
	/// The loads and stores by the number of the access. Those through phi nodes occur several times.
	public List<Instruction> mMemoryInstructions = new .() ~ delete _;
	uint64 mMinDistance;
	uint64 mMaxSafeWidth = uint32.MaxValue;
	uint64 mMaxForwardDistance = uint64.MaxValue;
	uint64 mMaxTargetWidth;
	bool mShouldRetry;
	VectorizationSafety mSafety = .Safe;
	bool mRecordsDependences = true;
	List<AccessDependence> mDependences = new .() ~ delete _;
	Dictionary<BoundsKey, (SCEV start, SCEV end)> mBounds = new .() ~ delete _;

	// Run time checks (RuntimePointerChecking)

	public bool mNeedsChecks;
	public List<CheckedPointer> mPointers = new .() ~ delete _;
	public List<PointerGroup> mGroups = new .() ~ DeleteContainerAndItems!(_);
	public List<PointerCheck> mChecks = new .() ~ delete _;

	// Sets of accesses (AccessAnalysis)

	EquivalenceClasses<MemAccess> mCandidates = new .() ~ delete _;
	List<MemAccess> mAccesses = new .() ~ delete _;
	Dictionary<MemAccess, List<IRType>> mAccessTypes = new .() ~ DeleteDictionaryAndValues!(_);
	List<MemAccess> mToCheck = new .() ~ delete _;
	HashSet<Value> mReadOnly = new .() ~ delete _;
	AAQuery mQuery ~ delete _;
	AliasSetTracker mSets ~ delete _;
	HashSet<Metadata> mLoopScopes = new .() ~ delete _;
	bool mNeedsAnalysis;

	public this(Loop loop, LoopAccessInfoManager manager, bool allowPartial, bool analyze = true)
	{
		mLoop = loop;
		mFunc = loop.Header.mFunc;
		mLayout = mFunc.mModule.mDataLayout;
		mEvolution = manager.mEvolution;
		mPredicated = new .(mEvolution, loop);
		mAliases = manager.mAliases;
		mTree = manager.mTree;
		mLoops = manager.mLoops;
		mAssumptions = manager.mAssumptions;
		mLibrary = manager.mLibrary;
		mAllowPartial = allowPartial;
		mMaxDependences = manager.mAnalyses.GetOption("max-dependences", 100);
		mMaxForkDepth = manager.mAnalyses.GetOption("max-forked-scev-depth", 5);
		mUsesStrides = manager.mAnalyses.GetOption("enable-mem-access-versioning", 1) != 0;
		// Without a limit for targets with scalable vectors, of which there is none.
		mMaxTargetWidth = (uint64)manager.mTarget.VectorRegisterBitWidth * 2;
		mHoistsChecks = manager.mAnalyses.GetOption("hoist-runtime-checks", 1) != 0;
		mCanUseDiffChecks = true;
		let width = manager.mAnalyses.GetOption("force-vector-width", 0), interleave = manager.mAnalyses.GetOption("force-vector-interleave", 0);
		mMinIterations = (.)Math.Max(Math.Max(width, 1) * Math.Max(interleave, 1), 2);
		if (analyze && CanAnalyzeLoop())
			mCanVectorizeMemory = AnalyzeLoop();
	}

	LoopGuards Guards
	{
		get
		{
			if (mGuards == null)
			{
				mGuards = new .(mEvolution);
				LoopGuards.Collect(mLoop, mEvolution, mGuards);
			}
			return mGuards;
		}
	}

	SCEV ApplyGuards(SCEV s) => mEvolution.ApplyLoopGuards(s, Guards);

	/// The dependences between accesses, or null if there were too many.
	public List<AccessDependence> Dependences => mRecordsDependences ? mDependences : null;

	Span<int> GetOrder(Value pointer, bool isWrite) => mOrder.TryGetValue(.(pointer, isWrite), let order) ? order : default;

	public void GetInstructionsForAccess(Value pointer, bool isWrite, List<Instruction> result)
	{
		for (let index in GetOrder(pointer, isWrite))
			result.Add(mMemoryInstructions[index]);
	}

	static IRType GetAccessType(Instruction inst) => ((MemoryInst)inst).AccessType;
	static Value GetPointer(Value value)
	{
		let inst = value as MemoryInst;
		return ((inst != null) && ((inst.mOpcode == .Load) || (inst.mOpcode == .Store))) ? inst.Pointer : null;
	}

	void Report(StringView text)
	{
		Runtime.Assert(mReport == null, "Multiple reports generated");
		mReport = new .(text);
	}

	/// Whether the block is not run in each iteration.
	public static bool BlockNeedsPredication(BasicBlock block, Loop loop, DominatorTree tree) => !tree.Dominates(block, loop.Latch);

	bool IsNullDefined(int addressSpace) => IRFunction.IsNullPointerDefined(mFunc, addressSpace);

	// Strides

	/// The expression of a pointer. If its stride is a variable, that is taken to be one.
	public static SCEV ReplaceSymbolicStride(PredicatedScalarEvolution predicated, Dictionary<Value, SCEV> strides, Value pointer)
	{
		let expr = predicated.GetSCEV(pointer);
		SCEV stride = null;
		strides?.TryGetValue(pointer, out stride);
		if (stride == null)
			// For a non-symbolic stride, just return the original expression.
			return expr;
		predicated.AddPredicate(predicated.mSE.GetEqualPredicate(stride, predicated.mSE.GetOne(stride.mType)));
		return predicated.GetSCEV(pointer);
	}

	/// The stride of the recurrence in elements if it is constant.
	static int64? GetStride(SCEVAddRecExpr recurrence, Loop loop, IRType accessType, ScalarEvolution evolution)
	{
		if (accessType.IsScalable)
			return null;
		// The access function must stride over the innermost loop.
		if (loop != recurrence.mLoop)
			return null;
		// Check the step is constant.
		let step = recurrence.GetStepRecurrence(evolution) as SCEVConstant;
		if (step == null)
			return null;
		let size = (int64)evolution.mLayout.AllocSize(accessType);
		// Huge step value - give up.
		if (step.mValue.mValue.SignificantBits > 64)
			return null;
		let value = step.mValue.mValue.SExtValue;
		// Strided access. An empty type makes upstream divide by zero.
		return ((size == 0) || (value % size != 0)) ? (int64?)null : value / size;
	}

	/// Check whether the recurrence does not wrap. If there is a pointer, use what the IR says about it.
	static bool IsNoWrap(PredicatedScalarEvolution predicated, SCEVAddRecExpr recurrence, Value pointer, IRType accessType, Loop loop, bool assume,
		DominatorTree tree, int64? knownStride = null)
	{
		// FIXME: This should probably only return true for NUW.
		if (recurrence.GetFlags(.All) != .AnyWrap)
			return true;
		if ((pointer != null) && predicated.HasNoOverflow(pointer, .NUSW))
			return true;
		// An nusw getelementptr that is an AddRec cannot wrap. If it would wrap, the distance between the previously accessed location and the
		// wrapped location will be larger than half the pointer index type space. In that case, the GEP would be poison and any memory access
		// dependent on it would be immediate UB when executed.
		let gep = pointer as GetElementPtrInst;
		if ((gep != null) && gep.mFlags.HasFlag(.NUSW))
		{
			// For the above reasoning to apply, the pointer must be dereferenced in every iteration.
			if (loop.Header == loop.Latch)
				return true;
			for (let user in gep.Users)
			{
				if ((GetPointer(user) == gep) && !BlockNeedsPredication(((Instruction)user).mParent, loop, tree))
					return true;
			}
		}
		let stride = knownStride ?? GetStride(recurrence, loop, accessType, predicated.mSE);
		if (stride.HasValue)
		{
			// If the null pointer is undefined, then a access sequence which would otherwise access it can be assumed not to unsigned wrap. Note
			// that this assumes the object in memory is aligned to the natural alignment.
			if (!IRFunction.IsNullPointerDefined(loop.Header.mFunc, recurrence.mType.AddressSpace) && ((stride.Value == 1) || (stride.Value == -1)))
				return true;
		}
		if ((pointer != null) && assume)
		{
			predicated.SetNoOverflow(pointer, .NUSW);
			return true;
		}
		return false;
	}

	/// The stride of a pointer in elements: 0 if it stays the same, null if it is not constant or the pointer may wrap. (getPtrStride)
	public static int64? GetPtrStride(PredicatedScalarEvolution predicated, IRType accessType, Value pointer, Loop loop, DominatorTree tree,
		Dictionary<Value, SCEV> strides = null, bool assume = false, bool shouldCheckWrap = true)
	{
		let expr = ReplaceSymbolicStride(predicated, strides, pointer);
		if (predicated.mSE.IsLoopInvariant(expr, loop))
			return 0;
		var recurrence = expr as SCEVAddRecExpr;
		if (assume && (recurrence == null))
			recurrence = predicated.GetAsAddRec(pointer);
		if (recurrence == null)
			return null;
		let stride = GetStride(recurrence, loop, accessType, predicated.mSE);
		if (!shouldCheckWrap || !stride.HasValue)
			return stride;
		return IsNoWrap(predicated, recurrence, pointer, accessType, loop, assume, tree, stride) ? stride : (int64?)null;
	}

	int64? GetPtrStride(IRType accessType, Value pointer, bool assume) => GetPtrStride(mPredicated, accessType, pointer, mLoop, mTree, mSymbolicStrides, assume);

	// Bounds

	/// The operands must have the same type. Null if the result may wrap.
	SCEV AddNoOverflow(SCEV a, SCEV b) => mEvolution.WillNotOverflow(.Add, false, a, b) ? mEvolution.GetAddExpr(a, b) : null;
	SCEV MulNoOverflow(SCEV a, SCEV b) => mEvolution.WillNotOverflow(.Mul, false, a, b) ? mEvolution.GetMulExpr(a, b) : null;

	/// Whether the recurrence does not wrap until the greatest count, as the accessed object is known to be large enough.
	bool WillNotWrapAt(SCEVAddRecExpr recurrence, SCEV maxCount, SCEV elementSize)
	{
		let evolution = mEvolution;
		let start = evolution.GetPointerBase(recurrence.mOperands[0]) as SCEVUnknown;
		if (start == null)
			return false;
		let loop = recurrence.mLoop;
		let pointer = start.mValue;
		let known = pointer.GetDereferenceableBytes(mLayout, let canBeNull);
		if ((known != 0) && canBeNull)
			return false;
		var step = recurrence.GetStepRecurrence(evolution);
		let wide = evolution.GetWiderType(maxCount.mType, step.mType);
		var size = evolution.GetConstant(wide, known);
		// Check if we have a suitable dereferencable assumption we can use.
		var context = loop.Header.FirstNonPhi;
		if (let pred = (BasicBlock)loop.Predecessor)
		{
			if (pred.Terminator.mOpcode == .Br)
				context = pred.Terminator;
		}
		let assumed = AssumeBundles.GetKnowledgeForValue(pointer, scope AttrKind[](.Dereferenceable), mAssumptions, scope [&] (knowledge, assume, bundle) =>
			ValueTracking.IsValidAssumeForContext(assume, context, mTree) &&
			(!pointer.CanBeFreed || ValueTracking.WillNotFreeBetween(assume, context)));
		if (assumed.IsValid)
			size = evolution.GetUMaxExpr(size, evolution.GetSCEV(assumed.mIRArgValue));
		if (size.IsZero)
			return false;
		let isNonNegative = evolution.IsKnownNonNegative(step);
		if (!isNonNegative && !evolution.IsKnownNegative(step))
			return false;
		step = evolution.GetNoopOrSignExtend(step, wide);
		var count = evolution.GetNoopOrZeroExtend(maxCount, wide);
		// For the computations below, make sure they don't unsigned wrap.
		if (!evolution.IsKnownPredicate(.(CmpPredicate.IUGE), recurrence.mOperands[0], start))
			return false;
		let startOffset = evolution.GetNoopOrZeroExtend(evolution.GetMinusSCEV(recurrence.mOperands[0], start), wide);
		count = ApplyGuards(count);
		var lastOffset = MulNoOverflow(count, evolution.GetAbsExpr(step, false));
		if (lastOffset == null)
		{
			// Re-try with constant max backedge-taken count if using the symbolic one failed.
			count = evolution.GetConstantMaxBackedgeTakenCount(loop);
			if (count is SCEVCouldNotCompute)
				return false;
			count = evolution.GetNoopOrZeroExtend(count, wide);
			lastOffset = MulNoOverflow(count, evolution.GetAbsExpr(step, false));
			if (lastOffset == null)
				return false;
		}
		let endOffset = AddNoOverflow(lastOffset, evolution.GetNoopOrZeroExtend(elementSize, wide));
		if (endOffset == null)
			return false;
		if (isNonNegative)
		{
			// For positive steps, check if (AR->getStart() - StartPtr) + (MaxBTC * Step) + EltSize <= DerefBytes, while making sure none of the
			// computations unsigned wrap themselves.
			let end = AddNoOverflow(startOffset, endOffset);
			return (end != null) && evolution.IsKnownPredicate(.(CmpPredicate.IULE), end, ApplyGuards(size));
		}
		// For negative steps check if StartOffset >= (MaxBTC * Step + EltSize) and StartOffset <= DerefBytes.
		return evolution.IsKnownPredicate(.(CmpPredicate.ISGE), startOffset, endOffset) &&
			evolution.IsKnownPredicate(.(CmpPredicate.IULE), startOffset, size);
	}

	/// The first address that the pointer has in the loop and the end of the last access. (getStartAndEndForAccess)
	(SCEV start, SCEV end) GetStartAndEnd(SCEV pointer, IRType accessType)
	{
		let key = BoundsKey() { mExpr = pointer, mType = accessType };
		if (mBounds.TryGetValue(key, let known))
			return known;
		let result = ComputeStartAndEnd(pointer, accessType);
		mBounds[key] = result;
		return result;
	}

	(SCEV start, SCEV end) ComputeStartAndEnd(SCEV pointer, IRType accessType)
	{
		let evolution = mEvolution;
		let count = mPredicated.GetBackedgeTakenCount(), maxCount = mPredicated.GetSymbolicMaxBackedgeTakenCount();
		let elementSize = evolution.GetStoreSizeOfExpr(mLayout.GetIndexType(pointer.mType), accessType);
		SCEV start, end;
		if (evolution.IsLoopInvariant(pointer, mLoop))
		{
			start = pointer;
			end = pointer;
		}
		else if (let recurrence = pointer as SCEVAddRecExpr)
		{
			start = recurrence.mOperands[0];
			if (!(count is SCEVCouldNotCompute))
				// Evaluating AR at an exact BTC is safe: LAA separately checks that accesses cannot wrap in the loop. If evaluating AR at BTC wraps,
				// then the loop either triggers UB when executing a memory access with a poison pointer or the wrapping/poisoned pointer is not used.
				end = recurrence.EvaluateAtIteration(count, evolution);
			else if (WillNotWrapAt(recurrence, maxCount, elementSize))
				end = recurrence.EvaluateAtIteration(maxCount, evolution);
			else
			{
				// Evaluating AR at MaxBTC may wrap and create an expression that is less than the start of the AddRec due to wrapping (for example
				// consider MaxBTC = -2). If that's the case, set ScEnd to -(EltSize + 1). ScEnd will get incremented by EltSize before returning, so
				// this effectively sets ScEnd to the maximum unsigned value for the type. Note that LAA separately checks that accesses cannot not
				// wrap, so unsigned max represents an upper bound.
				let last = ConstantFold.GetCast(.IntToPtr, recurrence.mType.mContext.GetAllOnes(elementSize.mType), recurrence.mType);
				end = evolution.GetAddExpr(evolution.GetNegativeSCEV(elementSize), evolution.GetSCEV(last));
			}
			// For expressions with negative step, the upper bound is ScStart and the lower bound is ScEnd.
			if (let step = recurrence.GetStepRecurrence(evolution) as SCEVConstant)
			{
				if (step.mValue.mValue.IsNegative)
					Swap!(start, end);
			}
			else
			{
				// Fallback case: the step is not constant, but we can still get the upper and lower bounds of the interval by using min/max
				// expressions.
				start = evolution.GetUMinExpr(start, end);
				end = evolution.GetUMaxExpr(recurrence.mOperands[0], end);
			}
		}
		else
			return (evolution.CouldNotCompute, evolution.CouldNotCompute);
		// Add the size of the pointed element to ScEnd.
		return (start, evolution.GetAddExpr(end, elementSize));
	}

	// Run time checks

	void ResetChecks()
	{
		mCanUseDiffChecks = true;
		mDiffChecks.Clear();
		mNeedsChecks = false;
		mPointers.Clear();
		mChecks.Clear();
		ClearAndDeleteItems!(mGroups);
	}

	public bool NeedsChecking(int a, int b)
	{
		let first = mPointers[a], second = mPointers[b];
		// No need to check if two readonly pointers intersect.
		if (!first.mIsWrite && !second.mIsWrite)
			return false;
		// Only need to check pointers between two different dependency sets, and only in the same alias set.
		return (first.mDependencySet != second.mDependencySet) && (first.mAliasSet == second.mAliasSet);
	}

	bool NeedsChecking(PointerGroup a, PointerGroup b)
	{
		for (let i in a.mMembers)
		{
			for (let j in b.mMembers)
			{
				if (NeedsChecking(i, j))
					return true;
			}
		}
		return false;
	}

	void GenerateChecks(bool useDependencies)
	{
		GroupChecks(useDependencies);
		for (int i < mGroups.Count)
		{
			for (int j = i + 1; j < mGroups.Count; j++)
			{
				if (NeedsChecking(mGroups[i], mGroups[j]))
				{
					mCanUseDiffChecks = mCanUseDiffChecks && TryDiffCheck(mGroups[i], mGroups[j]);
					mChecks.Add(.(mGroups[i], mGroups[j]));
				}
			}
		}
	}

	void GroupChecks(bool useDependencies)
	{
		// We build the groups from dependency candidates equivalence classes because:
		//    - We know that pointers in the same equivalence class share the same underlying object and therefore there is a chance that we can
		//      compare pointers
		//    - We wouldn't be able to merge two pointers for which we need to emit a memcheck. The classes in DepCands are already conveniently
		//      built such that no two pointers in the same class need checking against each other.

		// We use the following (greedy) algorithm to construct the groups. For every pointer in the equivalence class:
		//   For each existing group:
		//   - if the difference between this pointer and the min/max bounds of the group is a constant, then make the pointer part of the group and
		//     update the min/max bounds of that group as required.
		ClearAndDeleteItems!(mGroups);

		// If we don't have the dependency partitions, construct a new checking pointer group for each pointer. This is also required for
		// correctness, because in this case we can have checking between pointers to the same underlying object.
		if (!useDependencies)
		{
			for (int i < mPointers.Count)
				mGroups.Add(new .(i, mPointers[i]));
			return;
		}
		int comparisons = 0;
		let positions = scope Dictionary<Value, List<int>>();
		defer { ClearAndDeleteDictionaryValues(positions); }
		for (let pointer in mPointers)
		{
			if (positions.TryAdd(pointer.mPointer, ?, let list))
				*list = new .();
			(*list).Add(@pointer.Index);
		}
		// We need to keep track of what pointers we've already seen so we don't process them twice.
		let seen = scope HashSet<int>();
		// Go through all equivalence classes, get the "pointer check groups" and add them to the overall solution. We use the order in which accesses
		// appear in 'Pointers' to enforce determinism.
		for (int i < mPointers.Count)
		{
			// We've seen this pointer before, and therefore already processed its equivalence class.
			if (seen.Contains(i))
				continue;
			let first = mGroups.Count;
			for (let member in mCandidates.GetMembers(.(mPointers[i].mPointer, mPointers[i].mIsWrite)))
			{
				// If we can't find the pointer in PositionMap that means we can't generate a memcheck for it.
				if (!positions.TryGetValue(member.mPointer, let indices))
					continue;
				for (let index in indices)
				{
					bool merged = false;
					// Mark this pointer as seen.
					seen.Add(index);
					// Go through all the existing sets and see if we can find one which can include this pointer.
					for (int j = first; j < mGroups.Count; j++)
					{
						// Don't perform more than a certain amount of comparisons. This should limit the cost of grouping the pointers to something
						// reasonable. If we do end up hitting this threshold, the algorithm will create separate groups for all remaining pointers.
						if (comparisons > cMergeThreshold)
							break;
						comparisons++;
						if (mGroups[j].Add(index, mPointers[index], mEvolution))
						{
							merged = true;
							break;
						}
					}
					if (!merged)
						mGroups.Add(new .(index, mPointers[index]));
				}
			}
		}
	}

	static void ClearAndDeleteDictionaryValues(Dictionary<Value, List<int>> lists)
	{
		for (let list in lists.Values)
			delete list;
		lists.Clear();
	}

	/// Walk back through the IR for a pointer, looking for a select like the following:
	///
	///  %offset = select i1 %cmp, i64 %a, i64 %b
	///  %addr = getelementptr double, double* %base, i64 %offset
	///  %ld = load double, double* %addr, align 8
	///
	/// We won't be able to form a single SCEVAddRecExpr from this since the address for each loop iteration depends on %cmp. We could potentially
	/// produce multiple valid SCEVAddRecExprs, though, and check all of them for memory safety/aliasing if needed.
	///
	/// If we encounter some IR we don't yet handle, or something obviously fine like a constant, then we just add the SCEV for that term to the
	/// list passed in by the caller. If we have a node that may potentially yield a valid SCEVAddRecExpr then we decompose it into parts and build
	/// the SCEV terms ourselves before adding to the list.
	void FindForkedExprs(Value pointer, List<ForkedExpr> result, int depth)
	{
		let evolution = mEvolution;
		// If our Value is a SCEVAddRecExpr, loop invariant, not an instruction, or we've exceeded our limit on recursion, just return whatever we have
		// regardless of whether it can be used for a forked pointer or not, along with an indication of whether it might be a poison or undef value.
		let expr = evolution.GetSCEV(pointer);
		let inst = pointer as Instruction;
		bool MayBePoison() => !ValueTracking.IsGuaranteedNotToBeUndefOrPoison(pointer);
		if ((expr is SCEVAddRecExpr) || (inst == null) || mLoop.IsInvariant(pointer) || (depth == 0))
		{
			result.Add(.(expr, MayBePoison()));
			return;
		}
		let left = scope List<ForkedExpr>(), right = scope List<ForkedExpr>();
		// Both parts of an operation. Returns false if there is not a single fork, on either side.
		bool GetParts(out bool needsFreeze)
		{
			FindForkedExprs(inst.GetOperand(0), left, depth - 1);
			FindForkedExprs(inst.GetOperand(1), right, depth - 1);
			// See if we need to freeze our fork...
			needsFreeze = false;
			for (let part in left)
				needsFreeze |= part.mNeedsFreeze;
			for (let part in right)
				needsFreeze |= part.mNeedsFreeze;
			// Copy the SCEV across for the one without a fork in order to generate the full SCEV for both sides.
			if ((left.Count == 2) && (right.Count == 1))
				right.Add(ForkedExpr(right[0].mExpr, right[0].mNeedsFreeze));
			else if ((right.Count == 2) && (left.Count == 1))
				left.Add(ForkedExpr(left[0].mExpr, left[0].mNeedsFreeze));
			else
				return false;
			return true;
		}
		switch (inst.mOpcode)
		{
		case .GetElementPtr:
			let gep = (GetElementPtrInst)inst;
			// We only handle base + single offset GEPs here for now. Not dealing with preexisting gathers yet, so no vectors.
			if ((inst.NumOperands != 2) || gep.mSourceType.IsVector)
			{
				result.Add(.(expr, MayBePoison()));
				break;
			}
			if (!GetParts(let gepNeedsFreeze))
			{
				result.Add(.(expr, gepNeedsFreeze));
				break;
			}
			let intType = evolution.GetEffectiveSCEVType(gep.GetOperand(0).mType);
			// Find the size of the type being pointed to. We only have a single index term (guarded above) so we don't need to index into arrays or
			// structures, just get the size of the scalar value.
			let size = evolution.GetSizeOfExpr(intType, gep.mSourceType);
			for (int i < 2)
			{
				// Scale up the offsets by the size of the type, then add to the bases.
				let scaled = evolution.GetMulExpr(size, evolution.GetTruncateOrSignExtend(right[i].mExpr, intType));
				result.Add(.(evolution.GetAddExpr(left[i].mExpr, scaled), gepNeedsFreeze));
			}
		case .Select, .PHI:
			// A select or phi means we've found a forked pointer, but we currently only support a single one per pointer so if there's another behind
			// this then we just bail out and return the generic SCEV.
			if (let phi = inst as PHINode)
			{
				if (phi.NumIncoming == 2)
				{
					FindForkedExprs(phi.GetIncomingValue(0), left, depth - 1);
					FindForkedExprs(phi.GetIncomingValue(1), left, depth - 1);
				}
			}
			else
			{
				FindForkedExprs(inst.GetOperand(1), left, depth - 1);
				FindForkedExprs(inst.GetOperand(2), left, depth - 1);
			}
			if (left.Count == 2)
				result.AddRange(left);
			else
				result.Add(.(expr, MayBePoison()));
		case .Add, .Sub:
			if (!GetParts(let needsFreeze))
			{
				result.Add(.(expr, needsFreeze));
				break;
			}
			for (int i < 2)
				result.Add(.((inst.mOpcode == .Add) ? evolution.GetAddExpr(left[i].mExpr, right[i].mExpr) :
					evolution.GetMinusSCEV(left[i].mExpr, right[i].mExpr), needsFreeze));
		default:
			// Just return the current SCEV if we haven't handled the instruction yet.
			result.Add(.(expr, MayBePoison()));
		}
	}

	/// Adds the access to those that are checked at run time if its bounds are known. With assume, further predicates may be added for that.
	bool CreateCheckForAccess(MemAccess access, IRType accessType, Dictionary<Value, int> setIDs, ref int nextID, int aliasSet, bool assume)
	{
		let pointer = access.mPointer;
		let evolution = mEvolution;
		let exprs = scope List<ForkedExpr>();
		FindForkedExprs(pointer, exprs, mMaxForkDepth);
		// RTCheckPtrs must have size 2 if there are forked pointers. Otherwise, there are no forked pointers; replaceSymbolicStridesSCEV in this case.
		bool isForked = exprs.Count == 2;
		for (let part in exprs)
			isForked &= evolution.IsLoopInvariant(part.mExpr, mLoop) || (part.mExpr is SCEVAddRecExpr);
		if (!isForked)
		{
			exprs.Clear();
			exprs.Add(.(ReplaceSymbolicStride(mPredicated, mSymbolicStrides, pointer), false));
		}

		// Check whether all pointers can participate in a runtime bounds check. They must either be invariant or non-wrapping affine AddRecs.
		for (int i < exprs.Count)
		{
			// The bounds for loop-invariant pointer is trivial.
			if (evolution.IsLoopInvariant(exprs[i].mExpr, mLoop))
				continue;
			var recurrence = exprs[i].mExpr as SCEVAddRecExpr;
			if ((recurrence == null) && assume)
				recurrence = mPredicated.GetAsAddRec(pointer);
			if ((recurrence == null) || !recurrence.IsAffine)
				return false;
			// If there's only one option for Ptr, look it up after bounds and wrap checking, because assumptions might have been added to PSE.
			if (exprs.Count == 1)
			{
				recurrence = (SCEVAddRecExpr)ReplaceSymbolicStride(mPredicated, mSymbolicStrides, pointer);
				exprs[i].mExpr = recurrence;
			}
			if (!IsNoWrap(mPredicated, recurrence, (exprs.Count == 1) ? pointer : null, accessType, mLoop, assume, mTree))
				return false;
		}
		for (let part in exprs)
		{
			// The id of the dependence set.
			int id;
			if (!mToCheck.IsEmpty)
			{
				let leader = mCandidates.GetLeader(access).mPointer;
				if (!setIDs.TryGetValue(leader, out id))
				{
					id = nextID++;
					setIDs[leader] = id;
				}
			}
			else
				// Each access has its own dependence set.
				id = nextID++;
			let (start, end) = GetStartAndEnd(part.mExpr, accessType);
			mPointers.Add(CheckedPointer() { mPointer = pointer, mStart = start, mEnd = end, mIsWrite = access.mIsWrite, mDependencySet = id,
				mAliasSet = aliasSet, mExpr = part.mExpr, mNeedsFreeze = part.mNeedsFreeze });
		}
		return true;
	}

	/// The different pointers of the set in the order they were added.
	static void GetPointers(AliasSet set, List<Value> result)
	{
		let seen = scope HashSet<Value>();
		for (let location in set.mLocations)
		{
			if (seen.Add(location.mPtr))
				result.Add(location.mPtr);
		}
	}

	/// Whether no check is needed or all of the pointers have bounds, so that checks can be made. Otherwise tells the pointer without. With
	/// mAllowPartial, checks for the others are kept.
	bool CanCheckAtRuntime()
	{
		// Find pointers with computable bounds. We are going to use this information to place a runtime bound check.
		bool canCheck = true, mayNeedChecks = false;
		if (!mNeedsAnalysis)
			return true;
		// We assign a consecutive id to access from different alias sets. Accesses between different groups doesn't need to be checked.
		int aliasSet = 0;
		for (let set in mSets.mSets)
		{
			if (set.mForward != null)
				continue;
			int numReads = 0, numWrites = 0;
			bool canCheckSet = true;
			aliasSet++;
			// We assign consecutive id to access from different dependence sets. Accesses within the same set don't need a runtime check.
			int nextID = 1;
			let setIDs = scope Dictionary<Value, int>();
			let retries = scope List<(MemAccess access, IRType type)>();
			// First, count how many write and read accesses are in the alias set. Also collect MemAccessInfos for later.
			let accesses = scope List<MemAccess>();
			for (let pointer in GetPointers(set, .. scope .()))
			{
				let isWrite = mAccessTypes.ContainsKey(.(pointer, true));
				if (isWrite)
					numWrites++;
				else
					numReads++;
				accesses.Add(.(pointer, isWrite));
			}
			// We do not need runtime checks for this alias set, if there are no writes or a single write and no reads.
			if ((numWrites == 0) || ((numWrites == 1) && (numReads == 0)))
				continue;
			for (let access in accesses)
			{
				for (let type in mAccessTypes[access])
				{
					if (!CreateCheckForAccess(access, type, setIDs, ref nextID, aliasSet, false))
					{
						retries.Add((access, type));
						canCheckSet = false;
					}
				}
			}
			// Note that this function computes CanDoRT and MayNeedRTCheck independently. For example CanDoRT=false, MayNeedRTCheck=false means that we
			// have a pointer for which we couldn't find the bounds but we don't actually need to emit any checks so it does not matter.
			//
			// We need runtime checks for this alias set, if there are at least 2 dependence sets (in which case RunningDepId > 2) or if we need to
			// re-try any bound checks (because in that case the number of dependence sets is incomplete).
			let needsChecks = (nextID > 2) || !retries.IsEmpty;
			// We need to perform run-time alias checks, but some pointers had bounds that couldn't be checked.
			if (needsChecks && !canCheckSet)
			{
				// Reset the CanDoSetRt flag and retry all accesses that have failed. We know that we need these checks, so we can now be more aggressive
				// and add further checks if required (overflow checks).
				canCheckSet = true;
				for (let retry in retries)
				{
					if (CreateCheckForAccess(retry.access, retry.type, setIDs, ref nextID, aliasSet, true))
						continue;
					canCheckSet = false;
					if (!mAllowPartial)
						break;
				}
			}
			canCheck &= canCheckSet;
			mayNeedChecks |= needsChecks;
			aliasSet++;
		}

		// If the pointers that we would use for the bounds comparison have different address spaces, assume the values aren't directly comparable, so
		// we can't use them for the runtime check. We also have to assume they could overlap. In the future there should be metadata for whether
		// address spaces are disjoint.
		for (int i < mPointers.Count)
		{
			for (int j = i + 1; j < mPointers.Count; j++)
			{
				if ((mPointers[i].mDependencySet != mPointers[j].mDependencySet) && (mPointers[i].mAliasSet == mPointers[j].mAliasSet) &&
					(mPointers[i].mPointer.mType.AddressSpace != mPointers[j].mPointer.mType.AddressSpace))
					return false;
			}
		}
		if (mayNeedChecks && (canCheck || mAllowPartial))
			GenerateChecks(!mToCheck.IsEmpty);
		// If we can do run-time checks, but there are no checks, no runtime checks are needed. This can happen when all pointers point to the same
		// underlying object for example.
		mNeedsChecks = canCheck ? !mChecks.IsEmpty : mayNeedChecks;
		let result = !mNeedsChecks || canCheck;
		if (!result && !mAllowPartial)
			ResetChecks();
		return result;
	}

	/// Go over all memory access and check whether runtime pointer checks are needed and build sets of dependency check candidates.
	void BuildDependenceSets()
	{
		// We process the set twice: first we process read-write pointers, last we process read-only pointers. This allows us to skip dependence tests
		// for read-only pointers.

		// The AliasSetTracker has nicely partitioned our pointers by metadata compatibility and potential for underlying-object overlap. As a result,
		// we only need to check for potential pointer dependencies within each alias set.
		for (let set in mSets.mSets)
		{
			if (set.mForward != null)
				continue;
			let pointers = GetPointers(set, .. scope .());
			bool hasWrite = false;
			// Map of (pointer to underlying objects, accessed address space) to last access encountered.
			let lastAccess = scope Dictionary<ObjectKey, MemAccess>();
			// Set of access to check after all writes have been processed.
			let deferred = scope List<MemAccess>();
			// Iterate over each alias set twice, once to process read/write pointers, and then to process read-only pointers.
			for (int round < 2)
			{
				let useDeferred = round > 0;
				for (let pointer in pointers)
				{
					// For a single memory access in AliasSetTracker, Accesses may contain both read and write, and they both need to be handled for
					// CheckDeps.
					for (let access in useDeferred ? deferred : mAccesses)
					{
						if (access.mPointer != pointer)
							continue;
						// If we're using the deferred access set, then it contains only reads.
						let isReadOnly = mReadOnly.Contains(pointer) && !access.mIsWrite;
						if (useDeferred && !isReadOnly)
							continue;
						mCandidates.Insert(access);
						// Memorize read-only pointers for later processing and skip them in the first round (they need to be checked after we have seen
						// all write pointers). Note: we also mark pointer that are not consecutive as "read-only" pointers (so that we check
						// "a[b[i]] +="). Hence, we need the second check for "!IsWrite".
						if (!useDeferred && isReadOnly)
						{
							deferred.Add(access);
							continue;
						}
						// If this is a write - check other reads and writes for conflicts. If this is a read only check other writes for conflicts (but
						// only if there is no other write to the ptr - this is an optimization to catch "a[i] = a[i] + " without having to do a dependence
						// check).
						if ((access.mIsWrite || isReadOnly) && hasWrite)
						{
							mToCheck.Add(access);
							mNeedsAnalysis = true;
						}
						if (access.mIsWrite)
							hasWrite = true;
						// Create sets of pointers connected by a shared alias set and underlying object.
						for (let object in ValueTracking.GetUnderlyingObjects(pointer, .. scope .(), mLoops))
						{
							// nullptr never alias, don't join sets for pointer that have "null" in their UnderlyingObjects list.
							if ((object is ConstantPointerNull) && !IsNullDefined(object.mType.AddressSpace))
								continue;
							let key = ObjectKey() { mObject = object, mAddressSpace = pointer.mType.AddressSpace };
							if (!lastAccess.TryAdd(key, access))
							{
								mCandidates.Union(access, lastAccess[key]);
								lastAccess[key] = access;
							}
						}
					}
				}
			}
		}
	}

	// Dependences

	/// Walks through phi nodes in the loop other than those in the header: their incoming pointers are accesses of their own.
	void VisitPointers(Value start, delegate void(Value pointer) visit)
	{
		let visited = scope HashSet<Value>();
		let work = scope List<Value>()..Add(start);
		while (!work.IsEmpty)
		{
			let pointer = work.PopBack();
			if (!visited.Add(pointer))
				continue;
			let phi = pointer as PHINode;
			// SCEV does not look through non-header PHIs inside the loop. Such phis can be analyzed by adding separate accesses for each incoming
			// pointer value.
			if ((phi != null) && mLoop.Contains(phi.mParent) && (phi.mParent != mLoop.Header))
			{
				for (int i < phi.NumIncoming)
					work.Add(phi.GetIncomingValue(i));
			}
			else
				visit(pointer);
		}
	}

	void AddAccess(MemoryInst inst)
	{
		VisitPointers(inst.Pointer, scope (pointer) =>
			{
				if (mOrder.TryAdd(.(pointer, inst.mOpcode == .Store), ?, let order))
					*order = new .();
				(*order).Add(mMemoryInstructions.Count);
				mMemoryInstructions.Add(inst);
			});
	}

	/// Whether a vector load could not get its value from the store buffer, as it is written by several stores or a part of one.
	bool CouldPreventForwarding(uint64 distance, uint64 size, uint64 commonStride = 0)
	{
		// If loads occur at a distance that is not a multiple of a feasible vector factor store-load forwarding does not take place. Positive
		// dependences might cause troubles because vectorizing them might prevent store-load forwarding making vectorized code run a lot slower.
		//   a[i] = a[i-3] ^ a[i-8];
		//   The stores to a[i:i+1] don't align with the stores to a[i-3:i-2] and hence on your typical architecture store-load forwarding does not
		//   take place. Vectorizing in such cases does not make sense.

		// Store-load forwarding distance. After this many iterations store-to-load forwarding conflicts should not cause any slowdowns.
		let numIterations = 8 * size;
		// Maximum vector factor.
		var maxFactor = Math.Min(cMaxVectorWidth * size, mMaxForwardDistance);
		// Compute the smallest VF at which the store and load would be misaligned.
		for (uint64 factor = 2 * size; factor <= maxFactor; factor *= 2)
		{
			// If the number of vector iteration between the store and the load are small we could incur conflicts.
			if ((distance % factor != 0) && (distance / factor < numIterations))
			{
				maxFactor = factor >> 1;
				break;
			}
		}
		if (maxFactor < 2 * size)
			return true;
		if ((commonStride != 0) && (maxFactor < mMaxForwardDistance) && (maxFactor != cMaxVectorWidth * size))
		{
			let quotient = maxFactor / commonStride;
			let factor = (quotient == 0) ? 0 : (uint64)1 << (APInt(64, quotient).ActiveBits - 1);
			mMaxForwardDistance = Math.Min(mMaxForwardDistance, factor * size * 8);
		}
		return false;
	}

	/// Given a dependence-distance between two memory accesses, that have strides in the same direction whose absolute value of the maximum stride is
	/// given, in a loop whose maximum backedge taken count is known, check if it is possible to prove statically that the dependence distance is larger
	/// than the range that the accesses will travel through the execution of the loop. This is useful for example in loops such as the following
	/// (PR31098):
	///
	///     for (i = 0; i < D; ++i) {
	///                = out[i];
	///       out[i+D] =
	///     }
	bool IsSafeDistance(SCEV maxCount, SCEV distance, uint64 maxStride)
	{
		// If we can prove that
		//      (**) |Dist| > MaxBTC * Step
		// where Step is the absolute stride of the memory accesses in bytes, then there is no dependence.
		let evolution = mEvolution;
		let product = evolution.GetMulExpr(maxCount, evolution.GetConstant(maxCount.mType, maxStride));
		var castDistance = distance, castProduct = product;
		// The dependence distance can be positive/negative, so we sign extend Dist; The multiplication of the absolute stride in bytes and the
		// backedgeTakenCount is non-negative, so we zero extend Product.
		if (evolution.GetTypeSizeInBits(distance.mType) > evolution.GetTypeSizeInBits(product.mType))
			castProduct = evolution.GetZeroExtendExpr(product, distance.mType);
		else
			castDistance = evolution.GetNoopOrSignExtend(distance, product.mType);
		// Is  Dist - (MaxBTC * Step) > 0 ? (If so, then we have proven (**) because |Dist| >= Dist)
		if (evolution.IsKnownPositive(evolution.GetMinusSCEV(castDistance, castProduct)))
			return true;
		// Second try: Is  -Dist - (MaxBTC * Step) > 0 ? (If so, then we have proven (**) because |Dist| >= -1*Dist)
		return evolution.IsKnownPositive(evolution.GetMinusSCEV(evolution.GetNegativeSCEV(castDistance), castProduct));
	}

	/// Whether one access only touches memory behind that of the other.
	bool AreCompletelyApart(MemAccess a, int aIndex, MemAccess b, int bIndex)
	{
		let source = mPredicated.GetSCEV(a.mPointer), sink = mPredicated.GetSCEV(b.mPointer);
		let (sourceStart, sourceEnd) = GetStartAndEnd(source, GetAccessType(mMemoryInstructions[aIndex]));
		if ((sourceStart is SCEVCouldNotCompute) || (sourceEnd is SCEVCouldNotCompute))
			return false;
		let (sinkStart, sinkEnd) = GetStartAndEnd(sink, GetAccessType(mMemoryInstructions[bIndex]));
		if ((sinkStart is SCEVCouldNotCompute) || (sinkEnd is SCEVCouldNotCompute))
			return false;
		return mEvolution.IsKnownPredicate(.(CmpPredicate.IULE), ApplyGuards(sourceEnd), ApplyGuards(sinkStart)) ||
			mEvolution.IsKnownPredicate(.(CmpPredicate.IULE), ApplyGuards(sinkEnd), ApplyGuards(sourceStart));
	}

	struct DistanceInfo
	{
		public SCEV mDistance;
		/// In bytes. The common stride is 0 if they differ.
		public uint64 mMaxStride, mCommonStride;
		/// 0 if the sizes differ.
		public uint64 mTypeSize;
	}

	/// How far apart two accesses are. Returns a type of dependence if that is known or cannot be computed.
	MemoryDependenceType? GetDistance(MemAccess a, int aIndex, MemAccess b, int bIndex, out DistanceInfo info)
	{
		info = default;
		// Two reads are independent.
		if (!a.mIsWrite && !b.mIsWrite)
			return MemoryDependenceType.NoDep;
		var aType = GetAccessType(mMemoryInstructions[aIndex]), bType = GetAccessType(mMemoryInstructions[bIndex]);
		// We cannot check pointers in different address spaces.
		if (a.mPointer.mType.AddressSpace != b.mPointer.mType.AddressSpace)
			return MemoryDependenceType.Unknown;
		var aStride = GetPtrStride(aType, a.mPointer, true), bStride = GetPtrStride(bType, b.mPointer, true);
		var source = mPredicated.GetSCEV(a.mPointer), sink = mPredicated.GetSCEV(b.mPointer);
		// If the induction step is negative we have to invert source and sink of the dependence when measuring the distance between them. We should not
		// swap AIsWrite with BIsWrite, as their uses expect them in program order.
		if (aStride.HasValue && (aStride.Value < 0))
		{
			Swap!(source, sink);
			Swap!(aType, bType);
			Swap!(aStride, bStride);
		}
		let distance = mEvolution.GetMinusSCEV(sink, source);
		// Need accesses with constant strides and the same direction for further dependence analysis. We don't want to vectorize "A[B[i]] += ..." and
		// similar code or pointer arithmetic that could wrap in the address space.

		// If either Src or Sink are not strided (i.e. not a non-wrapping AddRec) and not loop-invariant (stride will be 0 in that case), we cannot analyze
		// the dependence further and also cannot generate runtime checks.
		if (!aStride.HasValue || !bStride.HasValue)
			return MemoryDependenceType.IndirectUnsafe;
		// At least Src or Sink are loop invariant and the other is strided or invariant. We can generate a runtime check to disambiguate the accesses.
		if ((aStride.Value == 0) || (bStride.Value == 0))
			return MemoryDependenceType.Unknown;
		// Both Src and Sink have a constant stride, check if they are in the same direction.
		if ((aStride.Value > 0) != (bStride.Value > 0))
			return MemoryDependenceType.Unknown;
		// If store sizes are not the same, set TypeByteSize to zero, so we can check it in the caller isDependent.
		let aSize = (uint64)mLayout.AllocSize(aType), bSize = (uint64)mLayout.AllocSize(bType);
		info.mTypeSize = (mLayout.StoreSize(aType) == mLayout.StoreSize(bType)) ? bSize : 0;
		let aScaled = (uint64)Math.Abs(aStride.Value) &* aSize, bScaled = (uint64)Math.Abs(bStride.Value) &* bSize;
		info.mMaxStride = Math.Max(aScaled, bScaled);
		info.mCommonStride = (aScaled == bScaled) ? aScaled : 0;
		// TODO: Historically, we didn't retry with runtime checks when (unscaled) strides were different but there is no inherent reason to.
		if (!(distance is SCEVConstant))
			mShouldRetry |= aStride.Value == bStride.Value;
		// If distance is a SCEVCouldNotCompute, return Unknown immediately.
		if (distance is SCEVCouldNotCompute)
			return MemoryDependenceType.Unknown;
		info.mDistance = distance;
		return null;
	}

	/// The indices are in program order.
	MemoryDependenceType GetDependence(MemAccess a, int aIndex, MemAccess b, int bIndex)
	{
		let evolution = mEvolution;
		// Check if we can prove that Sink only accesses memory after Src's end or vice versa. The helper is used to perform the checks only on the exit
		// paths where it helps to improve the analysis result.
		MemoryDependenceType UnlessApart(MemoryDependenceType type) => AreCompletelyApart(a, aIndex, b, bIndex) ? .NoDep : type;

		// Get the dependence distance, stride, type size and what access writes for the dependence between A and B.
		let known = GetDistance(a, aIndex, b, bIndex, let info);
		if (known.HasValue)
			return (known.Value == .Unknown) ? UnlessApart(.Unknown) : known.Value;
		var distance = info.mDistance;
		let typeSize = info.mTypeSize;
		let hasSameSize = typeSize > 0;

		// If the distance between the acecsses is larger than their maximum absolute stride multiplied by the symbolic maximum backedge taken count (which
		// is an upper bound of the number of iterations), the accesses are independet, i.e. they are far enough appart that accesses won't access the same
		// location across all loop ierations.
		if (hasSameSize && IsSafeDistance(mPredicated.GetSymbolicMaxBackedgeTakenCount(), distance, info.mMaxStride))
			return .NoDep;
		uint64 constantDistance = 0;
		// Attempt to prove strided accesses independent.
		if (let constant = distance as SCEVConstant)
		{
			constantDistance = constant.mValue.mValue.Abs().ZExtValue;
			// If the distance between accesses and their strides are known constants, check whether the accesses interlace each other.
			// No dependence if the distance is not multiple of the stride.
			// E.g.
			//      for (i = 0; i < 1024 ; i += 4)
			//        A[i+2] = A[i] + 1;
			//
			// Two accesses in memory (distance is 2, stride is 4):
			//     | A[0] |      |      |      | A[4] |      |      |      |
			//     |      |      | A[2] |      |      |      | A[6] |      |
			if ((constantDistance > 0) && (info.mCommonStride > 1) && hasSameSize && (constantDistance % typeSize == 0) &&
				(constantDistance % info.mCommonStride != 0))
				return .NoDep;
		}
		else
			distance = ApplyGuards(distance);

		// Negative distances are not plausible dependencies.
		if (evolution.IsKnownNonPositive(distance))
		{
			if (evolution.IsKnownNonNegative(distance))
				// Write to the same location with the same size.
				return hasSameSize ? .Forward : .Unknown;
			// Check if the first access writes to a location that is read in a later iteration, where the distance between them is not a multiple of a
			// vector factor and relatively small.
			//
			// NOTE: There is no need to update MaxSafeVectorWidthInBits after call to couldPreventStoreLoadForward, even if it changed MinDepDistBytes,
			// since a forward dependency will allow vectorization using any width.
			if (a.mIsWrite && !b.mIsWrite)
			{
				if (constantDistance == 0)
					return UnlessApart(.Unknown);
				if (!hasSameSize || CouldPreventForwarding(constantDistance, typeSize))
					return .ForwardButPreventsForwarding;
			}
			return .Forward;
		}
		let minDistance = evolution.GetSignedRangeMin(distance).SExtValue;
		// Below we only handle strictly positive distances.
		if (minDistance <= 0)
			return UnlessApart(.Unknown);
		if (!hasSameSize)
			return UnlessApart(.Unknown);

		// It's not vectorizable if the distance is smaller than the minimum distance needed for a vectroized/unrolled version. Vectorizing one iteration
		// in front needs MaxStride. Vectorizing the last iteration needs TypeByteSize. (No need to plus the last gap distance).
		//
		// We use MaxStride (maximum of src and sink strides) to get a conservative lower bound on the MinDistanceNeeded in case of different strides.

		// We know that Dist is positive, but it may not be constant. Use the signed minimum for computations below, as this ensures we compute the closest
		// possible dependence distance.
		let needed = info.mMaxStride * (mMinIterations - 1) + typeSize;
		if (needed > (uint64)minDistance)
		{
			// For non-constant distances, we checked the lower bound of the dependence distance and the distance may be larger at runtime (and safe for
			// vectorization). Classify it as Unknown, so we re-try with runtime checks, unless we can prove both accesses cannot overlap.
			return (constantDistance == 0) ? UnlessApart(.Unknown) : .Backward;
		}
		// Unsafe if the minimum distance needed is greater than smallest dependence distance distance.
		if (needed > mMinDistance)
			return .Backward;
		mMinDistance = Math.Min((uint64)minDistance, mMinDistance);
		if (!a.mIsWrite && b.mIsWrite && (constantDistance != 0) && CouldPreventForwarding((uint64)minDistance, typeSize, info.mCommonStride))
			return .BackwardVectorizableButPreventsForwarding;
		let maxWidth = mMinDistance / info.mMaxStride * typeSize * 8;
		if ((constantDistance == 0) && (maxWidth < mMaxTargetWidth))
			return UnlessApart(.Unknown);
		if (AreCompletelyApart(a, aIndex, b, bIndex))
			return .NoDep;
		mMaxSafeWidth = Math.Min(mMaxSafeWidth, maxWidth);
		return .BackwardVectorizable;
	}

	/// Whether no two accesses depend on each other in a way that forbids to vectorize the loop.
	bool AreDependencesSafe()
	{
		mMinDistance = uint64.MaxValue;
		let visited = scope HashSet<MemAccess>();
		for (let current in mToCheck)
		{
			if (visited.Contains(current))
				continue;
			// Check accesses within this set.
			let members = mCandidates.GetMembers(current);
			// Check every access pair.
			for (int i < members.Count)
			{
				visited.Add(members[i]);
				// Check loads only against next equivalent class, but stores also against other stores in the same equivalence class - to the same address.
				for (int j = members[i].mIsWrite ? i : i + 1; j < members.Count; j++)
				{
					// Check every accessing instruction pair in program order.
					let first = GetOrder(members[i].mPointer, members[i].mIsWrite), second = GetOrder(members[j].mPointer, members[j].mIsWrite);
					for (int k < first.Length)
					{
						// Scan all accesses of another equivalence class, but only the next accesses of the same equivalent class.
						for (int l = (i == j) ? k + 1 : 0; l < second.Length; l++)
						{
							var a = members[i], b = members[j];
							var aIndex = first[k], bIndex = second[l];
							if (aIndex > bIndex)
							{
								Swap!(a, b);
								Swap!(aIndex, bIndex);
							}
							let type = GetDependence(a, aIndex, b, bIndex);
							if (mSafety < type.Safety)
								mSafety = type.Safety;
							// Gather dependences unless we accumulated MaxDependences dependences. In that case return as soon as we find the first unsafe
							// dependence. This puts a limit on this quadratic algorithm.
							if (mRecordsDependences)
							{
								if (type != .NoDep)
									mDependences.Add(.(aIndex, bIndex, type));
								if (mDependences.Count >= mMaxDependences)
								{
									mRecordsDependences = false;
									mDependences.Clear();
								}
							}
							if (!mRecordsDependences && (mSafety != .Safe))
								return false;
						}
					}
				}
			}
		}
		return mSafety == .Safe;
	}

	// What the vectorizer asks

	public Loop InnermostLoop => mLoop;
	/// Stores to addresses that do not change in the loop
	public List<MemoryInst> mInvariantStores = new .() ~ delete _;
	public bool HasLoadStoreDependenceOnInvariantAddress => mHasLoadStoreDependence;
	public bool HasStoreStoreDependenceOnInvariantAddress => mHasStoreStoreDependence;
	public uint64 MaxSafeWidthInBits => mMaxSafeWidth;
	public bool IsSafeForAnyWidth => mMaxSafeWidth == uint32.MaxValue;
	public bool IsSafeForAnyForwardDistance => mMaxForwardDistance == uint64.MaxValue;
	public uint64 ForwardSafeDistanceInBits => mMaxForwardDistance;

	/// The pointers that access ahead of and behind a distance, with the size of their steps
	public struct DiffCheck
	{
		public SCEV mSourceStart, mSinkStart;
		public int mAccessSize;
		public bool mNeedsFreeze;
	}

	List<DiffCheck> mDiffChecks = new .() ~ delete _;
	bool mCanUseDiffChecks;
	/// Cheaper checks that do the work of all others, or null
	public List<DiffCheck> DiffChecks => mCanUseDiffChecks ? mDiffChecks : null;

	/// Try to create add a new (pointer-difference, access size) pair to DiffCheck for the two pointer groups, if possible. This is the case if both groups
	/// contain just a single pointer, and both pointers are addrecs with the same step.
	bool TryDiffCheck(PointerGroup a, PointerGroup b)
	{
		// If either group contains multiple different pointers, bail out.
		if ((a.mMembers.Count != 1) || (b.mMembers.Count != 1))
			return false;
		var source = mPointers[a.mMembers[0]], sink = mPointers[b.mMembers[0]];
		// If either pointer is read and written, multiple checks may be needed. Bail out.
		if (!GetOrder(source.mPointer, !source.mIsWrite).IsEmpty || !GetOrder(sink.mPointer, !sink.mIsWrite).IsEmpty)
			return false;
		let sourceOrder = GetOrder(source.mPointer, source.mIsWrite), sinkOrder = GetOrder(sink.mPointer, sink.mIsWrite);
		// If either pointer is accessed multiple times, there may not be a clear src/sink relation. Bail out for now.
		if ((sourceOrder.Length != 1) || (sinkOrder.Length != 1))
			return false;
		let sourceType = GetAccessType(mMemoryInstructions[sourceOrder[0]]), sinkType = GetAccessType(mMemoryInstructions[sinkOrder[0]]);
		// If the sink is accessed before src, swap src/sink.
		if (sinkOrder[0] < sourceOrder[0])
			Swap!(source, sink);
		let sourceRec = source.mExpr as SCEVAddRecExpr, sinkRec = sink.mExpr as SCEVAddRecExpr;
		if ((sourceRec == null) || (sinkRec == null) || !sourceRec.IsAffine || !sinkRec.IsAffine || (sourceRec.mLoop != mLoop) || (sinkRec.mLoop != mLoop))
			return false;
		let step = sourceRec.GetStepRecurrence(mEvolution) as SCEVConstant;
		if ((step == null) || (sinkRec.GetStepRecurrence(mEvolution) != step) || sourceType.IsScalable || sinkType.IsScalable)
			return false;
		let size = Math.Max(mLayout.AllocSize(sourceType), mLayout.AllocSize(sinkType));
		// Only matching constant steps matching the AllocSize are supported at the moment. This simplifies the difference computation.
		if (step.mValue.mValue.Abs() != size)
			return false;
		let intType = mFunc.mModule.mContext.GetInt((.)mLayout.PointerBits(a.mAddressSpace));
		var sourceStart = sourceRec.mOperands[0], sinkStart = sinkRec.mOperands[0];
		// When counting down, the dependence distance needs to be swapped.
		if (step.mValue.mValue.IsNegative)
			Swap!(sourceStart, sinkStart);
		let sinkInt = mEvolution.GetPtrToIntExpr(sinkStart, intType), sourceInt = mEvolution.GetPtrToIntExpr(sourceStart, intType);
		if ((sinkInt is SCEVCouldNotCompute) || (sourceInt is SCEVCouldNotCompute))
			return false;
		// If the start values for both Src and Sink also vary according to an outer loop, then it's probably better to avoid creating diff checks because
		// they may not be hoisted. We should instead let llvm::addRuntimeChecks do the expanded full range overlap checks, which can be hoisted.
		let sourceOuter = sourceInt as SCEVAddRecExpr, sinkOuter = sinkInt as SCEVAddRecExpr;
		if (mHoistsChecks && (mLoop.mParent != null) && (sourceOuter != null) && (sinkOuter != null) && (sourceOuter.mLoop == sinkOuter.mLoop) &&
			(sourceOuter.mLoop == mLoop.mParent) && (sourceOuter.GetStepRecurrence(mEvolution) != sinkOuter.GetStepRecurrence(mEvolution)))
			return false;
		mDiffChecks.Add(.() { mSourceStart = sourceInt, mSinkStart = sinkInt, mAccessSize = (.)size, mNeedsFreeze = source.mNeedsFreeze || sink.mNeedsFreeze });
		return true;
	}

	// The loop

	bool CanAnalyzeLoop()
	{
		// We can only analyze innermost loops.
		if (!mLoop.IsInnermost)
		{
			Report("loop is not the innermost loop");
			return false;
		}
		// We must have a single backedge.
		if (mLoop.NumBackEdges != 1)
		{
			Report("loop control flow is not understood by analyzer");
			return false;
		}
		// ScalarEvolution needs to be able to find the symbolic max backedge taken count, which is an upper bound on the number of loop iterations. The
		// loop may execute fewer iterations, if it exits via an uncountable exit.
		if (mPredicated.GetSymbolicMaxBackedgeTakenCount() is SCEVCouldNotCompute)
		{
			Report("could not determine number of loop iterations");
			return false;
		}
		return true;
	}

	/// The call can become an operation on vectors or does not matter for vectorization. (getVectorIntrinsicIDForCall)
	bool IsVectorizableIntrinsic(CallBase call)
	{
		let id = ValueTracking.GetIntrinsicForCallSite(call, mLibrary);
		if (id == .None)
			return false;
		if (VectorUtils.IsTriviallyVectorizable(id))
			return true;
		switch (id)
		{
		case .LifetimeStart, .LifetimeEnd, .Assume, .ExperimentalNoaliasScopeDecl, .Sideeffect, .Pseudoprobe: return true;
		default: return false;
		}
	}

	static bool HasPointerArguments(CallBase call)
	{
		for (int i < call.mNumArgs)
		{
			if (call.GetOperand(i).mType.IsPointer)
				return true;
		}
		return false;
	}

	/// Drop alias scopes that are only valid within a single loop iteration.
	MDNode AdjustScopes(MDNode scopes)
	{
		if (scopes == null)
			return null;
		// For the sake of simplicity, drop the whole scope list if any scope is iteration-local.
		for (let element in scopes.mOperands)
		{
			if (mLoopScopes.Contains(element))
				return null;
		}
		return scopes;
	}

	void RegisterAccess(MemoryInst inst, IRType type, bool isReadOnly)
	{
		var tags = MemoryLocation.Get(inst).mTags;
		// The TBAA metadata could have a control dependency on the predication condition, so we cannot rely on it when determining whether or not we need
		// runtime pointer checks.
		if (BlockNeedsPredication(inst.mParent, mLoop, mTree))
			tags.mTBAA = null;
		// Adjust the MemoryLocation so that it represents accesses to this location across all iterations, rather than a single one.
		tags.mScope = AdjustScopes(tags.mScope);
		tags.mNoAlias = AdjustScopes(tags.mNoAlias);
		VisitPointers(inst.Pointer, scope [&] (pointer) =>
			{
				let isWrite = inst.mOpcode == .Store;
				// The accessed location varies within the loop, but remains within the underlying object.
				mSets.Add(MemoryLocation(pointer, .BeforeOrAfterPointer, tags), isWrite ? .Mod : .Ref);
				let access = MemAccess(pointer, isWrite);
				if (mAccessTypes.TryAdd(access, ?, let types))
				{
					*types = new .();
					mAccesses.Add(access);
				}
				if (!(*types).Contains(type))
					(*types).Add(type);
				if (isReadOnly)
					mReadOnly.Add(pointer);
			});
	}

	bool AnalyzeLoop()
	{
		// Holds the Load and Store instructions.
		let loads = scope List<MemoryInst>(), stores = scope List<MemoryInst>();
		// Holds all the different accesses in the loop.
		int numReads = 0, numReadWrites = 0;
		bool hasComplexInst = false;
		// A runtime check is only legal to insert if there are no convergent calls.
		let isAnnotatedParallel = mLoop.IsAnnotatedParallel;
		let useStrides = mUsesStrides && !mFunc.HasOptSize;
		void Complain(StringView text)
		{
			Report(text);
			hasComplexInst = true;
		}
		// Traverse blocks in fixed RPOT order, regardless of their storage in the loop info, as it may be arbitrary.
		let order = scope LoopBlocksDFS(mLoop, mLoops);
		for (int i < order.Count)
		{
			// Scan the BB and collect legal loads and stores. Also detect any convergent instructions.
			for (let inst in order.GetRPO(i).Instructions)
			{
				let call = inst as CallBase;
				if ((call != null) && call.IsConvergent)
					mHasConvergentOp = true;
				// With both a non-vectorizable memory instruction and a convergent operation, found in this loop, no reason to continue the search.
				if (hasComplexInst && mHasConvergentOp)
					return false;
				// Avoid hitting recordAnalysis multiple times.
				if (hasComplexInst)
					continue;
				// Record alias scopes defined inside the loop.
				if ((call != null) && (call.IntrinsicID == .ExperimentalNoaliasScopeDecl))
				{
					for (let element in ((MDNode)((MetadataAsValue)call.GetOperand(0)).mMetadata).mOperands)
						mLoopScopes.Add(element);
				}
				// Many math library functions read the rounding mode. We will only vectorize a loop if it contains known function calls that don't set the
				// flag. Therefore, it is safe to ignore this read from memory.
				let isCall = inst.mOpcode == .Call;
				if (isCall && IsVectorizableIntrinsic(call))
					continue;
				// If this is a load, save it. If this instruction can read from memory but is not a load, we only allow it if it's a call to a function with
				// a vector mapping and no pointer arguments.
				if (inst.MayReadMemory)
				{
					// If the function has an explicit vectorized counterpart, and does not take output/input pointers, we can safely assume that it can be
					// vectorized.
					if (isCall && !call.IsNoBuiltin && (call.CalledFunction != null) && !HasPointerArguments(call) &&
						VFDatabase.HasMappings(call))
						continue;
					if (inst.mOpcode != .Load)
					{
						Complain("instruction cannot be vectorized");
						continue;
					}
					let load = (MemoryInst)inst;
					if (!load.IsSimple && !isAnnotatedParallel)
					{
						Complain("read with atomic ordering or volatile read");
						continue;
					}
					mNumLoads++;
					loads.Add(load);
					AddAccess(load);
					if (useStrides)
						CollectStridedAccess(load);
					continue;
				}
				// Save 'store' instructions. Abort if other instructions write to memory.
				if (inst.MayWriteMemory)
				{
					if (inst.mOpcode != .Store)
					{
						Complain("instruction cannot be vectorized");
						continue;
					}
					let store = (MemoryInst)inst;
					if (!store.IsSimple && !isAnnotatedParallel)
					{
						Complain("write with atomic ordering or volatile write");
						continue;
					}
					mNumStores++;
					stores.Add(store);
					AddAccess(store);
					if (useStrides)
						CollectStridedAccess(store);
				}
			}
		}
		if (hasComplexInst)
			return false;

		// Now we have two lists that hold the loads and the stores. Next, we find the pointers that they use.

		// Check if we see any stores. If there are no stores, then we don't care if the pointers are *restrict*.
		if (stores.IsEmpty)
			return true;
		// We're analyzing dependences across loop iterations.
		mQuery = new .(mAliases);
		mQuery.mMayBeCrossIteration = true;
		mSets = new .(mQuery);

		// Holds the analyzed pointers. We don't want to call getUnderlyingObjects multiple times on the same object. If the ptr is accessed twice, once for
		// read and once for write, it will only appear once (on the write list). This is okay, since we are going to check for conflicts between writes and
		// between reads and writes, but not between reads and reads.
		let seen = scope HashSet<PointerAndType>();
		// Record uniform store addresses to identify if we have multiple stores to the same address.
		let uniformStores = scope HashSet<Value>();
		for (let store in stores)
		{
			let pointer = store.Pointer;
			if (IsInvariant(pointer))
			{
				mInvariantStores.Add(store);
				mHasStoreStoreDependence |= !uniformStores.Add(pointer);
			}
			// If we did *not* see this pointer before, insert it to the read-write list. At this phase it is only a 'write' list.
			let type = GetAccessType(store);
			if (seen.Add(PointerAndType() { mPointer = pointer, mType = type }))
			{
				numReadWrites++;
				RegisterAccess(store, type, false);
			}
		}
		if (isAnnotatedParallel)
			return true;
		for (let load in loads)
		{
			let pointer = load.Pointer;
			// If we did *not* see this pointer before, insert it to the read list. If we *did* see it before, then it is already in the read-write list. This
			// allows us to vectorize expressions such as A[i] += x;  Because the address of A[i] is a read-write pointer. This only works if the index of A[i]
			// is consecutive. If the address of i is unknown (for example A[B[i]]) then we may read a few words, modify, and write a few words, and some of the
			// words may be written to the same address.
			bool isReadOnly = false;
			let type = GetAccessType(load);
			if (seen.Add(PointerAndType() { mPointer = pointer, mType = type }) || !GetPtrStride(type, pointer, false).HasValue)
			{
				numReads++;
				isReadOnly = true;
			}
			// See if there is an unsafe dependency between a load to a uniform address and store to the same uniform address.
			if (uniformStores.Contains(pointer))
				mHasLoadStoreDependence = true;
			RegisterAccess(load, type, isReadOnly);
		}
		// If we write (or read-write) to a single destination and there are no other reads in this loop then is it safe to vectorize.
		if ((numReadWrites == 1) && (numReads == 0))
			return true;

		// Build dependence sets and check whether we need a runtime pointer bounds check.
		BuildDependenceSets();
		// Find pointers with computable bounds. We are going to use this information to place a runtime bound check.
		mHasCompleteChecks = CanCheckAtRuntime();
		if (!mHasCompleteChecks)
		{
			Report("cannot identify array bounds");
			return false;
		}
		bool isSafe = true;
		if (!mToCheck.IsEmpty)
		{
			isSafe = AreDependencesSafe();
			if (!isSafe && mShouldRetry && (mSafety == .PossiblySafeWithChecks))
			{
				// Clear the dependency checks. We assume they are not needed.
				mToCheck.Clear();
				mDependences.Clear();
				ResetChecks();
				mNeedsChecks = true;
				mHasCompleteChecks = CanCheckAtRuntime();
				// Check that we found the bounds for the pointer.
				if (!mHasCompleteChecks)
				{
					Report("cannot check memory dependencies at runtime");
					return false;
				}
				isSafe = true;
			}
		}
		if (mHasConvergentOp)
		{
			Report("cannot add control dependency to convergent operation");
			return false;
		}
		if (!isSafe)
			ReportUnsafeDependence();
		return isSafe;
	}

	struct PointerAndType : IHashable
	{
		public Value mPointer;
		public IRType mType;
		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mPointer) / 16 * 31 + (int)Internal.UnsafeCastToPtr(mType) / 16;
		public static bool operator==(Self a, Self b) => (a.mPointer == b.mPointer) && (a.mType == b.mType);
	}

	void ReportUnsafeDependence()
	{
		if (Dependences == null)
			return;
		for (let dependence in mDependences)
		{
			if (dependence.mType.Safety == .Safe)
				continue;
			let text = scope String("unsafe dependent memory operations in loop.");
			if (!mLoop.HasTrueOption("llvm.loop.distribute.enable"))
				text.Append(" Use #pragma clang loop distribute(enable) to allow loop distribution to attempt to isolate the offending operations into a separate loop");
			switch (dependence.mType)
			{
			case .Backward: text.Append("\nBackward loop carried data dependence.");
			case .ForwardButPreventsForwarding: text.Append("\nForward loop carried data dependence that prevents store-to-load forwarding.");
			case .BackwardVectorizableButPreventsForwarding: text.Append("\nBackward loop carried data dependence that prevents store-to-load forwarding.");
			case .IndirectUnsafe: text.Append("\nUnsafe indirect dependence.");
			default: text.Append("\nUnknown data dependence.");
			}
			let source = mMemoryInstructions[dependence.mSource];
			var location = source.DebugLoc;
			if (let pointer = GetPointer(source) as Instruction)
				location = pointer.DebugLoc;
			if (location != null)
			{
				text.Append(" Memory location is the same as accessed at ");
				if (let file = DebugInfo.GetNode(DebugInfo.GetNode(location, "scope"), "file")?.GetField("filename")?.mText)
					text.Append(StringView(file)..Trim('"'));
				text.AppendF($":{DebugInfo.GetNumber(location, "line")}:{DebugInfo.GetNumber(location, "column")}");
			}
			Report(text);
			return;
		}
	}

	public bool IsInvariant(Value value) => mLoop.IsInvariant(value) || (mEvolution.IsSCEVable(value.mType) && mEvolution.IsLoopInvariant(mEvolution.GetSCEV(value), mLoop));

	/// If the pointer is a GEP, which has a loop-variant operand, return that operand. Otherwise, return the pointer.
	Value GetVariantOperand(Value pointer)
	{
		let gep = pointer as GetElementPtrInst;
		if (gep == null)
			return pointer;
		Value result = pointer;
		for (int i < gep.NumOperands)
		{
			let operand = gep.GetOperand(i);
			if (mEvolution.IsLoopInvariant(mEvolution.GetSCEV(operand), mLoop))
				continue;
			if (result != pointer)
				// There must be exactly one loop-variant operand.
				return pointer;
			result = operand;
		}
		return result;
	}

	/// Get the stride of a pointer access in a loop. Looks for symbolic strides "a[i*stride]". Returns the symbolic stride, or null otherwise.
	SCEV GetSymbolicStride(Value original)
	{
		if (!original.mType.IsPointer)
			return null;
		// Try to remove a gep instruction to make the pointer (actually index at this point) easier analyzable. If OrigPtr is equal to Ptr we are analyzing
		// the pointer, otherwise, we are analyzing the index.
		let pointer = GetVariantOperand(original);
		var expr = mEvolution.GetSCEV(pointer);
		if (pointer != original)
		{
			// Strip off casts.
			while (expr is SCEVIntegralCastExpr)
				expr = expr.mOperands[0];
		}
		let recurrence = expr as SCEVAddRecExpr;
		if ((recurrence == null) || !recurrence.IsAffine || (recurrence.mLoop != mLoop))
			return null;
		let step = recurrence.mOperands[1];
		// Note that the restriction after this loop invariant check are only profitability restrictions.
		if (!mEvolution.IsLoopInvariant(step, mLoop))
			return null;
		// Look for the loop invariant symbolic value.
		return ((step is SCEVUnknown) || ((step is SCEVIntegralCastExpr) && (step.mOperands[0] is SCEVUnknown))) ? step : null;
	}

	void CollectStridedAccess(MemoryInst inst)
	{
		// Note: getStrideFromPointer is a *profitability* heuristic. We could broaden the scope of values returned here - to anything which happens to be loop
		// invariant and contributes to the computation of an interesting IV - but we chose not to as we don't have a cost model here, and broadening the scope
		// exposes far too many unprofitable cases.
		let stride = GetSymbolicStride(inst.Pointer);
		if ((stride == null) || Match(stride, m_scev_UndefOrPoison()))
			return;
		// Avoid adding the "Stride == 1" predicate when we know that Stride >= Trip-Count. Such a predicate will effectively optimize a single or zero
		// iteration loop, as Trip-Count <= Stride == 1.
		let evolution = mEvolution;
		let maxCount = mPredicated.GetSymbolicMaxBackedgeTakenCount();
		// Match the types so we can compare the stride and the MaxBTC. The Stride can be positive/negative, so we sign extend Stride; The backedgeTakenCount
		// is non-negative, so we zero extend MaxBTC.
		var castStride = stride;
		var castCount = maxCount;
		if (evolution.GetTypeSizeInBits(maxCount.mType) >= evolution.GetTypeSizeInBits(stride.mType))
			castStride = evolution.GetNoopOrSignExtend(stride, maxCount.mType);
		else
			castCount = evolution.GetZeroExtendExpr(maxCount, stride.mType);
		// Since TripCount == BackEdgeTakenCount + 1, checking: "Stride >= TripCount" is equivalent to checking: Stride - MaxBTC> 0
		if (evolution.IsKnownPositive(evolution.GetMinusSCEV(castStride, castCount)))
			return;
		// Strip back off the integer cast, and check that our result is a SCEVUnknown as we expect.
		mSymbolicStrides[inst.Pointer] = (stride is SCEVIntegralCastExpr) ? stride.mOperands[0] : stride;
	}

	// Output

	static void Indent(String text, int depth) => text.Append(' ', depth);

	static void PrintValue(Value value, String text, AsmWriter writer)
	{
		if (let inst = value as Instruction)
			writer.WriteNumbered(inst, text);
		else if (let global = value as GlobalVariable)
			writer.WriteDefinition(global, text);
		else
			AsmWriter.PrintOperand(value, text, true);
		text.Append("\n");
	}

	public void Print(String text, int depth, AsmWriter writer)
	{
		if (mCanVectorizeMemory)
		{
			Indent(text, depth);
			text.Append("Memory dependences are safe");
			if (mMaxSafeWidth != uint32.MaxValue)
				text.AppendF($" with a maximum safe vector width of {mMaxSafeWidth} bits");
			if (mMaxForwardDistance != uint64.MaxValue)
				text.AppendF($", with a maximum safe store-load forward width of {mMaxForwardDistance} bits");
			if (mNeedsChecks)
				text.Append(" with run-time checks");
			text.Append("\n");
		}
		if (mHasConvergentOp)
			text.AppendF($"{Spaces(depth, .. scope .())}Has convergent operation in loop\n");
		if (mReport != null)
			text.AppendF($"{Spaces(depth, .. scope .())}Report: {mReport}\n");
		Indent(text, depth);
		if (mRecordsDependences)
		{
			text.Append("Dependences:\n");
			for (let dependence in mDependences)
			{
				text.AppendF($"{Spaces(depth + 2, .. scope:: .())}{dependence.mType}:\n");
				Indent(text, depth + 4);
				PrintValue(mMemoryInstructions[dependence.mSource], text, writer);
				text.RemoveFromEnd(1);
				text.Append(" -> \n");
				Indent(text, depth + 4);
				PrintValue(mMemoryInstructions[dependence.mDestination], text, writer);
				text.Append("\n");
			}
		}
		else
			text.Append("Too many dependences, not recorded\n");

		// List the pair of accesses need run-time checks to prove independence.
		text.AppendF($"{Spaces(depth, .. scope .())}Run-time memory checks:\n");
		for (let check in mChecks)
		{
			text.AppendF($"{Spaces(depth, .. scope:: .())}Check {@check.Index}:\n");
			void PrintGroup(StringView title, PointerGroup group)
			{
				text.AppendF($"{Spaces(depth + 2, .. scope .())}{title} group GRP{mGroups.IndexOf(group)}:\n");
				for (let member in group.mMembers)
				{
					Indent(text, depth + 2);
					PrintValue(mPointers[member].mPointer, text, writer);
				}
			}
			PrintGroup("Comparing", check.mFirst);
			PrintGroup("Against", check.mSecond);
		}
		text.AppendF($"{Spaces(depth, .. scope .())}Grouped accesses:\n");
		for (let group in mGroups)
		{
			text.AppendF($"{Spaces(depth + 2, .. scope:: .())}Group GRP{@group.Index}:\n{Spaces(depth + 4, .. scope:: .())}(Low: {group.mLow} High: {group.mHigh})\n");
			for (let member in group.mMembers)
				text.AppendF($"{Spaces(depth + 6, .. scope:: .())}Member: {mPointers[member].mExpr}\n");
		}
		if (mNeedsChecks && !mHasCompleteChecks)
			text.AppendF($"{Spaces(depth, .. scope .())}Generated run-time checks are incomplete\n");
		text.Append("\n");
		text.AppendF($"{Spaces(depth, .. scope .())}Non vectorizable stores to invariant address were {(mHasStoreStoreDependence || mHasLoadStoreDependence) ? "" : "not "}found in loop.\n");
		text.AppendF($"{Spaces(depth, .. scope .())}SCEV assumptions:\n");
		mPredicated.Predicate.Print(text, depth);
		text.Append("\n");
		text.AppendF($"{Spaces(depth, .. scope .())}Expressions re-written:\n");
		mPredicated.Print(text, depth);
	}

	static void Spaces(int count, String text) => text.Append(' ', count);
}

/// The access information of the innermost loops of a function, computed on demand. (LoopAccessInfoManager)
class LoopAccessInfoManager : IAnalysis<LoopAccessInfoManager>
{
	public static LoopAccessInfoManager Run(IRFunction func, AnalysisManager analyses) => new .(func, analyses);
	public static bool DependsOnlyOnCFG => false;
	public static bool IsStateless => false;

	public ScalarEvolution mEvolution;
	public AAResults mAliases;
	public DominatorTree mTree;
	public LoopInfo mLoops;
	public AssumptionCache mAssumptions;
	public TargetLibraryInfo mLibrary;
	public TargetTransformInfo mTarget;
	public AnalysisManager mAnalyses;
	Dictionary<Loop, LoopAccessInfo> mInfos = new .() ~ DeleteDictionaryAndValues!(_);

	public this(IRFunction func, AnalysisManager analyses)
	{
		mAnalyses = analyses;
		mEvolution = analyses.Get<ScalarEvolution>(func);
		mAliases = analyses.Get<AAResults>(func);
		mTree = analyses.Get<DominatorTree>(func);
		mLoops = analyses.Get<LoopInfo>(func);
		mAssumptions = analyses.Get<AssumptionCache>(func);
		mLibrary = analyses.Get<TargetLibraryInfo>(func);
		mTarget = analyses.Get<TargetTransformInfo>(func);
	}

	public LoopAccessInfo GetInfo(Loop loop, bool allowPartial = false)
	{
		if (mInfos.TryGetValue(loop, let known))
		{
			if (known.mAllowPartial == allowPartial)
				return known;
			delete known;
		}
		let info = new LoopAccessInfo(loop, this, allowPartial);
		mInfos[loop] = info;
		if (info.mUnsupported != null)
			mAnalyses.ReportUnsupported(info.mUnsupported);
		return info;
	}

	/// Collect LoopAccessInfo entries that may keep references to IR outside the analyzed loop or SCEVs that may have been modified or invalidated. At the
	/// moment, that is loops requiring memory or SCEV runtime checks, as those cache SCEVs, e.g. for pointer expressions.
	public void Clear()
	{
		for (let (loop, info) in mInfos)
		{
			if (info.mChecks.IsEmpty && info.mPredicated.Predicate.IsAlwaysTrue)
				continue;
			@loop.Remove();
			delete info;
		}
	}
}

/// print<access-info>
class LoopAccessInfoPrinterPass : FunctionPass
{
	bool mAllowPartial;
	public override bool IsRequired => true;

	public this(bool allowPartial) { mAllowPartial = allowPartial; }

	static void AddPreorder(Loop loop, List<Loop> result)
	{
		result.Add(loop);
		for (int i = loop.mSubLoops.Count - 1; i >= 0; i--)
			AddPreorder((Loop)loop.mSubLoops[i], result);
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let infos = analyses.Get<LoopAccessInfoManager>(func);
		let text = scope String();
		text.AppendF($"Printing analysis 'Loop Access Analysis' for function '{func.Name}':\n");
		let loops = scope List<Loop>();
		for (let loop in infos.mLoops.mTopLevel)
			AddPreorder(loop, loops);
		if (loops.IsEmpty)
		{
			Console.Error.Write(text);
			return .All();
		}
		let writer = AsmWriter.ForFunction(func, null);
		defer delete writer;
		while (!loops.IsEmpty)
		{
			let loop = loops.PopBack();
			text.AppendF($"  {loop.Header.Name}:\n");
			infos.GetInfo(loop, mAllowPartial).Print(text, 4, writer);
		}
		Console.Error.Write(text);
		return .All();
	}
}
