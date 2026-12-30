// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/ScalarEvolution.h and the parts of llvm/lib/Analysis/ScalarEvolution.cpp that manage the results
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.Analysis.SCEVPatternMatch;

namespace BeefLLVM.Analysis;

/// What makes an expression or predicate unique: its kind, operands and one more property such as the type or loop.
struct SCEVKey : IHashable
{
	int mKind;
	void* mExtra;
	Span<SCEV> mOperands;

	public this(SCEVKind kind, Span<SCEV> operands, Object extra = null)
	{
		mKind = (int)kind;
		mExtra = (extra != null) ? Internal.UnsafeCastToPtr(extra) : null;
		mOperands = operands;
	}

	public this(int kind, Span<SCEV> operands)
	{
		mKind = kind;
		mExtra = null;
		mOperands = operands;
	}

	public int GetHashCode()
	{
		int hash = mKind * 31 + (int)mExtra / 16;
		for (let operand in mOperands)
			hash = (hash &* 0x9E3779B1) ^ ((int)Internal.UnsafeCastToPtr(operand) / 16);
		return hash ^ (hash >> 15);
	}

	public static bool operator==(Self a, Self b)
	{
		if (a.mKind != b.mKind || a.mExtra != b.mExtra || a.mOperands.Length != b.mOperands.Length)
			return false;
		for (int i < a.mOperands.Length)
		{
			if (a.mOperands[i] != b.mOperands[i])
				return false;
		}
		return true;
	}
}

extension SCEV
{
	/// The last part of the key, besides kind and operands.
	public Object KeyExtra
	{
		get
		{
			switch (mKind)
			{
			case .Constant: return ((SCEVConstant)this).mValue;
			case .Unknown: return ((SCEVUnknown)this).mValue;
			case .AddRec: return ((SCEVAddRecExpr)this).mLoop;
			case .VScale, .Truncate, .ZeroExtend, .SignExtend, .PtrToInt: return mType;
			default: return null;
			}
		}
	}

	/// The expressions that have this one as an operand, once for each time.
	public SCEVUse* mFirstUse;
	/// Whether the tree contains a recurrence.
	public bool mHasAddRec;
	/// Counts expressions in the order of their creation.
	public int32 mId;

	public void Print(String text)
	{
		switch (mKind)
		{
		case .Constant:
			AsmWriter.PrintOperand(((SCEVConstant)this).mValue, text, false);
		case .VScale:
			text.Append("vscale");
		case .PtrToInt, .Truncate, .ZeroExtend, .SignExtend:
			StringView name;
			switch (mKind)
			{
			case .PtrToInt: name = "ptrtoint";
			case .Truncate: name = "trunc";
			case .ZeroExtend: name = "zext";
			default: name = "sext";
			}
			text.AppendF($"({name} {mOperands[0].mType} ");
			mOperands[0].Print(text);
			text.AppendF($" to {mType})");
		case .AddRec:
			text.Append("{");
			PrintOperands(text, ",+,");
			text.Append("}<");
			if (HasFlag(.NUW))
				text.Append("nuw><");
			if (HasFlag(.NSW))
				text.Append("nsw><");
			if (HasFlag(.NW) && !HasFlag(.NUW | .NSW))
				text.Append("nw><");
			AsmWriter.PrintOperand(((SCEVAddRecExpr)this).mLoop.Header, text, false);
			text.Append(">");
		case .Add, .Mul, .UMax, .SMax, .UMin, .SMin, .SequentialUMin, .UDiv:
			StringView separator;
			switch (mKind)
			{
			case .Add: separator = " + ";
			case .Mul: separator = " * ";
			case .UMax: separator = " umax ";
			case .SMax: separator = " smax ";
			case .UMin: separator = " umin ";
			case .SMin: separator = " smin ";
			case .UDiv: separator = " /u ";
			default: separator = " umin_seq ";
			}
			text.Append("(");
			PrintOperands(text, separator);
			text.Append(")");
			if (mKind == .Add || mKind == .Mul)
			{
				if (HasFlag(.NUW))
					text.Append("<nuw>");
				if (HasFlag(.NSW))
					text.Append("<nsw>");
			}
		case .Unknown:
			AsmWriter.PrintOperand(((SCEVUnknown)this).mValue, text, false);
		case .CouldNotCompute:
			text.Append("***COULDNOTCOMPUTE***");
		}
	}

	void PrintOperands(String text, StringView separator)
	{
		for (int i < mOperands.Length)
		{
			if (i > 0)
				text.Append(separator);
			mOperands[i].Print(text);
		}
	}

	public override void ToString(String strBuffer) => Print(strBuffer);
}

/// An entry in the list of an expression's users.
struct SCEVUse
{
	public SCEV mUser;
	public SCEVUse* mNext;
}

extension SCEVUnknown
{
	/// The next unknown with the same value; replacing a value can leave several.
	public SCEVUnknown mNextSame;
}

/// The relationship between an expression and a loop.
enum LoopDisposition
{
	/// The value changes in the loop in an unknown way.
	LoopVariant,
	LoopInvariant,
	/// The value varies predictably with the loop.
	LoopComputable
}

/// The relationship between an expression and a block.
enum BlockDisposition
{
	DoesNotDominateBlock,
	DominatesBlock,
	ProperlyDominatesBlock
}

/// Which of the counts of an exit or loop is meant. "Backedge taken count" and "exit count" are the number of times the
/// back edge of the loop has executed before the loop is left.
enum ExitCountKind
{
	/// Exactly the number of times the back edge has executed when the loop is left.
	Exact,
	/// A constant upper bound of the exact count.
	ConstantMaximum,
	/// An upper bound of the exact count.
	SymbolicMaximum
}

/// A predicate is monotonically increasing if it may go from false to true as the loop iterates, but never the other way around.
enum MonotonicPredicateType
{
	MonotonicallyIncreasing,
	MonotonicallyDecreasing
}

/// The number of iterations for which the condition of an exit evaluates to the path that stays in the loop.
struct ExitLimit
{
	/// The exit is not taken exactly this many times.
	public SCEV mExactNotTaken;
	/// The exit is not taken at most this many times.
	public SCEV mConstantMaxNotTaken;
	public SCEV mSymbolicMaxNotTaken;
	/// Not taken either exactly mConstantMaxNotTaken or zero times.
	public bool mMaxOrZero;
	/// The result is only valid if all of these hold at run time. The memory belongs to ScalarEvolution.
	public Span<SCEVPredicate> mPredicates;

	public this(SCEV exact, SCEV constantMax, SCEV symbolicMax, bool maxOrZero, Span<SCEVPredicate> predicates)
	{
		mExactNotTaken = exact;
		mConstantMaxNotTaken = constantMax;
		mSymbolicMaxNotTaken = symbolicMax;
		mMaxOrZero = maxOrZero;
		mPredicates = predicates;
	}

	/// Whether there is any computed information.
	public bool HasAnyInfo => !(mExactNotTaken is SCEVCouldNotCompute) || !(mConstantMaxNotTaken is SCEVCouldNotCompute);
	public bool HasFullInfo => !(mExactNotTaken is SCEVCouldNotCompute);

	public static implicit operator Self(SCEV count) => .(count, count, count, false, default);
}

struct ExitNotTakenInfo
{
	public BasicBlock mExitingBlock;
	public ExitLimit mLimit;

	public bool HasAlwaysTruePredicate => mLimit.mPredicates.IsEmpty;
}

/// The backedge-taken counts of a loop. The memory belongs to ScalarEvolution, so that a result in use may be forgotten.
class BackedgeTakenInfo
{
	/// The computable exits. Loops almost never have more than one.
	public Span<ExitNotTakenInfo> mExitNotTaken;
	/// The least constant maximum count of the loop that is known. Only valid if the predicates of all exits hold.
	public SCEV mConstantMax;
	/// Whether there is an element for every exiting block.
	public bool mIsComplete;
	/// The least maximum count that is known, computed on demand.
	public SCEV mSymbolicMax;
	/// The back edge is taken either exactly mConstantMax or zero times.
	public bool mMaxOrZero;

	public bool HasAnyInfo => !mExitNotTaken.IsEmpty || !(mConstantMax is SCEVCouldNotCompute);
	public bool HasFullInfo => mIsComplete;
	public bool IsConstantMaxOrZero
	{
		get
		{
			for (let exit in mExitNotTaken)
			{
				if (!exit.HasAlwaysTruePredicate)
					return false;
			}
			return mMaxOrZero;
		}
	}

	/// The number of times the back edge is taken, valid if the predicates added to the list hold.
	public SCEV GetExact(Loop loop, ScalarEvolution se, List<SCEVPredicate> predicates = null)
	{
		// If any exits were not computable, the loop is not computable.
		if (!mIsComplete || mExitNotTaken.IsEmpty)
			return se.CouldNotCompute;
		// All exiting blocks dominate the latch, so the minimum of their counts is exact.
		if (loop.Latch == null)
			return se.CouldNotCompute;

		let counts = scope List<SCEV>();
		for (let exit in mExitNotTaken)
		{
			counts.Add(exit.mLimit.mExactNotTaken);
			if (predicates != null)
				predicates.AddRange(exit.mLimit.mPredicates);
			else
				Runtime.Assert(exit.HasAlwaysTruePredicate, "Predicate should be always true!");
		}
		// An earlier exit may be taken before a later count is evaluated, so its poison must not spread.
		return se.GetUMinFromMismatchedTypes(counts, true);
	}

	/// The limit of one exit, or null. Without a list for predicates only an unconditional one is found.
	ExitLimit? GetExitNotTaken(BasicBlock exitingBlock, List<SCEVPredicate> predicates)
	{
		for (let exit in mExitNotTaken)
		{
			if (exit.mExitingBlock != exitingBlock)
				continue;
			if (exit.HasAlwaysTruePredicate)
				return exit.mLimit;
			if (predicates != null)
			{
				predicates.AddRange(exit.mLimit.mPredicates);
				return exit.mLimit;
			}
		}
		return null;
	}

	public SCEV GetExact(BasicBlock exitingBlock, ScalarEvolution se, List<SCEVPredicate> predicates = null)
	{
		let limit = GetExitNotTaken(exitingBlock, predicates);
		return limit.HasValue ? limit.Value.mExactNotTaken : se.CouldNotCompute;
	}

	public SCEV GetConstantMax(BasicBlock exitingBlock, ScalarEvolution se, List<SCEVPredicate> predicates = null)
	{
		let limit = GetExitNotTaken(exitingBlock, predicates);
		return limit.HasValue ? limit.Value.mConstantMaxNotTaken : se.CouldNotCompute;
	}

	public SCEV GetSymbolicMax(BasicBlock exitingBlock, ScalarEvolution se, List<SCEVPredicate> predicates = null)
	{
		let limit = GetExitNotTaken(exitingBlock, predicates);
		return limit.HasValue ? limit.Value.mSymbolicMaxNotTaken : se.CouldNotCompute;
	}

	public SCEV GetConstantMax(ScalarEvolution se, List<SCEVPredicate> predicates = null)
	{
		if (mConstantMax == null)
			return se.CouldNotCompute;
		for (let exit in mExitNotTaken)
		{
			if (exit.HasAlwaysTruePredicate)
				continue;
			if (predicates == null)
				return se.CouldNotCompute;
			predicates.AddRange(exit.mLimit.mPredicates);
		}
		return mConstantMax;
	}

	public SCEV GetSymbolicMax(Loop loop, ScalarEvolution se, List<SCEVPredicate> predicates = null)
	{
		if (mSymbolicMax != null)
			return mSymbolicMax;
		// All exits of a natural loop with one latch dominate it, see GetExact.
		let counts = scope List<SCEV>();
		for (let exit in mExitNotTaken)
		{
			let count = exit.mLimit.mSymbolicMaxNotTaken;
			if (count is SCEVCouldNotCompute)
				continue;
			counts.Add(count);
			if (predicates != null)
				predicates.AddRange(exit.mLimit.mPredicates);
			else
				Runtime.Assert(exit.HasAlwaysTruePredicate, "Predicate should be always true!");
		}
		mSymbolicMax = counts.IsEmpty ? se.CouldNotCompute : se.GetUMinFromMismatchedTypes(counts, true);
		return mSymbolicMax;
	}
}

struct LoopInvariantPredicate
{
	public SameSignPredicate mPred;
	public SCEV mLHS;
	public SCEV mRHS;

	public this(SameSignPredicate pred, SCEV lhs, SCEV rhs)
	{
		mPred = pred;
		mLHS = lhs;
		mRHS = rhs;
	}
}

/// Finds closed forms for the values of a function: how they change with the iterations of the loops around them, and how
/// often the loops run. Expressions are made on demand and live as long as this object.
///
/// Values that change or go away are noticed. Everything else that makes a result wrong, such as changed control flow,
/// has to be told with the Forget methods.
class ScalarEvolution : IAnalysis<ScalarEvolution>, IValueHandle
{
	struct FoldID : IHashable
	{
		SCEVKind mKind;
		SCEV mOp;
		IRType mType;

		public this(SCEVKind kind, SCEV op, IRType type)
		{
			mKind = kind;
			mOp = op;
			mType = type;
		}

		public int GetHashCode() => ((int)Internal.UnsafeCastToPtr(mOp) / 16 &* 31) ^ ((int)Internal.UnsafeCastToPtr(mType) / 16 &* 7) ^
			(int)mKind;
		public static bool operator==(Self a, Self b) => a.mKind == b.mKind && a.mOp == b.mOp && a.mType == b.mType;
	}

	struct LoopProperties
	{
		/// No instruction can leave the loop other than by a branch, by an exception or a call that does not return.
		public bool mHasNoAbnormalExits;
		/// No instruction can have side effects.
		public bool mHasNoSideEffects;
	}

	/// Which of the two ranges a value has to work with.
	enum RangeSignHint
	{
		Unsigned,
		Signed
	}

	struct CondAndUse : IHashable
	{
		Value mCond;
		bool mControlsOnlyExit;

		public this(Value cond, bool controlsOnlyExit)
		{
			mCond = cond;
			mControlsOnlyExit = controlsOnlyExit;
		}

		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mCond) / 8 + (mControlsOnlyExit ? 1 : 0);
		public static bool operator==(Self a, Self b) => a.mCond == b.mCond && a.mControlsOnlyExit == b.mControlsOnlyExit;
	}

	/// The limits of the parts of one condition, to avoid exponential time.
	typealias ExitLimitCache = Dictionary<CondAndUse, ExitLimit>;

	struct PhiAndLoop : IHashable
	{
		SCEVUnknown mPhi;
		Loop mLoop;

		public this(SCEVUnknown phi, Loop loop)
		{
			mPhi = phi;
			mLoop = loop;
		}

		public SCEVUnknown Phi => mPhi;
		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mPhi) / 16 ^ (int)Internal.UnsafeCastToPtr(mLoop) / 8;
		public static bool operator==(Self a, Self b) => a.mPhi == b.mPhi && a.mLoop == b.mLoop;
	}

	public IRFunction mFunc;
	public DataLayout mLayout;
	/// Whether the module calls llvm.experimental.guard at all.
	bool mHasGuards;
	public TargetLibraryInfo mLibrary;
	public AssumptionCache mAssumptions;
	public DominatorTree mTree;
	public LoopInfo mLI;

	BumpAllocator mAlloc = new .() ~ delete _;
	SCEVCouldNotCompute mCouldNotCompute = new .() ~ delete _;
	Dictionary<SCEVKey, SCEV> mUniqueSCEVs = new .() ~ delete _;
	Dictionary<SCEVKey, SCEVPredicate> mUniquePreds = new .() ~ delete _;
	int32 mCount;

	/// The values an expression was made for.
	Dictionary<SCEV, SetVector<Value>> mExprValueMap = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<Value, SCEV> mValueExprMap = new .() ~ delete _;
	Dictionary<Value, SCEVUnknown> mUnknowns = new .() ~ delete _;
	/// Values that report changes to this object.
	HashSet<Value> mWatched = new .() ~ delete _;

	/// Expressions that were folded to a different one.
	Dictionary<FoldID, SCEV> mFoldCache = new .() ~ delete _;
	Dictionary<SCEV, List<FoldID>> mFoldCacheUser = new .() ~ DeleteDictionaryAndValues!(_);
	/// Conditions being processed by IsImpliedCond.
	HashSet<Value> mPendingLoopPredicates = new .() ~ delete _;
	/// Phis being processed by GetRangeRef, GetRangeRefIter and IsImpliedViaMerge.
	HashSet<PHINode> mPendingPhiRanges = new .() ~ delete _;
	HashSet<PHINode> mPendingPhiRangesIter = new .() ~ delete _;
	HashSet<PHINode> mPendingMerges = new .() ~ delete _;
	/// Set while IsLoopBackedgeGuardedByCond walks the conditions that dominate the back edge.
	bool mWalkingBEDominatingConds;
	/// Set while IsKnownPredicateViaSplitting splits a predicate.
	bool mProvingSplitPredicate;

	Dictionary<SCEV, APInt> mConstantMultipleCache = new .() ~ delete _;
	Dictionary<Loop, BackedgeTakenInfo> mBackedgeTakenCounts = new .() ~ delete _;
	Dictionary<Loop, BackedgeTakenInfo> mPredicatedBackedgeTakenCounts = new .() ~ delete _;
	/// Loops whose counts directly use an expression.
	Dictionary<SCEV, List<(Loop loop, bool predicated)>> mBECountUsers = new .() ~ DeleteDictionaryAndValues!(_);
	/// Null for phis whose value at the exit is unknown.
	Dictionary<PHINode, Constant> mConstantEvolutionLoopExitValue = new .() ~ delete _;
	Dictionary<SCEV, List<(Loop loop, SCEV value)>> mValuesAtScopes = new .() ~ DeleteDictionaryAndValues!(_);
	/// The expressions and loops of which an expression is the value at the scope.
	Dictionary<SCEV, List<(Loop loop, SCEV value)>> mValuesAtScopesUsers = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<SCEV, List<(Loop loop, LoopDisposition disposition)>> mLoopDispositions = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<SCEV, List<(BasicBlock block, BlockDisposition disposition)>> mBlockDispositions = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<Loop, LoopProperties> mLoopPropertiesCache = new .() ~ delete _;
	Dictionary<SCEV, ConstantRange> mUnsignedRanges = new .() ~ delete _;
	Dictionary<SCEV, ConstantRange> mSignedRanges = new .() ~ delete _;
	/// The recurrences that directly use a loop.
	Dictionary<Loop, List<SCEVAddRecExpr>> mLoopUsers = new .() ~ DeleteDictionaryAndValues!(_);
	/// Recurrences that phis with casts can be rewritten to under predicates.
	Dictionary<PhiAndLoop, (SCEV value, Span<SCEVPredicate> predicates)> mPredicatedSCEVRewrites = new .() ~ delete _;
	/// Recurrences for which a proof by induction has been tried.
	HashSet<SCEVAddRecExpr> mUnsignedWrapViaInductionTried = new .() ~ delete _;
	HashSet<SCEVAddRecExpr> mSignedWrapViaInductionTried = new .() ~ delete _;

	public this(IRFunction func, TargetLibraryInfo library, AssumptionCache assumptions, DominatorTree tree, LoopInfo loops)
	{
		mFunc = func;
		mLayout = func.DataLayout;
		mLibrary = library;
		mAssumptions = assumptions;
		mTree = tree;
		mLI = loops;
		mAlloc.DestructorHandling = .Ignore;
		// Checking the module once saves work at every condition when there are no guards. Passes that create guards run later.
		let guardDecl = func.mModule.GetNamed("llvm.experimental.guard");
		mHasGuards = guardDecl != null && guardDecl.HasUses;
	}

	public ~this()
	{
		let context = mFunc.Context;
		for (let value in mWatched)
			context.RemoveHandle(value, this);
	}

	public static ScalarEvolution Run(IRFunction func, AnalysisManager analyses)
	{
		let result = new ScalarEvolution(func, analyses.Get<TargetLibraryInfo>(func), analyses.Get<AssumptionCache>(func),
			analyses.Get<DominatorTree>(func), analyses.Get<LoopInfo>(func));
		result.SetOptions(analyses);
		return result;
	}

	public static bool DependsOnlyOnCFG => false;
	public static bool IsStateless => false;

	public Context Context => mFunc.Context;
	public DataLayout DataLayout => mLayout;
	public SCEV CouldNotCompute => mCouldNotCompute;

	public static SCEVFlags MaskFlags(SCEVFlags flags, SCEVFlags mask) => flags & mask;
	public static SCEVFlags SetFlags(SCEVFlags flags, SCEVFlags onFlags) => flags | onFlags;
	public static SCEVFlags ClearFlags(SCEVFlags flags, SCEVFlags offFlags) => flags & ~offFlags;
	public static bool HasFlags(SCEVFlags flags, SCEVFlags testFlags) => (flags & testFlags) == testFlags;

	// Uniquing

	Span<SCEV> CopyOperands(Span<SCEV> operands)
	{
		let copy = new:mAlloc SCEV[operands.Length]*;
		for (int i < operands.Length)
			copy[i] = operands[i];
		return .(copy, operands.Length);
	}

	SCEV FindSCEV(SCEVKey key)
	{
		if (mUniqueSCEVs.TryGetValue(key, let found))
			return found;
		return null;
	}

	/// Makes a new expression known.
	T Intern<T>(T s) where T : SCEV
	{
		s.mId = mCount++;
		s.mHasAddRec = s.mKind == .AddRec;
		for (let operand in s.mOperands)
		{
			s.mHasAddRec |= operand.mHasAddRec;
			// Constants never change, so nobody has to know their users.
			if (operand.mKind == .Constant)
				continue;
			let entry = new:mAlloc SCEVUse();
			entry.mUser = s;
			entry.mNext = operand.mFirstUse;
			operand.mFirstUse = entry;
		}
		mUniqueSCEVs[.(s.mKind, s.mOperands, s.KeyExtra)] = s;
		return s;
	}

	Span<SCEVPredicate> CopyPredicates(List<SCEVPredicate> predicates)
	{
		if (predicates.IsEmpty)
			return default;
		let copy = new:mAlloc SCEVPredicate[predicates.Count]*;
		for (int i < predicates.Count)
			copy[i] = predicates[i];
		return .(copy, predicates.Count);
	}

	ExitLimit MakeExitLimit(SCEV exact, SCEV constantMax, SCEV symbolicMax, bool maxOrZero, params Span<Span<SCEVPredicate>> lists)
	{
		var exact, symbolicMax;
		// If the maximum is zero, so are the others. This happens in practice due to differences in how context sensitive the
		// ways to compute them are.
		if (constantMax.IsZero)
		{
			exact = constantMax;
			symbolicMax = constantMax;
		}
		let predicates = scope List<SCEVPredicate>();
		for (let list in lists)
		{
			for (let predicate in list)
			{
				if (!predicates.Contains(predicate))
					predicates.Add(predicate);
			}
		}
		return .(exact, constantMax, symbolicMax, maxOrZero, CopyPredicates(predicates));
	}

	BackedgeTakenInfo MakeBackedgeTakenInfo(List<ExitNotTakenInfo> exits, bool isComplete, SCEV constantMax, bool maxOrZero)
	{
		let info = new:mAlloc BackedgeTakenInfo();
		let copy = new:mAlloc ExitNotTakenInfo[exits.Count]*;
		for (int i < exits.Count)
			copy[i] = exits[i];
		info.mExitNotTaken = .(copy, exits.Count);
		info.mIsComplete = isComplete;
		info.mConstantMax = constantMax;
		info.mMaxOrZero = maxOrZero;
		return info;
	}

	// Values

	void Watch(Value value)
	{
		// Other constants are never replaced or erased while the function exists.
		if (value is Constant && !(value is GlobalValue))
			return;
		if (mWatched.Add(value))
			Context.AddHandle(value, this);
	}

	public SCEV GetUnknown(Value value)
	{
		let key = SCEVKey(.Unknown, default, value);
		if (let known = FindSCEV(key))
		{
			Runtime.Assert(((SCEVUnknown)known).mValue == value, "Stale SCEVUnknown in uniquing map!");
			return known;
		}
		let s = Intern(new:mAlloc SCEVUnknown(value));
		AddUnknown(s);
		return s;
	}

	void AddUnknown(SCEVUnknown s)
	{
		Watch(s.mValue);
		if (mUnknowns.TryGetValue(s.mValue, let next))
			s.mNextSame = next;
		else
			s.mNextSame = null;
		mUnknowns[s.mValue] = s;
	}

	public void OnValueChange(Value value, Value replacement)
	{
		if (replacement == null)
		{
			if (let phi = value as PHINode)
				mConstantEvolutionLoopExitValue.Remove(phi);
			EraseValueFromMap(value);
		}
		// Without an expression for the value, those of its users stay as upstream, although they may be less exact than new ones.
		else if (mValueExprMap.ContainsKey(value))
			ForgetValue(value);

		if (mUnknowns.GetAndRemove(value) case .Ok(let pair))
		{
			SCEVUnknown next;
			for (var s = pair.value; s != null; s = next)
			{
				next = s.mNextSame;
				ForgetMemoizedResults(scope SCEV[](s));
				// It may no longer be the one that is found by its value.
				let key = SCEVKey(.Unknown, default, value);
				if (FindSCEV(key) == s)
					mUniqueSCEVs.Remove(key);
				s.mValue = replacement;
				s.mNextSame = null;
				if (replacement != null)
					AddUnknown(s);
			}
		}

		if (replacement == null && mWatched.Remove(value))
			Context.RemoveHandle(value, this);
	}

	/// The values an expression is known for.
	public Span<Value> GetSCEVValues(SCEV s)
	{
		if (mExprValueMap.TryGetValue(s, let values))
			return values.mItems;
		return default;
	}

	/// Erase a value from both maps. Should be called when the expression no longer stands for it.
	void EraseValueFromMap(Value value)
	{
		if (mValueExprMap.GetAndRemove(value) case .Ok(let pair))
		{
			if (mExprValueMap.TryGetValue(pair.value, let values))
				values.Remove(value);
		}
	}

	void InsertValueToMap(Value value, SCEV s)
	{
		// A recursive query may already have computed the expression. It might differ in flags, but is equally good.
		if (!mValueExprMap.TryAdd(value, s))
			return;
		Watch(value);
		if (mExprValueMap.TryAdd(s, ?, let values))
			*values = new .();
		(*values).Add(value);
	}

	/// The expression for a value; analyzes it if it is new.
	public SCEV GetSCEV(Value value)
	{
		if (let s = GetExistingSCEV(value))
			return s;
		return CreateSCEVIter(value);
	}

	public SCEV GetExistingSCEV(Value value)
	{
		if (mValueExprMap.TryGetValue(value, let s))
			return s;
		return null;
	}

	/// Whether an expression is made for values of this type.
	public bool IsSCEVable(IRType type) => type.IsInteger || type.IsPointer;

	public bool ContainsAddRecurrence(SCEV s) => s.mHasAddRec;

	// Forgetting

	/// Forgets everything about loops, for changes too deep to name what they affect. Expressions stay valid as objects.
	public void ForgetAllLoops()
	{
		// This is stronger than ForgetLoop: all values but constants and unknowns may depend on loops.
		mBackedgeTakenCounts.Clear();
		mPredicatedBackedgeTakenCounts.Clear();
		ClearLists(mBECountUsers);
		mLoopPropertiesCache.Clear();
		mConstantEvolutionLoopExitValue.Clear();
		mValueExprMap.Clear();
		for (let values in mExprValueMap.Values)
			delete values;
		mExprValueMap.Clear();
		ClearLists(mValuesAtScopes);
		ClearLists(mValuesAtScopesUsers);
		ClearLists(mLoopDispositions);
		ClearLists(mBlockDispositions);
		mUnsignedRanges.Clear();
		mSignedRanges.Clear();
		mConstantMultipleCache.Clear();
		mPredicatedSCEVRewrites.Clear();
		mFoldCache.Clear();
		ClearLists(mFoldCacheUser);
	}

	static void ClearLists<K, T>(Dictionary<K, List<T>> lists) where K : IHashable
	{
		for (let list in lists.Values)
			delete list;
		lists.Clear();
	}

	static void RemoveList<K, T>(Dictionary<K, List<T>> lists, K key) where K : IHashable
	{
		if (lists.GetAndRemove(key) case .Ok(let pair))
			delete pair.value;
	}

	static List<T> GetList<K, T>(Dictionary<K, List<T>> lists, K key) where K : IHashable
	{
		if (lists.TryAdd(key, ?, let list))
			*list = new .();
		return *list;
	}

	/// Forgets the values of the instructions in the worklist and everything computed from them.
	void VisitAndClearUsers(List<Instruction> work, HashSet<Instruction> visited, List<SCEV> toForget)
	{
		while (!work.IsEmpty)
		{
			let inst = work.PopBack();
			if (!IsSCEVable(inst.mType) && !InstCast.IsWithOverflowInst(inst))
				continue;
			if (mValueExprMap.TryGetValue(inst, let s))
			{
				EraseValueFromMap(inst);
				toForget.Add(s);
				if (let phi = inst as PHINode)
					mConstantEvolutionLoopExitValue.Remove(phi);
			}
			PushDefUseChildren(inst, work, visited);
		}
	}

	/// Has to be called before the body of a loop changes in a way that may change its trip count or the values of its phis.
	public void ForgetLoop(Loop loop)
	{
		let loops = scope List<Loop>()..Add(loop);
		let work = scope List<Instruction>();
		let visited = scope HashSet<Instruction>();
		let toForget = scope List<SCEV>();

		// Inner loops may have counts that depend on the outer one.
		while (!loops.IsEmpty)
		{
			let current = loops.PopBack();
			ForgetBackedgeTakenCounts(current, false);
			ForgetBackedgeTakenCounts(current, true);

			// Drop information about predicated rewrites for this loop.
			for (let entry in mPredicatedSCEVRewrites.Keys)
			{
				if (entry.[Friend]mLoop == current)
					@entry.Remove();
			}

			if (mLoopUsers.TryGetValue(current, let users))
			{
				for (let user in users)
					toForget.Add(user);
			}

			// The values that depend on the loop are those reachable from its phis.
			PushLoopPHIs(current, work, visited);
			VisitAndClearUsers(work, visited, toForget);

			mLoopPropertiesCache.Remove(current);
			for (let inner in current.mSubLoops)
				loops.Add((Loop)inner);
		}
		ForgetMemoizedResults(toForget);
	}

	/// Forgets the outermost loop around this one.
	public void ForgetTopmostLoop(Loop loop) => ForgetLoop((Loop)loop.Outermost);

	/// Has to be called before a value changes in a way that may change its expression, or before it is disconnected from its users.
	public void ForgetValue(Value value)
	{
		let inst = value as Instruction;
		if (inst == null)
			return;
		let work = scope List<Instruction>()..Add(inst);
		let visited = scope HashSet<Instruction>()..Add(inst);
		let toForget = scope List<SCEV>();
		VisitAndClearUsers(work, visited, toForget);
		ForgetMemoizedResults(toForget);
	}

	/// Forgets a phi at the exit of a loop after it got a new predecessor. Its expression may be that of its value in the loop.
	public void ForgetLcssaPhiWithNewPredecessor(Loop loop, PHINode phi)
	{
		if (!IsSCEVable(phi.mType))
			return;

		// If the expression of the phi contains recurrences of the loop, the phis of the loop are in it as well.
		if (let s = GetExistingSCEV(phi))
		{
			let toForget = scope List<SCEV>();
			SCEVTraversal.VisitAll(s, scope [&] (expr) =>
				{
					if (expr is SCEVUnknown && ((SCEVUnknown)expr).mValue is Instruction)
					{
						if (loop.Contains(((Instruction)((SCEVUnknown)expr).mValue).mParent))
							toForget.Add(expr);
					}
					if (expr is SCEVAddRecExpr && loop.Contains(((SCEVAddRecExpr)expr).mLoop))
						toForget.Add(expr);
					return true;
				}, scope () => false);
			ForgetMemoizedResults(toForget);
		}
		ForgetValue(phi);
	}

	/// Has to be called when values move between loops.
	public void ForgetLoopDispositions() => ClearLists(mLoopDispositions);

	/// Has to be called when a value moves to a different block, or without one when many did.
	public void ForgetBlockAndLoopDispositions(Value value = null)
	{
		// Without a value everything is forgotten.
		if (value == null)
		{
			ClearLists(mBlockDispositions);
			ClearLists(mLoopDispositions);
			return;
		}
		if (!IsSCEVable(value.mType))
			return;
		let s = GetExistingSCEV(value);
		if (s == null)
			return;

		// Go on to the users only if there is something to forget, as they were computed from it.
		let work = scope List<SCEV>()..Add(s);
		let seen = scope HashSet<SCEV>()..Add(s);
		while (!work.IsEmpty)
		{
			let current = work.PopBack();
			bool hadLoop = mLoopDispositions.ContainsKey(current);
			bool hadBlock = mBlockDispositions.ContainsKey(current);
			RemoveList(mLoopDispositions, current);
			RemoveList(mBlockDispositions, current);
			if (!hadLoop && !hadBlock)
				continue;
			for (var entry = current.mFirstUse; entry != null; entry = entry.mNext)
			{
				if (seen.Add(entry.mUser))
					work.Add(entry.mUser);
			}
		}
	}

	void ForgetBackedgeTakenCounts(Loop loop, bool predicated)
	{
		let counts = predicated ? mPredicatedBackedgeTakenCounts : mBackedgeTakenCounts;
		if (!(counts.GetAndRemove(loop) case .Ok(let pair)))
			return;
		for (let exit in pair.value.mExitNotTaken)
		{
			for (let s in SCEV[?](exit.mLimit.mExactNotTaken, exit.mLimit.mSymbolicMaxNotTaken))
			{
				if (s is SCEVConstant)
					continue;
				if (mBECountUsers.TryGetValue(s, let users))
					users.Remove((loop, predicated));
			}
		}
	}

	/// Drops what is known about expressions and all that have them as operands.
	void ForgetMemoizedResults(Span<SCEV> list)
	{
		let toForget = scope HashSet<SCEV>();
		let work = scope List<SCEV>();
		for (let s in list)
		{
			if (toForget.Add(s))
				work.Add(s);
		}
		while (!work.IsEmpty)
		{
			for (var entry = work.PopBack().mFirstUse; entry != null; entry = entry.mNext)
			{
				if (toForget.Add(entry.mUser))
					work.Add(entry.mUser);
			}
		}
		for (let s in toForget)
			ForgetMemoizedResultsImpl(s);
		for (let entry in mPredicatedSCEVRewrites.Keys)
		{
			if (toForget.Contains(entry.Phi))
				@entry.Remove();
		}
	}

	void ForgetMemoizedResultsImpl(SCEV s)
	{
		RemoveList(mLoopDispositions, s);
		RemoveList(mBlockDispositions, s);
		mUnsignedRanges.Remove(s);
		mSignedRanges.Remove(s);
		mConstantMultipleCache.Remove(s);
		if (let recurrence = s as SCEVAddRecExpr)
		{
			mUnsignedWrapViaInductionTried.Remove(recurrence);
			mSignedWrapViaInductionTried.Remove(recurrence);
		}
		if (mExprValueMap.GetAndRemove(s) case .Ok(let values))
		{
			for (let value in values.value)
				mValueExprMap.Remove(value);
			delete values.value;
		}
		if (mValuesAtScopes.GetAndRemove(s) case .Ok(let scopes))
		{
			for (let pair in scopes.value)
			{
				if (pair.value != null && !(pair.value is SCEVConstant) && mValuesAtScopesUsers.TryGetValue(pair.value, let users))
					users.Remove((pair.loop, s));
			}
			delete scopes.value;
		}
		if (mValuesAtScopesUsers.GetAndRemove(s) case .Ok(let users))
		{
			for (let pair in users.value)
			{
				if (mValuesAtScopes.TryGetValue(pair.value, let scopes))
					scopes.Remove((pair.loop, s));
			}
			delete users.value;
		}
		if (mBECountUsers.TryGetValue(s, let users))
		{
			for (let pair in scope List<(Loop loop, bool predicated)>(users.GetEnumerator()))
				ForgetBackedgeTakenCounts(pair.loop, pair.predicated);
			RemoveList(mBECountUsers, s);
		}
		if (mFoldCacheUser.GetAndRemove(s) case .Ok(let folds))
		{
			for (let id in folds.value)
				mFoldCache.Remove(id);
			delete folds.value;
		}
	}

	// Dispositions

	public LoopDisposition GetLoopDisposition(SCEV s, Loop loop)
	{
		if (mLoopDispositions.TryGetValue(s, let known))
		{
			for (let entry in known)
			{
				if (entry.loop == loop)
					return entry.disposition;
			}
		}
		GetList(mLoopDispositions, s).Add((loop, .LoopVariant));
		let result = ComputeLoopDisposition(s, loop);
		// The list may have grown in the meantime.
		let entries = GetList(mLoopDispositions, s);
		for (int i = entries.Count - 1; i >= 0; i--)
		{
			if (entries[i].loop == loop)
			{
				entries[i] = (loop, result);
				break;
			}
		}
		return result;
	}

	LoopDisposition ComputeLoopDisposition(SCEV s, Loop loop)
	{
		switch (s.mKind)
		{
		case .Constant, .VScale:
			return .LoopInvariant;
		case .AddRec:
			let recurrence = (SCEVAddRecExpr)s;
			// If the loop is the recurrence's own, it is computable.
			if (recurrence.mLoop == loop)
				return .LoopComputable;
			// Recurrences are variant when queried in the function outside of any loop.
			if (loop == null)
				return .LoopVariant;
			// Everything that is not defined at loop entry is variant.
			if (mTree.Dominates(loop.Header, recurrence.mLoop.Header))
				return .LoopVariant;
			// This recurrence is invariant if its loop contains the other one.
			if (recurrence.mLoop.Contains(loop))
				return .LoopInvariant;
			// It is variant as well if any of its operands are.
			for (let operand in recurrence.mOperands)
			{
				if (!IsLoopInvariant(operand, loop))
					return .LoopVariant;
			}
			// Otherwise it is invariant.
			return .LoopInvariant;
		case .Truncate, .ZeroExtend, .SignExtend, .PtrToInt, .Add, .Mul, .UDiv, .UMax, .SMax, .UMin, .SMin, .SequentialUMin:
			bool hasVarying = false;
			for (let operand in s.mOperands)
			{
				let disposition = GetLoopDisposition(operand, loop);
				if (disposition == .LoopVariant)
					return .LoopVariant;
				hasVarying |= disposition == .LoopComputable;
			}
			return hasVarying ? .LoopComputable : .LoopInvariant;
		case .Unknown:
			// Instructions are never invariant in the function body (null loop), even though constants and arguments are.
			if (let inst = ((SCEVUnknown)s).mValue as Instruction)
				return (loop != null && !loop.Contains(inst.mParent)) ? .LoopInvariant : .LoopVariant;
			return .LoopInvariant;
		case .CouldNotCompute:
			Runtime.FatalError("Attempt to use a SCEVCouldNotCompute object!");
		}
	}

	public bool IsLoopInvariant(SCEV s, Loop loop) => GetLoopDisposition(s, loop) == .LoopInvariant;
	public bool HasComputableLoopEvolution(SCEV s, Loop loop) => GetLoopDisposition(s, loop) == .LoopComputable;

	public BlockDisposition GetBlockDisposition(SCEV s, BasicBlock block)
	{
		if (mBlockDispositions.TryGetValue(s, let known))
		{
			for (let entry in known)
			{
				if (entry.block == block)
					return entry.disposition;
			}
		}
		GetList(mBlockDispositions, s).Add((block, .DoesNotDominateBlock));
		let result = ComputeBlockDisposition(s, block);
		let entries = GetList(mBlockDispositions, s);
		for (int i = entries.Count - 1; i >= 0; i--)
		{
			if (entries[i].block == block)
			{
				entries[i] = (block, result);
				break;
			}
		}
		return result;
	}

	BlockDisposition ComputeBlockDisposition(SCEV s, BasicBlock block)
	{
		switch (s.mKind)
		{
		case .Constant, .VScale:
			return .ProperlyDominatesBlock;
		case .AddRec, .Truncate, .ZeroExtend, .SignExtend, .PtrToInt, .Add, .Mul, .UDiv, .UMax, .SMax, .UMin, .SMin, .SequentialUMin:
			// This uses a "dominates" query instead of "properly dominates" to test for proper dominance too, because the
			// instruction which produces the recurrence's value is a phi, which effectively properly dominates its entire
			// containing block.
			if (s.mKind == .AddRec && !mTree.Dominates(((SCEVAddRecExpr)s).mLoop.Header, block))
				return .DoesNotDominateBlock;
			bool proper = true;
			for (let operand in s.mOperands)
			{
				let disposition = GetBlockDisposition(operand, block);
				if (disposition == .DoesNotDominateBlock)
					return .DoesNotDominateBlock;
				proper &= disposition != .DominatesBlock;
			}
			return proper ? .ProperlyDominatesBlock : .DominatesBlock;
		case .Unknown:
			if (let inst = ((SCEVUnknown)s).mValue as Instruction)
			{
				if (inst.mParent == block)
					return .DominatesBlock;
				return mTree.ProperlyDominates(inst.mParent, block) ? .ProperlyDominatesBlock : .DoesNotDominateBlock;
			}
			return .ProperlyDominatesBlock;
		case .CouldNotCompute:
			Runtime.FatalError("Attempt to use a SCEVCouldNotCompute object!");
		}
	}

	/// Whether the elements that make up the expression dominate the block, or are in it.
	public bool Dominates(SCEV s, BasicBlock block) => GetBlockDisposition(s, block) >= .DominatesBlock;
	public bool ProperlyDominates(SCEV s, BasicBlock block) => GetBlockDisposition(s, block) == .ProperlyDominatesBlock;

	/// Whether op occurs in the tree of s.
	public bool HasOperand(SCEV s, SCEV op) => SCEVTraversal.Contains(s, scope (expr) => expr == op);
	public bool ContainsUndefs(SCEV s) => SCEVTraversal.Contains(s, scope (expr) => expr is SCEVUnknown && ((SCEVUnknown)expr).mValue is UndefValue);
	public bool ContainsErasedValue(SCEV s) => SCEVTraversal.Contains(s, scope (expr) => expr is SCEVUnknown && ((SCEVUnknown)expr).mValue == null);

	// Shorthands

	public SCEV GetAddExpr(SCEV lhs, SCEV rhs, SCEVFlags flags = .AnyWrap, int depth = 0) => GetAddExpr(scope List<SCEV>() { lhs, rhs }, flags, depth);
	public SCEV GetAddExpr(SCEV op0, SCEV op1, SCEV op2, SCEVFlags flags = .AnyWrap, int depth = 0) =>
		GetAddExpr(scope List<SCEV>() { op0, op1, op2 }, flags, depth);
	public SCEV GetMulExpr(SCEV lhs, SCEV rhs, SCEVFlags flags = .AnyWrap, int depth = 0) => GetMulExpr(scope List<SCEV>() { lhs, rhs }, flags, depth);
	public SCEV GetMulExpr(SCEV op0, SCEV op1, SCEV op2, SCEVFlags flags = .AnyWrap, int depth = 0) =>
		GetMulExpr(scope List<SCEV>() { op0, op1, op2 }, flags, depth);
	public SCEV GetZero(IRType type) => GetConstant(type, 0);
	public SCEV GetOne(IRType type) => GetConstant(type, 1);
	public SCEV GetPowerOfTwo(IRType type, int power) => GetConstant(APInt.OneBit((int)GetTypeSizeInBits(type), power));
	public SCEV GetMinusOne(IRType type) => GetConstant(type, (uint64)-1, true);

	public SCEV GetConstantMaxBackedgeTakenCount(Loop loop) => GetBackedgeTakenCount(loop, .ConstantMaximum);
	public SCEV GetSymbolicMaxBackedgeTakenCount(Loop loop) => GetBackedgeTakenCount(loop, .SymbolicMaximum);
	public bool HasLoopInvariantBackedgeTakenCount(Loop loop) => !(GetBackedgeTakenCount(loop) is SCEVCouldNotCompute);
	public bool LoopHasNoAbnormalExits(Loop loop) => GetLoopProperties(loop).mHasNoAbnormalExits;
	public bool LoopHasNoSideEffects(Loop loop) => GetLoopProperties(loop).mHasNoSideEffects;

	public ConstantRange GetUnsignedRange(SCEV s) => GetRangeRef(s, .Unsigned);
	public APInt GetUnsignedRangeMin(SCEV s) => GetRangeRef(s, .Unsigned).UnsignedMin;
	public APInt GetUnsignedRangeMax(SCEV s) => GetRangeRef(s, .Unsigned).UnsignedMax;
	public ConstantRange GetSignedRange(SCEV s) => GetRangeRef(s, .Signed);
	public APInt GetSignedRangeMin(SCEV s) => GetRangeRef(s, .Signed).SignedMin;
	public APInt GetSignedRangeMax(SCEV s) => GetRangeRef(s, .Signed).SignedMax;

	ConstantRange SetRange(SCEV s, RangeSignHint hint, ConstantRange range)
	{
		((hint == .Unsigned) ? mUnsignedRanges : mSignedRanges)[s] = range;
		return range;
	}
}
