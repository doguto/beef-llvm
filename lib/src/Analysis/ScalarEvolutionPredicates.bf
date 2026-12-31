// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/ScalarEvolution.cpp (predicates)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// An assumption about expressions that can be addRecToCheck at run time. ScalarEvolution makes comparisons and wrap predicates
/// once, so they are compared by reference.
abstract class SCEVPredicate
{
	/// Roughly the number of run-time checks needed.
	public virtual int Complexity => 1;
	public abstract bool IsAlwaysTrue { get; }
	/// Whether this predicate implies the other one.
	public abstract bool Implies(SCEVPredicate other, ScalarEvolution se);
	public abstract void Print(String text, int depth = 0);
}

/// The assumption that a comparison holds.
class SCEVComparePredicate : SCEVPredicate
{
	public CmpPredicate mPredicate;
	public SCEV mLHS;
	public SCEV mRHS;

	public this(CmpPredicate predicate, SCEV lhs, SCEV rhs)
	{
		mPredicate = predicate;
		mLHS = lhs;
		mRHS = rhs;
	}

	public override bool IsAlwaysTrue => false;

	public override bool Implies(SCEVPredicate other, ScalarEvolution se)
	{
		let compare = other as SCEVComparePredicate;
		return compare != null && mPredicate == .IEQ && compare.mLHS == mLHS && compare.mRHS == mRHS;
	}

	public override void Print(String text, int depth = 0)
	{
		text.Append(' ', depth);
		if (mPredicate == .IEQ)
			text.AppendF($"Equal predicate: {mLHS} == {mRHS}\n");
		else
			text.AppendF($"Compare predicate: {mLHS} {mPredicate.Name}) {mRHS}\n");
	}
}

/// How the increment of a recurrence is assumed not to wrap.
///
/// The increment is considered to be signed, and a + b (where b is the increment) is considered to wrap unsigned if
/// zext(a + b) != zext(a) + sext(b). This is not commutative. NSSW has the same meaning as the NSW flag of expressions.
enum IncrementWrapFlags
{
	AnyWrap = 0,
	/// No unsigned with signed increment wrap.
	NUSW = 1,
	/// No signed with signed increment wrap.
	NSSW = 2,
	NoWrapMask = 3
}

/// The assumption that an affine recurrence {a,+,b} does not wrap in the first X iterations of its loop, where X is the
/// result of GetPredicatedBackedgeTakenCount. It may still wrap in the loop if there are more iterations.
class SCEVWrapPredicate : SCEVPredicate
{
	public SCEVAddRecExpr mAddRec;
	public IncrementWrapFlags mFlags;

	public this(SCEVAddRecExpr addRec, IncrementWrapFlags flags)
	{
		mAddRec = addRec;
		mFlags = flags;
	}

	public override bool Implies(SCEVPredicate other, ScalarEvolution se)
	{
		let wrap = other as SCEVWrapPredicate;
		if (wrap == null || (mFlags | wrap.mFlags) != mFlags)
			return false;
		if (wrap.mAddRec == mAddRec)
			return true;
		if (mFlags != .NSSW && mFlags != .NUSW)
			return false;

		var start = mAddRec.mOperands[0];
		var otherStart = wrap.mAddRec.mOperands[0];
		if (start.mType.IsPointer != otherStart.mType.IsPointer)
			return false;
		// Pointers can only be compared if they are the same.
		if (start.mType.IsPointer && start.mType != otherStart.mType)
			return false;

		var step = mAddRec.GetStepRecurrence(se);
		var otherStep = wrap.mAddRec.GetStepRecurrence(se);
		if (!se.IsKnownPositive(step) || !se.IsKnownPositive(otherStep))
			return false;

		// If both steps are positive, this implies the other one if its start and step are not greater, evaluated in the wider
		// of the types.
		let type = se.GetWiderType(step.mType, otherStep.mType);
		step = se.GetNoopOrZeroExtend(step, type);
		otherStep = se.GetNoopOrZeroExtend(otherStep, type);
		bool isUnsigned = mFlags == .NUSW;
		otherStart = isUnsigned ? se.GetNoopOrZeroExtend(otherStart, type) : se.GetNoopOrSignExtend(otherStart, type);
		start = isUnsigned ? se.GetNoopOrZeroExtend(start, type) : se.GetNoopOrSignExtend(start, type);
		SameSignPredicate predicate = .(isUnsigned ? .IULE : .ISLE);
		return se.IsKnownPredicate(predicate, otherStep, step) && se.IsKnownPredicate(predicate, otherStart, start);
	}

	public override bool IsAlwaysTrue
	{
		get
		{
			var flags = mFlags;
			if (mAddRec.HasFlag(.NSW))
				flags &= ~.NSSW;
			return flags == .AnyWrap;
		}
	}

	public override void Print(String text, int depth = 0)
	{
		text.Append(' ', depth);
		text.AppendF($"{mAddRec} Added Flags: ");
		if (mFlags.HasFlag(.NUSW))
			text.Append("<nusw>");
		if (mFlags.HasFlag(.NSSW))
			text.Append("<nssw>");
		text.Append("\n");
	}

	/// The flags that already follow from what is known about the recurrence.
	public static IncrementWrapFlags GetImpliedFlags(SCEVAddRecExpr addRec, ScalarEvolution se)
	{
		IncrementWrapFlags implied = .AnyWrap;
		if (addRec.HasFlag(.NSW))
			implied = .NSSW;
		if (addRec.HasFlag(.NUW))
		{
			// If the increment is positive, NUW implies NUSW.
			let step = addRec.GetStepRecurrence(se) as SCEVConstant;
			if (step != null && !step.mValue.mValue.IsNegative)
				implied |= .NUSW;
		}
		return implied;
	}
}

/// All of several predicates.
class SCEVUnionPredicate : SCEVPredicate
{
	public List<SCEVPredicate> mPredicates = new .() ~ delete _;

	public this(Span<SCEVPredicate> predicates, ScalarEvolution se)
	{
		for (let predicate in predicates)
			Add(predicate, se);
	}

	public override int Complexity => mPredicates.Count;

	public override bool IsAlwaysTrue
	{
		get
		{
			for (let predicate in mPredicates)
			{
				if (!predicate.IsAlwaysTrue)
					return false;
			}
			return true;
		}
	}

	public override bool Implies(SCEVPredicate other, ScalarEvolution se)
	{
		if (let union = other as SCEVUnionPredicate)
		{
			for (let predicate in union.mPredicates)
			{
				if (!Implies(predicate, se))
					return false;
			}
			return true;
		}
		for (let predicate in mPredicates)
		{
			if (predicate.Implies(other, se))
				return true;
		}
		return false;
	}

	public override void Print(String text, int depth = 0)
	{
		for (let predicate in mPredicates)
			predicate.Print(text, depth);
	}

	public void Add(SCEVPredicate added, ScalarEvolution se)
	{
		if (let union = added as SCEVUnionPredicate)
		{
			for (let predicate in union.mPredicates)
				Add(predicate, se);
			return;
		}
		// Implication checks may make the compile time quadratic.
		bool checkImplies = mPredicates.Count < 16;
		if (checkImplies)
		{
			if (Implies(added, se))
				return;
			for (let predicate in mPredicates)
			{
				if (added.Implies(predicate, se))
					@predicate.Remove();
			}
		}
		mPredicates.Add(added);
	}
}

/// Uses predicates to rewrite expressions, or collects those needed to turn an expression into a recurrence.
class SCEVPredicateRewriter : SCEVRewriteVisitor
{
	List<SCEVPredicate> mNewPreds;
	SCEVPredicate mPred;
	Loop mLoop;

	this(Loop loop, ScalarEvolution se, List<SCEVPredicate> newPreds, SCEVPredicate pred) : base(se)
	{
		mNewPreds = newPreds;
		mPred = pred;
		mLoop = loop;
	}

	/// Rewrites s in the context of a loop and an optional predicate. Without a list for new predicates only assumptions that
	/// follow from pred are used.
	public static SCEV Rewrite(SCEV s, Loop loop, ScalarEvolution se, List<SCEVPredicate> newPreds, SCEVPredicate pred) =>
		scope Self(loop, se, newPreds, pred).Visit(s);

	static SCEV FindReplacement(SCEVPredicate predicate, SCEV s)
	{
		let compare = predicate as SCEVComparePredicate;
		return (compare != null && compare.mLHS == s && compare.mPredicate == .IEQ) ? compare.mRHS : null;
	}

	protected override SCEV VisitUnknown(SCEVUnknown s)
	{
		if (let union = mPred as SCEVUnionPredicate)
		{
			for (let predicate in union.mPredicates)
			{
				if (let replacement = FindReplacement(predicate, s))
					return replacement;
			}
		}
		else if (let replacement = FindReplacement(mPred, s))
			return replacement;
		return ConvertToAddRecWithPreds(s);
	}

	protected override SCEV VisitZeroExtendExpr(SCEVZeroExtendExpr s)
	{
		let operand = Visit(s.mOperands[0]);
		let addRec = operand as SCEVAddRecExpr;
		if (addRec != null && addRec.mLoop == mLoop && addRec.IsAffine)
		{
			// This couldn't be folded because the operand didn't have the nuw flag. Add the nusw flag as an assumption that we could make.
			let step = addRec.GetStepRecurrence(mSE);
			if (AddOverflowAssumption(addRec, .NUSW))
				return mSE.GetAddRecExpr(mSE.GetZeroExtendExpr(addRec.mOperands[0], s.mType), mSE.GetSignExtendExpr(step, s.mType), mLoop, addRec.mFlags);
		}
		return mSE.GetZeroExtendExpr(operand, s.mType);
	}

	protected override SCEV VisitSignExtendExpr(SCEVSignExtendExpr s)
	{
		let operand = Visit(s.mOperands[0]);
		let addRec = operand as SCEVAddRecExpr;
		if (addRec != null && addRec.mLoop == mLoop && addRec.IsAffine)
		{
			let step = addRec.GetStepRecurrence(mSE);
			if (AddOverflowAssumption(addRec, .NSSW))
				return mSE.GetAddRecExpr(mSE.GetSignExtendExpr(addRec.mOperands[0], s.mType), mSE.GetSignExtendExpr(step, s.mType), mLoop, addRec.mFlags);
		}
		return mSE.GetSignExtendExpr(operand, s.mType);
	}

	bool AddOverflowAssumption(SCEVPredicate predicate)
	{
		if (mNewPreds == null)
			return mPred != null && mPred.Implies(predicate, mSE);
		mNewPreds.Add(predicate);
		return true;
	}

	bool AddOverflowAssumption(SCEVAddRecExpr addRec, IncrementWrapFlags flags) => AddOverflowAssumption(mSE.GetWrapPredicate(addRec, flags));

	/// If s is a phi, tries to turn it into a recurrence under predicates. If they are not already implied and there is no list
	/// to add them to, s stays as it is.
	SCEV ConvertToAddRecWithPreds(SCEVUnknown s)
	{
		if (!(s.mValue is PHINode))
			return s;
		let rewrite = mSE.CreateAddRecFromPHIWithCasts(s);
		if (!rewrite.HasValue)
			return s;
		for (let predicate in rewrite.Value.predicates)
		{
			// Wrap predicates from outer loops are not supported.
			let wrap = predicate as SCEVWrapPredicate;
			if (wrap != null && wrap.mAddRec.mLoop != mLoop)
				return s;
			if (!AddOverflowAssumption(predicate))
				return s;
		}
		return rewrite.Value.value;
	}
}

extension ScalarEvolution
{
	const int cCompareKey = 0x100;
	const int cWrapKey = 0x200;

	public SCEVPredicate GetEqualPredicate(SCEV lhs, SCEV rhs) => GetComparePredicate(.IEQ, lhs, rhs);

	public SCEVPredicate GetComparePredicate(CmpPredicate predicate, SCEV lhs, SCEV rhs)
	{
		if (mUniquePreds.TryGetValue(.(cCompareKey + (int)predicate, scope SCEV[](lhs, rhs)), let known))
			return known;
		let result = new:mAlloc SCEVComparePredicate(predicate, lhs, rhs);
		mUniquePreds[.(cCompareKey + (int)predicate, CopyOperands(scope SCEV[](lhs, rhs)))] = result;
		return result;
	}

	public SCEVPredicate GetWrapPredicate(SCEVAddRecExpr addRec, IncrementWrapFlags flags)
	{
		if (mUniquePreds.TryGetValue(.(cWrapKey + (int)flags, scope SCEV[](addRec)), let known))
			return known;
		let result = new:mAlloc SCEVWrapPredicate(addRec, flags);
		mUniquePreds[.(cWrapKey + (int)flags, CopyOperands(scope SCEV[](addRec)))] = result;
		return result;
	}

	/// Rewrites s in the context of a loop, assuming a predicate.
	public SCEV RewriteUsingPredicate(SCEV s, Loop loop, SCEVPredicate predicate) => SCEVPredicateRewriter.Rewrite(s, loop, this, null, predicate);

	/// Tries to convert s to a recurrence of the loop, adding the predicates needed. Null if it does not work.
	public SCEVAddRecExpr ConvertSCEVToAddRecWithPredicates(SCEV s, Loop loop, List<SCEVPredicate> predicates)
	{
		let newPreds = scope List<SCEVPredicate>();
		let addRec = SCEVPredicateRewriter.Rewrite(s, loop, this, newPreds, null) as SCEVAddRecExpr;
		if (addRec == null)
			return null;

		// Check if any of the predicates is known to be false. In that case, it doesn't make sense to convert to a predicated
		// recurrence, as the versioned loop will never execute.
		for (let predicate in newPreds)
		{
			let wrap = predicate as SCEVWrapPredicate;
			if (wrap == null || wrap.mFlags != .NSSW)
				continue;
			let addRecToCheck = wrap.mAddRec;
			let exitCount = GetBackedgeTakenCount(addRecToCheck.mLoop);
			if (exitCount is SCEVCouldNotCompute)
				continue;
			let step = addRecToCheck.GetStepRecurrence(this);
			if (!step.IsOne)
				continue;
			let add = GetAddExpr(addRecToCheck.mOperands[0], GetTruncateOrSignExtend(exitCount, step.mType));
			if (IsKnownPredicate(.(.ISLT), add, addRecToCheck.mOperands[0]))
				return null;
		}

		// Since the transformation was successful, we can now transfer the predicates.
		predicates.AddRange(newPreds);
		return addRec;
	}
}

/// Expressions for the values of a loop under predicates that grow over time. Once a value has become a recurrence by
/// assuming more, it stays one.
class PredicatedScalarEvolution
{
	public ScalarEvolution mSE;
	Loop mLoop;
	/// Expressions with the number of the generation they were rewritten in. Older ones are rewritten from the earlier result,
	/// which keeps the order of transformations.
	Dictionary<SCEV, (int generation, SCEV value)> mRewriteMap = new .() ~ delete _;
	Dictionary<Value, IncrementWrapFlags> mFlagsMap = new .() ~ delete _;
	SCEVUnionPredicate mPreds ~ delete _;
	int mGeneration;
	SCEV mBackedgeCount;
	SCEV mSymbolicMaxBackedgeCount;
	int? mSmallConstantMaxTripCount;

	public this(ScalarEvolution se, Loop loop)
	{
		mSE = se;
		mLoop = loop;
		mPreds = new .(default, se);
	}

	public SCEVUnionPredicate Predicate => mPreds;

	/// The expression for a value in the loop, assuming the predicates.
	public SCEV GetSCEV(Value value) => GetPredicatedSCEV(mSE.GetSCEV(value));

	public SCEV GetPredicatedSCEV(SCEV s)
	{
		var current = s;
		if (mRewriteMap.TryGetValue(s, let entry))
		{
			if (entry.generation == mGeneration)
				return entry.value;
			// We found an entry but it's stale. Rewrite the stale entry according to the current predicate.
			current = entry.value;
		}
		let result = mSE.RewriteUsingPredicate(current, mLoop, mPreds);
		mRewriteMap[s] = (mGeneration, result);
		return result;
	}

	public SCEV GetBackedgeTakenCount()
	{
		if (mBackedgeCount == null)
		{
			let predicates = scope List<SCEVPredicate>();
			mBackedgeCount = mSE.GetPredicatedBackedgeTakenCount(mLoop, predicates);
			for (let predicate in predicates)
				AddPredicate(predicate);
		}
		return mBackedgeCount;
	}

	public SCEV GetSymbolicMaxBackedgeTakenCount()
	{
		if (mSymbolicMaxBackedgeCount == null)
		{
			let predicates = scope List<SCEVPredicate>();
			mSymbolicMaxBackedgeCount = mSE.GetPredicatedSymbolicMaxBackedgeTakenCount(mLoop, predicates);
			for (let predicate in predicates)
				AddPredicate(predicate);
		}
		return mSymbolicMaxBackedgeCount;
	}

	public int GetSmallConstantMaxTripCount()
	{
		if (!mSmallConstantMaxTripCount.HasValue)
		{
			let predicates = scope List<SCEVPredicate>();
			mSmallConstantMaxTripCount = mSE.GetSmallConstantMaxTripCount(mLoop, predicates);
			for (let predicate in predicates)
				AddPredicate(predicate);
		}
		return mSmallConstantMaxTripCount.Value;
	}

	public void AddPredicate(SCEVPredicate predicate)
	{
		if (mPreds.Implies(predicate, mSE))
			return;
		mPreds.Add(predicate, mSE);
		mGeneration++;
	}

	/// Proves that the recurrence of a value has the flags by adding a predicate.
	public void SetNoOverflow(Value value, IncrementWrapFlags flags)
	{
		let addRec = (SCEVAddRecExpr)GetSCEV(value);
		// Clear the statically implied flags.
		let added = flags & ~SCEVWrapPredicate.GetImpliedFlags(addRec, mSE);
		AddPredicate(mSE.GetWrapPredicate(addRec, added));
		if (mFlagsMap.TryAdd(value, ?, let known))
			*known = added;
		else
			*known |= added;
	}

	public bool HasNoOverflow(Value value, IncrementWrapFlags flags)
	{
		let addRec = (SCEVAddRecExpr)GetSCEV(value);
		var missing = flags & ~SCEVWrapPredicate.GetImpliedFlags(addRec, mSE);
		if (mFlagsMap.TryGetValue(value, let known))
			missing &= ~known;
		return missing == .AnyWrap;
	}

	/// Tries to produce a recurrence for a value by adding predicates.
	public SCEVAddRecExpr GetAsAddRec(Value value)
	{
		let predicates = scope List<SCEVPredicate>();
		let result = mSE.ConvertSCEVToAddRecWithPredicates(GetSCEV(value), mLoop, predicates);
		if (result == null)
			return null;
		for (let predicate in predicates)
			AddPredicate(predicate);
		mRewriteMap[mSE.GetSCEV(value)] = (mGeneration, result);
		return result;
	}

	/// The instructions with an expression that differs under the predicates.
	public void Print(String text, int depth)
	{
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if (!mSE.IsSCEVable(inst.mType))
					continue;
				let expr = mSE.GetSCEV(inst);
				if (!mRewriteMap.TryGetValue(expr, let entry) || (entry.value == expr))
					continue;
				text.Append(' ', depth);
				text.Append("[PSE]");
				AsmWriter.PrintInstruction(inst, text);
				text.Append(":\n");
				text.Append(' ', depth + 2);
				text.AppendF($"{expr}\n");
				text.Append(' ', depth + 2);
				text.AppendF($"--> {entry.value}\n");
			}
		}
	}
}
