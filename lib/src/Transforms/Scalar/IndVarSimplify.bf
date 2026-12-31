// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/IndVarSimplify.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Scalar;

/// indvars: simplifies induction variables and what is computed from them, inside the loop and behind it.
class IndVarSimplifyPass : LoopPass
{
	bool mWiden;

	Loop mLoop;
	LoopPassContext mContext;
	bool mMakesUnswitchable;
	LoopInfo mLoops;
	ScalarEvolution mSE;
	DominatorTree mTree;
	TargetLibraryInfo mLibrary;
	TargetTransformInfo mTarget;
	AnalysisManager mAnalyses;
	SCEVExpander mExpander;
	/// Instructions to delete at the end if nothing uses them.
	WeakValueList mDead;
	int mBudget;

	public this(bool widen = true)
	{
		mWiden = widen;
	}

	bool GetFlag(StringView name, bool defaultValue) => mAnalyses.GetOption(name, defaultValue ? 1 : 0) != 0;

	public override bool Run(Loop loop, LoopPassContext context)
	{
		if (!loop.IsSimplifyForm)
			return false;
		mLoop = loop;
		mContext = context;
		mLoops = context.mLoops;
		mSE = context.mEvolution;
		mTree = context.mTree;
		mAnalyses = context.mAnalyses;
		mLibrary = mSE.mLibrary;
		mTarget = mAnalyses.Get<TargetTransformInfo>(context.mFunc);
		mBudget = mAnalyses.GetOption("scev-cheap-expansion-budget", InductionUserSimplifier.cCheapExpansionBudget);
		mDead = scope WeakValueList();
		mMakesUnswitchable = false;

		bool changed = RewriteFloatInductions();
		{
			mExpander = scope SCEVExpander(mSE, "indvars");
			// Users go first, so that flags are known before expressions are extended.
			mExpander.DisableCanonicalMode();
			changed |= SimplifyAndWiden();
			if (LoopUtils.RewriteLoopExitValues(loop, mLoops, mLibrary, mSE, mTarget, mExpander, .OnlyCheap, mDead, mBudget) != 0)
				changed = true;
			// Counted, but upstream does not consider it a change.
			mExpander.ReplaceCongruentIVs(loop, mDead, mTarget);
			changed |= CanonicalizeExitConditions();
			if (OptimizeExits())
			{
				changed = true;
				// Loops around this one may leave through the same block.
				mSE.ForgetTopmostLoop(loop);
			}
			if (GetFlag("indvars-predicate-loops", true) && PredicateExits())
			{
				changed = true;
				mSE.ForgetLoop(loop);
			}
			if (!GetFlag("disable-lftr", false))
				changed |= ReplaceExitTests();
		}

		let updater = (context.mMemory != null) ? scope:: MemorySSAUpdater(context.mMemory) : null;
		delegate void(Instruction) aboutToDelete = (updater == null) ? null : scope:: (inst) =>
			{
				updater.Remove(inst);
			};
		while (!mDead.IsEmpty)
		{
			let value = mDead.PopBack();
			if (let phi = value as PHINode)
				changed |= Local.RecursivelyDeleteDeadPHINode(phi, mLibrary, aboutToDelete);
			else
				changed |= Local.RecursivelyDeleteTriviallyDeadInstructions(value, mLibrary, aboutToDelete);
		}
		changed |= SinkUnusedInvariants();
		changed |= RewriteFirstIterationExitValues();

		let header = scope List<PHINode>();
		for (let phi in loop.Header.Phis)
			header.Add(phi);
		// Some may disappear together with others. The first comes last here.
		let phis = scope WeakValueList();
		for (let phi in header.Reversed)
			phis.Add(phi);
		while (!phis.IsEmpty)
		{
			if (let phi = phis.PopBack() as PHINode)
				changed |= Local.RecursivelyDeleteDeadPHINode(phi, mLibrary, aboutToDelete);
		}
		if (changed && mMakesUnswitchable)
			context.MarkUnswitchable();
		return changed;
	}

	// Floating point

	/// The value if it is an integer that has neighbors of the same type.
	static bool ToExactInteger(APFloat value, out int64 result)
	{
		result = 0;
		if (!value.IsInteger)
			return false;
		if (value.ToInt(64, true) case .Ok(let integer))
		{
			result = integer.SExtValue;
			return true;
		}
		return false;
	}

	static bool IsRepresentable(APFloat value, int64 integer)
	{
		switch (value.mKind)
		{
		case .Half, .BFloat, .Single, .Double, .Quad:
			let precision = value.mKind.Precision;
			return (precision >= 64) || ((uint64)Math.Abs(integer) < (1uL << precision));
		default: return false;
		}
	}

	static CmpPredicate GetIntegerPredicate(CmpPredicate predicate)
	{
		switch (predicate)
		{
		case .OEQ, .UEQ: return .IEQ;
		case .ONE, .UNE: return .INE;
		case .OGT, .UGT: return .ISGT;
		case .OGE, .UGE: return .ISGE;
		case .OLT, .ULT: return .ISLT;
		case .OLE, .ULE: return .ISLE;
		default: return .FFalse;
		}
	}

	static bool FitsInt32(int64 value) => value == (int64)(int32)value;

	/// Counts with integers if start, step and end are integers.
	bool RewriteFloatInductions()
	{
		let phis = scope WeakValueList();
		for (let phi in mLoop.Header.Phis)
			phis.Add(phi);
		let order = scope List<PHINode>();
		for (let phi in mLoop.Header.Phis)
			order.Add(phi);
		bool changed = false;
		// Rewriting one deletes only that one.
		for (let phi in order)
			changed |= RewriteFloatInduction(phi);
		if (changed)
			mSE.ForgetLoop(mLoop);
		return changed;
	}

	bool RewriteFloatInduction(PHINode phi)
	{
		if (phi.NumIncoming != 2)
			return false;
		let entry = mLoop.Contains(phi.GetIncomingBlock(0)) ? 1 : 0;
		let start = phi.GetIncomingValue(entry) as ConstantFP;
		let add = phi.GetIncomingValue(entry ^ 1) as Instruction;
		if ((start == null) || (add == null) || (add.mOpcode != .FAdd) || (add.GetOperand(0) != phi) || !add.HasNUses(2))
			return false;
		let step = add.GetOperand(1) as ConstantFP;
		if (step == null)
			return false;
		CmpInst compare = null;
		for (let user in add.Users)
		{
			compare = AsFCmpInst(user);
			if (compare != null)
				break;
		}
		if ((compare == null) || !compare.HasOneUse)
			return false;
		// The new variable could wrap unnoticed if the comparison did not control the loop.
		let branch = AsBranchInst(compare.mUseList.mUser);
		if ((branch == null) || !mLoop.Contains(branch.mParent) || (mLoop.Contains(branch.GetSuccessor(0)) && mLoop.Contains(branch.GetSuccessor(1))))
			return false;
		let end = compare.GetOperand(1) as ConstantFP;
		if (end == null)
			return false;

		let predicate = GetIntegerPredicate(compare.mPredicate);
		let isExact = ToExactInteger(start.mValue, let first) & ToExactInteger(step.mValue, let stride) & ToExactInteger(end.mValue, let last);
		if ((predicate == .FFalse) || !isExact || !IsRepresentable(start.mValue, first) || !IsRepresentable(end.mValue, last))
			return false;
		if (!FitsInt32(first) || !FitsInt32(stride) || !FitsInt32(last) || !EndsBeforeWrap(first, stride, last, predicate))
			return false;

		let type = phi.Context.Int32Type;
		let newPhi = new PHINode(type);
		newPhi.InsertBefore(phi);
		newPhi.SetName(scope $"{phi.Name}.int");
		newPhi.AddIncoming(ConstantInt.Get(type, APInt(32, (uint64)first, true)), phi.GetIncomingBlock(entry));
		newPhi.DebugLoc = phi.DebugLoc;
		let newAdd = Instruction.CreateBinary(.Add, newPhi, ConstantInt.Get(type, APInt(32, (uint64)stride, true)));
		newAdd.InsertBefore(add);
		newAdd.SetName(scope $"{add.Name}.int");
		newAdd.DebugLoc = add.DebugLoc;
		newPhi.AddIncoming(newAdd, phi.GetIncomingBlock(entry ^ 1));
		let newCompare = new CmpInst(predicate, phi.Context.Int1Type, newAdd, ConstantInt.Get(type, APInt(32, (uint64)last, true)));
		newCompare.InsertBefore(branch);
		newCompare.DebugLoc = compare.DebugLoc;
		let name = scope String(compare.Name);
		// Upstream uses up a number for a second one of this name.
		newCompare.SetName(name);
		compare.SetName("");
		newCompare.SetName(name);

		let rest = scope WeakValueList();
		rest.Add(phi);
		compare.ReplaceAllUsesWith(newCompare);
		Local.RecursivelyDeleteTriviallyDeadInstructions(compare, mLibrary);
		add.ReplaceAllUsesWith(PoisonValue.Get(add.mType));
		Local.RecursivelyDeleteTriviallyDeadInstructions(add, mLibrary);
		if (rest.PopBack() != null)
		{
			let conversion = Instruction.CreateCast(.SIToFP, newPhi, phi.mType);
			phi.mParent.Insert(conversion, phi.mParent.FirstInsertionPoint, true);
			conversion.SetName("indvar.conv");
			conversion.DebugLoc = phi.DebugLoc;
			phi.ReplaceAllUsesWith(conversion);
			Local.RecursivelyDeleteTriviallyDeadInstructions(phi, mLibrary);
		}
		return true;
	}

	/// Whether counting in 32 bits leaves the loop in the same iteration as before.
	static bool EndsBeforeWrap(int64 first, int64 stride, int64 last, CmpPredicate predicate)
	{
		if (stride == 0)
			return false;
		let isUp = stride > 0;
		if (isUp ? (first >= last) : (first <= last))
			return false;
		var range = (uint32)(isUp ? last - first : first - last);
		if (isUp ? ((predicate == .ISLE) || (predicate == .ISGT)) : ((predicate == .ISGE) || (predicate == .ISLT)))
		{
			if (++range == 0)
				return false;
		}
		let leftover = range % (uint32)(isUp ? stride : -stride);
		if (leftover == 0)
			return true;
		// The end has to be hit exactly, or passed without a wrap.
		if (predicate.IsEquality)
			return false;
		let next = (int32)(last + stride);
		return isUp ? (next >= last) : (next <= last);
	}

	// Users and width

	/// Notes the type of a cast if it is as cheap to compute with.
	void VisitCast(Instruction cast, WideIVInfo info)
	{
		let isSigned = cast.mOpcode == .SExt;
		if (!isSigned && (cast.mOpcode != .ZExt))
			return;
		let type = cast.mType;
		let width = mSE.GetTypeSizeInBits(type);
		// The cast may extend a truncated value.
		if (!mSE.mLayout.IsLegalInteger((int)width) || (mSE.GetTypeSizeInBits(info.mNarrow.mType) >= width))
			return;
		if (mTarget.GetArithmeticInstrCost(.Add, type, .RecipThroughput) > mTarget.GetArithmeticInstrCost(.Add, cast.GetOperand(0).mType, .RecipThroughput))
			return;
		if ((info.mWideType == null) || (width > mSE.GetTypeSizeInBits(info.mWideType)))
		{
			info.mWideType = mSE.GetEffectiveSCEVType(type);
			info.mIsSigned = isSigned;
		}
		else
			info.mIsSigned |= isSigned;
	}

	bool SimplifyAndWiden()
	{
		let guards = mLoop.Header.mFunc.mModule.GetNamed("llvm.experimental.guard");
		let hasGuards = (guards != null) && guards.HasUses;
		let usePostIncrementRanges = GetFlag("indvars-post-increment-ranges", true);
		let widen = mWiden && GetFlag("indvars-widen-indvars", true);
		let phis = scope List<PHINode>();
		for (let phi in mLoop.Header.Phis)
			phis.Add(phi);
		let wide = scope List<WideIVInfo>();
		defer { ClearAndDeleteItems!(wide); }
		bool changed = false;
		while (!phis.IsEmpty)
		{
			while (!phis.IsEmpty)
			{
				let info = new WideIVInfo() { mNarrow = phis.PopBack() };
				let simplifier = scope InductionUserSimplifier(mLoop, mLoops, mSE, mTree, mTarget, mExpander, mDead) { mBudget = mBudget };
				simplifier.mVisitCast = scope (cast) => { VisitCast(cast, info); };
				simplifier.SimplifyUsers(info.mNarrow);
				changed |= simplifier.mChanged;
				mMakesUnswitchable |= simplifier.mMakesUnswitchable;
				if (info.mWideType != null)
					wide.Add(info);
				else
					delete info;
			}
			// Wide variables are simplified like the original ones.
			while (widen && !wide.IsEmpty)
			{
				let info = wide.PopBack();
				let phi = scope InductionWidener(info, mLoops, mSE, mTree, mDead, hasGuards, usePostIncrementRanges).Create(mExpander);
				delete info;
				if (phi != null)
				{
					changed = true;
					phis.Add(phi);
				}
			}
		}
		return changed;
	}

	// Exit conditions

	/// The comparison that alone decides whether to leave the loop from a block.
	static CmpInst GetExitCompare(BasicBlock exiting)
	{
		let branch = exiting.Terminator;
		let compare = branch.IsConditional ? AsICmpInst(branch.GetOperand(0)) : null;
		return ((compare != null) && compare.HasOneUse) ? compare : null;
	}

	/// Whether an invariant value fits into the type of a value that is extended without sign.
	bool FitsUnsigned(Value value, IRType narrow)
	{
		let range = ConstantRange.GetFull(narrow.BitWidth).ZeroExtend(value.mType.BitWidth);
		return range.Contains(mSE.GetUnsignedRange(mSE.ApplyLoopGuards(mSE.GetSCEV(value), mLoop)));
	}

	/// Compares without sign and without extension in the loop where possible.
	bool CanonicalizeExitConditions()
	{
		let exiting = mLoop.GetExitingBlocks(.. scope .());
		bool changed = false;
		for (let block in exiting)
		{
			let compare = GetExitCompare(block);
			if (compare == null)
				continue;
			var a = compare.GetOperand(0), b = compare.GetOperand(1);
			// Expressions in the loop should not be computed yet, they would be worse than later.
			if (!mLoop.IsInvariant(b))
			{
				if (!mLoop.IsInvariant(a))
					continue;
				Swap!(a, b);
			}
			let widened = AsZExtInst(a);
			if ((widened == null) || !compare.mPredicate.IsSigned || !widened.mType.IsInteger || !FitsUnsigned(b, widened.GetOperand(0).mType))
				continue;
			compare.mPredicate = compare.mPredicate.Unsigned;
			changed = true;
		}
		for (let block in exiting)
		{
			let compare = GetExitCompare(block);
			if ((compare == null) || !compare.mPredicate.IsUnsigned)
				continue;
			var a = compare.GetOperand(0), b = compare.GetOperand(1);
			let isSwapped = mLoop.IsInvariant(a);
			if (isSwapped == mLoop.IsInvariant(b))
				continue;
			if (isSwapped)
				Swap!(a, b);
			let widened = AsZExtInst(a);
			if ((widened == null) || !widened.mType.IsInteger)
				continue;
			let narrow = widened.GetOperand(0);
			// One more instruction is fine if the number of iterations becomes known by that.
			if ((!widened.HasOneUse && !(mSE.GetSCEV(narrow) is SCEVAddRecExpr)) || !FitsUnsigned(b, narrow.mType))
				continue;
			let trunc = Instruction.CreateCast(.Trunc, b, narrow.mType);
			trunc.InsertBefore(mLoop.Preheader.Terminator);
			DebugInfo.DropLocation(trunc);
			compare.SetOperand(isSwapped ? 1 : 0, narrow);
			compare.SetOperand(isSwapped ? 0 : 1, trunc);
			compare.SetSameSign(false);
			if (!widened.HasUses)
				mDead.Add(widened);
			changed = true;
		}
		return changed;
	}

	void ReplaceCondition(Instruction branch, Value condition)
	{
		let old = branch.GetOperand(0);
		branch.SetOperand(0, condition);
		if (!old.HasUses)
			mDead.Add(old);
	}

	/// The condition with which the exit is always or never taken.
	Constant GetFoldedCondition(BasicBlock exiting, bool isTaken) =>
		exiting.Context.GetBool(isTaken != mLoop.Contains(exiting.Terminator.GetSuccessor(0)));

	/// The loop body runs at most once, so phi nodes in the header only have their first value.
	void ReplacePhisWithFirstValues()
	{
		let work = scope List<Instruction>();
		for (let phi in mLoop.Header.Phis)
		{
			let value = phi.GetValueFor(mLoop.Preheader);
			for (let user in phi.Users)
				work.Add((Instruction)user);
			mSE.ForgetValue(phi);
			phi.ReplaceAllUsesWith(value);
			mDead.Add(phi);
		}
		let visited = scope HashSet<Instruction>();
		while (!work.IsEmpty)
		{
			let inst = work.PopBack();
			if (!visited.Add(inst) || !mLoop.Contains(inst.mParent))
				continue;
			let simple = InstructionSimplify.Simplify(inst, .(mSE.mLayout));
			if ((simple == null) || !mLoops.ReplacementPreservesLCSSA(inst, simple))
				continue;
			for (let user in inst.Users)
				work.Add((Instruction)user);
			inst.ReplaceAllUsesWith(simple);
			mDead.Add(inst);
		}
	}

	/// A condition with the same result as the comparison in all iterations up to the last one, or null.
	Value CreateReplacement(CmpInst compare, BasicBlock exiting, SCEV lastIteration, bool isInverted, bool skipLast)
	{
		let branch = exiting.Terminator;
		var predicate = SameSignPredicate(compare.mPredicate, compare.HasSameSign);
		if (isInverted)
			predicate = predicate.Inverse;
		let a = mSE.GetSCEVAtScope(compare.GetOperand(0), mLoop), b = mSE.GetSCEVAtScope(compare.GetOperand(1), mLoop);
		if (let known = mSE.EvaluatePredicateAt(predicate, a, b, branch))
			return GetFoldedCondition(exiting, !known);

		var last = lastIteration;
		let width = mSE.GetTypeSizeInBits(a.mType), lastWidth = mSE.GetTypeSizeInBits(last.mType);
		if (width > lastWidth)
			last = mSE.GetZeroExtendExpr(last, a.mType);
		else if (width < lastWidth)
		{
			if (mSE.IsKnownPredicateAt(.IULE, last, mSE.GetZeroExtendExpr(mSE.GetMinusOne(a.mType), last.mType), branch))
				last = mSE.GetTruncateExpr(last, a.mType);
		}
		if (skipLast)
		{
			// umin(a, b) - 1 would not become umin(a - 1, b - 1).
			if (last is SCEVUMinExpr)
			{
				let operands = scope List<SCEV>();
				for (let operand in last.mOperands)
					operands.Add(mSE.GetMinusSCEV(operand, mSE.GetOne(operand.mType)));
				last = mSE.GetUMinFromMismatchedTypes(operands);
			}
			else
				last = mSE.GetMinusSCEV(last, mSE.GetOne(last.mType));
		}
		let found = mSE.GetLoopInvariantExitCondDuringFirstIterations(predicate, a, b, mLoop, branch, last);
		if (!found.HasValue)
			return null;
		let invariant = found.Value;
		if (mSE.IsKnownPredicateAt(invariant.mPred, invariant.mLHS, invariant.mRHS, branch))
			return GetFoldedCondition(exiting, false);

		let before = mLoop.Preheader.Terminator;
		let left = mExpander.ExpandCodeFor(invariant.mLHS, null, before);
		let right = mExpander.ExpandCodeFor(invariant.mRHS, null, before);
		var result = invariant.mPred;
		if (!mLoop.Contains(branch.GetSuccessor(0)))
			result = result.Inverse;
		return scope FoldingBuilder(before).CreateICmp(result, left, right, branch.GetOperand(0).Name);
	}

	/// Makes parts of an exit condition invariant that do not change up to the last iteration.
	bool OptimizeUnknownExit(BasicBlock exiting, SCEV lastIteration, bool skipLast)
	{
		let branch = exiting.Terminator;
		// The loop goes on if all parts are true, or if all are false.
		let isInverted = mLoop.Contains(branch.GetSuccessor(1));
		let parts = scope List<CmpInst>();
		let work = scope List<Value>();
		let visited = scope HashSet<Value>();
		visited.Add(branch.GetOperand(0));
		work.Add(branch.GetOperand(0));
		while (!work.IsEmpty)
		{
			let current = work.PopBack();
			// Others would have to be duplicated.
			if (!current.HasOneUse)
				continue;
			Value a = null, b = null;
			if (isInverted ? Match(current, m_LogicalOr(m_Value(ref a), m_Value(ref b))) : Match(current, m_LogicalAnd(m_Value(ref a), m_Value(ref b))))
			{
				if (visited.Add(a))
					work.Add(a);
				if (visited.Add(b))
					work.Add(b);
			}
			else if (let compare = AsICmpInst(current))
				parts.Add(compare);
		}

		// If another part ends the loop in the last iteration, the result does not matter there.
		let failingLast = scope HashSet<CmpInst>();
		if (!skipLast && (parts.Count > 1) && (mSE.GetExitCount(mLoop, exiting, .SymbolicMaximum) == lastIteration))
		{
			for (let compare in parts)
			{
				let count = mSE.ComputeExitLimitFromCond(mLoop, compare, isInverted, false).mSymbolicMaxNotTaken;
				if (count is SCEVCouldNotCompute)
					continue;
				let type = mSE.GetWiderType(count.mType, lastIteration.mType);
				if (mSE.GetNoopOrZeroExtend(count, type) == mSE.GetNoopOrZeroExtend(lastIteration, type))
					failingLast.Add(compare);
			}
		}

		bool changed = false;
		for (let compare in parts)
		{
			let skip = skipLast || (failingLast.Count > 1) || ((failingLast.Count == 1) && !failingLast.Contains(compare));
			let replacement = CreateReplacement(compare, exiting, lastIteration, isInverted, skip);
			if (replacement == null)
				continue;
			changed = true;
			if (let inst = replacement as Instruction)
				inst.SetName(scope $"{compare.Name}.first_iter");
			compare.ReplaceAllUsesWith(replacement);
			mDead.Add(compare);
			failingLast.Remove(compare);
		}
		return changed;
	}

	/// Sorts blocks that all dominate the same one from first to last.
	void SortByDominance(List<BasicBlock> blocks)
	{
		blocks.Sort(scope (a, b) => (a == b) ? 0 : (mTree.Dominates(a, b) ? -1 : 1));
	}

	/// Removes exits that are never taken, or always, according to the number of iterations.
	bool OptimizeExits()
	{
		let exiting = scope List<BasicBlock>();
		for (let block in mLoop.GetExitingBlocks(.. scope .()))
		{
			let branch = block.Terminator;
			// With another loop in between, the number of its iterations would change.
			if ((mLoops.GetLoop(block) != mLoop) || (branch.mOpcode != .Br) || !mTree.Dominates(block, mLoop.Latch))
				continue;
			if (let condition = branch.GetOperand(0) as ConstantInt)
			{
				if (!mLoop.Contains(branch.GetSuccessor(condition.IsNullValue ? 1 : 0)))
					ReplacePhisWithFirstValues();
				continue;
			}
			exiting.Add(block);
		}
		if (exiting.IsEmpty)
			return false;
		var lastIteration = mSE.GetSymbolicMaxBackedgeTakenCount(mLoop);
		if (lastIteration is SCEVCouldNotCompute)
			return false;
		SortByDominance(exiting);

		bool changed = false, skipLast = false;
		SCEV least = null;
		let known = scope HashSet<SCEV>();
		for (let block in exiting)
		{
			var count = mSE.GetExitCount(mLoop, block);
			let isExact = !(count is SCEVCouldNotCompute);
			let maximum = isExact ? count : mSE.GetExitCount(mLoop, block, .SymbolicMaximum);
			if (!isExact)
			{
				// Without the last iteration one can prove more, unless the number of iterations might be zero.
				if (OptimizeUnknownExit(block, lastIteration, false) || (skipLast && OptimizeUnknownExit(block, lastIteration, true)))
					changed = true;
			}
			if (!skipLast && !(maximum is SCEVCouldNotCompute))
			{
				least = (least == null) ? maximum : mSE.GetUMinFromMismatchedTypes(least, maximum);
				// Exits further down are reached once less.
				skipLast = least == lastIteration;
			}
			if (!isExact)
				continue;
			if (count.IsZero)
			{
				ReplaceCondition(block.Terminator, GetFoldedCondition(block, true));
				ReplacePhisWithFirstValues();
				changed = true;
				continue;
			}
			let type = mSE.GetWiderType(lastIteration.mType, count.mType);
			count = mSE.GetNoopOrZeroExtend(count, type);
			lastIteration = mSE.GetNoopOrZeroExtend(lastIteration, type);
			// Another exit is taken before this one or, if the count is the same, in the same iteration but further up.
			if (mSE.IsLoopEntryGuardedByCond(mLoop, .IULT, lastIteration, count) || !known.Add(count))
			{
				ReplaceCondition(block.Terminator, GetFoldedCondition(block, false));
				changed = true;
			}
		}
		return changed;
	}

	/// Whether the block does nothing that depends on the loop before it ends the program.
	static bool IsCrashWithoutEffect(BasicBlock block)
	{
		for (let inst in block.Instructions)
		{
			let call = inst as CallBase;
			if ((inst.mOpcode != .Unreachable) && ((call == null) || !ModRefEffects(call.MemoryEffects).OnlyAccessesInaccessibleMem))
				return false;
		}
		return true;
	}

	bool CanPredicate(BasicBlock exiting)
	{
		let branch = exiting.Terminator;
		if ((mLoops.GetLoop(exiting) != mLoop) || (branch.mOpcode != .Br) || (branch.GetOperand(0) is Constant))
			return false;
		// Values from the loop would be missing.
		let exit = branch.GetSuccessor(mLoop.Contains(branch.GetSuccessor(0)) ? 1 : 0);
		if (exit.mFirst is PHINode)
			return false;
		let count = mSE.GetExitCount(mLoop, exiting);
		return !(count is SCEVCouldNotCompute) && mExpander.IsSafeToExpand(count);
	}

	/// Leaves the loop in the first iteration already if nobody notices.
	bool PredicateExits()
	{
		let total = mSE.GetBackedgeTakenCount(mLoop);
		if ((total is SCEVCouldNotCompute) || !mExpander.IsSafeToExpand(total))
			return false;
		let exiting = mLoop.GetExitingBlocks(.. scope .());
		for (let block in exiting)
		{
			if (!mTree.Dominates(block, mLoop.Latch))
				return false;
		}
		SortByDominance(exiting);
		// An exit that comes first in the same iteration has to be handled as well.
		for (int i < exiting.Count)
		{
			if (!CanPredicate(exiting[i]))
			{
				exiting.RemoveRange(i, exiting.Count - i);
				break;
			}
		}
		if (exiting.IsEmpty)
			return false;

		bool hasStores = false;
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.MayHaveSideEffects)
				{
					// Nobody sees simple stores if the program ends behind the loop.
					if ((inst.mOpcode != .Store) || !inst.IsSimpleAccess || !GetFlag("indvars-predicate-loop-traps", true))
						return false;
					hasStores = true;
				}
				if (inst.mType.IsToken)
				{
					for (let user in inst.Users)
					{
						if (!mLoop.Contains(((Instruction)user).mParent))
							return false;
					}
				}
			}
		}

		bool changed = false;
		let before = mLoop.Preheader.Terminator;
		let builder = scope FoldingBuilder(before);
		Value totalValue = null;
		for (let block in exiting)
		{
			let branch = block.Terminator;
			if (hasStores)
			{
				BasicBlock crash = null;
				for (int i < branch.NumSuccessors)
				{
					if (branch.GetSuccessor(i).Terminator.mOpcode == .Unreachable)
						crash = branch.GetSuccessor(i);
				}
				if ((crash == null) || !IsCrashWithoutEffect(crash))
					return changed;
			}
			let count = mSE.GetExitCount(mLoop, block);
			let goesOnIfTrue = mLoop.Contains(branch.GetSuccessor(0));
			Value condition;
			if (count == total)
				condition = block.Context.GetBool(!goesOnIfTrue);
			else
			{
				var a = mExpander.ExpandCodeFor(count, null, before);
				if (totalValue == null)
					totalValue = mExpander.ExpandCodeFor(total, null, before);
				var b = totalValue;
				if (a.mType != b.mType)
				{
					let type = mSE.GetWiderType(a.mType, b.mType);
					a = builder.CreateZExt(a, type);
					b = builder.CreateZExt(b, type);
				}
				condition = builder.CreateICmp(goesOnIfTrue ? CmpPredicate.INE : CmpPredicate.IEQ, a, b);
			}
			ReplaceCondition(branch, condition);
			mMakesUnswitchable = true;
			changed = true;
		}
		return changed;
	}

	// Exit tests

	/// The phi node in the header that a value is the next one of.
	PHINode GetPhiForCounter(Value next)
	{
		let inst = next as Instruction;
		if (inst == null)
			return null;
		let isGEP = inst.mOpcode == .GetElementPtr;
		if ((inst.mOpcode != .Add) && (inst.mOpcode != .Sub) && !(isGEP && (inst.NumOperands == 2)))
			return null;
		var phi = inst.GetOperand(0) as PHINode;
		if ((phi != null) && (phi.mParent == mLoop.Header))
			return mLoop.IsInvariant(inst.GetOperand(1)) ? phi : null;
		if (isGEP)
			return null;
		phi = inst.GetOperand(1) as PHINode;
		return ((phi != null) && (phi.mParent == mLoop.Header) && mLoop.IsInvariant(inst.GetOperand(0))) ? phi : null;
	}

	static bool IsTestedBy(Value value, BasicBlock exiting)
	{
		let compare = AsICmpInst(exiting.Terminator.GetOperand(0));
		return (compare != null) && ((compare.GetOperand(0) == value) || (compare.GetOperand(1) == value));
	}

	/// Whether the exit test is something else than an equality with a counter.
	bool NeedsReplacement(BasicBlock exiting)
	{
		let condition = exiting.Terminator.GetOperand(0);
		// The number of iterations that is known may be less precise than such a test.
		if (mLoop.IsInvariant(condition))
			return false;
		let compare = AsICmpInst(condition);
		if ((compare == null) || !compare.mPredicate.IsEquality)
			return true;
		var a = compare.GetOperand(0), b = compare.GetOperand(1);
		if (!mLoop.IsInvariant(b))
		{
			if (!mLoop.IsInvariant(a))
				return true;
			Swap!(a, b);
		}
		let phi = (a as PHINode) ?? GetPhiForCounter(a);
		if (phi == null)
			return true;
		let index = phi.GetBlockIndex(mLoop.Latch);
		return (index < 0) || (phi != GetPhiForCounter(phi.GetIncomingValue(index)));
	}

	/// Whether the value cannot be undefined, as far as can be told from the instructions around it.
	static bool IsConcrete(Value value, HashSet<Value> visited, int depth = 0)
	{
		if (value is Constant)
			return !(value is UndefValue);
		let inst = value as Instruction;
		if ((depth >= 6) || (inst == null) || inst.MayReadMemory || (inst is CallBase))
			return false;
		for (let use in inst.OperandUses)
		{
			if (visited.Add(use.mValue) && !IsConcrete(use.mValue, visited, depth + 1))
				return false;
		}
		return true;
	}

	/// Whether the phi node counts up by one.
	bool IsCounter(PHINode phi)
	{
		if (!mSE.IsSCEVable(phi.mType))
			return false;
		let recurrence = mSE.GetSCEV(phi) as SCEVAddRecExpr;
		if ((recurrence == null) || (recurrence.mLoop != mLoop) || !recurrence.IsAffine || !recurrence.mOperands[1].IsOne)
			return false;
		let next = phi.GetValueFor(mLoop.Latch);
		return (GetPhiForCounter(next) == phi) && (mSE.GetSCEV(next) is SCEVAddRecExpr);
	}

	/// Whether the phi node is only used by its increment and the condition.
	public static bool IsAlmostDead(PHINode phi, BasicBlock latch, Value condition)
	{
		let next = phi.GetValueFor(latch);
		for (let user in phi.Users)
		{
			if ((user != condition) && (user != next))
				return false;
		}
		for (let user in next.Users)
		{
			if ((user != condition) && (user != phi))
				return false;
		}
		return true;
	}

	/// The best counter to compare with, or null.
	PHINode FindCounter(BasicBlock exiting, SCEV count)
	{
		let countWidth = mSE.GetTypeSizeInBits(count.mType);
		let condition = exiting.Terminator.GetOperand(0);
		PHINode best = null;
		SCEV bestStart = null;
		for (let phi in mLoop.Header.Phis)
		{
			if (!IsCounter(phi))
				continue;
			let width = mSE.GetTypeSizeInBits(phi.mType);
			if ((width < countWidth) || !mSE.mLayout.IsLegalInteger((int)width))
				continue;
			// A value that may be undefined can only be tested if it is already.
			let visited = scope HashSet<Value>();
			visited.Add(phi);
			if (!IsConcrete(phi, visited) && !IsTestedBy(phi, exiting) && !IsTestedBy(phi.GetValueFor(mLoop.Latch), exiting))
				continue;
			// Integers can lose flags that make them poison, but nothing would bring inbounds back.
			if (!phi.mType.IsInteger && !ValueTracking.MustExecuteUBIfPoisonOnPathTo(phi, exiting.Terminator, mTree))
				continue;
			let start = mSE.GetSCEV(phi).mOperands[0];
			if ((best != null) && !IsAlmostDead(best, mLoop.Latch, condition))
			{
				if (IsAlmostDead(phi, mLoop.Latch, condition))
					continue;
				if (bestStart.IsZero != start.IsZero)
				{
					if (bestStart.IsZero)
						continue;
				}
				// The narrower one was probably widened and will be deleted.
				else if (width <= mSE.GetTypeSizeInBits(best.mType))
					continue;
			}
			best = phi;
			bestStart = start;
		}
		return best;
	}

	/// Compares a counter with its value in the last iteration.
	void ReplaceExitTest(BasicBlock exiting, SCEV count, PHINode counter)
	{
		let next = (Instruction)counter.GetValueFor(mLoop.Latch);
		Value tested = counter;
		let usesNext = (exiting == mLoop.Latch) && (counter.mType.IsInteger || IsTestedBy(next, exiting) ||
			ValueTracking.MustExecuteUBIfPoisonOnPathTo(next, exiting.Terminator, mTree));
		if (usesNext)
			tested = next;

		// Poison in the last iteration may not have mattered so far.
		if (next.IsBinaryOp)
		{
			let recurrence = (SCEVAddRecExpr)mSE.GetSCEV(next);
			if (next.HasNoUnsignedWrap)
				next.SetHasNoUnsignedWrap(recurrence.mFlags.HasFlag(.NUW));
			if (next.HasNoSignedWrap)
				next.SetHasNoSignedWrap(recurrence.mFlags.HasFlag(.NSW));
		}

		let branch = exiting.Terminator;
		var recurrence = (SCEVAddRecExpr)mSE.GetSCEV(counter);
		// The limit is cheaper in the type of the count, unless it is a constant.
		if (counter.mType.IsInteger && (mSE.GetTypeSizeInBits(recurrence.mType) > mSE.GetTypeSizeInBits(count.mType)) &&
			(!(recurrence.mOperands[0] is SCEVConstant) || !(count is SCEVConstant)))
			recurrence = (SCEVAddRecExpr)mSE.GetTruncateExpr(recurrence, count.mType);
		if (usesNext)
			recurrence = recurrence.GetPostIncExpr(mSE);
		var limit = mExpander.ExpandCodeFor(recurrence.EvaluateAtIteration(count, mSE), recurrence.mType, branch);

		let builder = scope FoldingBuilder(branch);
		if (let condition = branch.GetOperand(0) as Instruction)
			builder.mLocation = condition.DebugLoc;
		if (mSE.GetTypeSizeInBits(tested.mType) > mSE.GetTypeSizeInBits(limit.mType))
		{
			// Better extend the limit in front of the loop than truncate in it.
			let expr = mSE.GetSCEV(tested);
			let narrow = mSE.GetTruncateExpr(expr, limit.mType);
			let isZExt = mSE.GetZeroExtendExpr(narrow, tested.mType) == expr;
			if (isZExt || (mSE.GetSignExtendExpr(narrow, tested.mType) == expr))
			{
				limit = isZExt ? builder.CreateZExt(limit, counter.mType, "wide.trip.count") : builder.CreateSExt(limit, counter.mType, "wide.trip.count");
				bool moved = false;
				mLoop.MakeInvariant(limit, ref moved);
			}
			else
				tested = builder.CreateTrunc(tested, limit.mType, "lftr.wideiv");
		}
		let condition = builder.CreateICmp(mLoop.Contains(branch.GetSuccessor(0)) ? CmpPredicate.INE : CmpPredicate.IEQ, tested, limit, "exitcond");
		// Other users of the old one may be in front of the new one.
		let old = branch.GetOperand(0);
		branch.SetOperand(0, condition);
		mDead.Add(old);
	}

	bool ReplaceExitTests()
	{
		bool changed = false;
		for (let exiting in mLoop.GetExitingBlocks(.. scope .()))
		{
			if ((exiting.Terminator.mOpcode != .Br) || (mLoops.GetLoop(exiting) != mLoop) || !NeedsReplacement(exiting))
				continue;
			let count = mSE.GetExitCount(mLoop, exiting);
			if ((count is SCEVCouldNotCompute) || count.IsZero)
				continue;
			let counter = FindCounter(exiting, count);
			if ((counter == null) || mExpander.IsHighCostExpansion(scope SCEV[](count), mLoop, mBudget, mTarget, mLoop.Preheader.Terminator) ||
				!mExpander.IsSafeToExpand(count))
				continue;
			ReplaceExitTest(exiting, count, counter);
			changed = true;
		}
		return changed;
	}

	// Behind the loop

	/// Moves what is computed in front of the loop but only used behind it.
	bool SinkUnusedInvariants()
	{
		let exit = mLoop.ExitBlock;
		if (exit == null)
			return false;
		let preheader = mLoop.Preheader;
		bool changed = false;
		for (var inst = preheader.Terminator.mPrev; (inst != null) && !(inst is PHINode);)
		{
			let current = inst;
			inst = inst.mPrev;
			if (current.MayHaveSideEffects || current.MayReadMemory || current.IsDebugOrPseudoInst || current.IsEHPad || (current is AllocaInst))
				continue;
			bool isNeeded = false;
			for (let use in current.Uses)
			{
				let user = (Instruction)use.mUser;
				let block = (user is PHINode) ? ((PHINode)user).GetIncomingBlock(use.OperandIndex / 2) : user.mParent;
				if ((block == preheader) || mLoop.Contains(block))
				{
					isNeeded = true;
					break;
				}
			}
			if (isNeeded)
				continue;
			current.MoveBefore(exit.FirstInsertionPoint, false, true);
			mSE.ForgetValue(current);
			changed = true;
		}
		return changed;
	}

	/// If an exit depends on an invariant condition only, it is taken in the first iteration or never.
	bool RewriteFirstIterationExitValues()
	{
		bool changed = false;
		for (let exit in mLoop.GetUniqueExitBlocks(.. scope .()))
		{
			for (let phi in exit.Phis)
			{
				for (int i < phi.NumIncoming)
				{
					let block = phi.GetIncomingBlock(i);
					if ((mLoop.Latch == null) || !mTree.Dominates(block, mLoop.Latch))
						continue;
					let terminator = block.Terminator;
					if (!terminator.IsConditional && (terminator.mOpcode != .Switch))
						continue;
					let value = phi.GetIncomingValue(i) as PHINode;
					if (!mLoop.IsInvariant(terminator.GetOperand(0)) || (value == null) || (value.mParent != mLoop.Header))
						continue;
					let index = value.GetBlockIndex(mLoop.Preheader);
					if (index < 0)
						continue;
					phi.SetIncomingValue(i, value.GetIncomingValue(index));
					mSE.ForgetValue(phi);
					changed = true;
				}
			}
		}
		return changed;
	}
}
