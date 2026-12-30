// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/SimplifyIndVar.cpp (SimplifyIndvar)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Utils;

/// Simplifies what uses induction variables of a loop, directly or through other instructions with a recurrence.
class InductionUserSimplifier
{
	/// How many simple instructions a computation may take that replaces others.
	public const int cCheapExpansionBudget = 4;

	struct UserAndOperand : this(Instruction user, Instruction operand);

	Loop mLoop;
	LoopInfo mLoops;
	ScalarEvolution mSE;
	DominatorTree mTree;
	TargetTransformInfo mTarget;
	SCEVExpander mExpander;
	/// Instructions that can be deleted if nothing uses them.
	WeakValueList mDead;
	/// How far SCEV expressions may be expanded.
	public int mBudget = cCheapExpansionBudget;
	/// Gets the casts of induction variables, if set.
	public delegate void(Instruction cast) mVisitCast;
	public bool mChanged;
	/// A condition became invariant.
	public bool mMakesUnswitchable;

	public this(Loop loop, LoopInfo loops, ScalarEvolution evolution, DominatorTree tree, TargetTransformInfo target, SCEVExpander expander, WeakValueList dead)
	{
		mLoop = loop;
		mLoops = loops;
		mSE = evolution;
		mTree = tree;
		mTarget = target;
		mExpander = expander;
		mDead = dead;
	}

	/// A place that dominates all the instructions.
	public static Instruction FindCommonDominator<T>(List<T> instructions, DominatorTree tree) where T : Instruction
	{
		Instruction result = null;
		for (let inst in instructions)
			result = (result != null) ? tree.FindNearestCommonDominator(result, inst) : inst;
		return result;
	}

	static Instruction InsertBinary(Opcode opcode, Value a, Value b, StringView name, Instruction before)
	{
		let result = Instruction.CreateBinary(opcode, a, b);
		result.InsertBefore(before);
		if (!name.IsEmpty)
			result.SetName(name);
		return result;
	}

	void Replace(Instruction inst, Value value)
	{
		inst.ReplaceAllUsesWith(value);
		mDead.Add(inst);
		mChanged = true;
	}

	/// Divides the induction variable itself rather than its increment if the difference is lost anyway. Returns the
	/// operand then.
	Value FoldUser(Instruction user, Instruction operand)
	{
		if (((user.mOpcode != .UDiv) && (user.mOpcode != .LShr)) || (user.GetOperand(0) != operand) || !IsBinaryOperator(operand) ||
			!(operand.GetOperand(1) is ConstantInt))
			return null;
		var divisor = user.GetOperand(1) as ConstantInt;
		if (divisor == null)
			return null;
		let source = operand.GetOperand(0);
		if (user.mOpcode == .LShr)
		{
			let bits = user.mType.BitWidth;
			if (divisor.mValue.UGe((uint64)bits))
				return null;
			divisor = (ConstantInt)ConstantInt.Get(user.mType, APInt.OneBit(bits, (int)divisor.mValue.ZExtValue));
		}
		let dividend = mSE.GetSCEV(source), divisorExpr = mSE.GetSCEV(divisor);
		let quotient = mSE.GetUDivExpr(dividend, divisorExpr);
		let dropExact = user.IsExact && (dividend != mSE.GetMulExpr(quotient, divisorExpr));
		if (!mSE.IsSCEVable(user.mType) || (mSE.GetSCEV(user) != quotient))
			return null;
		user.SetOperand(0, source);
		if (dropExact)
			user.DropPoisonGeneratingFlags();
		mChanged = true;
		if (!operand.HasUses)
			mDead.Add(operand);
		return source;
	}

	/// Computes the comparison in front of the loop if its result is the same in each iteration that gets to it.
	bool MakeComparisonInvariant(CmpInst compare, Instruction operand)
	{
		let preheader = mLoop.Preheader;
		if (preheader == null)
			return false;
		let index = (operand == compare.GetOperand(0)) ? 0 : 1;
		var predicate = SameSignPredicate(compare.mPredicate, compare.HasSameSign);
		if (index != 0)
			predicate = predicate.Swapped;
		let scope_ = mLoops.GetLoop(compare.mParent);
		let a = mSE.GetSCEVAtScope(compare.GetOperand(index), scope_), b = mSE.GetSCEVAtScope(compare.GetOperand(1 - index), scope_);
		let found = mSE.GetLoopInvariantPredicate(predicate, a, b, mLoop, compare);
		if (!found.HasValue)
			return false;
		let before = preheader.Terminator;
		let left = found.Value.mLHS, right = found.Value.mRHS;
		if (mExpander.IsHighCostExpansion(scope SCEV[](left, right), mLoop, 2 * mBudget, mTarget, before) ||
			!mExpander.IsSafeToExpandAt(left, before) || !mExpander.IsSafeToExpandAt(right, before))
			return false;
		let newLeft = mExpander.ExpandCodeFor(left, operand.mType, before);
		let newRight = mExpander.ExpandCodeFor(right, operand.mType, before);
		compare.mPredicate = found.Value.mPred.mPredicate;
		compare.SetOperand(0, newLeft);
		compare.SetOperand(1, newRight);
		mMakesUnswitchable = true;
		return true;
	}

	void EliminateComparison(CmpInst compare, Instruction operand)
	{
		let index = (operand == compare.GetOperand(0)) ? 0 : 1;
		let original = SameSignPredicate(compare.mPredicate, compare.HasSameSign);
		let predicate = (index == 0) ? original : original.Swapped;
		let scope_ = mLoops.GetLoop(compare.mParent);
		let a = mSE.GetSCEVAtScope(compare.GetOperand(index), scope_), b = mSE.GetSCEVAtScope(compare.GetOperand(1 - index), scope_);
		let users = scope List<Instruction>();
		for (let user in compare.Users)
			users.Add((Instruction)user);
		if (let known = mSE.EvaluatePredicateAt(predicate, a, b, FindCommonDominator(users, mTree)))
		{
			mSE.ForgetValue(compare);
			Replace(compare, compare.Context.GetBool(known));
		}
		else if (MakeComparisonInvariant(compare, operand))
			mChanged = true;
		else if ((original.mPredicate.IsSigned || (original.mPredicate.IsUnsigned && !compare.HasSameSign)) && mSE.HaveSameSign(a, b))
		{
			compare.mPredicate = original.mPredicate.Unsigned;
			compare.SetSameSign();
			mChanged = true;
		}
	}

	/// Divides without sign if neither operand is negative.
	bool EliminateSDiv(Instruction division)
	{
		let loop = mLoops.GetLoop(division.mParent);
		let n = mSE.GetSCEVAtScope(mSE.GetSCEV(division.GetOperand(0)), loop), d = mSE.GetSCEVAtScope(mSE.GetSCEV(division.GetOperand(1)), loop);
		if (!mSE.IsKnownNonNegative(n) || !mSE.IsKnownNonNegative(d))
			return false;
		let result = InsertBinary(.UDiv, division.GetOperand(0), division.GetOperand(1), scope $"{division.Name}.udiv", division);
		result.SetIsExact(division.IsExact);
		result.DebugLoc = division.DebugLoc;
		Replace(division, result);
		return true;
	}

	void SimplifyRemainder(Instruction rem, Instruction operand, bool isSigned)
	{
		let dividend = rem.GetOperand(0), divisor = rem.GetOperand(1);
		let isDividend = operand == dividend;
		if (!isDividend && !isSigned)
			return;
		let loop = mLoops.GetLoop(rem.mParent);
		let n = mSE.GetSCEVAtScope(mSE.GetSCEV(dividend), loop);
		if (isSigned && !mSE.IsKnownNonNegative(n))
			return;
		let d = mSE.GetSCEVAtScope(mSE.GetSCEV(divisor), loop);
		if (isDividend)
		{
			let less = SameSignPredicate(isSigned ? CmpPredicate.ISLT : CmpPredicate.IULT);
			if (mSE.IsKnownPredicate(less, n, d))
			{
				Replace(rem, dividend);
				return;
			}
			if (mSE.IsKnownPredicate(less, mSE.GetMinusSCEV(n, mSE.GetOne(rem.mType)), d))
			{
				// It is zero or i + 1.
				let isEqual = new CmpInst(.IEQ, rem.Context.Int1Type, dividend, divisor);
				isEqual.InsertBefore(rem);
				isEqual.DebugLoc = rem.DebugLoc;
				let result = Instruction.CreateSelect(isEqual, Constant.NullValue(rem.mType), dividend);
				result.InsertBefore(rem);
				result.SetName("iv.rem");
				result.DebugLoc = rem.DebugLoc;
				Replace(rem, result);
				return;
			}
		}
		if (!isSigned || !mSE.IsKnownNonNegative(d))
			return;
		let result = InsertBinary(.URem, dividend, divisor, scope $"{rem.Name}.urem", rem);
		result.DebugLoc = rem.DebugLoc;
		Replace(rem, result);
	}

	bool WillNotOverflow(CallBase call) => mSE.WillNotOverflow(call.IntrinsicBinaryOp, call.IsSignedIntrinsic, mSE.GetSCEV(call.GetOperand(0)),
		mSE.GetSCEV(call.GetOperand(1)));

	bool EliminateOverflowCheck(CallBase call)
	{
		if (!WillNotOverflow(call))
			return false;
		let result = InsertBinary(call.IntrinsicBinaryOp, call.GetOperand(0), call.GetOperand(1), "", call);
		result.mFlags |= call.IntrinsicNoWrapKind;
		let extracts = scope List<ValueIndexInst>();
		for (let user in call.Users)
		{
			let extract = AsExtractValueInst(user);
			if (extract == null)
				continue;
			if (extract.mIndices[0] == 1)
				extract.ReplaceAllUsesWith(call.Context.GetBool(false));
			else
			{
				extract.ReplaceAllUsesWith(result);
				result.DebugLoc = extract.DebugLoc;
			}
			extracts.Add(extract);
		}
		for (let extract in extracts)
			extract.EraseFromParent();
		if (!call.HasUses)
			call.EraseFromParent();
		mChanged = true;
		return true;
	}

	bool EliminateSaturation(CallBase call)
	{
		if (!WillNotOverflow(call))
			return false;
		let result = InsertBinary(call.IntrinsicBinaryOp, call.GetOperand(0), call.GetOperand(1), call.Name, call);
		result.mFlags |= call.IntrinsicNoWrapKind;
		result.DebugLoc = call.DebugLoc;
		Replace(call, result);
		return true;
	}

	/// Compares the wide induction variable if the truncated one is only compared with invariant values.
	bool EliminateTrunc(Instruction trunc)
	{
		let wide = trunc.GetOperand(0);
		let wideExpr = mSE.GetSCEV(wide), narrowExpr = mSE.GetSCEV(trunc);
		let isSExt = wideExpr == mSE.GetSignExtendExpr(narrowExpr, wide.mType);
		let isZExt = wideExpr == mSE.GetZeroExtendExpr(narrowExpr, wide.mType);
		if (!isSExt && !isZExt)
			return false;
		let compares = scope List<CmpInst>();
		for (let user in trunc.Users)
		{
			if (!mTree.IsReachable(((Instruction)user).mParent))
				continue;
			let compare = AsICmpInst(user);
			if (compare == null)
				return false;
			let a = compare.GetOperand(0), b = compare.GetOperand(1);
			if (!((a == trunc) && mLoop.IsInvariant(b)) && !((b == trunc) && mLoop.IsInvariant(a)))
				return false;
			if ((compare.mPredicate.IsSigned && !isSExt) || (compare.mPredicate.IsUnsigned && !isZExt))
				return false;
			compares.Add(compare);
		}

		bool CanZeroExtend(CmpInst compare)
		{
			if (compare.mPredicate.IsUnsigned)
				return true;
			if (!isZExt)
				return false;
			return compare.mPredicate.IsEquality ||
				(mSE.IsKnownNonNegative(mSE.GetSCEV(compare.GetOperand(0))) && mSE.IsKnownNonNegative(mSE.GetSCEV(compare.GetOperand(1))));
		}

		for (let compare in compares)
		{
			let isSwapped = mLoop.IsInvariant(compare.GetOperand(0));
			let other = compare.GetOperand(isSwapped ? 0 : 1);
			let builder = scope FoldingBuilder(compare);
			var predicate = isSwapped ? compare.mPredicate.Swapped : compare.mPredicate;
			Value extended;
			if (CanZeroExtend(compare))
			{
				extended = builder.CreateZExt(other, wide.mType, "zext");
				predicate = predicate.Unsigned;
			}
			else
				extended = builder.CreateSExt(other, wide.mType, "sext");
			bool changed = false;
			mLoop.MakeInvariant(extended, ref changed);
			compare.ReplaceAllUsesWith(builder.CreateICmp(predicate, wide, extended));
			mDead.Add(compare);
		}
		trunc.ReplaceAllUsesWith(PoisonValue.Get(trunc.mType));
		mDead.Add(trunc);
		return true;
	}

	bool EliminateUser(Instruction user, Instruction operand)
	{
		switch (user.mOpcode)
		{
		case .ICmp:
			EliminateComparison((CmpInst)user, operand);
			return true;
		case .SRem, .URem:
			SimplifyRemainder(user, operand, user.mOpcode == .SRem);
			return true;
		case .SDiv: return EliminateSDiv(user);
		case .Trunc:
			if (EliminateTrunc(user))
				return true;
		default:
			if (let call = AsWithOverflowInst(user))
			{
				if (EliminateOverflowCheck(call))
					return true;
			}
			if (let call = AsSaturatingInst(user))
			{
				if (EliminateSaturation(call))
					return true;
			}
		}
		return EliminateIdentity(user, operand);
	}

	bool ReplaceWithInvariant(Instruction inst)
	{
		if (!mSE.IsSCEVable(inst.mType))
			return false;
		let expr = mSE.GetSCEV(inst);
		if (!mSE.IsLoopInvariant(expr, mLoop) || mExpander.IsHighCostExpansion(scope SCEV[](expr), mLoop, mBudget, mTarget, inst))
			return false;
		let before = mLoop.Preheader?.Terminator ?? inst;
		if (!mExpander.IsSafeToExpandAt(expr, before))
			return false;
		let value = mExpander.ExpandCodeFor(expr, inst.mType, before);
		let preservesLCSSA = mLoops.ReplacementPreservesLCSSA(inst, value);
		inst.ReplaceAllUsesWith(value);
		if (!preservesLCSSA)
		{
			let lcssa = scope LCSSA(mTree, mLoops) { mEvolution = mSE };
			lcssa.FormFor(scope List<Instruction>()..Add((Instruction)value));
		}
		mChanged = true;
		mDead.Add(inst);
		return true;
	}

	/// Uses the integer rather than converting it to a number that represents it exactly and back.
	bool ReplaceFloatWithInteger(Instruction user)
	{
		if ((user.mOpcode != .SIToFP) && (user.mOpcode != .UIToFP))
			return false;
		let integer = (Instruction)user.GetOperand(0);
		let expr = mSE.GetSCEV(integer);
		let bits = (user.mOpcode == .SIToFP) ? mSE.GetSignedRange(expr).MinSignedBits : mSE.GetUnsignedRange(expr).ActiveBits;
		if (bits > user.mType.FPMantissaWidth)
			return mChanged;
		let casts = scope List<Instruction>();
		for (let cast in user.Users)
			casts.Add((Instruction)cast);
		for (let cast in casts)
		{
			if ((cast.mOpcode != .FPToSI) && (cast.mOpcode != .FPToUI))
				continue;
			Value value = integer;
			if (integer.mType != cast.mType)
			{
				let builder = scope FoldingBuilder(cast);
				if (mSE.GetTypeSizeInBits(integer.mType) > mSE.GetTypeSizeInBits(cast.mType))
					value = builder.CreateTrunc(integer, cast.mType, scope $"{integer.Name}.trunc");
				else if ((cast.mOpcode == .FPToUI) || (user.mOpcode == .UIToFP))
					value = builder.CreateZExt(integer, cast.mType, scope $"{integer.Name}.zext");
				else
					value = builder.CreateSExt(integer, cast.mType, scope $"{integer.Name}.sext");
			}
			Replace(cast, value);
		}
		return mChanged;
	}

	/// Replaces a value that is the same as its operand.
	bool EliminateIdentity(Instruction user, Instruction operand)
	{
		if (!mSE.IsSCEVable(user.mType) || (user.mType != operand.mType))
			return false;
		let expr = mSE.GetSCEV(user);
		// The operand of a phi node need not dominate it.
		if ((expr != mSE.GetSCEV(operand)) || ((user is PHINode) && !mTree.Dominates(operand, user)) || !mLoops.ReplacementPreservesLCSSA(user, operand))
			return false;
		if (!ValueTracking.ImpliesPoison(operand, user))
		{
			let toDrop = scope List<Instruction>();
			if (!mSE.CanReuseInstruction(expr, operand, toDrop))
				return false;
			for (let inst in toDrop)
				inst.DropPoisonGeneratingAnnotations();
		}
		mSE.ForgetValue(user);
		Replace(user, operand);
		return true;
	}

	/// Adds the flags that hold according to the range of the induction variable.
	bool Strengthen(Instruction inst, Instruction operand)
	{
		if (IsOverflowingBinaryOperator(inst))
		{
			if (let flags = mSE.GetStrengthenedNoWrapFlagsFromBinOp(inst))
			{
				inst.SetHasNoUnsignedWrap(flags.HasFlag(.NUW));
				inst.SetHasNoSignedWrap(flags.HasFlag(.NSW));
				return true;
			}
		}
		if (inst.mOpcode != .Shl)
			return false;
		// (x << operand) >> c
		bool changed = false;
		let least = mSE.GetUnsignedRange(mSE.GetSCEV(operand)).UnsignedMin;
		for (let user in inst.Users)
		{
			let shift = (Instruction)user;
			if (((shift.mOpcode != .AShr) && (shift.mOpcode != .LShr)) || (shift.GetOperand(0) != inst) || (inst.GetOperand(1) != operand))
				continue;
			let amount = shift.GetOperand(1) as ConstantInt;
			if ((amount != null) && !shift.IsExact && least.UGe(amount.mValue))
			{
				shift.SetIsExact(true);
				changed = true;
			}
		}
		return changed;
	}

	void PushUsers(Instruction inst, HashSet<Instruction> seen, List<UserAndOperand> work)
	{
		for (let item in inst.Users)
		{
			let user = (Instruction)item;
			if ((user != inst) && mLoop.Contains(user.mParent) && seen.Add(user))
				work.Add(.(user, inst));
		}
	}

	/// Simplifies everything that is computed from the phi node.
	public void SimplifyUsers(PHINode phi)
	{
		if (!mSE.IsSCEVable(phi.mType))
			return;
		let seen = scope HashSet<Instruction>();
		let work = scope List<UserAndOperand>();
		PushUsers(phi, seen, work);
		while (!work.IsEmpty)
		{
			let item = work.PopBack();
			let user = item.user;
			if (Local.IsTriviallyDead(user))
			{
				mDead.Add(user);
				continue;
			}
			if ((user == phi) || ReplaceWithInvariant(user))
				continue;
			if ((user.mOpcode == .PtrToInt) || (user.mOpcode == .Trunc))
			{
				for (let next in user.Users)
				{
					if (ReplaceWithInvariant((Instruction)next))
						break;
				}
			}
			var operand = item.operand;
			while (operand != null)
			{
				let folded = FoldUser(user, operand);
				if (folded == null)
					break;
				operand = folded as Instruction;
			}
			if (operand == null)
				continue;
			if (EliminateUser(user, operand))
			{
				PushUsers(operand, seen, work);
				continue;
			}
			if (user.IsBinaryOp && Strengthen(user, operand))
				PushUsers(operand, seen, work);
			if (ReplaceFloatWithInteger(user))
			{
				PushUsers(operand, seen, work);
				continue;
			}
			if ((mVisitCast != null) && user.IsCast)
			{
				mVisitCast(user);
				continue;
			}
			if (mSE.IsSCEVable(user.mType))
			{
				let recurrence = mSE.GetSCEV(user) as SCEVAddRecExpr;
				if ((recurrence != null) && (recurrence.mLoop == mLoop))
					PushUsers(user, seen, work);
			}
		}
	}

	/// Does this for all phi nodes in the header of a loop, without making new ones.
	public static bool SimplifyLoop(Loop loop, ScalarEvolution evolution, DominatorTree tree, LoopInfo loops, TargetTransformInfo target, WeakValueList dead)
	{
		let expander = scope SCEVExpander(evolution, "indvars");
		bool changed = false;
		for (let phi in loop.Header.Phis)
		{
			let simplifier = scope InductionUserSimplifier(loop, loops, evolution, tree, target, expander, dead);
			simplifier.SimplifyUsers(phi);
			changed |= simplifier.mChanged;
		}
		return changed;
	}
}
