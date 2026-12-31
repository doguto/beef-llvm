// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/IVUsers.cpp and llvm/include/llvm/Analysis/IVUsers.h
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

/// A use of an induction variable by an instruction that is not an induction variable itself.
class IVStrideUse
{
	IVUsers mUsers;
	Instruction mUser;
	WeakValue mOperand = new .(null) ~ delete _;
	/// The loops for which the value after the increment is used.
	public List<Loop> mPostIncLoops = new .() ~ delete _;

	public this(IVUsers users, Instruction user, Value operand)
	{
		mUsers = users;
		mUser = user;
		mOperand.Set(operand);
	}

	public Instruction User => mUser;
	/// Null if it no longer exists.
	public Value Operand => mOperand.Value;

	/// Makes another instruction the user.
	public void SetUser(Instruction user)
	{
		let old = mUser;
		mUser = user;
		mUsers.Watch(user);
		mUsers.Forget(old);
		mUsers.Unwatch(old);
	}

	public void SetOperand(Value value) => mOperand.Set(value);

	public void TransformToPostInc(Loop loop)
	{
		if (!mPostIncLoops.Contains(loop))
			mPostIncLoops.Add(loop);
	}
}

/// The uses of induction variables of a loop.
class IVUsers : IValueHandle
{
	Loop mLoop;
	LoopInfo mLI;
	DominatorTree mTree;
	ScalarEvolution mSE;
	DataLayout mLayout;
	/// All instructions looked at.
	HashSet<Instruction> mProcessed = new .() ~ delete _;
	HashSet<Value> mEphemerals = new .() ~ delete _;
	HashSet<Instruction> mWatched = new .() ~ delete _;
	public List<IVStrideUse> mUses = new .() ~ DeleteContainerAndItems!(_);

	public this(Loop loop, ScalarEvolution se)
	{
		mLoop = loop;
		mSE = se;
		mLI = se.mLI;
		mTree = se.mTree;
		mLayout = se.mLayout;
		CodeMetrics.GetEphemeralValues(loop, se.mAssumptions, mEphemerals);
		for (let phi in loop.Header.Phis)
			AddUsersIfInteresting(phi);
	}

	public ~this()
	{
		for (let user in scope List<Instruction>(mWatched.GetEnumerator()))
			user.Context.RemoveHandle(user, this);
	}

	public void Watch(Instruction user)
	{
		if (mWatched.Add(user))
			user.Context.AddHandle(user, this);
	}

	public void Forget(Instruction inst) => mProcessed.Remove(inst);

	/// Unless there is a use left.
	public void Unwatch(Instruction user)
	{
		for (let use in mUses)
		{
			if (use.User == user)
				return;
		}
		if (mWatched.Remove(user))
			user.Context.RemoveHandle(user, this);
	}

	public void OnValueChange(Value value, Value replacement)
	{
		if (replacement != null)
			return;
		let user = (Instruction)value;
		mProcessed.Remove(user);
		for (int i = mUses.Count - 1; i >= 0; i--)
		{
			if (mUses[i].User != user)
				continue;
			delete mUses[i];
			mUses.RemoveAt(i);
		}
		mWatched.Remove(user);
		user.Context.RemoveHandle(user, this);
	}

	/// Whether loop strength reduction can work with the expression.
	bool IsInteresting(SCEV s, Instruction inst)
	{
		if (let recurrence = s as SCEVAddRecExpr)
		{
			// Steps that vary are only of interest outside of the loop if the value is simpler there.
			if (recurrence.mLoop == mLoop)
				return recurrence.IsAffine || (!mLoop.Contains(inst.mParent) && (mSE.GetSCEVAtScope(recurrence, mLI.GetLoop(inst.mParent)) != recurrence));
			return IsInteresting(recurrence.mOperands[0], inst) && !IsInteresting(recurrence.GetStepRecurrence(mSE), inst);
		}
		if (s is SCEVAddExpr)
		{
			bool any = false;
			for (let operand in s.mOperands)
			{
				if (!IsInteresting(operand, inst))
					continue;
				if (any)
					return false;
				any = true;
			}
			return any;
		}
		return false;
	}

	/// Whether the user should get the value after the increment, which it can only behind the latch.
	bool ShouldUsePostInc(Instruction user, Value operand, Loop loop)
	{
		if (loop.Contains(user.mParent))
			return false;
		let latch = loop.Latch;
		if (latch == null)
			return false;
		if (mTree.Dominates(latch, user.mParent))
			return true;
		let phi = user as PHINode;
		if ((phi == null) || (operand == null))
			return false;
		// The use is at the end of the incoming block.
		for (int i < phi.NumIncoming)
		{
			if ((phi.GetIncomingValue(i) == operand) && !mTree.Dominates(latch, phi.GetIncomingBlock(i)))
				return false;
		}
		return true;
	}

	/// Adds the users of the instruction unless they are of interest themselves. False if the instruction is not of interest.
	public bool AddUsersIfInteresting(Instruction inst)
	{
		// Upstream puts the instruction in the set even if it returns false below.
		if (!mProcessed.Add(inst))
			return true;
		if (!mSE.IsSCEVable(inst.mType))
			return false;
		// Every expression has to be safe to expand.
		if (!(inst is PHINode) && !ValueTracking.IsSafeToSpeculativelyExecute(inst))
			return false;
		// No wide integers, and no types the target does not have.
		let width = (int)mSE.GetTypeSizeInBits(inst.mType);
		if ((width > 64) || !mLayout.IsLegalInteger(width))
			return false;
		if (mEphemerals.Contains(inst))
			return false;
		var expr = mSE.GetSCEV(inst);
		if (!IsInteresting(expr, inst))
			return false;

		let users = scope HashSet<Instruction>();
		for (let use in inst.Uses)
		{
			let user = (Instruction)use.mUser;
			if (!users.Add(user))
				continue;
			// Phi nodes would lead to endless recursion.
			if ((user is PHINode) && mProcessed.Contains(user))
				continue;
			if (mLI.GetLoop(user.mParent) != mLoop)
			{
				if (!(user is PHINode) && !mProcessed.Contains(user) && AddUsersIfInteresting(user))
					continue;
			}
			else if (!mProcessed.Contains(user) && AddUsersIfInteresting(user))
				continue;

			let added = AddUser(user, inst);
			let original = expr;
			// Upstream goes on with the normalized expression for the next user as well.
			expr = mSE.NormalizeForPostIncUseIf(expr, scope (recurrence) =>
				{
					let result = ShouldUsePostInc(user, inst, recurrence.mLoop);
					if (result)
						added.TransformToPostInc(recurrence.mLoop);
					return result;
				});
			// Without wrapping before the increment, there may be some behind it.
			if ((original != expr) && (mSE.DenormalizeForPostIncUse(expr, added.mPostIncLoops) != original))
			{
				mUses.PopBack();
				delete added;
				Unwatch(user);
				return false;
			}
		}
		return true;
	}

	public IVStrideUse AddUser(Instruction user, Value operand)
	{
		let use = new IVStrideUse(this, user, operand);
		mUses.Add(use);
		Watch(user);
		return use;
	}

	public bool IsUserOrOperand(Instruction inst) => mProcessed.Contains(inst);

	/// The expression of the operand.
	public SCEV GetReplacementExpr(IVStrideUse use) => mSE.GetSCEV(use.Operand);

	/// The expression of the operand before increments. Null if there is none.
	public SCEV GetExpr(IVStrideUse use) => mSE.NormalizeForPostIncUse(GetReplacementExpr(use), use.mPostIncLoops);

	static SCEVAddRecExpr FindRecurrence(SCEV s, Loop loop)
	{
		if (let recurrence = s as SCEVAddRecExpr)
			return (recurrence.mLoop == loop) ? recurrence : FindRecurrence(recurrence.mOperands[0], loop);
		if (s is SCEVAddExpr)
		{
			for (let operand in s.mOperands)
			{
				let recurrence = FindRecurrence(operand, loop);
				if (recurrence != null)
					return recurrence;
			}
		}
		return null;
	}

	/// The step the operand has in the loop, or null.
	public SCEV GetStride(IVStrideUse use, Loop loop)
	{
		let expr = GetExpr(use);
		if (expr == null)
			return null;
		return FindRecurrence(expr, loop)?.GetStepRecurrence(mSE);
	}
}
