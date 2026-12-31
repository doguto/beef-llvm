// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopStrengthReduce.cpp (chains of increments)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Scalar;

/// An individual increment in a Chain of IV increments. Relate an IV user to an expression that computes the IV it uses from the
/// IV used by the previous link in the Chain.
///
/// For the head of a chain, IncExpr holds the absolute SCEV expression for the original IVOperand. The head of the chain's
/// IVOperand is only valid during chain collection, before LSR replaces IV users. During chain generation, IncExpr can be used to
/// find the new IVOperand that computes the same expression.
struct IVInc : this(Instruction mUser, Value mOperand, SCEV mIncrement);

/// The list of IV increments in program order. We typically add the head of a chain without finding subsequent links.
class IVChain
{
	/// The head comes first.
	public List<IVInc> mIncs = new .() ~ delete _;
	public SCEV mBase;

	/// Uses that definitely cross IV increments.
	public HashSet<Instruction> mFarUsers = new .() ~ delete _;
	/// Uses that may be between IV increments.
	public HashSet<Instruction> mNearUsers = new .() ~ delete _;

	public this(SCEV baseExpr) { mBase = baseExpr; }

	public bool HasIncs => mIncs.Count >= 2;
	public Instruction Tail => mIncs.Back.mUser;

	public bool Uses(Instruction inst)
	{
		for (let inc in mIncs)
		{
			if (inc.mUser == inst)
				return true;
		}
		return false;
	}
}

/// An operand of an instruction.
struct ChainedOperand : IHashable
{
	Instruction mUser;
	int mIndex;

	public this(Instruction user, int index)
	{
		mUser = user;
		mIndex = index;
	}

	/// The first place of the value.
	public static Self Find(Instruction user, Value operand)
	{
		int index = 0;
		while (user.GetOperand(index) != operand)
			index++;
		return .(user, index);
	}

	public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mUser) * 31 + mIndex;
	public static bool operator==(Self a, Self b) => (a.mUser == b.mUser) && (a.mIndex == b.mIndex);
}

extension LSRInstance
{
	/// Maximum number of chains per loop.
	const int cMaxChains = 8;

	/// Helper for CollectChains that finds an IV operand (computed by an AddRec in this loop) from an index on. If IVUsers mapped
	/// Instructions to IVStrideUses, we could partially skip this. Returns -1 if there is none.
	int FindIVOperand(Instruction inst, int start)
	{
		for (int i = start; i < inst.NumOperands; i++)
		{
			let operand = inst.GetOperand(i) as Instruction;
			if ((operand == null) || !mSE.IsSCEVable(operand.mType))
				continue;
			let recurrence = mSE.GetSCEV(operand) as SCEVAddRecExpr;
			if ((recurrence != null) && (recurrence.mLoop == mLoop))
				return i;
		}
		return -1;
	}

	/// IVChain logic must consistently peek base TruncInst operands, so wrap it in a convenient helper.
	static Value GetWideOperand(Value operand)
	{
		let inst = operand as Instruction;
		return ((inst != null) && (inst.mOpcode == .Trunc)) ? inst.GetOperand(0) : operand;
	}

	/// Return an approximation of this SCEV expression's "base", or NULL for any constant. Returning the expression itself is
	/// conservative. Returning a deeper subexpression is more precise and valid as long as it isn't less complex than another
	/// subexpression. For expressions involving multiple unscaled values, we need to return the pointer-type SCEVUnknown. This
	/// avoids forming chains across objects, such as: PrevOper==a[i], IVOper==b[i], IVInc==b-a.
	///
	/// Since SCEVUnknown is the rightmost type, and pointers are the rightmost SCEVUnknown, we simply return the rightmost SCEV
	/// operand.
	static SCEV GetExprBase(SCEV s)
	{
		switch (s.mKind)
		{
		case .Constant, .VScale: return null;
		case .Truncate, .ZeroExtend, .SignExtend, .AddRec: return GetExprBase(s.mOperands[0]);
		case .Add:
			// Skip over scaled operands (scMulExpr) to follow add operands as long as there's nothing more complex.
			for (int i = s.mOperands.Length - 1; i >= 0; i--)
			{
				let operand = s.mOperands[i];
				if (operand.mKind == .Add)
					return GetExprBase(operand);
				if (operand.mKind != .Mul)
					return operand;
			}
			return s; // all operands are scaled, be conservative.
		default: return s;
		}
	}

	/// Return true if the chain increment is profitable to expand into a loop invariant value, which may require its own register.
	/// A profitable chain increment will be an offset relative to the same base. We allow such offsets to potentially be used as
	/// chain increment as long as it's not obviously expensive to expand using real instructions.
	bool IsProfitableIncrement(IVChain chain, SCEV operand, SCEV increment)
	{
		// Aggressively form chains when -stress-ivchain.
		if (mStressChains)
			return true;
		// Do not replace a constant offset from IV head with a nonconstant IV increment.
		if (!(increment is SCEVConstant))
		{
			let head = mSE.GetSCEV(GetWideOperand(chain.mIncs[0].mOperand));
			if (mSE.GetMinusSCEV(operand, head) is SCEVConstant)
				return false;
		}
		return !LSRExpressions.IsHighCostExpansion(increment, scope .(), mSE);
	}

	/// Return true if the number of registers needed for the chain is estimated to be less than the number required for the
	/// individual IV users. First prohibit any IV users that keep the IV live across increments (the Users set should be empty).
	/// Next count the number and type of increments in the chain.
	///
	/// Chaining IVs can lead to considerable code bloat if ISEL doesn't effectively use postinc addressing modes. Only consider it
	/// profitable it the increments can be computed in fewer registers when chained.
	bool IsProfitableChain(IVChain chain)
	{
		if (mStressChains)
			return true;
		if (!chain.HasIncs || !chain.mFarUsers.IsEmpty)
			return false;
		// The chain itself may require a register, so intialize cost to 1.
		int cost = 1;
		// A complete chain likely eliminates the need for keeping the original IV in a register. LSR does not currently know how to
		// form a complete chain unless the header phi already exists.
		if ((chain.Tail is PHINode) && (mSE.GetSCEV(chain.Tail) == chain.mIncs[0].mIncrement))
			cost--;
		SCEV last = null;
		int constants = 0;
		int variables = 0;
		int reused = 0;
		if (mTTI.IsProfitableLSRChainElement(chain.mIncs[0].mUser))
			return true;
		for (int i = 1; i < chain.mIncs.Count; i++)
		{
			let inc = chain.mIncs[i];
			if (mTTI.IsProfitableLSRChainElement(inc.mUser))
				return true;
			if (inc.mIncrement.IsZero)
				continue;
			// Incrementing by zero or some constant is neutral. We assume constants can be folded into an addressing mode or an add's
			// immediate operand.
			if (inc.mIncrement is SCEVConstant)
			{
				constants++;
				continue;
			}
			if (inc.mIncrement == last)
				reused++;
			else
				variables++;
			last = inc.mIncrement;
		}
		// An IV chain with a single increment is handled by LSR's postinc uses. However, a chain with multiple increments requires
		// keeping the IV's value live longer than it needs to be if chained.
		if (constants > 1)
			cost--;
		// Materializing increment expressions in the preheader that didn't exist in the original code may cost a register. For
		// example, sign-extended array indices can produce ridiculous increments like this:
		// IV + ((sext i32 (2 * %s) to i64) + (-1 * (sext i32 %s to i64)))
		cost += variables;
		// Reusing variable increments likely saves a register to hold the multiple of the stride.
		cost -= reused;
		return cost < 0;
	}

	/// Add this IV user to an existing chain or make it the head of a new chain.
	void ChainInstruction(Instruction user, Instruction operand)
	{
		// When IVs are used as types of varying widths, they are generally converted to a wider type with some uses remaining narrow
		// under a (free) trunc.
		let next = GetWideOperand(operand);
		let expr = mSE.GetSCEV(next);
		let exprBase = GetExprBase(expr);

		// Visit all existing chains. Check if its IVOper can be computed as a profitable loop invariant increment from the last link
		// in the Chain.
		IVChain chain = null;
		SCEV increment = null;
		for (let candidate in mChains)
		{
			// Prune the solution space aggressively by checking that both IV operands are expressions that operate on the same unscaled
			// SCEVUnknown. This "base" will be canceled by the subsequent GetMinusSCEV call. Checking first avoids creating extra
			// SCEV expressions.
			if (!mStressChains && (candidate.mBase != exprBase))
				continue;
			let previous = GetWideOperand(candidate.mIncs.Back.mOperand);
			if (previous.mType != next.mType)
				continue;
			// A phi node terminates a chain.
			if ((user is PHINode) && (candidate.Tail is PHINode))
				continue;
			// The increment must be loop-invariant so it can be kept in a register.
			let difference = mSE.GetMinusSCEV(expr, mSE.GetSCEV(previous));
			if ((difference is SCEVCouldNotCompute) || !mSE.IsLoopInvariant(difference, mLoop))
				continue;
			if (IsProfitableIncrement(candidate, expr, difference))
			{
				chain = candidate;
				increment = difference;
				break;
			}
		}
		// If we haven't found a chain, create a new one, unless we hit the max. Don't bother for phi nodes, because they must be last
		// in the chain.
		if (chain == null)
		{
			if ((user is PHINode) || ((mChains.Count >= cMaxChains) && !mStressChains))
				return;
			// IVUsers may have skipped over sign/zero extensions. We don't currently attempt to form chains involving extensions unless
			// they can be hoisted into this loop's AddRec.
			if (!(expr is SCEVAddRecExpr))
				return;
			increment = expr;
			chain = new .(exprBase);
			mChains.Add(chain);
		}
		chain.mIncs.Add(.(user, operand, increment));

		// This chain's NearUsers become FarUsers.
		if (!increment.IsZero)
		{
			for (let near in chain.mNearUsers)
				chain.mFarUsers.Add(near);
			chain.mNearUsers.Clear();
		}

		// All other uses of IVOperand become near uses of the chain. We currently ignore intermediate values within SCEV expressions,
		// assuming they will eventually be used be the current chain, or can be computed from one of the chain increments. To be more
		// precise we could transitively follow its user and only add leaf IV users to the set.
		for (let use in operand.Uses)
		{
			let other = use.mUser as Instruction;
			// Uses in the chain will no longer be uses if the chain is formed.
			if ((other == null) || chain.Uses(other))
				continue;
			if (mSE.IsSCEVable(other.mType) && !(mSE.GetSCEV(other) is SCEVUnknown) && mIU.IsUserOrOperand(other))
				continue;
			chain.mNearUsers.Add(other);
		}
		// Since this user is part of the chain, it's no longer considered a use of the chain.
		chain.mFarUsers.Remove(user);
	}

	/// Populate the vector of Chains.
	///
	/// This decreases ILP at the architecture level. Targets with ample registers, multiple memory ports, and no register renaming
	/// probably don't want this. However, such targets should probably disable LSR altogether.
	///
	/// The job of LSR is to make a reasonable choice of induction variables across the loop. Subsequent passes can easily "unchain"
	/// computation exposing more ILP *within the loop* if the target wants it.
	///
	/// Finding the best IV chain is potentially a scheduling problem. Since LSR will not reorder memory operations, it will recognize
	/// this as a chain, but will generate redundant IV increments. Ideally this would be corrected later by a smart scheduler:
	///        = A[i]
	///        = A[i+x]
	/// A[i]   =
	/// A[i+x] =
	void CollectChains()
	{
		let path = scope List<BasicBlock>();
		let header = mLoop.Header;
		for (var rung = mTree.GetNode(mLoop.Latch); rung.mBlock != header; rung = rung.mIDom)
			path.Add(rung.mBlock);
		path.Add(header);

		// Walk the instruction stream from the loop header to the loop latch.
		let operands = scope HashSet<Instruction>();
		for (int i = path.Count - 1; i >= 0; i--)
		{
			for (let inst in path[i].Instructions)
			{
				// Skip instructions that weren't seen by IVUsers analysis.
				if ((inst is PHINode) || !mIU.IsUserOrOperand(inst))
					continue;
				// Ignore users that are part of a SCEV expression. This way we only consider leaf IV Users. This effectively rediscovers a
				// portion of IVUsers analysis but in program order this time.
				if (mSE.IsSCEVable(inst.mType) && !(mSE.GetSCEV(inst) is SCEVUnknown))
					continue;
				// Remove this instruction from any NearUsers set it may be in.
				for (let chain in mChains)
					chain.mNearUsers.Remove(inst);
				// Search for operands that can be chained.
				operands.Clear();
				for (int index = FindIVOperand(inst, 0); index != -1; index = FindIVOperand(inst, index + 1))
				{
					let operand = (Instruction)inst.GetOperand(index);
					if (operands.Add(operand))
						ChainInstruction(inst, operand);
				}
			}
		}
		// Visit phi backedges to determine if the chain can generate the IV postinc.
		for (let phi in header.Phis)
		{
			if (!mSE.IsSCEVable(phi.mType))
				continue;
			if (let increment = phi.GetValueFor(mLoop.Latch) as Instruction)
				ChainInstruction(phi, increment);
		}
		// Remove any unprofitable chains.
		for (int i = 0; i < mChains.Count; i++)
		{
			let chain = mChains[i];
			if (!IsProfitableChain(chain))
			{
				delete chain;
				mChains.RemoveAt(i--);
				continue;
			}
			for (int j = 1; j < chain.mIncs.Count; j++)
				mChainedOperands.Add(ChainedOperand.Find(chain.mIncs[j].mUser, chain.mIncs[j].mOperand));
		}
	}

	/// Return true if the IVInc can be folded into an addressing mode.
	bool CanFoldIncrement(SCEV increment, Instruction user, Value operand)
	{
		Immediate offset;
		if (let constant = increment as SCEVConstant)
		{
			if (constant.mValue.mValue.SignificantBits > 64)
				return false;
			offset = .(constant.mValue.mValue.SExtValue);
		}
		else
		{
			// Look for mul(vscale, constant), to detect a scalable offset.
			if (!(increment is SCEVMulExpr) || (increment.mOperands.Length != 2) || !(increment.mOperands[1] is SCEVVScale))
				return false;
			let factor = increment.mOperands[0] as SCEVConstant;
			if ((factor == null) || (factor.mValue.mValue.SignificantBits > 64))
				return false;
			offset = .(factor.mValue.mValue.SExtValue, true);
		}
		return IsAddressUse(user, operand) && IsAlwaysFoldable(.Address, GetAccessType(user, operand), null, offset, false);
	}

	/// Generate an add or subtract for each IVInc in a chain to materialize the IV user's operand from the previous IV user's
	/// operand.
	void GenerateIVChain(IVChain chain, WeakValueList dead)
	{
		// Find the new IVOperand for the head of the chain. It may have been replaced by LSR.
		let head = chain.mIncs[0];
		Value source = null;
		int index = FindIVOperand(head.mUser, 0);
		while (index != -1)
		{
			let operand = head.mUser.GetOperand(index);
			source = GetWideOperand(operand);
			// If this operand computes the expression that the chain needs, we may use it.
			//
			// Note that if Head.IncExpr is wider than IVSrc, then this phi is too narrow for the chain, so we can no longer use it. We
			// do allow using a wider phi, assuming the LSR checked for free truncation. In that case we should already have a truncate
			// on this operand such that getSCEV(IVSrc) == IncExpr.
			if ((mSE.GetSCEV(operand) == head.mIncrement) || (mSE.GetSCEV(source) == head.mIncrement))
				break;
			index = FindIVOperand(head.mUser, index + 1);
		}
		// Gracefully give up on this chain.
		if (index == -1)
			return;

		let type = source.mType;
		let intType = mSE.GetEffectiveSCEVType(type);
		SCEV leftOver = null;
		var sum = mSE.GetZero(intType);
		let bases = scope List<(SCEV expr, Value value)>();
		bases.Add((sum, source));
		Value AddTo(Value value, SCEV increment, Instruction before)
		{
			mExpander.ClearPostInc();
			let addend = mExpander.ExpandCodeFor(increment, intType, before);
			return mExpander.ExpandCodeFor(mSE.GetAddExpr(mSE.GetUnknown(value), mSE.GetUnknown(addend)), type, before);
		}
		for (int i = 1; i < chain.mIncs.Count; i++)
		{
			let inc = chain.mIncs[i];
			let before = (inc.mUser is PHINode) ? mLoop.Latch.Terminator : inc.mUser;
			// IVOper will replace the current IV User's operand. IVSrc is the IV value currently held in a register.
			var operand = source;
			if (!inc.mIncrement.IsZero)
			{
				// IncExpr was the result of subtraction of two narrow values, so must be signed.
				let increment = mSE.GetNoopOrSignExtend(inc.mIncrement, intType);
				sum = mSE.GetAddExpr(sum, increment);
				leftOver = (leftOver != null) ? mSE.GetAddExpr(leftOver, increment) : increment;
			}

			// Look through each base to see if any can produce a nice addressing mode.
			bool foundBase = false;
			for (int j = bases.Count - 1; j >= 0; j--)
			{
				let remainder = mSE.GetMinusSCEV(sum, bases[j].expr);
				if (!CanFoldIncrement(remainder, inc.mUser, inc.mOperand))
					continue;
				operand = remainder.IsZero ? bases[j].value : AddTo(bases[j].value, remainder, before);
				foundBase = true;
				break;
			}
			if (!foundBase && (leftOver != null) && !leftOver.IsZero)
			{
				// Expand the IV increment.
				operand = AddTo(source, leftOver, before);
				// If an IV increment can't be folded, use it as the next IV value.
				if (!CanFoldIncrement(leftOver, inc.mUser, inc.mOperand))
				{
					bases.Add((sum, operand));
					source = operand;
					leftOver = null;
				}
			}
			if (type != inc.mOperand.mType)
				operand = scope FoldingBuilder(before).CreateTruncOrBitCast(operand, inc.mOperand.mType, "lsr.chain");
			inc.mUser.ReplaceUsesOfWith(inc.mOperand, operand);
			if (inc.mOperand is Instruction)
				dead.Add(inc.mOperand);
		}
		// If LSR created a new, wider phi, we may also replace its postinc. We only do this if we also found a wide value for the head
		// of the chain.
		if (!(chain.Tail is PHINode))
			return;
		for (let phi in mLoop.Header.Phis)
		{
			if (phi.mType != source.mType)
				continue;
			let next = phi.GetValueFor(mLoop.Latch) as Instruction;
			if ((next == null) || (mSE.GetSCEV(next) != mSE.GetSCEV(source)))
				continue;
			phi.ReplaceUsesOfWith(next, source);
			dead.Add(next);
		}
	}
}
