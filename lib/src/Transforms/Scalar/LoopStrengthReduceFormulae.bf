// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopStrengthReduce.cpp (Immediate, RegUseTracker, Formula and what splits expressions)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using static BeefLLVM.Analysis.SCEVPatternMatch;

namespace BeefLLVM.Transforms.Scalar;

/// An offset from an address, or a multiple of vscale.
struct Immediate : IHashable
{
	public int64 mValue;
	public bool mIsScalable;

	public this(int64 value, bool isScalable = false)
	{
		mValue = value;
		mIsScalable = isScalable;
	}

	public static Self Zero => .(0);
	public bool IsZero => mValue == 0;
	/// Only for what is not scalable.
	public int64 FixedValue => mValue;

	public int GetHashCode() => (int)mValue * 2 + (mIsScalable ? 1 : 0);
	public static bool operator==(Self a, Self b) => (a.mValue == b.mValue) && (a.mIsScalable == b.mIsScalable);
	public static Self operator+(Self a, Self b) => .(a.mValue &+ b.mValue, (b.mValue != 0) ? b.mIsScalable : a.mIsScalable);
	public static Self operator-(Self a, Self b) => .(a.mValue &- b.mValue, (b.mValue != 0) ? b.mIsScalable : a.mIsScalable);

	public bool IsCompatible(Self other) => IsZero || other.IsZero || (other.mIsScalable == mIsScalable);
	public Self AddUnsigned(Self other) => .(mValue &+ other.mValue, mIsScalable || other.mIsScalable);
	public Self SubUnsigned(Self other) => .(mValue &- other.mValue, mIsScalable || other.mIsScalable);
	public Self MulUnsigned(int64 factor) => .(mValue &* factor, mIsScalable);

	public bool IsKnownLess(Self other) => (!mIsScalable || other.mIsScalable) && (mValue < other.mValue);
	public bool IsKnownGreater(Self other) => (mIsScalable || !other.mIsScalable) && (mValue > other.mValue);
	/// An order for sorted containers, scalable ones last.
	public bool IsBefore(Self other) => (mIsScalable != other.mIsScalable) ? !mIsScalable : (mValue < other.mValue);

	SCEV Scaled(SCEV s, ScalarEvolution se) => mIsScalable ? se.GetMulExpr(s, se.GetVScale(s.mType)) : s;

	public SCEV GetSCEV(ScalarEvolution se, IRType type) => Scaled(se.GetConstant(type, (uint64)mValue), se);
	public SCEV GetNegativeSCEV(ScalarEvolution se, IRType type) => Scaled(se.GetConstant(type, 0 &- (uint64)mValue), se);
	/// As a value, so that it does not fold into others.
	public SCEV GetUnknownSCEV(ScalarEvolution se, IRType type) =>
		Scaled(se.GetUnknown(ConstantInt.Get(se.Context, APInt(64, (uint64)mValue, true).SExtOrTrunc(type.BitWidth))), se);
}

/// Knows which uses have formulae with a register.
class RegUseTracker
{
	Dictionary<SCEV, BitVector> mUses = new .() ~ DeleteDictionaryAndValues!(_);
	/// The registers in the order they were first used.
	public List<SCEV> mSequence = new .() ~ delete _;

	public void Count(SCEV reg, int use)
	{
		if (mUses.TryAdd(reg, ?, var bits))
		{
			mSequence.Add(reg);
			*bits = new .();
		}
		if ((*bits).Count <= use)
			(*bits).Resize(use + 1);
		(*bits).Add(use);
	}

	public void Drop(SCEV reg, int use) => mUses[reg].Remove(use);

	/// The last use takes the place of another one, which is gone.
	public void SwapAndDropUse(int use, int last)
	{
		for (let bits in mUses.Values)
		{
			if (use < bits.Count)
			{
				if ((last < bits.Count) && bits[last])
					bits.Add(use);
				else
					bits.Remove(use);
			}
			bits.Resize(Math.Min(bits.Count, last));
		}
	}

	public bool IsUsedByOthers(SCEV reg, int use)
	{
		if (!mUses.TryGetValue(reg, let bits))
			return false;
		let first = bits.First;
		if (first == -1)
			return false;
		return (first != use) || (bits.Next(first + 1) != -1);
	}

	public BitVector GetUses(SCEV reg) => mUses[reg];

	public void Clear()
	{
		for (let bits in mUses.Values)
			delete bits;
		mUses.Clear();
		mSequence.Clear();
	}
}

/// A way to compute what a use needs:
/// global + base offset + base registers + scale * scaled register + unfolded offset
class Formula
{
	/// Global base address used for complex addressing.
	public GlobalValue mBaseGV;
	/// Base offset for complex addressing.
	public Immediate mBaseOffset = .Zero;
	/// Whether any complex addressing has a base register.
	public bool mHasBaseReg;
	/// The scale of any complex addressing.
	public int mScale;
	/// The list of "base" registers for this use. When this is non-empty. The canonical representation of a formula is
	/// 1. BaseRegs.size > 1 implies ScaledReg != NULL and
	/// 2. ScaledReg != NULL implies Scale != 1 || !BaseRegs.empty().
	/// 3. The reg containing recurrent expr related with currect loop in the formula should be put in the ScaledReg.
	/// #1 enforces that the scaled register is always used when at least two registers are needed by the formula:
	/// e.g., reg1 + reg2 is reg1 + 1 * reg2.
	/// #2 enforces that 1 * reg is reg.
	/// #3 ensures invariant regs with respect to current loop can be combined together in LSR codegen.
	/// This invariant can be temporarily broken while building a formula. However, every formula inserted into the
	/// LSRInstance must be in canonical form.
	public List<SCEV> mBaseRegs = new .() ~ delete _;
	/// The 'scaled' register for this use. This should be non-null when Scale is not zero.
	public SCEV mScaledReg;
	/// An additional constant offset which added near the use. This requires a temporary register, but the offset itself can
	/// live in an add immediate field rather than a register.
	public Immediate mUnfoldedOffset = .Zero;

	public this() {}

	public this(Formula other)
	{
		mBaseGV = other.mBaseGV;
		mBaseOffset = other.mBaseOffset;
		mHasBaseReg = other.mHasBaseReg;
		mScale = other.mScale;
		mBaseRegs.AddRange(other.mBaseRegs);
		mScaledReg = other.mScaledReg;
		mUnfoldedOffset = other.mUnfoldedOffset;
	}

	/// Splits an expression into what is known in front of the loop and the rest.
	static void Split(SCEV s, Loop loop, List<SCEV> good, List<SCEV> bad, ScalarEvolution se)
	{
		// Collect expressions which properly dominate the loop header.
		if (se.ProperlyDominates(s, loop.Header))
		{
			good.Add(s);
			return;
		}
		if (s is SCEVAddExpr)
		{
			for (let operand in s.mOperands)
				Split(operand, loop, good, bad, se);
			return;
		}
		if (let recurrence = s as SCEVAddRecExpr)
		{
			if (recurrence.IsAffine && !recurrence.mOperands[0].IsZero)
			{
				Split(recurrence.mOperands[0], loop, good, bad, se);
				Split(se.GetAddRecExpr(se.GetConstant(s.mType, 0), recurrence.mOperands[1], recurrence.mLoop, .AnyWrap), loop, good, bad, se);
				return;
			}
		}
		// Handle a multiplication by -1 (negation) if it didn't fold.
		if ((s is SCEVMulExpr) && s.mOperands[0].IsAllOnesValue)
		{
			let operands = scope List<SCEV>();
			for (int i = 1; i < s.mOperands.Length; i++)
				operands.Add(s.mOperands[i]);
			let product = se.GetMulExpr(operands);
			let myGood = scope List<SCEV>();
			let myBad = scope List<SCEV>();
			Split(product, loop, myGood, myBad, se);
			let minusOne = se.GetMinusOne(se.GetEffectiveSCEVType(product.mType));
			for (let part in myGood)
				good.Add(se.GetMulExpr(minusOne, part));
			for (let part in myBad)
				bad.Add(se.GetMulExpr(minusOne, part));
			return;
		}
		// Ok, we can't do anything interesting. Just stuff the whole thing into a register and hope for the best.
		bad.Add(s);
	}

	/// Incorporate loop-variant parts of S into this Formula, attempting to keep all loop-invariant and loop-computable values
	/// in a single base register.
	public void InitialMatch(SCEV s, Loop loop, ScalarEvolution se)
	{
		let good = scope List<SCEV>();
		let bad = scope List<SCEV>();
		Split(s, loop, good, bad, se);
		for (let parts in List<SCEV>[?](good, bad))
		{
			if (parts.IsEmpty)
				continue;
			let sum = se.GetAddExpr(parts);
			if (!sum.IsZero)
				mBaseRegs.Add(sum);
			mHasBaseReg = true;
		}
		Canonicalize(loop);
	}

	public static bool ContainsRecurrenceOf(SCEV s, Loop loop) =>
		SCEVTraversal.Contains(s, scope (expr) => (expr is SCEVAddRecExpr) && (((SCEVAddRecExpr)expr).mLoop == loop));

	public bool IsCanonical(Loop loop)
	{
		if (mScaledReg == null)
			return mBaseRegs.Count <= 1;
		if (mScale != 1)
			return true;
		if (mBaseRegs.IsEmpty)
			return false;
		if (ContainsRecurrenceOf(mScaledReg, loop))
			return true;
		for (let reg in mBaseRegs)
		{
			if (ContainsRecurrenceOf(reg, loop))
				return false;
		}
		return true;
	}

	public void Canonicalize(Loop loop)
	{
		if (IsCanonical(loop))
			return;
		if (mBaseRegs.IsEmpty)
		{
			// No base reg? Use scale reg with scale = 1 as such.
			mBaseRegs.Add(mScaledReg);
			mScale = 0;
			mScaledReg = null;
			return;
		}
		// Keep the invariant sum in BaseRegs and one of the variant sum in ScaledReg.
		if (mScaledReg == null)
		{
			mScaledReg = mBaseRegs.PopBack();
			mScale = 1;
		}
		if (ContainsRecurrenceOf(mScaledReg, loop))
			return;
		for (var reg in ref mBaseRegs)
		{
			if (!ContainsRecurrenceOf(reg, loop))
				continue;
			Swap!(mScaledReg, reg);
			break;
		}
	}

	/// Get rid of the scale in the formula. In other words, this method morphes reg1 + 1*reg2 into reg1 + reg2. Afterwards the
	/// formula may not be in the canonical form.
	public bool Unscale()
	{
		if (mScale != 1)
			return false;
		mScale = 0;
		mBaseRegs.Add(mScaledReg);
		mScaledReg = null;
		return true;
	}

	public bool HasZeroEnd => mUnfoldedOffset.IsZero && mBaseOffset.IsZero && (mBaseRegs.Count == 1) && (mScaledReg == null);

	/// Return the total number of register operands used by this formula. This does not include register uses implied by
	/// non-constant addrec strides.
	public int NumRegs => ((mScaledReg != null) ? 1 : 0) + mBaseRegs.Count;

	/// Return the type of this formula, if it has one, or null otherwise. This type is meaningless except for the bit size.
	public IRType Type => !mBaseRegs.IsEmpty ? mBaseRegs[0].mType : ((mScaledReg != null) ? mScaledReg.mType : mBaseGV?.mType);

	/// The last one takes its place.
	public void DeleteBaseReg(int index) => mBaseRegs.RemoveAtFast(index);

	public bool References(SCEV reg) => (reg == mScaledReg) || mBaseRegs.Contains(reg);

	/// Test whether this formula uses registers which are used by uses other than the use with the given index.
	public bool HasRegsUsedByOthers(int use, RegUseTracker uses)
	{
		if ((mScaledReg != null) && uses.IsUsedByOthers(mScaledReg, use))
			return true;
		for (let reg in mBaseRegs)
		{
			if (uses.IsUsedByOthers(reg, use))
				return true;
		}
		return false;
	}
}

/// Takes expressions apart.
static class LSRExpressions
{
	/// Whether sign extension to the given number of bits leaves the kind of expression as it is.
	static bool IsSExtable(SCEV s, ScalarEvolution se, int bits) => se.GetSignExtendExpr(s, se.Context.GetInt((int32)bits)).mKind == s.mKind;

	/// Return an expression for LHS /s RHS, if it can be determined and if the remainder is known to be zero, or null
	/// otherwise. If IgnoreSignificantBits is true, expressions like (X * Y) /s Y are simplified to X, ignoring that the
	/// multiplication may overflow, which is useful when the result will be used in a context where the most significant bits
	/// are ignored.
	public static SCEV GetExactSDiv(SCEV lhs, SCEV rhs, ScalarEvolution se, bool ignoreSignificantBits = false)
	{
		// Handle the trivial case, which works for any SCEV type.
		if (lhs == rhs)
			return se.GetConstant(lhs.mType, 1);
		let divisor = rhs as SCEVConstant;
		if (divisor != null)
		{
			// Handle x /s -1 as x * -1, to give ScalarEvolution a chance to do some folding.
			if (divisor.IsAllOnesValue)
				return lhs.mType.IsPointer ? null : se.GetMulExpr(lhs, divisor);
			if (divisor.IsOne)
				return lhs;
		}
		if (let constant = lhs as SCEVConstant)
		{
			if (divisor == null)
				return null;
			let a = constant.mValue.mValue;
			let b = divisor.mValue.mValue;
			return a.SRem(b).IsZero ? se.GetConstant(a.SDiv(b)) : null;
		}

		let bits = (int)se.GetTypeSizeInBits(lhs.mType);
		// Distribute the sdiv over addrec operands, if the addrec doesn't overflow.
		if (let recurrence = lhs as SCEVAddRecExpr)
		{
			if ((!ignoreSignificantBits && !IsSExtable(lhs, se, bits + 1)) || !recurrence.IsAffine)
				return null;
			let step = GetExactSDiv(recurrence.mOperands[1], rhs, se, ignoreSignificantBits);
			if (step == null)
				return null;
			let start = GetExactSDiv(recurrence.mOperands[0], rhs, se, ignoreSignificantBits);
			if (start == null)
				return null;
			return se.GetAddRecExpr(start, step, recurrence.mLoop, .AnyWrap);
		}
		// Distribute the sdiv over add operands, if the add doesn't overflow.
		if (lhs is SCEVAddExpr)
		{
			if (!ignoreSignificantBits && !IsSExtable(lhs, se, bits + 1))
				return null;
			let operands = scope List<SCEV>();
			for (let operand in lhs.mOperands)
			{
				let quotient = GetExactSDiv(operand, rhs, se, ignoreSignificantBits);
				if (quotient == null)
					return null;
				operands.Add(quotient);
			}
			return se.GetAddExpr(operands);
		}
		// Check for a multiply operand that we can pull RHS out of.
		if (lhs is SCEVMulExpr)
		{
			if (!ignoreSignificantBits && !IsSExtable(lhs, se, bits * lhs.mOperands.Length))
				return null;
			// Handle special case C1*X*Y /s C2*X*Y.
			if ((rhs is SCEVMulExpr) && (ignoreSignificantBits || IsSExtable(rhs, se, (int)se.GetTypeSizeInBits(rhs.mType) * rhs.mOperands.Length)))
			{
				if ((lhs.mOperands[0] is SCEVConstant) && (rhs.mOperands[0] is SCEVConstant) && (lhs.mOperands.Length == rhs.mOperands.Length))
				{
					bool isSame = true;
					for (int i = 1; i < lhs.mOperands.Length; i++)
						isSame &= lhs.mOperands[i] == rhs.mOperands[i];
					if (isSame)
						return GetExactSDiv(lhs.mOperands[0], rhs.mOperands[0], se, ignoreSignificantBits);
				}
			}
			let operands = scope List<SCEV>();
			bool found = false;
			for (var operand in lhs.mOperands)
			{
				if (!found)
				{
					let quotient = GetExactSDiv(operand, rhs, se, ignoreSignificantBits);
					if (quotient != null)
					{
						operand = quotient;
						found = true;
					}
				}
				operands.Add(operand);
			}
			return found ? se.GetMulExpr(operands) : null;
		}
		return null;
	}

	/// If S involves the addition of a constant integer value, return that integer value, and mutate S to point to a new SCEV
	/// with that value excluded.
	public static Immediate ExtractImmediate(ref SCEV s, ScalarEvolution se)
	{
		if (let constant = s as SCEVConstant)
		{
			if (constant.mValue.mValue.SignificantBits > 64)
				return .Zero;
			s = se.GetConstant(s.mType, 0);
			return .(constant.mValue.mValue.SExtValue);
		}
		if ((s is SCEVAddExpr) || (s is SCEVAddRecExpr))
		{
			let operands = scope List<SCEV>()..AddRange(s.mOperands);
			let result = ExtractImmediate(ref operands[0], se);
			if (!result.IsZero)
				s = Rebuild(s, operands, se);
			return result;
		}
		if ((s is SCEVMulExpr) && (s.mOperands.Length == 2) && (s.mOperands[0] is SCEVConstant) && (s.mOperands[1] is SCEVVScale))
		{
			let factor = ((SCEVConstant)s.mOperands[0]).mValue.mValue.SExtValue;
			s = se.GetConstant(s.mType, 0);
			return .(factor, true);
		}
		return .Zero;
	}

	static SCEV Rebuild(SCEV s, List<SCEV> operands, ScalarEvolution se) =>
		(s is SCEVAddExpr) ? se.GetAddExpr(operands) : se.GetAddRecExpr(operands, ((SCEVAddRecExpr)s).mLoop, .AnyWrap);

	/// If S involves the addition of a GlobalValue address, return that symbol, and mutate S to point to a new SCEV with that
	/// value excluded.
	public static GlobalValue ExtractSymbol(ref SCEV s, ScalarEvolution se)
	{
		if (let unknown = s as SCEVUnknown)
		{
			if (let global = unknown.mValue as GlobalValue)
			{
				s = se.GetConstant(global.mType, 0);
				return global;
			}
			return null;
		}
		if (!(s is SCEVAddExpr) && !(s is SCEVAddRecExpr))
			return null;
		let operands = scope List<SCEV>()..AddRange(s.mOperands);
		let result = ExtractSymbol(ref operands[(s is SCEVAddExpr) ? operands.Count - 1 : 0], se);
		if (result != null)
			s = Rebuild(s, operands, se);
		return result;
	}

	/// Return true if this AddRec is already a phi in its loop.
	public static bool IsExistingPhi(SCEVAddRecExpr s, ScalarEvolution se)
	{
		for (let phi in s.mLoop.Header.Phis)
		{
			if (se.IsSCEVable(phi.mType) && (se.GetEffectiveSCEVType(phi.mType) == se.GetEffectiveSCEVType(s.mType)) && (se.GetSCEV(phi) == s))
				return true;
		}
		return false;
	}

	/// Check if expanding this expression is likely to incur significant cost. This is tricky because SCEV doesn't track which
	/// expressions are actually computed by the current IR.
	///
	/// We currently allow expansion of IV increments that involve adds, multiplication by constants, and AddRecs from existing
	/// phis.
	public static bool IsHighCostExpansion(SCEV s, HashSet<SCEV> processed, ScalarEvolution se)
	{
		switch (s.mKind)
		{
		case .Unknown, .Constant, .VScale: return false;
		case .Truncate, .ZeroExtend, .SignExtend: return IsHighCostExpansion(s.mOperands[0], processed, se);
		default:
		}
		if (!processed.Add(s))
			return false;
		if (s is SCEVAddExpr)
		{
			for (let operand in s.mOperands)
			{
				if (IsHighCostExpansion(operand, processed, se))
					return true;
			}
			return false;
		}
		if ((s is SCEVMulExpr) && (s.mOperands.Length == 2))
		{
			// Multiplication by a constant is ok
			if (s.mOperands[0] is SCEVConstant)
				return IsHighCostExpansion(s.mOperands[1], processed, se);
			// If we have the value of one operand, check if an existing multiplication already generates this expression.
			if (let unknown = s.mOperands[1] as SCEVUnknown)
			{
				for (let use in unknown.mValue.Uses)
				{
					let inst = use.mUser as Instruction;
					if ((inst != null) && (inst.mOpcode == .Mul) && se.IsSCEVable(inst.mType))
						return se.GetSCEV(inst) == s;
				}
			}
		}
		if (let recurrence = s as SCEVAddRecExpr)
		{
			if (IsExistingPhi(recurrence, se))
				return false;
		}
		// Fow now, consider any other type of expression (div/mul/min/max) high cost.
		return true;
	}
}
