// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/ScalarEvolution.cpp (proofs of comparisons)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.Analysis.SCEVPatternMatch;
using static BeefLLVM.Analysis.ValueTracking;
using static BeefLLVM.IR.Algorithms;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Analysis;

extension ScalarEvolution
{
	public static bool MatchBinarySub(SCEV s, ref SCEV lhs, ref SCEV rhs)
	{
		SCEV op0 = null;
		SCEV op1 = null;
		if (!Match(s, m_scev_Add(m_SCEV(ref op0), m_SCEV(ref op1))))
			return false;
		if (Match(op0, m_scev_Mul(m_scev_AllOnes(), m_SCEV(ref rhs))))
		{
			lhs = op1;
			return true;
		}
		if (Match(op1, m_scev_Mul(m_scev_AllOnes(), m_SCEV(ref rhs))))
		{
			lhs = op0;
			return true;
		}
		return false;
	}

	/// Is MaybeMinMaxExpr an (U|S)(Min|Max) of Candidate and some other values?
	static bool IsMinMaxConsistingOf(SCEVKind kind, SCEV maybeMinMaxExpr, SCEV candidate) =>
		maybeMinMaxExpr.mKind == kind && IsContained(maybeMinMaxExpr.mOperands, candidate);

	static bool IsKnownPredicateViaAddRecStart(ScalarEvolution se, SameSignPredicate pred, SCEV lhs, SCEV rhs)
	{
		// If both sides are affine addrecs for the same loop, with equal
		// steps, and we know the recurrences don't wrap, then we only
		// need to check the predicate on the starting values.
		if (!!pred.IsEquality)
			return false;

		SCEV lStart = null;
		SCEV rStart = null;
		SCEV step = null;
		Loop l = null;
		if ((!Match(lhs, m_scev_AffineAddRec(m_SCEV(ref lStart), m_SCEV(ref step), m_Loop(ref l)))) ||
			(!Match(rhs, m_scev_AffineAddRec(m_SCEV(ref rStart), m_scev_Deferred(ref step), m_SpecificLoop(l)))))
			return false;
		let lar = (SCEVAddRecExpr)lhs;
		let rar = (SCEVAddRecExpr)rhs;
		SCEVFlags nw = pred.IsSigned ? SCEVFlags.NSW : SCEVFlags.NUW;
		if ((lar.GetFlags(nw) == .AnyWrap) || (rar.GetFlags(nw) == .AnyWrap))
			return false;

		return se.IsKnownPredicate(pred, lStart, rStart);
	}

	/// Is LHS `Pred` RHS true on the virtue of LHS or RHS being a Min or Max
	/// expression?
	static bool IsKnownPredicateViaMinOrMax(ScalarEvolution se, SameSignPredicate pred, SCEV lhs, SCEV rhs)
	{
		var lhs;
		var rhs;
		switch (pred.mPredicate)
		{
		case .ISGE:
			Swap!(lhs, rhs);
			fallthrough;
		case .ISLE:
			return IsMinMaxConsistingOf(.SMin, lhs, rhs) || IsMinMaxConsistingOf(.SMax, rhs, lhs);
		// min(A, ...) <= A
		// A <= max(A, ...)
		case .IUGE:
			Swap!(lhs, rhs);
			fallthrough;
		case .IULE:
			return IsMinMaxConsistingOf(.UMin, lhs, rhs) || IsMinMaxConsistingOf(.UMax, rhs, lhs);
		default:
			return false;
		}
	}

	static bool IsKnownPredicateExtendIdiom(SameSignPredicate pred, SCEV lhs, SCEV rhs)
	{
		var lhs;
		var rhs;
		// zext x u<= sext x, sext x s<= zext x
		SCEV op = null;
		switch (pred.mPredicate)
		{
		case .ISGE:
			Swap!(lhs, rhs);
			fallthrough;
		case .ISLE:
			// If operand >=s 0 then ZExt == SExt. If operand <s 0 then SExt <s ZExt.
			return Match(lhs, m_scev_SExt(m_SCEV(ref op))) && Match(rhs, m_scev_ZExt(m_scev_Deferred(ref op)));
		case .IUGE:
			Swap!(lhs, rhs);
			fallthrough;
		case .IULE:
			// If operand >=u 0 then ZExt == SExt.  If operand <u 0 then ZExt <u SExt.
			return Match(lhs, m_scev_ZExt(m_SCEV(ref op))) && Match(rhs, m_scev_SExt(m_scev_Deferred(ref op)));
		default:
			return false;
		}
		Runtime.FatalError("unhandled case");
	}

	/// Simplify LHS and RHS in a comparison with predicate Pred. Return true
	/// iff any changes were made. If the operands are provably equal or
	/// unequal, LHS and RHS are set to the same value and Pred is set to either
	/// ICMP_EQ or ICMP_NE.
	public bool SimplifyICmpOperands(ref SameSignPredicate pred, ref SCEV lhs, ref SCEV rhs, int depth = 0)
	{
		bool changed = false;
		// Simplifies ICMP to trivial true or false by turning it into '0 == 0' or
		// '0 != 0'.
		bool TrivialCase(bool triviallyTrue)
		{
			rhs = GetConstant(ConstantInt.False(this.Context));
			lhs = rhs;
			pred = SameSignPredicate(triviallyTrue ? CmpPredicate.IEQ : CmpPredicate.INE);
			return true;
		}
		// If we hit the max recursion limit bail out.
		if (depth >= 3)
			return false;

		SCEV newLHS = null;
		SCEV newRHS = null;
		if (Match(lhs, m_scev_c_Mul(m_SCEV(ref newLHS), m_SCEVVScale())) && Match(rhs, m_scev_c_Mul(m_SCEV(ref newRHS), m_SCEVVScale())))
		{
			let lMul = (SCEVMulExpr)lhs;
			let rMul = (SCEVMulExpr)rhs;

			// (X * vscale) pred (Y * vscale) ==> X pred Y
			//     when both multiples are NSW.
			// (X * vscale) uicmp/eq/ne (Y * vscale) ==> X uicmp/eq/ne Y
			//     when both multiples are NUW.
			if ((lMul.HasFlag(.NSW) && rMul.HasFlag(.NSW)) || (lMul.HasFlag(.NUW) && rMul.HasFlag(.NUW) && !pred.IsSigned))
			{
				lhs = newLHS;
				rhs = newRHS;
				changed = true;
			}
		}

		// Canonicalize a constant to the right side.
		if (let lhsc = lhs as SCEVConstant)
		{
			// Check for both operands constant.
			if (let rhsc = rhs as SCEVConstant)
			{
				if (!CmpInst.Compare(lhsc.mValue.mValue, rhsc.mValue.mValue, pred))
					return TrivialCase(false);
				return TrivialCase(true);
			}
			// Otherwise swap the operands to put the constant on the right.
			Swap!(lhs, rhs);
			pred = pred.Swapped;
			changed = true;
		}

		// If we're comparing an addrec with a value which is loop-invariant in the
		// addrec's loop, put the addrec on the left. Also make a dominance check,
		// as both operands could be addrecs loop-invariant in each other's loop.
		if (let ar = rhs as SCEVAddRecExpr)
		{
			let l = ar.mLoop;
			if (IsLoopInvariant(lhs, l) && ProperlyDominates(lhs, l.Header))
			{
				Swap!(lhs, rhs);
				pred = pred.Swapped;
				changed = true;
			}
		}

		// If there's a constant operand, canonicalize comparisons with boundary
		// cases, and canonicalize *-or-equal comparisons to regular comparisons.
		if (let rc = rhs as SCEVConstant)
		{
			let ra = rc.mValue.mValue;

			bool simplifiedByConstantRange = false;

			if (!pred.IsEquality)
			{
				let exactCR = ConstantRange.MakeExactICmpRegion(pred, ra);
				if (exactCR.IsFullSet)
					return TrivialCase(true);
				if (exactCR.IsEmptySet)
					return TrivialCase(false);

				APInt newRHS = default;
				CmpPredicate newPred = default;
				if (exactCR.GetEquivalentICmp(ref newPred, ref newRHS) && newPred.IsEquality)
				{
					// We were able to convert an inequality to an equality.
					pred = SameSignPredicate(newPred);
					rhs = GetConstant(newRHS);
					simplifiedByConstantRange = true;
					changed = simplifiedByConstantRange;
				}
			}

			if (!simplifiedByConstantRange)
			{
				switch (pred.mPredicate)
				{
				case .IEQ, .INE:
					// Fold ((-1) * %a) + %b == 0 (equivalent to %b-%a == 0) into %a == %b.
					if (ra.IsZero && MatchBinarySub(lhs, ref lhs, ref rhs))
						changed = true;
				// The "Should have been caught earlier!" messages refer to the fact
				// that the ExactCR.isFullSet() or ExactCR.isEmptySet() check above
				// should have fired on the corresponding cases, and canonicalized the
				// check to trivial case.
				case .IUGE:
					pred = .IUGT;
					rhs = GetConstant(ra - APInt(ra.Width, 1));
					changed = true;
				case .IULE:
					pred = .IULT;
					rhs = GetConstant(ra + APInt(ra.Width, 1));
					changed = true;
				case .ISGE:
					pred = .ISGT;
					rhs = GetConstant(ra - APInt(ra.Width, 1));
					changed = true;
				case .ISLE:
					pred = .ISLT;
					rhs = GetConstant(ra + APInt(ra.Width, 1));
					changed = true;
				default:
					break;
				}
			}
		}

		// Check for obvious equality.
		if (HasSameValue(lhs, rhs))
		{
			if (pred.IsTrueWhenEqual)
				return TrivialCase(true);
			if (pred.IsFalseWhenEqual)
				return TrivialCase(false);
		}

		// If possible, canonicalize GE/LE comparisons to GT/LT comparisons, by
		// adding or subtracting 1 from one of the operands.
		switch (pred.mPredicate)
		{
		case .ISLE:
			if (!GetSignedRangeMax(rhs).IsSignedMax)
			{
				rhs = GetAddExpr(GetConstant(rhs.mType, 1, true), rhs, .NSW);
				pred = .ISLT;
				changed = true;
			}
			else if (!GetSignedRangeMin(lhs).IsSignedMin)
			{
				lhs = GetAddExpr(GetConstant(rhs.mType, (uint64)(-1), true), lhs, .NSW);
				pred = .ISLT;
				changed = true;
			}
		case .ISGE:
			if (!GetSignedRangeMin(rhs).IsSignedMin)
			{
				rhs = GetAddExpr(GetConstant(rhs.mType, (uint64)(-1), true), rhs, .NSW);
				pred = .ISGT;
				changed = true;
			}
			else if (!GetSignedRangeMax(lhs).IsSignedMax)
			{
				lhs = GetAddExpr(GetConstant(rhs.mType, 1, true), lhs, .NSW);
				pred = .ISGT;
				changed = true;
			}
		case .IULE:
			if (!GetUnsignedRangeMax(rhs).IsAllOnes)
			{
				rhs = GetAddExpr(GetConstant(rhs.mType, 1, true), rhs, .NUW);
				pred = .IULT;
				changed = true;
			}
			else if (!GetUnsignedRangeMin(lhs).IsZero)
			{
				lhs = GetAddExpr(GetConstant(rhs.mType, (uint64)(-1), true), lhs);
				pred = .IULT;
				changed = true;
			}
		case .IUGE:
			// If RHS is an op we can fold the -1, try that first.
			// Otherwise prefer LHS to preserve the nuw flag.
			if (((rhs is SCEVConstant) ||
				(((rhs is SCEVAddExpr) || (rhs is SCEVAddRecExpr)) && (((SCEVNAryExpr)rhs).mOperands[0] is SCEVConstant))) &&
				(!GetUnsignedRangeMin(rhs).IsZero))
			{
				rhs = GetAddExpr(GetConstant(rhs.mType, (uint64)(-1), true), rhs);
				pred = .IUGT;
				changed = true;
			}
			else if (!GetUnsignedRangeMax(lhs).IsAllOnes)
			{
				lhs = GetAddExpr(GetConstant(rhs.mType, 1, true), lhs, .NUW);
				pred = .IUGT;
				changed = true;
			}
			else if (!GetUnsignedRangeMin(rhs).IsZero)
			{
				rhs = GetAddExpr(GetConstant(rhs.mType, (uint64)(-1), true), rhs);
				pred = .IUGT;
				changed = true;
			}
		default:
			break;
		}

		// TODO: More simplifications are possible here.
		// Recursively simplify until we either hit a recursion limit or nothing
		// changes.
		if (changed)
			SimplifyICmpOperands(ref pred, ref lhs, ref rhs, depth + 1);

		return changed;
	}

	/// Test if the given expression is known to be negative.
	public bool IsKnownNegative(SCEV s)
	{
		return GetSignedRangeMax(s).IsNegative;
	}

	/// Test if the given expression is known to be positive.
	public bool IsKnownPositive(SCEV s)
	{
		return GetSignedRangeMin(s).IsStrictlyPositive;
	}

	/// Test if the given expression is known to be non-negative.
	public bool IsKnownNonNegative(SCEV s)
	{
		return !GetSignedRangeMin(s).IsNegative;
	}

	/// Test if the given expression is known to be non-positive.
	public bool IsKnownNonPositive(SCEV s)
	{
		return !GetSignedRangeMax(s).IsStrictlyPositive;
	}

	/// Test if the given expression is known to be non-zero.
	public bool IsKnownNonZero(SCEV s)
	{
		// Query push down for cases where the unsigned range is
		// less than sufficient.
		if (let sExt = s as SCEVSignExtendExpr)
			return IsKnownNonZero(sExt.mOperands[0]);
		return !GetUnsignedRangeMin(s).IsValue(0);
	}

	/// Test if the given expression is known to be a power of 2.  OrNegative
	/// allows matching negative power of 2s, and OrZero allows matching 0.
	public bool IsKnownToBeAPowerOfTwo(SCEV s, bool orZero = false, bool orNegative = false)
	{
		bool NonRecursive(SCEV s)
		{
			if (let c = s as SCEVConstant)
				return c.mValue.mValue.IsPowerOf2 || (orNegative && c.mValue.mValue.IsNegatedPowerOf2);

			// The vscale_range indicates vscale is a power-of-two.
			return (s is SCEVVScale) && mFunc.HasFnAttribute(.VScaleRange);
		}

		if (NonRecursive(s))
			return true;

		let mul = s as SCEVMulExpr;
		if (mul == null)
			return false;
		for (let op in mul.mOperands)
		{
			if (!NonRecursive(op))
				return false;
		}
		return orZero || IsKnownNonZero(s);
	}

	/// Check that \p S is a multiple of \p M. When \p S is an AddRecExpr, \p S is
	/// a multiple of \p M if \p S starts with a multiple of \p M and at every
	/// iteration step \p S only adds multiples of \p M. \p Assumptions records
	/// the runtime predicates under which \p S is a multiple of \p M.
	public bool IsKnownMultipleOf(SCEV s, uint64 m, List<SCEVPredicate> assumptions)
	{
		if (m == 0)
			return false;
		if (m == 1)
			return true;

		// Recursively check AddRec operands. An AddRecExpr S is a multiple of M if S
		// starts with a multiple of M and at every iteration step S only adds
		// multiples of M.
		if (let addRec = s as SCEVAddRecExpr)
			return IsKnownMultipleOf(addRec.mOperands[0], m, assumptions) && IsKnownMultipleOf(addRec.GetStepRecurrence(this), m, assumptions);

		// For a constant, check that "S % M == 0".
		if (let cst = s as SCEVConstant)
		{
			let c = cst.mValue.mValue;
			return c.URem(m) == 0;
		}

		// TODO: Also check other SCEV expressions, i.e., SCEVAddRecExpr, etc.
		// Basic tests have failed.
		// Check "S % M == 0" at compile time and record runtime Assumptions.
		let sTy = s.mType.AsInteger;
		let smodM = GetURemExpr(s, GetConstant(sTy, m));
		let zero = GetZero(sTy);

		// Check whether "S % M == 0" is known at compile time.
		if (IsKnownPredicate(.IEQ, smodM, zero))
			return true;

		// Check whether "S % M != 0" is known at compile time.
		if (IsKnownPredicate(.INE, smodM, zero))
			return false;

		let p = GetComparePredicate(.IEQ, smodM, zero);

		// Detect redundant predicates.
		for (let a in assumptions)
		{
			if (a.Implies(p, this))
				return true;
		}

		// Only record non-redundant predicates.
		assumptions.Add(p);
		return true;
	}

	/// Return true if we know that S1 and S2 must have the same sign.
	public bool HaveSameSign(SCEV s1, SCEV s2)
	{
		return (IsKnownNonNegative(s1) && IsKnownNonNegative(s2)) || (IsKnownNegative(s1) && IsKnownNegative(s2));
	}

	/// Splits SCEV expression \p S into two SCEVs. One of them is obtained from
	/// \p S by substitution of all AddRec sub-expression related to loop \p L
	/// with initial value of that SCEV. The second is obtained from \p S by
	/// substitution of all AddRec sub-expressions related to loop \p L with post
	/// increment of this AddRec in the loop \p L. In both cases all other AddRec
	/// sub-expressions (not related to \p L) remain the same.
	/// If the \p S contains non-invariant unknown SCEV the function returns
	/// CouldNotCompute SCEV in both values of std::pair.
	/// For example, for SCEV S={0, +, 1}<L1> + {0, +, 1}<L2> and loop L=L1
	/// the function returns pair:
	/// first = {0, +, 1}<L2>
	/// second = {1, +, 1}<L1> + {0, +, 1}<L2>
	/// We can see that for the first AddRec sub-expression it was replaced with
	/// 0 (initial value) for the first element and to {1, +, 1}<L1> (post
	/// increment value) for the second one. In both cases AddRec expression
	/// related to L2 remains the same.
	public (SCEV, SCEV) SplitIntoInitAndPostInc(Loop l, SCEV s)
	{
		// Compute SCEV on entry of loop L.
		var start = SCEVInitRewriter.Rewrite(s, l, this);
		if (start == CouldNotCompute)
			return (start, start);
		// Compute post increment SCEV for loop L.
		var postInc = SCEVPostIncRewriter.Rewrite(s, l, this);
		return (start, postInc);
	}

	/// We'd like to check the predicate on every iteration of the most dominated
	/// loop between loops used in LHS and RHS.
	/// To do this we use the following list of steps:
	/// 1. Collect set S all loops on which either LHS or RHS depend.
	/// 2. If S is non-empty
	/// a. Let PD be the element of S which is dominated by all other elements.
	/// b. Let E(LHS) be value of LHS on entry of PD.
	///    To get E(LHS), we should just take LHS and replace all AddRecs that are
	///    attached to PD on with their entry values.
	///    Define E(RHS) in the same way.
	/// c. Let B(LHS) be value of L on backedge of PD.
	///    To get B(LHS), we should just take LHS and replace all AddRecs that are
	///    attached to PD on with their backedge values.
	///    Define B(RHS) in the same way.
	/// d. Note that E(LHS) and E(RHS) are automatically available on entry of PD,
	///    so we can assert on that.
	/// e. Return true if isLoopEntryGuardedByCond(Pred, E(LHS), E(RHS)) &&
	///                   isLoopBackedgeGuardedByCond(Pred, B(LHS), B(RHS))
	public bool IsKnownViaInduction(SameSignPredicate pred, SCEV lhs, SCEV rhs)
	{
		// First collect all loops.
		let loopsUsed = scope HashSet<Loop>();
		GetUsedLoops(lhs, loopsUsed);
		GetUsedLoops(rhs, loopsUsed);

		if (loopsUsed.IsEmpty)
			return false;

		// Domination relationship must be a linear order on collected loops.
		Loop mdl = null;
		for (let l in loopsUsed)
		{
			if (mdl == null || mTree.ProperlyDominates(mdl.Header, l.Header))
				mdl = l;
		}

		// Get init and post increment value for LHS.
		let splitLHS = SplitIntoInitAndPostInc(mdl, lhs);
		// if LHS contains unknown non-invariant SCEV then bail out.
		if (splitLHS.0 == CouldNotCompute)
			return false;
		// Get init and post increment value for RHS.
		let splitRHS = SplitIntoInitAndPostInc(mdl, rhs);
		// if RHS contains unknown non-invariant SCEV then bail out.
		if (splitRHS.0 == CouldNotCompute)
			return false;
		// It is possible that init SCEV contains an invariant load but it does
		// not dominate MDL and is not available at MDL loop entry, so we should
		// check it here.
		if (!IsAvailableAtLoopEntry(splitLHS.0, mdl) || !IsAvailableAtLoopEntry(splitRHS.0, mdl))
			return false;

		// It seems backedge guard check is faster than entry one so in some cases
		// it can speed up whole estimation by short circuit
		return IsLoopBackedgeGuardedByCond(mdl, pred, splitLHS.1, splitRHS.1) && IsLoopEntryGuardedByCond(mdl, pred, splitLHS.0, splitRHS.0);
	}

	/// Test if the given expression is known to satisfy the condition described
	/// by Pred, LHS, and RHS.
	public bool IsKnownPredicate(SameSignPredicate pred, SCEV lhs, SCEV rhs)
	{
		var pred;
		var lhs;
		var rhs;
		// Canonicalize the inputs first.
		SimplifyICmpOperands(ref pred, ref lhs, ref rhs);

		if (IsKnownViaInduction(pred, lhs, rhs))
			return true;

		if (IsKnownPredicateViaSplitting(pred, lhs, rhs))
			return true;

		// Otherwise see what can be done with some simple reasoning.
		return IsKnownViaNonRecursiveReasoning(pred, lhs, rhs);
	}

	/// Check whether the condition described by Pred, LHS, and RHS is true or
	/// false. If we know it, return the evaluation of this condition. If neither
	/// is proved, return std::nullopt.
	public bool? EvaluatePredicate(SameSignPredicate pred, SCEV lhs, SCEV rhs)
	{
		if (IsKnownPredicate(pred, lhs, rhs))
			return true;
		if (IsKnownPredicate(pred.Inverse, lhs, rhs))
			return false;
		return null;
	}

	/// Test if the given expression is known to satisfy the condition described
	/// by Pred, LHS, and RHS in the given Context.
	public bool IsKnownPredicateAt(SameSignPredicate pred, SCEV lhs, SCEV rhs, Instruction ctxI)
	{
		// TODO: Analyze guards and assumes from Context's block.
		return IsKnownPredicate(pred, lhs, rhs) || IsBasicBlockEntryGuardedByCond(ctxI.mParent, pred, lhs, rhs);
	}

	/// Check whether the condition described by Pred, LHS, and RHS is true or
	/// false in the given \p Context. If we know it, return the evaluation of
	/// this condition. If neither is proved, return std::nullopt.
	public bool? EvaluatePredicateAt(SameSignPredicate pred, SCEV lhs, SCEV rhs, Instruction ctxI)
	{
		bool? knownWithoutContext = EvaluatePredicate(pred, lhs, rhs);
		if (knownWithoutContext.HasValue)
			return knownWithoutContext;

		if (IsBasicBlockEntryGuardedByCond(ctxI.mParent, pred, lhs, rhs))
			return true;
		if (IsBasicBlockEntryGuardedByCond(ctxI.mParent, pred.Inverse, lhs, rhs))
			return false;
		return null;
	}

	/// Test if the condition described by Pred, LHS, RHS is known to be true on
	/// every iteration of the loop of the recurrency LHS.
	public bool IsKnownOnEveryIteration(SameSignPredicate pred, SCEVAddRecExpr lhs, SCEV rhs)
	{
		let l = lhs.mLoop;
		return IsLoopEntryGuardedByCond(l, pred, lhs.mOperands[0], rhs) && IsLoopBackedgeGuardedByCond(l, pred, lhs.GetPostIncExpr(this), rhs);
	}

	/// If, for all loop invariant X, the predicate "LHS `Pred` X" is
	/// monotonically increasing or decreasing, returns
	/// Some(MonotonicallyIncreasing) and Some(MonotonicallyDecreasing)
	/// respectively. If we could not prove either of these facts, returns
	/// std::nullopt.
	public MonotonicPredicateType? GetMonotonicPredicateType(SCEVAddRecExpr lhs, CmpPredicate pred)
	{
		MonotonicPredicateType? result = GetMonotonicPredicateTypeImpl(lhs, pred);

		// Verify an invariant: inverting the predicate should turn a monotonically
		// increasing change to a monotonically decreasing one, and vice versa.
		return result;
	}

	public MonotonicPredicateType? GetMonotonicPredicateTypeImpl(SCEVAddRecExpr lhs, CmpPredicate pred)
	{
		// A zero step value for LHS means the induction variable is essentially a
		// loop invariant value. We don't really depend on the predicate actually
		// flipping from false to true (for increasing predicates, and the other way
		// around for decreasing predicates), all we care about is that *if* the
		// predicate changes then it only changes from false to true.
		//
		// A zero step value in itself is not very useful, but there may be places
		// where SCEV can prove X >= 0 but not prove X > 0, so it is helpful to be
		// as general as possible.
		// Only handle LE/LT/GE/GT predicates.
		if (!!pred.IsEquality)
			return null;

		bool isGreater = pred.IsGE || pred.IsGT;

		// Check that AR does not wrap.
		if (pred.IsUnsigned)
		{
			if (!lhs.HasFlag(.NUW))
				return null;
			return isGreater ? MonotonicPredicateType.MonotonicallyIncreasing : MonotonicPredicateType.MonotonicallyDecreasing;
		}
		if (!lhs.HasFlag(.NSW))
			return null;

		let step = lhs.GetStepRecurrence(this);

		if (IsKnownNonNegative(step))
			return isGreater ? MonotonicPredicateType.MonotonicallyIncreasing : MonotonicPredicateType.MonotonicallyDecreasing;

		if (IsKnownNonPositive(step))
			return (!isGreater) ? MonotonicPredicateType.MonotonicallyIncreasing : MonotonicPredicateType.MonotonicallyDecreasing;

		return null;
	}

	/// If the result of the predicate LHS `Pred` RHS is loop invariant with
	/// respect to L, return a LoopInvariantPredicate with LHS and RHS being
	/// invariants, available at L's entry. Otherwise, return std::nullopt.
	public LoopInvariantPredicate? GetLoopInvariantPredicate(SameSignPredicate pred, SCEV lhs, SCEV rhs, Loop l, Instruction ctxI = null)
	{
		var pred;
		var lhs;
		var rhs;
		// If there is a loop-invariant, force it into the RHS, otherwise bail out.
		if (!IsLoopInvariant(rhs, l))
		{
			if (!IsLoopInvariant(lhs, l))
				return null;

			Swap!(lhs, rhs);
			pred = pred.Swapped;
		}

		let arLHS = lhs as SCEVAddRecExpr;
		if (arLHS == null || arLHS.mLoop != l)
			return null;

		MonotonicPredicateType? monotonicType = GetMonotonicPredicateType(arLHS, pred);
		if (!monotonicType.HasValue)
			return null;
		// If the predicate "ArLHS `Pred` RHS" monotonically increases from false to
		// true as the loop iterates, and the backedge is control dependent on
		// "ArLHS `Pred` RHS" == true then we can reason as follows:
		//
		//   * if the predicate was false in the first iteration then the predicate
		//     is never evaluated again, since the loop exits without taking the
		//     backedge.
		//   * if the predicate was true in the first iteration then it will
		//     continue to be true for all future iterations since it is
		//     monotonically increasing.
		//
		// For both the above possibilities, we can replace the loop varying
		// predicate with its value on the first iteration of the loop (which is
		// loop invariant).
		//
		// A similar reasoning applies for a monotonically decreasing predicate, by
		// replacing true with false and false with true in the above two bullets.
		bool increasing = monotonicType.Value == .MonotonicallyIncreasing;
		let p = increasing ? pred : pred.Inverse;

		if (IsLoopBackedgeGuardedByCond(l, p, lhs, rhs))
			return LoopInvariantPredicate(pred, arLHS.mOperands[0], rhs);

		if (ctxI == null)
			return null;
		// Try to prove via context.
		// TODO: Support other cases.
		switch (pred.mPredicate)
		{
		case .IULE, .IULT:
			// Given preconditions
			// (1) ArLHS does not cross the border of positive and negative parts of
			//     range because of:
			//     - Positive step; (TODO: lift this limitation)
			//     - nuw - does not cross zero boundary;
			//     - nsw - does not cross SINT_MAX boundary;
			// (2) ArLHS <s RHS
			// (3) RHS >=s 0
			// we can replace the loop variant ArLHS <u RHS condition with loop
			// invariant Start(ArLHS) <u RHS.
			//
			// Because of (1) there are two options:
			// - ArLHS is always negative. It means that ArLHS <u RHS is always false;
			// - ArLHS is always non-negative. Because of (3) RHS is also non-negative.
			//   It means that ArLHS <s RHS <=> ArLHS <u RHS.
			//   Because of (2) ArLHS <u RHS is trivially true.
			// All together it means that ArLHS <u RHS <=> Start(ArLHS) >=s 0.
			// We can strengthen this to Start(ArLHS) <u RHS.
			CmpPredicate signFlippedPred = pred.FlippedSignedness;
			if (arLHS.HasFlag(.NSW) && arLHS.IsAffine && IsKnownPositive(arLHS.GetStepRecurrence(this)) && IsKnownNonNegative(rhs) &&
				IsKnownPredicateAt(SameSignPredicate(signFlippedPred), arLHS, rhs, ctxI))
				return LoopInvariantPredicate(pred, arLHS.mOperands[0], rhs);
			fallthrough;
		default:
			break;
		}

		return null;
	}

	/// If the result of the predicate LHS `Pred` RHS is loop invariant with
	/// respect to L at given Context during at least first MaxIter iterations,
	/// return a LoopInvariantPredicate with LHS and RHS being invariants,
	/// available at L's entry. Otherwise, return std::nullopt. The predicate
	/// should be the loop's exit condition.
	public LoopInvariantPredicate? GetLoopInvariantExitCondDuringFirstIterations(SameSignPredicate pred, SCEV lhs, SCEV rhs, Loop l,
		Instruction ctxI, SCEV maxIter)
	{
		if (let lip = GetLoopInvariantExitCondDuringFirstIterationsImpl(pred, lhs, rhs, l, ctxI, maxIter))
			return lip;
		if (let uMin = maxIter as SCEVUMinExpr)
		{
			// Number of iterations expressed as UMIN isn't always great for expressing
			// the value on the last iteration. If the straightforward approach didn't
			// work, try the following trick: if the a predicate is invariant for X, it
			// is also invariant for umin(X, ...). So try to find something that works
			// among subexpressions of MaxIter expressed as umin.
			for (let op in uMin.mOperands)
			{
				if (let lip = GetLoopInvariantExitCondDuringFirstIterationsImpl(pred, lhs, rhs, l, ctxI, op))
					return lip;
			}
		}
		return null;
	}

	public LoopInvariantPredicate? GetLoopInvariantExitCondDuringFirstIterationsImpl(SameSignPredicate pred, SCEV lhs, SCEV rhs, Loop l,
		Instruction ctxI, SCEV maxIter)
	{
		var pred;
		var lhs;
		var rhs;

		// Try to prove the following set of facts:
		// - The predicate is monotonic in the iteration space.
		// - If the check does not fail on the 1st iteration:
		//   - No overflow will happen during first MaxIter iterations;
		//   - It will not fail on the MaxIter'th iteration.
		// If the check does fail on the 1st iteration, we leave the loop and no
		// other checks matter.
		// If there is a loop-invariant, force it into the RHS, otherwise bail out.
		if (!IsLoopInvariant(rhs, l))
		{
			if (!IsLoopInvariant(lhs, l))
				return null;

			Swap!(lhs, rhs);
			pred = pred.Swapped;
		}

		let ar = lhs as SCEVAddRecExpr;
		if (ar == null || ar.mLoop != l)
			return null;

		// The predicate must be relational (i.e. <, <=, >=, >).
		if (!!pred.IsEquality)
			return null;

		// TODO: Support steps other than +/- 1.
		let step = ar.GetStepRecurrence(this);
		let one = GetOne(step.mType);
		let minusOne = GetNegativeSCEV(one);
		if (step != one && step != minusOne)
			return null;

		// Type mismatch here means that MaxIter is potentially larger than max
		// unsigned value in start type, which mean we cannot prove no wrap for the
		// indvar.
		if (ar.mType != maxIter.mType)
			return null;

		// Value of IV on suggested last iteration.
		let last = ar.EvaluateAtIteration(maxIter, this);
		// Does it still meet the requirement?
		if (!IsLoopBackedgeGuardedByCond(l, pred, last, rhs))
			return null;
		// Because step is +/- 1 and MaxIter has same type as Start (i.e. it does
		// not exceed max unsigned value of this type), this effectively proves
		// that there is no wrap during the iteration. To prove that there is no
		// signed/unsigned wrap, we need to check that
		// Start <= Last for step = 1 or Start >= Last for step = -1.
		CmpPredicate noOverflowPred = pred.IsSigned ? CmpPredicate.ISLE : CmpPredicate.IULE;
		if (step == minusOne)
			noOverflowPred = SameSignPredicate(noOverflowPred).Swapped;
		let start = ar.mOperands[0];
		if (!IsKnownPredicateAt(SameSignPredicate(noOverflowPred), start, last, ctxI))
			return null;

		// Everything is fine.
		return LoopInvariantPredicate(pred, start, rhs);
	}

	/// Test if the given expression is known to satisfy the condition described
	/// by Pred and the known constant ranges of LHS and RHS.
	public bool IsKnownPredicateViaConstantRanges(SameSignPredicate pred, SCEV lhs, SCEV rhs)
	{
		if (HasSameValue(lhs, rhs))
			return pred.IsTrueWhenEqual;

		bool CheckRange(bool isSigned)
		{
			let rangeLHS = isSigned ? GetSignedRange(lhs) : GetUnsignedRange(lhs);
			let rangeRHS = isSigned ? GetSignedRange(rhs) : GetUnsignedRange(rhs);
			return rangeLHS.Icmp(pred, rangeRHS);
		}

		// The check at the top of the function catches the case where the values are
		// known to be equal.
		if (pred == CmpPredicate.IEQ)
			return false;

		if (pred == CmpPredicate.INE)
		{
			if (CheckRange(true) || CheckRange(false))
				return true;
			let diff = GetMinusSCEV(lhs, rhs);
			return !(diff is SCEVCouldNotCompute) && IsKnownNonZero(diff);
		}

		return CheckRange(pred.IsSigned);
	}

	/// Try to prove the condition described by "LHS Pred RHS" by ruling out
	/// integer overflow.
	///
	/// For instance, this will return true for "A s< (A + C)<nsw>" if C is
	/// positive.
	public bool IsKnownPredicateViaNoOverflow(SameSignPredicate pred, SCEV lhs, SCEV rhs)
	{
		var lhs;
		var rhs;
		// Match X to (A + C1)<ExpectedFlags> and Y to (A + C2)<ExpectedFlags>, where
		// C1 and C2 are constant integers. If either X or Y are not add expressions,
		// consider them as X + 0 and Y + 0 respectively. C1 and C2 are returned via
		// OutC1 and OutC2.
		bool MatchBinaryAddToConst(SCEV x, SCEV y, ref APInt outC1, ref APInt outC2, SCEVFlags expectedFlags)
		{
			SCEV xNonConstOp = null;
			SCEV xConstOp = null;
			SCEV yNonConstOp = null;
			SCEV yConstOp = null;
			SCEVFlags xFlagsPresent = default;
			SCEVFlags yFlagsPresent = default;

			if (!SplitBinaryAdd(x, ref xConstOp, ref xNonConstOp, ref xFlagsPresent))
			{
				xConstOp = GetZero(x.mType);
				xNonConstOp = x;
				xFlagsPresent = expectedFlags;
			}
			if (!(xConstOp is SCEVConstant))
				return false;

			if (!SplitBinaryAdd(y, ref yConstOp, ref yNonConstOp, ref yFlagsPresent))
			{
				yConstOp = GetZero(y.mType);
				yNonConstOp = y;
				yFlagsPresent = expectedFlags;
			}

			if (yNonConstOp != xNonConstOp)
				return false;

			if (!(yConstOp is SCEVConstant))
				return false;

			// When matching ADDs with NUW flags (and unsigned predicates), only the
			// second ADD (with the larger constant) requires NUW.
			if ((yFlagsPresent & expectedFlags) != expectedFlags)
				return false;
			if (expectedFlags != .NUW && ((xFlagsPresent & expectedFlags) != expectedFlags))
				return false;

			outC1 = ((SCEVConstant)xConstOp).mValue.mValue;
			outC2 = ((SCEVConstant)yConstOp).mValue.mValue;

			return true;
		}

		APInt c1 = default;
		APInt c2 = default;

		switch (pred.mPredicate)
		{
		case .ISGE:
			Swap!(lhs, rhs);
			fallthrough;
		case .ISLE:
			// (X + C1)<nsw> s<= (X + C2)<nsw> if C1 s<= C2.
			if (MatchBinaryAddToConst(lhs, rhs, ref c1, ref c2, .NSW) && c1.SLe(c2))
				return true;
		case .ISGT:
			Swap!(lhs, rhs);
			fallthrough;
		case .ISLT:
			// (X + C1)<nsw> s< (X + C2)<nsw> if C1 s< C2.
			if (MatchBinaryAddToConst(lhs, rhs, ref c1, ref c2, .NSW) && c1.SLt(c2))
				return true;
		case .IUGE:
			Swap!(lhs, rhs);
			fallthrough;
		case .IULE:
			// (X + C1) u<= (X + C2)<nuw> for C1 u<= C2.
			if (MatchBinaryAddToConst(lhs, rhs, ref c1, ref c2, .NUW) && c1.ULe(c2))
				return true;
		case .IUGT:
			Swap!(lhs, rhs);
			fallthrough;
		case .IULT:
			// (X + C1) u< (X + C2)<nuw> if C1 u< C2.
			if (MatchBinaryAddToConst(lhs, rhs, ref c1, ref c2, .NUW) && c1.ULt(c2))
				return true;
		default:
			break;
		}

		return false;
	}

	/// Try to split Pred LHS RHS into logical conjunctions (and's) and try to
	/// prove them individually.
	public bool IsKnownPredicateViaSplitting(SameSignPredicate pred, SCEV lhs, SCEV rhs)
	{
		if (pred != CmpPredicate.IULT || mProvingSplitPredicate)
			return false;

		// Allowing arbitrary number of activations of isKnownPredicateViaSplitting on
		// the stack can result in exponential time complexity.
		mProvingSplitPredicate = true;
		defer { mProvingSplitPredicate = false; }

		// If L >= 0 then I `ult` L <=> I >= 0 && I `slt` L
		//
		// To prove L >= 0 we use isKnownNonNegative whereas to prove I >= 0 we use
		// isKnownPredicate.  isKnownPredicate is more powerful, but also more
		// expensive; and using isKnownNonNegative(RHS) is sufficient for most of the
		// interesting cases seen in practice.  We can consider "upgrading" L >= 0 to
		// use isKnownPredicate later if needed.
		return IsKnownNonNegative(rhs) && IsKnownPredicate(.ISGE, lhs, GetZero(lhs.mType)) &&
			IsKnownPredicate(.ISLT, lhs, rhs);
	}

	/// Return true if the condition denoted by \p LHS \p Pred \p RHS is implied
	/// by a call to @llvm.experimental.guard in \p BB.
	public bool IsImpliedViaGuard(BasicBlock bb, SameSignPredicate pred, SCEV lhs, SCEV rhs)
	{
		// No need to even try if we know the module has no guards.
		if (!mHasGuards)
			return false;

		for (var inst = bb.mFirst; inst != null; inst = inst.mNext)
		{
			Value condition = null;
			if (Match(inst, m_Intrinsic(.ExperimentalGuard, m_Value(ref condition))) && IsImpliedCond(pred, lhs, rhs, condition, false))
				return true;
		}
		return false;
	}

	/// isLoopBackedgeGuardedByCond - Test whether the backedge of the loop is
	/// protected by a conditional between LHS and RHS.  This is used to
	/// to eliminate casts.
	public bool IsLoopBackedgeGuardedByCond(Loop l, SameSignPredicate pred, SCEV lhs, SCEV rhs)
	{
		// Interpret a null as meaning no loop, where there is obviously no guard
		// (interprocedural conditions notwithstanding). Do not bother about
		// unreachable loops.
		if (l == null || !mTree.IsReachable(l.Header))
			return true;

		if (IsKnownViaNonRecursiveReasoning(pred, lhs, rhs))
			return true;

		let latch = l.Latch;
		if (latch == null)
			return false;

		let loopContinuePredicate = AsBranchInst(latch.Terminator);
		if (loopContinuePredicate != null && loopContinuePredicate.IsConditional &&
			IsImpliedCond(pred, lhs, rhs, loopContinuePredicate.GetOperand(0), loopContinuePredicate.GetSuccessor(0) != l.Header))
			return true;

		// We don't want more than one activation of the following loops on the stack
		// -- that can lead to O(n!) time complexity.
		if (mWalkingBEDominatingConds)
			return false;

		mWalkingBEDominatingConds = true;
		defer { mWalkingBEDominatingConds = false; }

		// See if we can exploit a trip count to prove the predicate.
		let beTakenInfo = GetBackedgeTakenInfo(l);
		let latchBECount = beTakenInfo.GetExact(latch, this);
		if (latchBECount != CouldNotCompute)
		{
			// We know that Latch branches back to the loop header exactly
			// LatchBECount times.  This means the backdege condition at Latch is
			// equivalent to  "{0,+,1} u< LatchBECount".
			let ty = latchBECount.mType;
			SCEVFlags noWrapFlags = SCEVFlags.NUW | SCEVFlags.NW;
			let loopCounter = GetAddRecExpr(GetZero(ty), GetOne(ty), l, noWrapFlags);
			if (IsImpliedCond(pred, lhs, rhs, .IULT, loopCounter, latchBECount))
				return true;
		}

		// Check conditions due to any @llvm.assume intrinsics.
		for (let ci in mAssumptions.GetAssumptions(.. scope .()))
		{
			if (!mTree.Dominates(ci, latch.Terminator))
				continue;

			if (IsImpliedCond(pred, lhs, rhs, ci.GetOperand(0), false))
				return true;
		}

		if (IsImpliedViaGuard(latch, pred, lhs, rhs))
			return true;

		let headerDTN = mTree.GetNode(l.Header);
		for (var dtn = mTree.GetNode(latch); dtn != headerDTN; dtn = dtn.mIDom)
		{
			let bb = dtn.mBlock;
			if (IsImpliedViaGuard(bb, pred, lhs, rhs))
				return true;

			let pbb = bb.SinglePredecessor;
			if (pbb == null)
				continue;

			let continuePredicate = AsBranchInst(pbb.Terminator);
			if (continuePredicate == null || !continuePredicate.IsConditional)
				continue;

			let condition = continuePredicate.GetOperand(0);

			// If we have an edge `E` within the loop body that dominates the only
			// latch, the condition guarding `E` also guards the backedge.  This
			// reasoning works only for loops with a single latch.
			let dominatingEdge = BasicBlockEdge(pbb, bb);
			if (dominatingEdge.IsSingleEdge)
			{
				// We're constructively (and conservatively) enumerating edges within the
				// loop body that dominate the latch.  The dominator tree better agree
				// with us on this:

				if (IsImpliedCond(pred, lhs, rhs, condition, bb != continuePredicate.GetSuccessor(0)))
					return true;
			}
		}

		return false;
	}

	/// Test whether entry to the basic block is protected by a conditional
	/// between LHS and RHS.
	public bool IsBasicBlockEntryGuardedByCond(BasicBlock bb, SameSignPredicate pred, SCEV lhs, SCEV rhs)
	{
		var bb;
		// Do not bother proving facts for unreachable code.
		if (!mTree.IsReachable(bb))
			return true;

		// If we cannot prove strict comparison (e.g. a > b), maybe we can prove
		// the facts (a >= b && a != b) separately. A typical situation is when the
		// non-strict comparison is known from ranges and non-equality is known from
		// dominating predicates. If we are proving strict comparison, we always try
		// to prove non-equality and non-strict comparison separately.
		let nonStrictPredicate = SameSignPredicate(pred.mPredicate.NonStrict, pred.mSameSign);
		bool provingStrictComparison = pred != nonStrictPredicate.DropSameSign();
		bool provedNonStrictComparison = false;
		bool provedNonEquality = false;

		bool SplitAndProve(delegate bool(SameSignPredicate) fn)
		{
			if (!provedNonStrictComparison)
				provedNonStrictComparison = fn(nonStrictPredicate);
			if (!provedNonEquality)
				provedNonEquality = fn(SameSignPredicate(.INE));
			if (provedNonStrictComparison && provedNonEquality)
				return true;
			return false;
		}

		if (provingStrictComparison)
		{
			bool ProofFn(SameSignPredicate p)
			{
				return IsKnownViaNonRecursiveReasoning(p, lhs, rhs);
			}
			if (SplitAndProve(scope => ProofFn))
				return true;
		}

		// Try to prove (Pred, LHS, RHS) using isImpliedCond.
		bool ProveViaCond(Value condition, bool inverse)
		{
			let ctxI = bb.mFirst;
			if (IsImpliedCond(pred, lhs, rhs, condition, inverse, ctxI))
				return true;
			if (provingStrictComparison)
			{
				bool ProofFn(SameSignPredicate p)
				{
					return IsImpliedCond(p, lhs, rhs, condition, inverse, ctxI);
				}
				if (SplitAndProve(scope => ProofFn))
					return true;
			}
			return false;
		}

		// Starting at the block's predecessor, climb up the predecessor chain, as long
		// as there are predecessors that can be found that have unique successors
		// leading to the original block.
		let containingLoop = mLI.GetLoop(bb);
		BasicBlock predBB = null;
		if (containingLoop != null && containingLoop.Header == bb)
			predBB = containingLoop.Predecessor;
		else
			predBB = bb.SinglePredecessor;
		for (var pair = (predBB, bb); pair.0 != null; pair = GetPredecessorWithUniqueSuccessorForBB(pair.0))
		{
			let blockEntryPredicate = AsBranchInst(pair.0.Terminator);
			if (blockEntryPredicate == null || blockEntryPredicate.IsUnconditional)
				continue;

			if (ProveViaCond(blockEntryPredicate.GetOperand(0), blockEntryPredicate.GetSuccessor(0) != pair.1))
				return true;
		}

		// Check conditions due to any @llvm.assume intrinsics.
		for (let ci in mAssumptions.GetAssumptions(.. scope .()))
		{
			if (!mTree.Dominates(ci, bb))
				continue;

			if (ProveViaCond(ci.GetOperand(0), false))
				return true;
		}

		// Check conditions due to any @llvm.experimental.guard intrinsics.
		let guardDecl = mFunc.mModule.GetNamed("llvm.experimental.guard");
		if (guardDecl != null)
		{
			for (let gu in guardDecl.Users)
			{
				if (let guard = AsIntrinsicInst(gu))
				{
					if (guard.mParent.mFunc == bb.mFunc && mTree.Dominates(guard, bb))
					{
						if (ProveViaCond(guard.GetOperand(0), false))
							return true;
					}
				}
			}
		}
		return false;
	}

	/// Test whether entry to the loop is protected by a conditional between LHS
	/// and RHS.  This is used to help avoid max expressions in loop trip
	/// counts, and to eliminate casts.
	public bool IsLoopEntryGuardedByCond(Loop l, SameSignPredicate pred, SCEV lhs, SCEV rhs)
	{
		// Interpret a null as meaning no loop, where there is obviously no guard
		// (interprocedural conditions notwithstanding).
		if (l == null)
			return false;

		// Both LHS and RHS must be available at loop entry.

		if (IsKnownViaNonRecursiveReasoning(pred, lhs, rhs))
			return true;

		return IsBasicBlockEntryGuardedByCond(l.Header, pred, lhs, rhs);
	}

	/// Test whether the condition described by Pred, LHS, and RHS is true
	/// whenever the given FoundCondValue value evaluates to true in given
	/// Context. If Context is nullptr, then the found predicate is true
	/// everywhere. LHS and FoundLHS may have different type width.
	public bool IsImpliedCond(SameSignPredicate pred, SCEV lhs, SCEV rhs, Value foundCondValue, bool inverse, Instruction ctxI = null)
	{
		// False conditions implies anything. Do not bother analyzing it further.
		if (foundCondValue == ConstantInt.Bool(foundCondValue.Context, inverse))
			return true;

		if (!mPendingLoopPredicates.Add(foundCondValue))
			return false;

		defer
		{
			mPendingLoopPredicates.Remove(foundCondValue);
		}

		// Recursively handle And and Or conditions.
		Value op0 = null;
		Value op1 = null;
		if (Match(foundCondValue, m_LogicalAnd(m_Value(ref op0), m_Value(ref op1))))
		{
			if (!inverse)
				return IsImpliedCond(pred, lhs, rhs, op0, inverse, ctxI) || IsImpliedCond(pred, lhs, rhs, op1, inverse, ctxI);
		}
		else if (Match(foundCondValue, m_LogicalOr(m_Value(ref op0), m_Value(ref op1))))
		{
			if (inverse)
				return IsImpliedCond(pred, lhs, rhs, op0, inverse, ctxI) || IsImpliedCond(pred, lhs, rhs, op1, inverse, ctxI);
		}

		let ici = AsICmpInst(foundCondValue);
		if (ici == null)
			return false;

		// Now that we found a conditional branch that dominates the loop or controls
		// the loop latch. Check to see if it is the comparison we are looking for.
		SameSignPredicate foundPred = .();
		if (inverse)
			foundPred = ici.CmpPredicate.Inverse;
		else
			foundPred = ici.CmpPredicate;

		let foundLHS = GetSCEV(ici.GetOperand(0));
		let foundRHS = GetSCEV(ici.GetOperand(1));

		return IsImpliedCond(pred, lhs, rhs, foundPred, foundLHS, foundRHS, ctxI);
	}

	/// Test whether the condition described by Pred, LHS, and RHS is true
	/// whenever the condition described by FoundPred, FoundLHS, FoundRHS is
	/// true in given Context. If Context is nullptr, then the found predicate is
	/// true everywhere.
	public bool IsImpliedCond(SameSignPredicate pred, SCEV lhs, SCEV rhs, SameSignPredicate foundPred, SCEV foundLHS, SCEV foundRHS,
		Instruction ctxI = null)
	{
		var lhs;
		var rhs;
		var foundLHS;
		var foundRHS;
		// Balance the types.
		if (GetTypeSizeInBits(lhs.mType) < GetTypeSizeInBits(foundLHS.mType))
		{
			// For unsigned and equality predicates, try to prove that both found
			// operands fit into narrow unsigned range. If so, try to prove facts in
			// narrow types.
			if (!foundPred.IsSigned && !foundLHS.mType.IsPointer && !foundRHS.mType.IsPointer)
			{
				let narrowType = lhs.mType;
				let wideType = foundLHS.mType;
				uint64 bitWidth = GetTypeSizeInBits(narrowType);
				let maxValue = GetZeroExtendExpr(GetConstant(APInt.AllOnes((int)bitWidth)), wideType);
				if (IsKnownViaNonRecursiveReasoning(.IULE, foundLHS, maxValue) &&
					IsKnownViaNonRecursiveReasoning(.IULE, foundRHS, maxValue))
				{
					let truncFoundLHS = GetTruncateExpr(foundLHS, narrowType);
					let truncFoundRHS = GetTruncateExpr(foundRHS, narrowType);
					// We cannot preserve samesign after truncation.
					if (IsImpliedCondBalancedTypes(pred, lhs, rhs, SameSignPredicate(foundPred.DropSameSign()), truncFoundLHS, truncFoundRHS, ctxI))
						return true;
				}
			}

			if (lhs.mType.IsPointer || rhs.mType.IsPointer)
				return false;
			if (pred.IsSigned)
			{
				lhs = GetSignExtendExpr(lhs, foundLHS.mType);
				rhs = GetSignExtendExpr(rhs, foundLHS.mType);
			}
			else
			{
				lhs = GetZeroExtendExpr(lhs, foundLHS.mType);
				rhs = GetZeroExtendExpr(rhs, foundLHS.mType);
			}
		}
		else if (GetTypeSizeInBits(lhs.mType) > GetTypeSizeInBits(foundLHS.mType))
		{
			if (foundLHS.mType.IsPointer || foundRHS.mType.IsPointer)
				return false;
			if (foundPred.IsSigned)
			{
				foundLHS = GetSignExtendExpr(foundLHS, lhs.mType);
				foundRHS = GetSignExtendExpr(foundRHS, lhs.mType);
			}
			else
			{
				foundLHS = GetZeroExtendExpr(foundLHS, lhs.mType);
				foundRHS = GetZeroExtendExpr(foundRHS, lhs.mType);
			}
		}
		return IsImpliedCondBalancedTypes(pred, lhs, rhs, foundPred, foundLHS, foundRHS, ctxI);
	}

	/// Test whether the condition described by Pred, LHS, and RHS is true
	/// whenever the given FoundCondValue value evaluates to true in given
	/// Context. If Context is nullptr, then the found predicate is true
	/// everywhere. LHS and FoundLHS must have same type width.
	public bool IsImpliedCondBalancedTypes(SameSignPredicate pred, SCEV lhs, SCEV rhs, SameSignPredicate foundPred, SCEV foundLHS, SCEV foundRHS,
		Instruction ctxI)
	{
		var pred;
		var lhs;
		var rhs;
		var foundPred;
		var foundLHS;
		var foundRHS;
		// Canonicalize the query to match the way instcombine will have
		// canonicalized the comparison.
		if (SimplifyICmpOperands(ref pred, ref lhs, ref rhs))
		{
			if (lhs == rhs)
				return pred.IsTrueWhenEqual;
		}
		if (SimplifyICmpOperands(ref foundPred, ref foundLHS, ref foundRHS))
		{
			if (foundLHS == foundRHS)
				return foundPred.IsFalseWhenEqual;
		}

		// Check to see if we can make the LHS or RHS match.
		if (lhs == foundRHS || rhs == foundLHS)
		{
			if (rhs is SCEVConstant)
			{
				Swap!(foundLHS, foundRHS);
				foundPred = foundPred.Swapped;
			}
			else
			{
				Swap!(lhs, rhs);
				pred = pred.Swapped;
			}
		}

		// Check whether the found predicate is the same as the desired predicate.
		if (let p = SameSignPredicate.Matching(foundPred, pred))
			return IsImpliedCondOperands(p, lhs, rhs, foundLHS, foundRHS, ctxI);

		// Check whether swapping the found predicate makes it the same as the
		// desired predicate.
		if (let p = SameSignPredicate.Matching(foundPred.Swapped, pred))
		{
			// We can write the implication
			// 0.  LHS Pred      RHS  <-   FoundLHS SwapPred  FoundRHS
			// using one of the following ways:
			// 1.  LHS Pred      RHS  <-   FoundRHS Pred      FoundLHS
			// 2.  RHS SwapPred  LHS  <-   FoundLHS SwapPred  FoundRHS
			// 3.  LHS Pred      RHS  <-  ~FoundLHS Pred     ~FoundRHS
			// 4. ~LHS SwapPred ~RHS  <-   FoundLHS SwapPred  FoundRHS
			// Forms 1. and 2. require swapping the operands of one condition. Don't
			// do this if it would break canonical constant/addrec ordering.
			if (!(rhs is SCEVConstant) && !(lhs is SCEVAddRecExpr))
				return IsImpliedCondOperands(p.Swapped, rhs, lhs, foundLHS, foundRHS, ctxI);
			if (!(foundRHS is SCEVConstant) && !(foundLHS is SCEVAddRecExpr))
				return IsImpliedCondOperands(p, lhs, rhs, foundRHS, foundLHS, ctxI);

			// There's no clear preference between forms 3. and 4., try both.  Avoid
			// forming getNotSCEV of pointer values as the resulting subtract is
			// not legal.
			if (!lhs.mType.IsPointer && !rhs.mType.IsPointer &&
				IsImpliedCondOperands(p.Swapped, GetNotSCEV(lhs), GetNotSCEV(rhs), foundLHS, foundRHS, ctxI))
				return true;

			if (!foundLHS.mType.IsPointer && !foundRHS.mType.IsPointer &&
				IsImpliedCondOperands(p, lhs, rhs, GetNotSCEV(foundLHS), GetNotSCEV(foundRHS), ctxI))
				return true;

			return false;
		}

		bool IsSignFlippedPredicate(CmpPredicate p1, CmpPredicate p2)
		{
			return !p2.IsEquality && p1 == p2.FlippedSignedness;
		}
		if (IsSignFlippedPredicate(pred, foundPred))
		{
			// Unsigned comparison is the same as signed comparison when both the
			// operands are non-negative or negative.
			if (HaveSameSign(foundLHS, foundRHS))
				return IsImpliedCondOperands(pred, lhs, rhs, foundLHS, foundRHS, ctxI);
			// Create local copies that we can freely swap and canonicalize our
			// conditions to "le/lt".
			var canonicalPred = pred;
			var canonicalFoundPred = foundPred;
			var canonicalLHS = lhs;
			var canonicalRHS = rhs;
			var canonicalFoundLHS = foundLHS;
			var canonicalFoundRHS = foundRHS;
			if (canonicalPred.IsGT || canonicalPred.IsGE)
			{
				canonicalPred = canonicalPred.Swapped;
				canonicalFoundPred = canonicalFoundPred.Swapped;
				Swap!(canonicalLHS, canonicalRHS);
				Swap!(canonicalFoundLHS, canonicalFoundRHS);
			}
			if (canonicalPred.IsSigned && IsKnownNonNegative(canonicalRHS))
			{
				// Use implication:
				// x <u y && y >=s 0 --> x <s y.
				// If we can prove the left part, the right part is also proven.
				return IsImpliedCondOperands(canonicalFoundPred, canonicalLHS, canonicalRHS, canonicalFoundLHS, canonicalFoundRHS);
			}
			if (canonicalPred.IsUnsigned && IsKnownNegative(canonicalRHS))
			{
				// Use implication:
				// x <s y && y <s 0 --> x <u y.
				// If we can prove the left part, the right part is also proven.
				return IsImpliedCondOperands(canonicalFoundPred, canonicalLHS, canonicalRHS, canonicalFoundLHS, canonicalFoundRHS);
			}
		}

		// Check if we can make progress by sharpening ranges.
		if (foundPred == CmpPredicate.INE && ((foundLHS is SCEVConstant) || (foundRHS is SCEVConstant)))
		{
			SCEVConstant c = null;
			SCEV v = null;

			if (foundLHS is SCEVConstant)
			{
				c = (SCEVConstant)foundLHS;
				v = foundRHS;
			}
			else
			{
				c = (SCEVConstant)foundRHS;
				v = foundLHS;
			}

			// The guarding predicate tells us that C != V. If the known range
			// of V is [C, t), we can sharpen the range to [C + 1, t).  The
			// range we consider has to correspond to same signedness as the
			// predicate we're interested in folding.
			let min = pred.IsSigned ? GetSignedRangeMin(v) : GetUnsignedRangeMin(v);

			if (min == c.mValue.mValue)
			{
				// Given (V >= Min && V != Min) we conclude V >= (Min + 1).
				// This is true even if (Min + 1) wraps around -- in case of
				// wraparound, (Min + 1) < Min, so (V >= Min => V >= (Min + 1)).
				let sharperMin = min + APInt(min.Width, 1);

				switch (pred.mPredicate)
				{
				case .ISGE, .IUGE:
					// We know V `Pred` SharperMin.  If this implies LHS `Pred`
					// RHS, we're done.
					if (IsImpliedCondOperands(pred, lhs, rhs, v, GetConstant(sharperMin), ctxI))
						return true;
					fallthrough;
				case .ISGT, .IUGT:

					// We know from the range information that (V `Pred` Min ||
					// V == Min).  We know from the guarding condition that !(V
					// == Min).  This gives us
					//
					//       V `Pred` Min || V == Min && !(V == Min)
					//   =>  V `Pred` Min
					//
					// If V `Pred` Min implies LHS `Pred` RHS, we're done.
					if (IsImpliedCondOperands(pred, lhs, rhs, v, GetConstant(min), ctxI))
						return true;
				// `LHS < RHS` and `LHS <= RHS` are handled in the same way as `RHS > LHS` and `RHS >= LHS` respectively.
				case .ISLE, .IULE:
					if (IsImpliedCondOperands(pred.Swapped, rhs, lhs, v, GetConstant(sharperMin), ctxI))
						return true;
					fallthrough;
				case .ISLT, .IULT:
					if (IsImpliedCondOperands(pred.Swapped, rhs, lhs, v, GetConstant(min), ctxI))
						return true;
				default:
					break;
				// No change
				}
			}
		}

		// Check whether the actual condition is beyond sufficient.
		if (foundPred == CmpPredicate.IEQ)
		{
			if (pred.IsTrueWhenEqual)
			{
				if (IsImpliedCondOperands(pred, lhs, rhs, foundLHS, foundRHS, ctxI))
					return true;
			}
		}
		if (pred == CmpPredicate.INE)
		{
			if (!foundPred.IsTrueWhenEqual)
			{
				if (IsImpliedCondOperands(foundPred, lhs, rhs, foundLHS, foundRHS, ctxI))
					return true;
			}
		}

		if (IsImpliedCondOperandsViaRanges(pred, lhs, rhs, foundPred, foundLHS, foundRHS))
			return true;

		// Otherwise assume the worst.
		return false;
	}

	/// Try to match the Expr as "(L + R)<Flags>".
	public bool SplitBinaryAdd(SCEV expr, ref SCEV l, ref SCEV r, ref SCEVFlags flags)
	{
		if (!Match(expr, m_scev_Add(m_SCEV(ref l), m_SCEV(ref r))))
			return false;

		flags = ((SCEVAddExpr)expr).mFlags;
		return true;
	}

	/// Compute \p LHS - \p RHS and returns the result as an APInt if it is a
	/// constant, and std::nullopt if it isn't.
	///
	/// This is intended to be a cheaper version of getMinusSCEV.  We can be
	/// frugal here since we just bail out of actually constructing and
	/// canonicalizing an expression in the cases where the result isn't going
	/// to be a constant.
	public APInt? ComputeConstantDifference(SCEV more, SCEV less)
	{
		var more;
		var less;

		// We avoid subtracting expressions here because this function is usually
		// fairly deep in the call stack (i.e. is called many times).
		int bw = (int)GetTypeSizeInBits(more.mType);
		var diff = APInt(bw, 0);
		var diffMul = APInt(bw, 1);
		// Try various simplifications to reduce the difference to a constant. Limit
		// the number of allowed simplifications to keep compile-time low.
		for (int i = 0; i < 8; i++)
		{
			if (more == less)
				return diff;

			// Reduce addrecs with identical steps to their start value.
			if ((less is SCEVAddRecExpr) && (more is SCEVAddRecExpr))
			{
				let lar = (SCEVAddRecExpr)less;
				let mar = (SCEVAddRecExpr)more;

				if (lar.mLoop != mar.mLoop)
					return null;

				// We look at affine expressions only; not for correctness but to keep
				// getStepRecurrence cheap.
				if (!lar.IsAffine || !mar.IsAffine)
					return null;

				if (lar.GetStepRecurrence(this) != mar.GetStepRecurrence(this))
					return null;

				less = lar.mOperands[0];
				more = mar.mOperands[0];
				continue;
			}

			// Try to match a common constant multiply.
			APInt moreFactor = default;
			APInt lessFactor = default;
			SCEV moreOp = null;
			SCEV lessOp = null;
			if (Match(more, m_scev_Mul(m_scev_APInt(ref moreFactor), m_SCEV(ref moreOp))) &&
				Match(less, m_scev_Mul(m_scev_APInt(ref lessFactor), m_SCEV(ref lessOp))) && moreFactor == lessFactor)
			{
				more = moreOp;
				less = lessOp;
				diffMul *= moreFactor;
				continue;
			}

			// Try to cancel out common factors in two add expressions.
			let multiplicity = scope Dictionary<SCEV, int>();
			void Add(SCEV s, int mul)
			{
				if (let c = s as SCEVConstant)
				{
					if (mul == 1)
						diff += c.mValue.mValue * diffMul;
					else
						diff -= c.mValue.mValue * diffMul;
				}
				else
				{
					if (multiplicity.TryAdd(s, ?, let count))
						*count = 0;
					*count += mul;
				}
			}
			void Decompose(SCEV s, int mul)
			{
				if (s is SCEVAddExpr)
				{
					for (let op in s.mOperands)
						Add(op, mul);
				}
				else
					Add(s, mul);
			}
			Decompose(more, 1);
			Decompose(less, -1);

			// Check whether all the non-constants cancel out, or reduce to new
			// More/Less values.
			SCEV newMore = null;
			SCEV newLess = null;
			for (let (s, mul) in multiplicity)
			{
				if (mul == 0)
					continue;
				if (mul == 1)
				{
					if (newMore != null)
						return null;
					newMore = s;
				}
				else if (mul == (-1))
				{
					if (newLess != null)
						return null;
					newLess = s;
				}
				else
					return null;
			}

			// Values stayed the same, no point in trying further.
			if (newMore == more || newLess == less)
				return null;

			more = newMore;
			less = newLess;

			// Reduced to constant.
			if (more == null && less == null)
				return diff;

			// Left with variable on only one side, bail out.
			if (more == null || less == null)
				return null;
		}

		// Did not reduce to constant.
		return null;
	}

	/// Test whether the condition described by Pred, LHS, and RHS is true
	/// whenever the condition described by Pred, FoundLHS, and FoundRHS is
	/// true.
	///
	/// This routine tries to weaken the known condition basing on fact that
	/// FoundLHS is an AddRec.
	public bool IsImpliedCondOperandsViaAddRecStart(SameSignPredicate pred, SCEV lhs, SCEV rhs, SCEV foundLHS, SCEV foundRHS, Instruction ctxI)
	{
		// Try to recognize the following pattern:
		//
		//   FoundRHS = ...
		// ...
		// loop:
		//   FoundLHS = {Start,+,W}
		// context_bb: // Basic block from the same loop
		//   known(Pred, FoundLHS, FoundRHS)
		//
		// If some predicate is known in the context of a loop, it is also known on
		// each iteration of this loop, including the first iteration. Therefore, in
		// this case, `FoundLHS Pred FoundRHS` implies `Start Pred FoundRHS`. Try to
		// prove the original pred using this fact.
		if (ctxI == null)
			return false;
		let contextBB = ctxI.mParent;
		// Make sure AR varies in the context block.
		if (let ar = foundLHS as SCEVAddRecExpr)
		{
			let l = ar.mLoop;
			// Make sure that context belongs to the loop and executes on 1st iteration
			// (if it ever executes at all).
			if (!l.Contains(contextBB) || !mTree.Dominates(contextBB, l.Latch))
				return false;
			if (!IsAvailableAtLoopEntry(foundRHS, ar.mLoop))
				return false;
			return IsImpliedCondOperands(pred, lhs, rhs, ar.mOperands[0], foundRHS);
		}

		if (let ar = foundRHS as SCEVAddRecExpr)
		{
			let l = ar.mLoop;
			// Make sure that context belongs to the loop and executes on 1st iteration
			// (if it ever executes at all).
			if (!l.Contains(contextBB) || !mTree.Dominates(contextBB, l.Latch))
				return false;
			if (!IsAvailableAtLoopEntry(foundLHS, ar.mLoop))
				return false;
			return IsImpliedCondOperands(pred, lhs, rhs, foundLHS, ar.mOperands[0]);
		}

		return false;
	}

	/// Test whether the condition described by Pred, LHS, and RHS is true
	/// whenever the condition described by Pred, FoundLHS, and FoundRHS is
	/// true.
	///
	/// This routine tries to rule out certain kinds of integer overflow, and
	/// then tries to reason about arithmetic properties of the predicates.
	public bool IsImpliedCondOperandsViaNoOverflow(SameSignPredicate pred, SCEV lhs, SCEV rhs, SCEV foundLHS, SCEV foundRHS)
	{
		if (pred != CmpPredicate.ISLT && pred != CmpPredicate.IULT)
			return false;

		let addRecLHS = lhs as SCEVAddRecExpr;
		if (addRecLHS == null)
			return false;

		let addRecFoundLHS = foundLHS as SCEVAddRecExpr;
		if (addRecFoundLHS == null)
			return false;

		// We'd like to let SCEV reason about control dependencies, so we constrain
		// both the inequalities to be about add recurrences on the same loop.  This
		// way we can use isLoopEntryGuardedByCond later.
		let l = addRecFoundLHS.mLoop;
		if (l != addRecLHS.mLoop)
			return false;

		//  FoundLHS u< FoundRHS u< -C =>  (FoundLHS + C) u< (FoundRHS + C) ... (1)
		//
		//  FoundLHS s< FoundRHS s< INT_MIN - C => (FoundLHS + C) s< (FoundRHS + C)
		//
		// Informal proof for (2), assuming (1) [*]:
		//
		// We'll also assume (A s< B) <=> ((A + INT_MIN) u< (B + INT_MIN)) ... (3)[**]
		//
		// Then
		//
		//       FoundLHS s< FoundRHS s< INT_MIN - C
		// <=>  (FoundLHS + INT_MIN) u< (FoundRHS + INT_MIN) u< -C   [ using (3) ]
		// <=>  (FoundLHS + INT_MIN + C) u< (FoundRHS + INT_MIN + C) [ using (1) ]
		// <=>  (FoundLHS + INT_MIN + C + INT_MIN) s<
		// <=>  FoundLHS + C s< FoundRHS + C
		//
		// [*]: (1) can be proved by ruling out overflow.
		//
		// [**]: This can be proved by analyzing all the four possibilities:
		//    (A s< 0, B s< 0), (A s< 0, B s>= 0), (A s>= 0, B s< 0) and
		//    (A s>= 0, B s>= 0).
		//
		// Note:
		// Despite (2), "FoundRHS s< INT_MIN - C" does not mean that "FoundRHS + C"
		// will not sign underflow.  For instance, say FoundLHS = (i8 -128), FoundRHS
		// = (i8 -127) and C = (i8 -100).  Then INT_MIN - C = (i8 -28), and FoundRHS
		// s< (INT_MIN - C).  Lack of sign overflow / underflow in "FoundRHS + C" is
		// neither necessary nor sufficient to prove "(FoundLHS + C) s< (FoundRHS +
		// C)".
		APInt? lDiff = ComputeConstantDifference(lhs, foundLHS);
		if (!lDiff.HasValue)
			return false;
		APInt? rDiff = ComputeConstantDifference(rhs, foundRHS);
		if (!rDiff.HasValue || lDiff.Value != rDiff.Value)
			return false;

		if (lDiff.Value.IsZero)
			return true;

		APInt foundRHSLimit = default;

		if (pred == CmpPredicate.IULT)
			foundRHSLimit = -rDiff.Value;
		else
			foundRHSLimit = APInt.SignedMin((int)GetTypeSizeInBits(rhs.mType)) - rDiff.Value;

		// Try to prove (1) or (2), as needed.
		return IsAvailableAtLoopEntry(foundRHS, l) && IsLoopEntryGuardedByCond(l, pred, foundRHS, GetConstant(foundRHSLimit));
	}

	/// Test whether the condition described by Pred, LHS, and RHS is true
	/// whenever the condition described by Pred, FoundLHS, and FoundRHS is
	/// true.
	///
	/// This routine tries to figure out predicate for Phis which are SCEVUnknown
	/// if it is true for every possible incoming value from their respective
	/// basic blocks.
	public bool IsImpliedViaMerge(SameSignPredicate pred, SCEV lhs, SCEV rhs, SCEV foundLHS, SCEV foundRHS, int depth)
	{
		var pred;
		var lhs;
		var rhs;
		var foundLHS;
		var foundRHS;
		PHINode lPhi = null;
		PHINode rPhi = null;

		defer
		{
			if (lPhi != null)
			{
				bool erased = mPendingMerges.Remove(lPhi);
			}
			if (rPhi != null)
			{
				bool erased = mPendingMerges.Remove(rPhi);
			}
		}

		// Find respective Phis and check that they are not being pending.
		if (let lu = lhs as SCEVUnknown)
		{
			if (let phi = lu.mValue as PHINode)
			{
				if (!mPendingMerges.Add(phi))
					return false;
				lPhi = phi;
			}
		}
		if (let ru = rhs as SCEVUnknown)
		{
			if (let phi = ru.mValue as PHINode)
			{
				// If we detect a loop of Phi nodes being processed by this method, for
				// example:
				//
				//   %a = phi i32 [ %some1, %preheader ], [ %b, %latch ]
				//   %b = phi i32 [ %some2, %preheader ], [ %a, %latch ]
				//
				// we don't want to deal with a case that complex, so return conservative
				// answer false.
				if (!mPendingMerges.Add(phi))
					return false;
				rPhi = phi;
			}
		}

		// If none of LHS, RHS is a Phi, nothing to do here.
		if (lPhi == null && rPhi == null)
			return false;

		// If there is a SCEVUnknown Phi we are interested in, make it left.
		if (lPhi == null)
		{
			Swap!(lhs, rhs);
			Swap!(foundLHS, foundRHS);
			Swap!(lPhi, rPhi);
			pred = pred.Swapped;
		}

		let lbb = lPhi.mParent;
		let rar = rhs as SCEVAddRecExpr;

		bool ProvedEasily(SCEV s1, SCEV s2)
		{
			return IsKnownViaNonRecursiveReasoning(pred, s1, s2) || IsImpliedCondOperandsViaRanges(pred, s1, s2, pred, foundLHS, foundRHS) ||
				IsImpliedViaOperations(pred, s1, s2, foundLHS, foundRHS, depth);
		}

		if (rPhi != null && rPhi.mParent == lbb)
		{
			// Case one: RHS is also a SCEVUnknown Phi from the same basic block.
			// If we compare two Phis from the same block, and for each entry block
			// the predicate is true for incoming values from this block, then the
			// predicate is also true for the Phis.
			for (let incBB in lbb.GetPredecessors(.. scope .()))
			{
				let l = GetSCEV(lPhi.GetValueFor(incBB));
				let r = GetSCEV(rPhi.GetValueFor(incBB));
				if (!ProvedEasily(l, r))
					return false;
			}
		}
		else if (rar != null && rar.mLoop.Header == lbb)
		{
			// Case two: RHS is also a Phi from the same basic block, and it is an
			// AddRec. It means that there is a loop which has both AddRec and Unknown
			// PHIs, for it we can compare incoming values of AddRec from above the loop
			// and latch with their respective incoming values of LPhi.
			// TODO: Generalize to handle loops with many inputs in a header.
			if (lPhi.NumIncoming != 2)
				return false;

			let rLoop = rar.mLoop;
			let predecessor = rLoop.Predecessor;
			let l1 = GetSCEV(lPhi.GetValueFor(predecessor));
			if (!ProvedEasily(l1, rar.mOperands[0]))
				return false;
			let latch = rLoop.Latch;
			let l2 = GetSCEV(lPhi.GetValueFor(latch));
			if (!ProvedEasily(l2, rar.GetPostIncExpr(this)))
				return false;
		}
		else
		{
			// In all other cases go over inputs of LHS and compare each of them to RHS,
			// the predicate is true for (LHS, RHS) if it is true for all such pairs.
			// At this point RHS is either a non-Phi, or it is a Phi from some block
			// different from LBB.
			for (let incBB in lbb.GetPredecessors(.. scope .()))
			{
				// Check that RHS is available in this block.
				if (!Dominates(rhs, incBB))
					return false;
				let l = GetSCEV(lPhi.GetValueFor(incBB));
				// Make sure L does not refer to a value from a potentially previous
				// iteration of a loop.
				if (!ProperlyDominates(l, lbb))
					return false;
				// Addrecs are considered to properly dominate their loop, so are missed
				// by the previous check. Discard any values that have computable
				// evolution in this loop.
				if (let loop = mLI.GetLoop(lbb))
				{
					if (HasComputableLoopEvolution(l, loop))
						return false;
				}
				if (!ProvedEasily(l, rhs))
					return false;
			}
		}
		return true;
	}

	/// Test whether the condition described by Pred, LHS, and RHS is true
	/// whenever the condition described by Pred, FoundLHS, and FoundRHS is
	/// true.
	///
	/// This routine tries to reason about shifts.
	public bool IsImpliedCondOperandsViaShift(SameSignPredicate pred, SCEV lhs, SCEV rhs, SCEV foundLHS, SCEV foundRHS)
	{
		var pred;
		var lhs;
		var rhs;
		var foundLHS;
		var foundRHS;
		// We want to imply LHS < RHS from LHS < (RHS >> shiftvalue).  First, make
		// sure that we are dealing with same LHS.
		if (rhs == foundRHS)
		{
			Swap!(lhs, rhs);
			Swap!(foundLHS, foundRHS);
			pred = pred.Swapped;
		}
		if (lhs != foundLHS)
			return false;

		let suFoundRHS = foundRHS as SCEVUnknown;
		if (suFoundRHS == null)
			return false;

		Value shiftee = null;
		Value shiftValue = null;

		if (Match(suFoundRHS.mValue, m_LShr(m_Value(ref shiftee), m_Value(ref shiftValue))))
		{
			let shifteeS = GetSCEV(shiftee);
			// Prove one of the following:
			// LHS <u (shiftee >> shiftvalue) && shiftee <=u RHS ---> LHS <u RHS
			// LHS <=u (shiftee >> shiftvalue) && shiftee <=u RHS ---> LHS <=u RHS
			// LHS <s (shiftee >> shiftvalue) && shiftee <=s RHS && shiftee >=s 0
			//   ---> LHS <s RHS
			// LHS <=s (shiftee >> shiftvalue) && shiftee <=s RHS && shiftee >=s 0
			//   ---> LHS <=s RHS
			if (pred == CmpPredicate.IULT || pred == CmpPredicate.IULE)
				return IsKnownPredicate(.IULE, shifteeS, rhs);
			if (pred == CmpPredicate.ISLT || pred == CmpPredicate.ISLE)
			{
				if (IsKnownNonNegative(shifteeS))
					return IsKnownPredicate(.ISLE, shifteeS, rhs);
			}
		}

		return false;
	}

	/// Test whether the condition described by Pred, LHS, and RHS is true
	/// whenever the condition described by Pred, FoundLHS, and FoundRHS is
	/// true in given Context. If Context is nullptr, then the found predicate is
	/// true everywhere.
	public bool IsImpliedCondOperands(SameSignPredicate pred, SCEV lhs, SCEV rhs, SCEV foundLHS, SCEV foundRHS, Instruction ctxI = null)
	{
		return IsImpliedCondOperandsViaRanges(pred, lhs, rhs, pred, foundLHS, foundRHS) ||
			IsImpliedCondOperandsViaNoOverflow(pred, lhs, rhs, foundLHS, foundRHS) ||
			IsImpliedCondOperandsViaShift(pred, lhs, rhs, foundLHS, foundRHS) ||
			IsImpliedCondOperandsViaAddRecStart(pred, lhs, rhs, foundLHS, foundRHS, ctxI) ||
			IsImpliedCondOperandsHelper(pred, lhs, rhs, foundLHS, foundRHS);
	}

	/// Test whether the condition described by Pred, LHS, and RHS is true
	/// whenever the condition described by Pred, FoundLHS, and FoundRHS is
	/// true. Here LHS is an operation that includes FoundLHS as one of its
	/// arguments.
	public bool IsImpliedViaOperations(SameSignPredicate pred, SCEV lhs, SCEV rhs, SCEV foundLHS, SCEV foundRHS, int depth = 0)
	{
		var pred;
		var lhs;
		var rhs;
		var foundLHS;
		var foundRHS;
		// We want to avoid hurting the compile time with analysis of too big trees.
		if (depth > cMaxSCEVOperationsImplicationDepth)
			return false;

		// We only want to work with GT comparison so far.
		if (pred.IsLT)
		{
			pred = pred.Swapped;
			Swap!(lhs, rhs);
			Swap!(foundLHS, foundRHS);
		}

		CmpPredicate p = pred.PreferredSignedPredicate;

		// For unsigned, try to reduce it to corresponding signed comparison.
		if (p == .IUGT)
		{
			// We can replace unsigned predicate with its signed counterpart if all
			// involved values are non-negative.
			// TODO: We could have better support for unsigned.
			if (IsKnownNonNegative(foundLHS) && IsKnownNonNegative(foundRHS))
			{
				// Knowing that both FoundLHS and FoundRHS are non-negative, and knowing
				// FoundLHS >u FoundRHS, we also know that FoundLHS >s FoundRHS. Let us
				// use this fact to prove that LHS and RHS are non-negative.
				let minusOne = GetMinusOne(lhs.mType);
				if (IsImpliedCondOperands(.ISGT, lhs, minusOne, foundLHS, foundRHS) &&
					IsImpliedCondOperands(.ISGT, rhs, minusOne, foundLHS, foundRHS))
					p = .ISGT;
			}
		}

		if (p != .ISGT)
			return false;

		SCEV GetOpFromSExt(SCEV s)
		{
			if (let ext = s as SCEVSignExtendExpr)
				return ext.mOperands[0];
			// TODO: If S is a SCEVConstant then you can cheaply "strip" the sext off
			// the constant in some cases.
			return s;
		}

		// Acquire values from extensions.
		let origLHS = lhs;
		let origFoundLHS = foundLHS;
		lhs = GetOpFromSExt(lhs);
		foundLHS = GetOpFromSExt(foundLHS);

		// Is the SGT predicate can be proved trivially or using the found context.
		bool IsSGTViaContext(SCEV s1, SCEV s2)
		{
			return IsKnownViaNonRecursiveReasoning(.ISGT, s1, s2) ||
				IsImpliedViaOperations(.ISGT, s1, s2, origFoundLHS, foundRHS, depth + 1);
		}

		if (let lhsAddExpr = lhs as SCEVAddExpr)
		{
			// We want to avoid creation of any new non-constant SCEV. Since we are
			// going to compare the operands to RHS, we should be certain that we don't
			// need any size extensions for this. So let's decline all cases when the
			// sizes of types of LHS and RHS do not match.
			// TODO: Maybe try to get RHS from sext to catch more cases?
			if (GetTypeSizeInBits(lhs.mType) != GetTypeSizeInBits(rhs.mType))
				return false;

			// Should not overflow.
			if (!lhsAddExpr.HasFlag(.NSW))
				return false;

			let ll = lhsAddExpr.mOperands[0];
			let lr = lhsAddExpr.mOperands[1];
			let minusOne = GetMinusOne(rhs.mType);

			// Checks that S1 >= 0 && S2 > RHS, trivially or using the found context.
			bool IsSumGreaterThanRHS(SCEV s1, SCEV s2)
			{
				return IsSGTViaContext(s1, minusOne) && IsSGTViaContext(s2, rhs);
			}
			// Try to prove the following rule:
			// (LHS = LL + LR) && LL >= 0 && LR > RHS => (LHS > RHS).
			// (LHS = LL + LR) && LR >= 0 && LL > RHS => (LHS > RHS).
			if (IsSumGreaterThanRHS(ll, lr) || IsSumGreaterThanRHS(lr, ll))
				return true;
		}
		else if (let lhsUnknownExpr = lhs as SCEVUnknown)
		{
			Value ll = null;
			Value lr = null;

			// FIXME: Once we have SDiv implemented, we can get rid of this matching.

			if (Match(lhsUnknownExpr.mValue, m_SDiv(m_Value(ref ll), m_Value(ref lr))))
			{
				// Rules for division.
				// We are going to perform some comparisons with Denominator and its
				// derivative expressions. In general case, creating a SCEV for it may
				// lead to a complex analysis of the entire graph, and in particular it
				// can request trip count recalculation for the same loop. This would
				// cache as SCEVCouldNotCompute to avoid the infinite recursion. To avoid
				// this, we only want to create SCEVs that are constants in this section.
				// So we bail if Denominator is not a constant.
				if (!(lr is ConstantInt))
					return false;

				let denominator = (SCEVConstant)GetSCEV(lr);

				// We want to make sure that LHS = FoundLHS / Denominator. If it is so,
				// then a SCEV for the numerator already exists and matches with FoundLHS.
				let numerator = GetExistingSCEV(ll);
				if (numerator == null || numerator.mType != foundLHS.mType)
					return false;

				// Make sure that the numerator matches with FoundLHS and the denominator
				// is positive.
				if (!HasSameValue(numerator, foundLHS) || !IsKnownPositive(denominator))
					return false;

				let dTy = denominator.mType;
				let frhsTy = foundRHS.mType;
				if (dTy.IsPointer != frhsTy.IsPointer)
				{
					// One of types is a pointer and another one is not. We cannot extend
					// them properly to a wider type, so let us just reject this case.
					// TODO: Usage of getEffectiveSCEVType for DTy, FRHSTy etc should help
					// to avoid this check.
					return false;
				}

				// Given that:
				// FoundLHS > FoundRHS, LHS = FoundLHS / Denominator, Denominator > 0.
				let wTy = GetWiderType(dTy, frhsTy);
				let denominatorExt = GetNoopOrSignExtend(denominator, wTy);
				let foundRHSExt = GetNoopOrSignExtend(foundRHS, wTy);

				// Try to prove the following rule:
				// (FoundRHS > Denominator - 2) && RHS <= 0 => (LHS > RHS).
				// For example, given that FoundLHS > 2. It means that FoundLHS is at
				// least 3. If we divide it by Denominator < 4, we will have at least 1.
				let denomMinusTwo = GetMinusSCEV(denominatorExt, GetConstant(wTy, 2));
				if (IsKnownNonPositive(rhs) && IsSGTViaContext(foundRHSExt, denomMinusTwo))
					return true;

				// Try to prove the following rule:
				// (FoundRHS > -1 - Denominator) && RHS < 0 => (LHS > RHS).
				// For example, given that FoundLHS > -3. Then FoundLHS is at least -2.
				// If we divide it by Denominator > 2, then:
				// 1. If FoundLHS is negative, then the result is 0.
				// 2. If FoundLHS is non-negative, then the result is non-negative.
				// Anyways, the result is non-negative.
				let minusOne = GetMinusOne(wTy);
				let negDenomMinusOne = GetMinusSCEV(minusOne, denominatorExt);
				if (IsKnownNegative(rhs) && IsSGTViaContext(foundRHSExt, negDenomMinusOne))
					return true;
			}
		}

		// If our expression contained SCEVUnknown Phis, and we split it down and now
		// need to prove something for them, try to prove the predicate for every
		// possible incoming values of those Phis.
		if (IsImpliedViaMerge(pred, origLHS, rhs, origFoundLHS, foundRHS, depth + 1))
			return true;

		return false;
	}

	/// Test whether the condition described by Pred, LHS, and RHS is true.
	/// Use only simple non-recursive types of checks, such as range analysis etc.
	public bool IsKnownViaNonRecursiveReasoning(SameSignPredicate pred, SCEV lhs, SCEV rhs)
	{
		return IsKnownPredicateExtendIdiom(pred, lhs, rhs) || IsKnownPredicateViaConstantRanges(pred, lhs, rhs) ||
			IsKnownPredicateViaMinOrMax(this, pred, lhs, rhs) || IsKnownPredicateViaAddRecStart(this, pred, lhs, rhs) ||
			IsKnownPredicateViaNoOverflow(pred, lhs, rhs);
	}

	/// Test whether the condition described by Pred, LHS, and RHS is true
	/// whenever the condition described by Pred, FoundLHS, and FoundRHS is
	/// true.
	public bool IsImpliedCondOperandsHelper(SameSignPredicate pred, SCEV lhs, SCEV rhs, SCEV foundLHS, SCEV foundRHS)
	{
		switch (pred.mPredicate)
		{
		case .IEQ, .INE:
			if (HasSameValue(lhs, foundLHS) && HasSameValue(rhs, foundRHS))
				return true;
		case .ISLT, .ISLE:
			if (IsKnownViaNonRecursiveReasoning(.ISLE, lhs, foundLHS) &&
				IsKnownViaNonRecursiveReasoning(.ISGE, rhs, foundRHS))
				return true;
		case .ISGT, .ISGE:
			if (IsKnownViaNonRecursiveReasoning(.ISGE, lhs, foundLHS) &&
				IsKnownViaNonRecursiveReasoning(.ISLE, rhs, foundRHS))
				return true;
		case .IULT, .IULE:
			if (IsKnownViaNonRecursiveReasoning(.IULE, lhs, foundLHS) &&
				IsKnownViaNonRecursiveReasoning(.IUGE, rhs, foundRHS))
				return true;
		case .IUGT, .IUGE:
			if (IsKnownViaNonRecursiveReasoning(.IUGE, lhs, foundLHS) &&
				IsKnownViaNonRecursiveReasoning(.IULE, rhs, foundRHS))
				return true;
		default:
			Runtime.FatalError("Unexpected CmpPredicate value!");
		}

		// Maybe it can be proved via operations?
		if (IsImpliedViaOperations(pred, lhs, rhs, foundLHS, foundRHS))
			return true;

		return false;
	}

	/// Test whether the condition described by Pred, LHS, and RHS is true
	/// whenever the condition described by Pred, FoundLHS, and FoundRHS is
	/// true.  Utility function used by isImpliedCondOperands.  Tries to get
	/// cases like "X `sgt` 0 => X - 1 `sgt` -1".
	public bool IsImpliedCondOperandsViaRanges(SameSignPredicate pred, SCEV lhs, SCEV rhs, SameSignPredicate foundPred, SCEV foundLHS, SCEV foundRHS)
	{
		if (!(rhs is SCEVConstant) || !(foundRHS is SCEVConstant))
		{
			// The restriction on `FoundRHS` be lifted easily -- it exists only to
			// reduce the compile time impact of this optimization.
			return false;
		}

		APInt? addend = ComputeConstantDifference(lhs, foundLHS);
		if (!addend.HasValue)
			return false;

		let constFoundRHS = ((SCEVConstant)foundRHS).mValue.mValue;

		// `FoundLHSRange` is the range we know `FoundLHS` to be in by virtue of the
		// antecedent "`FoundLHS` `FoundPred` `FoundRHS`".
		let foundLHSRange = ConstantRange.MakeExactICmpRegion(foundPred, constFoundRHS);

		// Since `LHS` is `FoundLHS` + `Addend`, we can compute a range for `LHS`:
		let lhsRange = foundLHSRange.Add(ConstantRange(addend.Value));

		// We can also compute the range of values for `LHS` that satisfy the
		// consequent, "`LHS` `Pred` `RHS`":
		let constRHS = ((SCEVConstant)rhs).mValue.mValue;
		// The antecedent implies the consequent if every value of `LHS` that
		// satisfies the antecedent also satisfies the consequent.
		return lhsRange.Icmp(pred, ConstantRange(constRHS));
	}

	/// Collect all loops of recurrences in the expression.
	void GetUsedLoops(SCEV s, HashSet<Loop> loopsUsed)
	{
		SCEVTraversal.VisitAll(s, scope (s) =>
			{
				if (let addRec = s as SCEVAddRecExpr)
					loopsUsed.Add(addRec.mLoop);
				return true;
			}, scope () => false);
	}
}
