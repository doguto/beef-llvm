// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/ScalarEvolution.cpp (LoopGuards)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using static BeefLLVM.Analysis.SCEVPatternMatch;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Analysis;

/// What the conditions that guard the entry of a loop say about expressions.
class LoopGuards
{
	public struct ExprPair : IHashable
	{
		SCEV mFirst;
		SCEV mSecond;

		/// The order of the two does not matter.
		public this(SCEV a, SCEV b)
		{
			mFirst = (a.mId < b.mId) ? a : b;
			mSecond = (a.mId < b.mId) ? b : a;
		}

		public int GetHashCode() => mFirst.mId * 31 + mSecond.mId;
		public static bool operator==(Self a, Self b) => a.mFirst == b.mFirst && a.mSecond == b.mSecond;
	}

	public Dictionary<SCEV, SCEV> mRewriteMap = new .() ~ delete _;
	public HashSet<ExprPair> mNotEqual = new .() ~ delete _;
	public bool mPreserveNUW;
	public bool mPreserveNSW;
	ScalarEvolution mSE;

	public this(ScalarEvolution se) { mSE = se; }

	/// Collects rewrite rules for the loop. They are only valid for conditions on entry to the loop, not in its iterations.
	public static void Collect(Loop loop, ScalarEvolution se, LoopGuards guards)
	{
		let pred = loop.Predecessor;
		if (pred == null)
			return;
		CollectFromBlock(se, guards, loop.Header, pred, scope .());
	}

	public SCEV Rewrite(SCEV s)
	{
		if (mRewriteMap.IsEmpty && mNotEqual.IsEmpty)
			return s;
		return scope Rewriter(mSE, this).Visit(s);
	}


	/// Collect loop guards in \p Guards, starting from PHINode \p
	/// Phi, by calling \p collectFromBlock on the incoming blocks of
	/// \Phi and trying to merge the found constraints into a single
	/// combined one for \p Phi.
	public static void CollectFromPHI(ScalarEvolution se, LoopGuards guards, PHINode phi, HashSet<BasicBlock> visitedBlocks,
		Dictionary<BasicBlock, LoopGuards> incomingGuards, int depth)
	{
		if (!se.IsSCEVable(phi.mType))
			return;

		/// The constant bound that is known for an incoming value, with the kind of the minimum or maximum. Null if there is none.
		(SCEVConstant bound, SCEVKind kind) GetMinMaxConst(int incomingIdx)
		{
			let inBlock = phi.GetIncomingBlock(incomingIdx);
			if (!visitedBlocks.Add(inBlock))
				return (null, .CouldNotCompute);

			// Avoid analyzing unreachable blocks so that we don't get trapped
			// traversing cycles with ill-formed dominance or infinite cycles
			if (!se.mTree.IsReachable(inBlock))
				return (null, .CouldNotCompute);

			if (!incomingGuards.TryGetValue(inBlock, var incoming))
			{
				incoming = new LoopGuards(se);
				incomingGuards[inBlock] = incoming;
				CollectFromBlock(se, incoming, phi.mParent, inBlock, visitedBlocks, depth + 1);
			}
			// Not even asking keeps the set of analyzed values as small as upstream's.
			if (incoming.mRewriteMap.IsEmpty)
				return (null, .CouldNotCompute);
			if (!incoming.mRewriteMap.TryGetValue(se.GetSCEV(phi.GetIncomingValue(incomingIdx)), let s))
				return (null, .CouldNotCompute);
			let bounded = s as SCEVMinMaxExpr;
			if (bounded == null)
				return (null, .CouldNotCompute);
			if (let bound = bounded.mOperands[0] as SCEVConstant)
				return (bound, s.mKind);
			return (null, .CouldNotCompute);
		}

		var (bound, kind) = GetMinMaxConst(0);
		for (int i = 1; i < phi.NumIncoming; i++)
		{
			if (bound == null)
				return;
			let (other, otherKind) = GetMinMaxConst(i);
			if (other == null || otherKind != kind)
				return;
			let a = bound.mValue.mValue;
			let b = other.mValue.mValue;
			bool keep;
			switch (kind)
			{
			case .UMax: keep = a.ULt(b);
			case .SMax: keep = a.SLt(b);
			case .UMin: keep = a.UGt(b);
			case .SMin: keep = a.SGt(b);
			default: Runtime.FatalError("Trying to merge non-MinMaxExpr SCEVs.");
			}
			if (!keep)
				bound = other;
		}
		if (bound == null)
			return;
		let lhs = se.GetSCEV(phi);
		guards.mRewriteMap.TryAdd(lhs, se.GetMinMaxExpr(kind, scope List<SCEV>() { bound, lhs }));
	}

	/// Recursively collect loop guards in \p Guards, starting from
	/// block \p Block with predecessor \p Pred. The intended starting point
	/// is to collect from a loop header and its predecessor.
	public static void CollectFromBlock(ScalarEvolution se, LoopGuards guards, BasicBlock block, BasicBlock pred, HashSet<BasicBlock> visitedBlocks,
		int depth = 0)
	{
		var guards;
		var block;
		var pred;

		let exprsToRewrite = scope List<SCEV>();
		void CollectCondition(CmpPredicate predicate, SCEV lhs, SCEV rhs, Dictionary<SCEV, SCEV> rewriteMap, LoopGuards divGuards)
		{
			var predicate, lhs, rhs;
			// WARNING: It is generally unsound to apply any wrap flags to the proposed
			// replacement SCEV which isn't directly implied by the structure of that
			// SCEV.  In particular, using contextual facts to imply flags is *NOT*
			// legal.  See the scoping rules for flags in the header to understand why.
			// Check for a condition of the form (-C1 + X < C2).  InstCombine will
			// create this form when combining two checks of the form (X u< C2 + C1) and
			// (X >=u C1).
			bool MatchRangeCheckIdiom()
			{
				SCEVConstant c1 = null;
				SCEVUnknown lhsUnknown = null;
				let c2 = rhs as SCEVConstant;
				if ((!Match(lhs, m_scev_Add(m_SCEVConstant(ref c1), m_SCEVUnknown(ref lhsUnknown)))) || c2 == null)
					return false;

				let exactRegion = ConstantRange.MakeExactICmpRegion(predicate, c2.mValue.mValue).Sub(ConstantRange(c1.mValue.mValue));

				// Bail out, unless we have a non-wrapping, monotonic range.
				if (exactRegion.IsWrappedSet || exactRegion.IsFullSet)
					return false;
				let rewrittenLHS = rewriteMap.TryGetValue(lhsUnknown, let known) ? known : lhsUnknown;
				rewriteMap[lhsUnknown] = se.GetUMaxExpr(se.GetConstant(exactRegion.UnsignedMin),
					se.GetUMinExpr(rewrittenLHS, se.GetConstant(exactRegion.UnsignedMax)));
				exprsToRewrite.Add(lhsUnknown);
				return true;
			}
			if (MatchRangeCheckIdiom())
				return;

			// Do not apply information for constants or if RHS contains an AddRec.
			if ((lhs is SCEVConstant) || se.ContainsAddRecurrence(rhs))
				return;

			// If RHS is SCEVUnknown, make sure the information is applied to it.
			if (!(lhs is SCEVUnknown) && (rhs is SCEVUnknown))
			{
				Swap!(lhs, rhs);
				predicate = predicate.Swapped;
			}

			// Puts rewrite rule From -> To into the rewrite map. Also if From
			// and FromRewritten are the same (i.e. there has been no rewrite
			// registered for From), then puts this value in the list of rewritten
			// expressions.
			void AddRewrite(SCEV from, SCEV fromRewritten, SCEV to)
			{
				if (from == fromRewritten)
					exprsToRewrite.Add(from);
				rewriteMap[from] = to;
			}

			// Checks whether S has already been rewritten. In that case returns the
			// existing rewrite because we want to chain further rewrites onto the
			// already rewritten value. Otherwise returns S.
			SCEV GetMaybeRewritten(SCEV s)
			{
				if (rewriteMap.TryGetValue(s, let known))
					return known;
				return s;
			}

			let rewrittenLHS = GetMaybeRewritten(lhs);
			// Apply divisibility information when computing the constant multiple.
			let dividesBy = se.GetConstantMultiple(divGuards.Rewrite(rewrittenLHS));

			// Collect rewrites for LHS and its transitive operands based on the
			// condition.
			// For min/max expressions, also apply the guard to its operands:
			//  'min(a, b) >= c'   ->   '(a >= c) and (b >= c)',
			//  'min(a, b) >  c'   ->   '(a >  c) and (b >  c)',
			//  'max(a, b) <= c'   ->   '(a <= c) and (b <= c)',
			//  'max(a, b) <  c'   ->   '(a <  c) and (b <  c)'.
			// We cannot express strict predicates in SCEV, so instead we replace them
			// with non-strict ones against plus or minus one of RHS depending on the
			// predicate.
			let one = se.GetOne(rhs.mType);
			switch (predicate)
			{
			case .IULT:
				if (rhs.mType.IsPointer)
					return;
				rhs = se.GetUMaxExpr(rhs, one);
				fallthrough;
			case .ISLT:
				rhs = se.GetMinusSCEV(rhs, one);
				rhs = ScalarEvolution.GetPreviousSCEVDivisibleByDivisor(rhs, dividesBy, se);
			case .IUGT, .ISGT:
				rhs = se.GetAddExpr(rhs, one);
				rhs = ScalarEvolution.GetNextSCEVDivisibleByDivisor(rhs, dividesBy, se);
			case .IULE, .ISLE:
				rhs = ScalarEvolution.GetPreviousSCEVDivisibleByDivisor(rhs, dividesBy, se);
			case .IUGE, .ISGE:
				rhs = ScalarEvolution.GetNextSCEVDivisibleByDivisor(rhs, dividesBy, se);
			default:
				break;
			}

			let worklist = scope List<SCEV>()..Add(lhs);
			let visited = scope HashSet<SCEV>();

			void EnqueueOperands(SCEVNAryExpr s)
			{
				worklist.AddRange(s.mOperands);
			}

			while (!worklist.IsEmpty)
			{
				let from = worklist.PopBack();
				if (from is SCEVConstant)
					continue;
				if (!visited.Add(from))
					continue;
				let fromRewritten = GetMaybeRewritten(from);
				SCEV to = null;

				switch (predicate)
				{
				case .IULT, .IULE:
					to = se.GetUMinExpr(fromRewritten, rhs);
					if (let uMax = fromRewritten as SCEVUMaxExpr)
						EnqueueOperands(uMax);
				case .ISLT, .ISLE:
					to = se.GetSMinExpr(fromRewritten, rhs);
					if (let sMax = fromRewritten as SCEVSMaxExpr)
						EnqueueOperands(sMax);
				case .IUGT, .IUGE:
					to = se.GetUMaxExpr(fromRewritten, rhs);
					if (let uMin = fromRewritten as SCEVUMinExpr)
						EnqueueOperands(uMin);
				case .ISGT, .ISGE:
					to = se.GetSMaxExpr(fromRewritten, rhs);
					if (let sMin = fromRewritten as SCEVSMinExpr)
						EnqueueOperands(sMin);
				case .IEQ:
					if (rhs is SCEVConstant)
						to = rhs;
				case .INE:
					if (Match(rhs, m_scev_Zero()))
					{
						let oneAlignedUp = ScalarEvolution.GetNextSCEVDivisibleByDivisor(one, dividesBy, se);
						to = se.GetUMaxExpr(fromRewritten, oneAlignedUp);
					}
					else
					{
						// LHS != RHS can be rewritten as (LHS - RHS) = UMax(1, LHS - RHS),
						// but creating the subtraction eagerly is expensive. Track the
						// inequalities in a separate map, and materialize the rewrite lazily
						// when encountering a suitable subtraction while re-writing.
						if (lhs.mType.IsPointer)
						{
							lhs = se.GetLosslessPtrToIntExpr(lhs);
							rhs = se.GetLosslessPtrToIntExpr(rhs);
							if ((lhs is SCEVCouldNotCompute) || (rhs is SCEVCouldNotCompute))
								break;
						}
						SCEVConstant c = null;
						SCEV a = null;
						SCEV b = null;
						if (Match(rhs, m_scev_Add(m_SCEVConstant(ref c), m_SCEV(ref a))) &&
							Match(lhs, m_scev_Add(m_scev_Specific(c), m_SCEV(ref b))))
						{
							rhs = a;
							lhs = b;
						}
						guards.mNotEqual.Add(.(lhs, rhs));
						continue;
					}
				default:
					break;
				}

				if (to != null)
					AddRewrite(from, fromRewritten, to);
			}
		}

		let terms = scope List<(Value cond, bool enterIfTrue)>();
		// First, collect information from assumptions dominating the loop.
		for (let call in se.mAssumptions.GetAssumptions(.. scope .()))
		{
			if (se.mTree.Dominates(call, block))
				terms.Add((call.GetOperand(0), true));
		}

		// Second, collect information from llvm.experimental.guards dominating the loop.
		if (let guardDecl = se.mFunc.mModule.GetNamed("llvm.experimental.guard"))
		{
			for (let user in guardDecl.Users)
			{
				let guard = AsIntrinsicInst(user);
				if (guard != null && guard.mParent.mFunc == block.mFunc && se.mTree.Dominates(guard, block))
					terms.Add((guard.GetOperand(0), true));
			}
		}

		// Third, collect conditions from dominating branches. Starting at the loop
		// predecessor, climb up the predecessor chain, as long as there are
		// predecessors that can be found that have unique successors leading to the
		// original header.
		// TODO: share this logic with isLoopEntryGuardedByCond.
		int numCollectedConditions = 0;
		visitedBlocks.Add(block);
		var pair = (pred, block);
		for (; pair.0 != null; pair = se.GetPredecessorWithUniqueSuccessorForBB(pair.0))
		{
			visitedBlocks.Add(pair.1);
			let loopEntryPredicate = AsBranchInst(pair.0.Terminator);
			if (loopEntryPredicate == null || loopEntryPredicate.IsUnconditional)
				continue;

			terms.Add((loopEntryPredicate.GetOperand(0), loopEntryPredicate.GetSuccessor(0) == pair.1));
			numCollectedConditions++;

			// If we are recursively collecting guards stop after 2
			// conditions to limit compile-time impact for now.
			if (depth > 0 && numCollectedConditions == 2)
				break;
		}
		// Finally, if we stopped climbing the predecessor chain because
		// there wasn't a unique one to continue, try to collect conditions
		// for PHINodes by recursively following all of their incoming
		// blocks and try to merge the found conditions to build a new one
		// for the Phi.
		if (pair.1.HasNPredecessorsOrMore(2) && depth < ScalarEvolution.cMaxLoopGuardCollectionDepth)
		{
			let incomingGuards = scope Dictionary<BasicBlock, LoopGuards>();
			defer
			{
				for (let incoming in incomingGuards.Values)
					delete incoming;
			}
			for (let phi in pair.1.Phis)
				LoopGuards.CollectFromPHI(se, guards, phi, visitedBlocks, incomingGuards, depth);
		}

		// Now apply the information from the collected conditions to
		// Guards.RewriteMap. Conditions are processed in reverse order, so the
		// earliest conditions is processed first, except guards with divisibility
		// information, which are moved to the back. This ensures the SCEVs with the
		// shortest dependency chains are constructed first.
		let guardsToProcess = scope List<(CmpPredicate, SCEV, SCEV)>();
		for (int i = terms.Count - 1; i >= 0; i--)
		{
			let (term, enterIfTrue) = terms[i];
			let worklist = scope List<Value>();
			let visited = scope HashSet<Value>();
			worklist.Add(term);
			while (!worklist.IsEmpty)
			{
				let cond = worklist.PopBack();
				if (!visited.Add(cond))
					continue;

				if (let cmp = AsICmpInst(cond))
				{
					CmpPredicate predicate = enterIfTrue ? cmp.mPredicate : cmp.mPredicate.Inverse;
					var lhs = se.GetSCEV(cmp.GetOperand(0));
					var rhs = se.GetSCEV(cmp.GetOperand(1));
					// If LHS is a constant, apply information to the other expression.
					// TODO: If LHS is not a constant, check if using CompareSCEVComplexity
					// can improve results.
					if (lhs is SCEVConstant)
					{
						Swap!(lhs, rhs);
						predicate = predicate.Swapped;
					}
					guardsToProcess.Add((predicate, lhs, rhs));
					continue;
				}

				Value l = null;
				Value r = null;
				if (enterIfTrue ? Match(cond, m_LogicalAnd(m_Value(ref l), m_Value(ref r))) :
					Match(cond, m_LogicalOr(m_Value(ref l), m_Value(ref r))))
				{
					worklist.Add(l);
					worklist.Add(r);
				}
			}
		}

		// Process divisibility guards in reverse order to populate DivGuards early.
		let multiples = scope Dictionary<SCEV, APInt>();
		let divGuards = scope LoopGuards(se);
		for (let (predicate, lhs, rhs) in guardsToProcess)
		{
			if (!ScalarEvolution.IsDivisibilityGuard(lhs, rhs, se))
				continue;
			ScalarEvolution.CollectDivisibilityInformation(predicate, lhs, rhs, divGuards.mRewriteMap, multiples, se);
		}

		for (let (predicate, lhs, rhs) in guardsToProcess)
			CollectCondition(predicate, lhs, rhs, guards.mRewriteMap, divGuards);

		// Apply divisibility information last. This ensures it is applied to the
		// outermost expression after other rewrites for the given value.
		for (let (k, divisor) in multiples)
		{
			let divisorSCEV = se.GetConstant(divisor);
			guards.mRewriteMap[k] =
				se.GetMulExpr(se.GetUDivExpr(ScalarEvolution.ApplyDivisibilityOnMinMaxExpr(guards.Rewrite(k), divisor, se), divisorSCEV), divisorSCEV);
			exprsToRewrite.Add(k);
		}

		// Let the rewriter preserve NUW/NSW flags if the unsigned/signed ranges of
		// the replacement expressions are contained in the ranges of the replaced
		// expressions.
		guards.mPreserveNUW = true;
		guards.mPreserveNSW = true;
		for (let expr in exprsToRewrite)
		{
			let rewriteTo = guards.mRewriteMap[expr];
			guards.mPreserveNUW &= se.GetUnsignedRange(expr).Contains(se.GetUnsignedRange(rewriteTo));
			guards.mPreserveNSW &= se.GetSignedRange(expr).Contains(se.GetSignedRange(rewriteTo));
		}

		// Now that all rewrite information is collect, rewrite the collected
		// expressions with the information in the map. This applies information to
		// sub-expressions.
		if (exprsToRewrite.Count > 1)
		{
			for (var expr in exprsToRewrite)
			{
				let rewriteTo = guards.mRewriteMap[expr];
				guards.mRewriteMap.Remove(expr);
				guards.mRewriteMap[expr] = guards.Rewrite(rewriteTo);
			}
		}
	}

	/// Try to apply the collected loop guards to \p Expr.
	class Rewriter : SCEVRewriteVisitor
	{
		LoopGuards mGuards;
		SCEVFlags mFlagMask;

		public this(ScalarEvolution se, LoopGuards guards) : base(se)
		{
			mGuards = guards;
			if (guards.mPreserveNUW)
				mFlagMask |= .NUW;
			if (guards.mPreserveNSW)
				mFlagMask |= .NSW;
		}

		SCEV Lookup(SCEV s)
		{
			if (mGuards.mRewriteMap.TryGetValue(s, let result))
				return result;
			return null;
		}

		protected override SCEV VisitAddRecExpr(SCEVAddRecExpr s) => s;
		protected override SCEV VisitUnknown(SCEVUnknown s) => Lookup(s) ?? s;

		protected override SCEV VisitZeroExtendExpr(SCEVZeroExtendExpr s)
		{
			if (let known = Lookup(s))
				return known;
			// If we didn't find the extact ZExt expr in the map, check if there's an entry for a smaller ZExt we can use instead.
			let operand = s.mOperands[0];
			int bits = s.mType.ScalarSizeInBits / 2;
			while (bits % 8 == 0 && bits >= 8 && bits > operand.mType.ScalarSizeInBits)
			{
				let narrow = mSE.GetZeroExtendExpr(operand, mSE.Context.GetInt(bits));
				if (let known = Lookup(narrow))
					return mSE.GetZeroExtendExpr(known, s.mType);
				bits /= 2;
			}
			return base.VisitZeroExtendExpr(s);
		}

		protected override SCEV VisitSignExtendExpr(SCEVSignExtendExpr s) => Lookup(s) ?? base.VisitSignExtendExpr(s);
		protected override SCEV VisitUMinExpr(SCEVUMinExpr s) => Lookup(s) ?? base.VisitUMinExpr(s);
		protected override SCEV VisitSMinExpr(SCEVSMinExpr s) => Lookup(s) ?? base.VisitSMinExpr(s);

		/// If s is a subtraction (A - B) where A != B, returns umax(s, 1), otherwise null.
		SCEV RewriteSubtraction(SCEV s)
		{
			SCEV lhs = null;
			SCEV rhs = null;
			if (!ScalarEvolution.MatchBinarySub(s, ref lhs, ref rhs) || !mGuards.mNotEqual.Contains(.(lhs, rhs)))
				return null;
			let oneAlignedUp = ScalarEvolution.GetNextSCEVDivisibleByDivisor(mSE.GetOne(s.mType), mSE.GetConstantMultiple(s), mSE);
			return mSE.GetUMaxExpr(oneAlignedUp, s);
		}

		protected override SCEV VisitAddExpr(SCEVAddExpr s)
		{
			if (let rewritten = RewriteSubtraction(s))
				return rewritten;

			// Trip count expressions sometimes consist of adding 3 operands, i.e. (Const + A + B). There may be guard info for A + B,
			// and if so, apply it.
			if (s.mOperands[0] is SCEVConstant && s.mOperands.Length == 3)
			{
				let add = mSE.GetAddExpr(s.mOperands[1], s.mOperands[2]);
				if (let rewritten = RewriteSubtraction(add))
					return mSE.GetAddExpr(s.mOperands[0], rewritten, s.GetFlags(mFlagMask));
				if (let known = Lookup(add))
					return mSE.GetAddExpr(s.mOperands[0], known);
			}
			// Operands are only replaced with equivalent values, so transfer the flags from the original expression.
			let operands = scope List<SCEV>();
			return VisitOperands(s, operands) ? mSE.GetAddExpr(operands, s.GetFlags(mFlagMask)) : s;
		}

		protected override SCEV VisitMulExpr(SCEVMulExpr s)
		{
			let operands = scope List<SCEV>();
			return VisitOperands(s, operands) ? mSE.GetMulExpr(operands, s.GetFlags(mFlagMask)) : s;
		}
	}
}

extension ScalarEvolution
{
	/// Rewrites an expression with what the conditions around the loop say.
	public SCEV ApplyLoopGuards(SCEV s, Loop loop)
	{
		let guards = scope LoopGuards(this);
		LoopGuards.Collect(loop, this, guards);
		return guards.Rewrite(s);
	}

	public SCEV ApplyLoopGuards(SCEV s, LoopGuards guards) => guards.Rewrite(s);


	// Return a new SCEV that modifies Expr to the closest number divides by
	// Divisor and less or equal than Expr. For now, only handle constant
	// Expr.
	public static SCEV GetPreviousSCEVDivisibleByDivisor(SCEV expr, APInt divisorVal, ScalarEvolution se)
	{
		APInt exprVal = default;
		if (!Match(expr, m_scev_APInt(ref exprVal)) || exprVal.IsNegative || !divisorVal.IsStrictlyPositive)
			return expr;
		let rem = exprVal.URem(divisorVal);
		// return the SCEV: Expr - Expr % Divisor
		return se.GetConstant(exprVal - rem);
	}

	// Return a new SCEV that modifies Expr to the closest number divides by
	// Divisor and greater or equal than Expr. For now, only handle constant
	// Expr.
	public static SCEV GetNextSCEVDivisibleByDivisor(SCEV expr, APInt divisorVal, ScalarEvolution se)
	{
		APInt exprVal = default;
		if (!Match(expr, m_scev_APInt(ref exprVal)) || exprVal.IsNegative || !divisorVal.IsStrictlyPositive)
			return expr;
		let rem = exprVal.URem(divisorVal);
		if (rem.IsZero)
			return expr;
		// return the SCEV: Expr + Divisor - Expr % Divisor
		return se.GetConstant((exprVal + divisorVal) - rem);
	}

	public static bool CollectDivisibilityInformation(CmpPredicate predicate, SCEV lhs, SCEV rhs, Dictionary<SCEV, SCEV> divInfo, Dictionary<SCEV,
		APInt> multiples, ScalarEvolution se)
	{
		var se;
		// If we have LHS == 0, check if LHS is computing a property of some unknown
		// SCEV %v which we can rewrite %v to express explicitly.
		if (predicate != .IEQ || !Match(rhs, m_scev_Zero()))
			return false;
		// If LHS is A % B, i.e. A % B == 0, rewrite A to (A /u B) * B to
		// explicitly express that.
		SCEVUnknown uRemLHS = null;
		SCEV uRemRHS = null;
		if (!Match(lhs, m_scev_URem(m_SCEVUnknown(ref uRemLHS), m_SCEV(ref uRemRHS), se)))
			return false;

		let multiple = se.GetMulExpr(se.GetUDivExpr(uRemLHS, uRemRHS), uRemRHS);
		divInfo[uRemLHS] = multiple;
		if (let c = uRemRHS as SCEVConstant)
			multiples[uRemLHS] = c.mValue.mValue;
		return true;
	}

	// Check if the condition is a divisibility guard (A % B == 0).
	public static bool IsDivisibilityGuard(SCEV lhs, SCEV rhs, ScalarEvolution se)
	{
		var se;
		SCEV x = null;
		SCEV y = null;
		return Match(lhs, m_scev_URem(m_SCEV(ref x), m_SCEV(ref y), se)) && rhs.IsZero;
	}

	// Apply divisibility by Divisor on MinMaxExpr with constant values,
	// recursively. This is done by aligning up/down the constant value to the
	// Divisor.
	public static SCEV ApplyDivisibilityOnMinMaxExpr(SCEV minMaxExpr, APInt divisor, ScalarEvolution se)
	{
		var minMaxExpr;
		// Return true if Expr is a MinMax SCEV expression with a non-negative
		// constant operand. If so, return in SCTy the SCEV type and in RHS
		// the non-constant operand and in LHS the constant operand.
		bool IsMinMaxSCEVWithNonNegativeConstant(SCEV expr, ref SCEVKind scTy, ref SCEV lhs, ref SCEV rhs)
		{
			if (let minMax = expr as SCEVMinMaxExpr)
			{
				if (minMax.mOperands.Length != 2)
					return false;
				if (let c = minMax.mOperands[0] as SCEVConstant)
				{
					if (c.mValue.mValue.IsNegative)
						return false;
					scTy = minMax.mKind;
					lhs = minMax.mOperands[0];
					rhs = minMax.mOperands[1];
					return true;
				}
			}
			return false;
		}

		SCEV minMaxLHS = null;
		SCEV minMaxRHS = null;
		SCEVKind scTy = default;
		if (!IsMinMaxSCEVWithNonNegativeConstant(minMaxExpr, ref scTy, ref minMaxLHS, ref minMaxRHS))
			return minMaxExpr;
		bool isMin = (minMaxExpr is SCEVSMinExpr) || (minMaxExpr is SCEVUMinExpr);
		let divisibleExpr = isMin ? GetPreviousSCEVDivisibleByDivisor(minMaxLHS, divisor, se) : GetNextSCEVDivisibleByDivisor(minMaxLHS, divisor, se);
		let ops = scope List<SCEV>()..AddRange(scope SCEV[](ApplyDivisibilityOnMinMaxExpr(minMaxRHS, divisor, se), divisibleExpr));
		return se.GetMinMaxExpr(scTy, ops);
	}
}
