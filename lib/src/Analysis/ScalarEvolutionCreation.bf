// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/ScalarEvolution.cpp (expressions for values)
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
	/// Push users of the given Instruction onto the given Worklist.
	static void PushDefUseChildren(Instruction inst, List<Instruction> worklist, HashSet<Instruction> visited)
	{
		// Push the def-use children onto the Worklist stack.
		for (let u in inst.Users)
		{
			let userInsn = (Instruction)u;
			if (visited.Add(userInsn))
				worklist.Add(userInsn);
		}
	}

	/// Takes SCEV S and Loop L. For each AddRec sub-expression, use its start
	/// expression in case its Loop is L. If it is not L then
	/// if IgnoreOtherLoops is true then use AddRec itself
	/// otherwise rewrite cannot be done.
	/// If SCEV contains non-invariant unknown SCEV rewrite cannot be done.
	/// Rewrites the recurrences of a loop, and notes what else depends on loops.
	abstract class LoopRewriter : SCEVRewriteVisitor
	{
		protected Loop mLoop;
		protected bool mSeenLoopVariantSCEVUnknown;
		protected bool mSeenOtherLoops;

		protected this(Loop loop, ScalarEvolution se) : base(se) { mLoop = loop; }

		protected override SCEV VisitUnknown(SCEVUnknown s)
		{
			if (!mSE.IsLoopInvariant(s, mLoop))
				mSeenLoopVariantSCEVUnknown = true;
			return s;
		}
	}

	/// Takes an expression S and rewrites its recurrences of the loop to their start values.
	class SCEVInitRewriter : LoopRewriter
	{
		this(Loop loop, ScalarEvolution se) : base(loop, se) {}

		public static SCEV Rewrite(SCEV s, Loop loop, ScalarEvolution se, bool ignoreOtherLoops = true)
		{
			let rewriter = scope Self(loop, se);
			let result = rewriter.Visit(s);
			if (rewriter.mSeenLoopVariantSCEVUnknown || (rewriter.mSeenOtherLoops && !ignoreOtherLoops))
				return se.CouldNotCompute;
			return result;
		}

		protected override SCEV VisitAddRecExpr(SCEVAddRecExpr s)
		{
			if (s.mLoop == mLoop)
				return s.mOperands[0];
			mSeenOtherLoops = true;
			return s;
		}
	}

	/// Rewrites the recurrences of the loop to their values after the increment.
	class SCEVPostIncRewriter : LoopRewriter
	{
		this(Loop loop, ScalarEvolution se) : base(loop, se) {}

		public static SCEV Rewrite(SCEV s, Loop loop, ScalarEvolution se)
		{
			let rewriter = scope Self(loop, se);
			let result = rewriter.Visit(s);
			return rewriter.mSeenLoopVariantSCEVUnknown ? se.CouldNotCompute : result;
		}

		protected override SCEV VisitAddRecExpr(SCEVAddRecExpr s) => (s.mLoop == mLoop) ? s.GetPostIncExpr(mSE) : s;
	}

	/// Rewrites the recurrences of the loop to their values one iteration earlier.
	class SCEVShiftRewriter : LoopRewriter
	{
		bool mValid = true;

		this(Loop loop, ScalarEvolution se) : base(loop, se) {}

		public static SCEV Rewrite(SCEV s, Loop loop, ScalarEvolution se)
		{
			let rewriter = scope Self(loop, se);
			let result = rewriter.Visit(s);
			return (rewriter.mValid && !rewriter.mSeenLoopVariantSCEVUnknown) ? result : se.CouldNotCompute;
		}

		protected override SCEV VisitAddRecExpr(SCEVAddRecExpr s)
		{
			if (s.mLoop == mLoop && s.IsAffine)
				return mSE.GetMinusSCEV(s, s.GetStepRecurrence(mSE));
			mValid = false;
			return s;
		}
	}

	/// This class evaluates the compare condition by matching it against the condition of loop latch. If there is a match we
	/// assume a true value for the condition while building SCEV nodes.
	class SCEVBackedgeConditionFolder : LoopRewriter
	{
		/// Loop back condition.
		Value mBackedgeCond;
		/// Whether the back edge is taken when the condition is true.
		bool mIsPositive;

		this(Loop loop, Value condition, bool isPositive, ScalarEvolution se) : base(loop, se)
		{
			mBackedgeCond = condition;
			mIsPositive = isPositive;
		}

		public static SCEV Rewrite(SCEV s, Loop loop, ScalarEvolution se)
		{
			bool isPositive = false;
			Value condition = null;
			if (let latch = loop.Latch)
			{
				let branch = AsBranchInst(latch.Terminator);
				if (branch == null || !branch.IsConditional)
					return s;
				condition = branch.GetOperand(0);
				isPositive = branch.GetSuccessor(0) == loop.Header;
			}
			return scope Self(loop, condition, isPositive, se).Visit(s);
		}

		/// The value of a condition, or null.
		SCEV CompareWithBackedgeCondition(Value condition)
		{
			if (mBackedgeCond != condition)
				return null;
			return mIsPositive ? mSE.GetOne(mSE.Context.Int1Type) : mSE.GetZero(mSE.Context.Int1Type);
		}

		protected override SCEV VisitUnknown(SCEVUnknown s)
		{
			if (mSE.IsLoopInvariant(s, mLoop))
				return s;
			let inst = (Instruction)s.mValue;
			if (inst.mOpcode == .Select)
			{
				if (let condition = CompareWithBackedgeCondition(inst.GetOperand(0)))
					return mSE.GetSCEV(condition.IsOne ? inst.GetOperand(1) : inst.GetOperand(2));
				return s;
			}
			return CompareWithBackedgeCondition(inst) ?? s;
		}
	}

	struct BinaryOp
	{
		public Opcode mOpcode;
		public Value mLHS;
		public Value mRHS;
		public bool mIsNSW = false;
		public bool mIsNUW = false;
		/// Op is set if this BinaryOp corresponds to a concrete LLVM instruction or
		/// constant expression.
		public User mOp = null;

		public this(User op)
		{
			mOpcode = op.AnyOpcode;
			mLHS = op.GetOperand(0);
			mRHS = op.GetOperand(1);
			mOp = op;
			if (let obo = AsOverflowingBinaryOperator(op))
			{
				mIsNSW = obo.HasNoSignedWrap;
				mIsNUW = obo.HasNoUnsignedWrap;
			}
		}

		public this(Opcode opcode, Value lhs, Value rhs, bool isNSW = false, bool isNUW = false)
		{
			mOpcode = opcode;
			mLHS = lhs;
			mRHS = rhs;
			mIsNSW = isNSW;
			mIsNUW = isNUW;
		}
	}

	/// Try to map V into a BinaryOp, and return std::nullopt on failure.
	static BinaryOp? MatchBinaryOp(Value v, DataLayout dl, AssumptionCache ac, DominatorTree dt, Instruction cxtI)
	{
		let op = AsOperator(v);
		if (op == null)
			return null;

		// Implementation detail: all the cleverness here should happen without
		// creating new SCEV expressions -- our caller knowns tricks to avoid creating
		// SCEV expressions when possible, and we should not break that.
		switch (op.AnyOpcode)
		{
		case .Add, .Sub, .Mul, .UDiv, .URem, .And, .AShr, .Shl:
			return BinaryOp(op);
		case .Or:
			// Convert or disjoint into add nuw nsw.
			if (((Instruction)op).IsDisjoint)
				return BinaryOp(.Add, op.GetOperand(0), op.GetOperand(1), true, true);
			return BinaryOp(op);
		case .Xor:
			if (let rhsc = op.GetOperand(1) as ConstantInt)
			{
				// If the RHS of the xor is a signmask, then this is just an add.
				// Instcombine turns add of signmask into xor as a strength reduction step.
				if (rhsc.mValue.IsSignedMin)
					return BinaryOp(.Add, op.GetOperand(0), op.GetOperand(1));
			}
			// Binary `xor` is a bit-wise `add`.
			if (v.mType.IsIntegerOf(1))
				return BinaryOp(.Add, op.GetOperand(0), op.GetOperand(1));
			return BinaryOp(op);
		case .LShr:
			// Turn logical shift right of a constant into a unsigned divide.
			if (let sa = op.GetOperand(1) as ConstantInt)
			{
				int bitWidth = op.mType.BitWidth;

				// If the shift count is not less than the bitwidth, the result of
				// the shift is undefined. Don't try to analyze it, because the
				// resolution chosen here may differ from the resolution chosen in
				// other parts of the compiler.
				if (sa.mValue.ULt((uint64)bitWidth))
				{
					let x = ConstantInt.Get(sa.Context, APInt.OneBit(bitWidth, (int)sa.ZExtValue));
					return BinaryOp(.UDiv, op.GetOperand(0), x);
				}
			}
			return BinaryOp(op);
		case .ExtractValue:
			let evi = (ValueIndexInst)op;
			if (evi.mIndices.Count != 1 || evi.mIndices[0] != 0)
				break;

			let wo = AsWithOverflowInst(evi.GetOperand(0));
			if (wo == null)
				break;

			Opcode binOp = wo.IntrinsicBinaryOp;
			bool signed = wo.IsSignedIntrinsic;
			// TODO: Should add nuw/nsw flags for mul as well.
			if (binOp == .Mul || !IsOverflowIntrinsicNoWrap(wo, dt))
				return BinaryOp(binOp, wo.GetOperand(0), wo.GetOperand(1));

			// Now that we know that all uses of the arithmetic-result component of
			// CI are guarded by the overflow check, we can go ahead and pretend
			// that the arithmetic is non-overflowing.
			return BinaryOp(binOp, wo.GetOperand(0), wo.GetOperand(1), signed, !signed);
		default:
			break;
		}

		// Recognise intrinsic loop.decrement.reg, and as this has exactly the same
		// semantics as a Sub, return a binary sub expression.
		if (let ii = AsIntrinsicInst(v))
		{
			if (ii.IntrinsicID == .LoopDecrementReg)
				return BinaryOp(.Sub, ii.GetOperand(0), ii.GetOperand(1));
		}

		return null;
	}

	/// Helper function to createAddRecFromPHIWithCasts. We have a phi
	/// node whose symbolic (unknown) SCEV is SymbolicPHI, which is updated via
	/// the loop backedge by a SCEVAddExpr, possibly also with a few casts on the
	/// way. This function checks if Op, an operand of this SCEVAddExpr,
	/// follows one of the following patterns:
	/// Op == (SExt ix (Trunc iy (%SymbolicPHI) to ix) to iy)
	/// Op == (ZExt ix (Trunc iy (%SymbolicPHI) to ix) to iy)
	/// If the SCEV expression of Op conforms with one of the expected patterns
	/// we return the type of the truncation operation, and indicate whether the
	/// truncated type should be treated as signed/unsigned by setting
	/// Signed to true/false, respectively.
	static IRType IsSimpleCastedPHI(SCEV op, SCEVUnknown symbolicPHI, ref bool signed, ScalarEvolution se)
	{
		var symbolicPHI;
		// The case where Op == SymbolicPHI (that is, with no type conversions on
		// the way) is handled by the regular add recurrence creating logic and
		// would have already been triggered in createAddRecForPHI. Reaching it here
		// means that createAddRecFromPHI had failed for this PHI before (e.g.,
		// because one of the other operands of the SCEVAddExpr updating this PHI is
		// not invariant).
		//
		// Here we look for the case where Op = (ext(trunc(SymbolicPHI))), and in
		// this case predicates that allow us to prove that Op == SymbolicPHI will
		// be added.
		if (op == symbolicPHI)
			return null;

		int sourceBits = (int)se.GetTypeSizeInBits(symbolicPHI.mType);
		int newBits = (int)se.GetTypeSizeInBits(op.mType);
		if (sourceBits != newBits)
			return null;

		if (Match(op, m_scev_SExt(m_scev_Trunc(m_scev_Specific(symbolicPHI)))))
		{
			signed = true;
			return ((SCEVCastExpr)op).mOperands[0].mType;
		}
		if (Match(op, m_scev_ZExt(m_scev_Trunc(m_scev_Specific(symbolicPHI)))))
		{
			signed = false;
			return ((SCEVCastExpr)op).mOperands[0].mType;
		}
		return null;
	}

	static Loop IsIntegerLoopHeaderPHI(PHINode pn, LoopInfo li)
	{
		if (!pn.mType.IsInteger)
			return null;
		let l = li.GetLoop(pn.mParent);
		if (l == null || l.Header != pn.mParent)
			return null;
		return l;
	}

	// Try to match a control flow sequence that branches out at BI and merges back
	// at Merge into a "C ? LHS : RHS" select pattern.  Return true on a successful
	// match.
	static bool BrPHIToSelect(DominatorTree dt, Instruction bi, PHINode merge, ref Value c, ref Value lhs, ref Value rhs)
	{
		c = bi.GetOperand(0);

		let leftEdge = BasicBlockEdge(bi.mParent, bi.GetSuccessor(0));
		let rightEdge = BasicBlockEdge(bi.mParent, bi.GetSuccessor(1));

		if (!leftEdge.IsSingleEdge)
			return false;

		let leftUse = merge.GetOperandUse(0);
		// The operands of a phi alternate with its blocks.
		let rightUse = merge.GetOperandUse(2);

		if (dt.Dominates(leftEdge, leftUse) && dt.Dominates(rightEdge, rightUse))
		{
			lhs = leftUse.mValue;
			rhs = rightUse.mValue;
			return true;
		}

		if (dt.Dominates(leftEdge, rightUse) && dt.Dominates(rightEdge, leftUse))
		{
			lhs = rightUse.mValue;
			rhs = leftUse.mValue;
			return true;
		}

		return false;
	}

	public static bool SCEVMinMaxExprContains(SCEV root, SCEV operandToFind, SCEVKind rootKind)
	{
		// We can only recurse into the SCEV expression of the same effective type
		// as the type of our root SCEV expression, and into zero-extensions.
		let nonSequential = SCEVSequentialMinMaxExpr.GetEquivalentNonSequentialSCEVType(rootKind);
		bool found = false;
		SCEVTraversal.VisitAll(root, scope [&] (s) =>
			{
				found = s == operandToFind;
				return !found && (s.mKind == rootKind || s.mKind == nonSequential || s.mKind == .ZeroExtend);
			}, scope [&] () => found);
		return found;
	}

	static SCEV CreateNodeForSelectViaUMinSeq(ScalarEvolution se, SCEV condExpr, SCEV trueExpr, SCEV falseExpr)
	{
		var condExpr;

		// i1 cond ? i1 x : i1 C  -->  C + (i1  cond ? (i1 x - i1 C) : i1 0)
		//
		// i1 cond ? i1 C : i1 x  -->  C + (i1  cond ? i1 0 : (i1 x - i1 C))
		// FIXME: while we can't legally model the case where both of the hands
		// are fully variable, we only require that the *difference* is constant.
		if (!(trueExpr is SCEVConstant) && !(falseExpr is SCEVConstant))
			return null;

		SCEV x = null;
		SCEV c = null;
		if (trueExpr is SCEVConstant)
		{
			condExpr = se.GetNotSCEV(condExpr);
			x = falseExpr;
			c = trueExpr;
		}
		else
		{
			x = trueExpr;
			c = falseExpr;
		}
		return se.GetAddExpr(c, se.GetUMinExpr(condExpr, se.GetMinusSCEV(x, c), true));
	}

	static SCEV CreateNodeForSelectViaUMinSeq(ScalarEvolution se, Value cond, Value trueVal, Value falseVal)
	{
		if (!(trueVal is ConstantInt) && !(falseVal is ConstantInt))
			return null;

		let seCond = se.GetSCEV(cond);
		let seTrue = se.GetSCEV(trueVal);
		let seFalse = se.GetSCEV(falseVal);
		return CreateNodeForSelectViaUMinSeq(se, seCond, seTrue, seFalse);
	}

	public SCEVFlags ProveNoWrapViaConstantRanges(SCEVAddRecExpr ar)
	{
		if (!ar.IsAffine)
			return .AnyWrap;

		SCEVFlags result = .AnyWrap;

		if (!ar.HasFlag(.NW))
		{
			let beCount = GetConstantMaxBackedgeTakenCount(ar.mLoop);
			if (let beCountMax = beCount as SCEVConstant)
			{
				let stepCR = GetSignedRange(ar.GetStepRecurrence(this));
				let beCountAP = beCountMax.mValue.mValue;
				int noOverflowBitWidth = beCountAP.ActiveBits + stepCR.MinSignedBits;
				if (((uint64)noOverflowBitWidth) <= GetTypeSizeInBits(ar.mType))
					result = ScalarEvolution.SetFlags(result, .NW);
			}
		}

		if (!ar.HasFlag(.NSW))
		{
			let addRecRange = GetSignedRange(ar);
			let incRange = GetSignedRange(ar.GetStepRecurrence(this));

			let nswRegion = ConstantRange.MakeGuaranteedNoWrapRegion(.Add, incRange, InstFlags.NSW);
			if (nswRegion.Contains(addRecRange))
				result = ScalarEvolution.SetFlags(result, .NSW);
		}

		if (!ar.HasFlag(.NUW))
		{
			let addRecRange = GetUnsignedRange(ar);
			let incRange = GetUnsignedRange(ar.GetStepRecurrence(this));

			let nuwRegion = ConstantRange.MakeGuaranteedNoWrapRegion(.Add, incRange, InstFlags.NUW);
			if (nuwRegion.Contains(addRecRange))
				result = ScalarEvolution.SetFlags(result, .NUW);
		}

		return result;
	}

	/// Try to prove NSW on \p AR by proving facts about conditions known  on
	/// entry and backedge.
	public SCEVFlags ProveNoSignedWrapViaInduction(SCEVAddRecExpr ar)
	{
		SCEVFlags result = ar.mFlags;

		if (ar.HasFlag(.NSW))
			return result;

		if (!ar.IsAffine)
			return result;

		// This function can be expensive, only try to prove NSW once per AddRec.
		if (!mSignedWrapViaInductionTried.Add(ar))
			return result;

		let step = ar.GetStepRecurrence(this);
		let l = ar.mLoop;

		// Check whether the backedge-taken count is SCEVCouldNotCompute.
		// Note that this serves two purposes: It filters out loops that are
		// simply not analyzable, and it covers the case where this code is
		// being called from within backedge-taken count analysis, such that
		// attempting to ask for the backedge-taken count would likely result
		// in infinite recursion. In the later case, the analysis code will
		// cope with a conservative value, and it will take care to purge
		// that value once it has finished.
		let maxBECount = GetConstantMaxBackedgeTakenCount(l);

		// Normally, in the cases we can prove no-overflow via a
		// backedge guarding condition, we can also compute a backedge
		// taken count for the loop.  The exceptions are assumptions and
		// guards present in the loop -- SCEV is not great at exploiting
		// these to compute max backedge taken counts, but can still use
		// these to prove lack of overflow.  Use this fact to avoid
		// doing extra work that may not pay off.
		if ((maxBECount is SCEVCouldNotCompute) && !mHasGuards && !mAssumptions.HasAssumptions)
			return result;

		// If the backedge is guarded by a comparison with the pre-inc  value the
		// addrec is safe. Also, if the entry is guarded by a comparison with the
		// start value and the backedge is guarded by a comparison with the post-inc
		// value, the addrec is safe.
		CmpPredicate pred = default;
		let overflowLimit = GetSignedOverflowLimitForStep(step, ref pred, this);
		if (overflowLimit != null &&
			(IsLoopBackedgeGuardedByCond(l, SameSignPredicate(pred), ar, overflowLimit) ||
			IsKnownOnEveryIteration(SameSignPredicate(pred), ar, overflowLimit)))
			result = ScalarEvolution.SetFlags(result, .NSW);
		return result;
	}

	/// Try to prove NUW on \p AR by proving facts about conditions known on
	/// entry and backedge.
	public SCEVFlags ProveNoUnsignedWrapViaInduction(SCEVAddRecExpr ar)
	{
		SCEVFlags result = ar.mFlags;

		if (ar.HasFlag(.NUW))
			return result;

		if (!ar.IsAffine)
			return result;

		// This function can be expensive, only try to prove NUW once per AddRec.
		if (!mUnsignedWrapViaInductionTried.Add(ar))
			return result;

		let step = ar.GetStepRecurrence(this);
		int bitWidth = (int)GetTypeSizeInBits(ar.mType);
		let l = ar.mLoop;

		// Check whether the backedge-taken count is SCEVCouldNotCompute.
		// Note that this serves two purposes: It filters out loops that are
		// simply not analyzable, and it covers the case where this code is
		// being called from within backedge-taken count analysis, such that
		// attempting to ask for the backedge-taken count would likely result
		// in infinite recursion. In the later case, the analysis code will
		// cope with a conservative value, and it will take care to purge
		// that value once it has finished.
		let maxBECount = GetConstantMaxBackedgeTakenCount(l);

		// Normally, in the cases we can prove no-overflow via a
		// backedge guarding condition, we can also compute a backedge
		// taken count for the loop.  The exceptions are assumptions and
		// guards present in the loop -- SCEV is not great at exploiting
		// these to compute max backedge taken counts, but can still use
		// these to prove lack of overflow.  Use this fact to avoid
		// doing extra work that may not pay off.
		if ((maxBECount is SCEVCouldNotCompute) && !mHasGuards && !mAssumptions.HasAssumptions)
			return result;

		// If the backedge is guarded by a comparison with the pre-inc  value the
		// addrec is safe. Also, if the entry is guarded by a comparison with the
		// start value and the backedge is guarded by a comparison with the post-inc
		// value, the addrec is safe.
		if (IsKnownPositive(step))
		{
			let n = GetConstant(APInt.Zero(bitWidth) - GetUnsignedRangeMax(step));
			if (IsLoopBackedgeGuardedByCond(l, .IULT, ar, n) || IsKnownOnEveryIteration(.IULT, ar, n))
				result = ScalarEvolution.SetFlags(result, .NUW);
		}

		return result;
	}

	// Analyze SymbolicPHI, a SCEV expression of a phi node, and check if the
	// computation that updates the phi follows the following pattern:
	//   (SExt/ZExt ix (Trunc iy (%SymbolicPHI) to ix) to iy) + InvariantAccum
	// which correspond to a phi->trunc->sext/zext->add->phi update chain.
	// If so, try to see if it can be rewritten as an AddRecExpr under some
	// Predicates. If successful, return them as a pair. Also cache the results
	// of the analysis.
	//
	// Example usage scenario:
	//    Say the Rewriter is called for the following SCEV:
	//    where:
	//    It will visitMul->visitAdd->visitSExt->visitTrunc->visitUnknown(%X),
	//    and call this function with %SymbolicPHI = %X.
	//
	//    The analysis will find that the value coming around the backedge has
	//    the following SCEV:
	//    Upon concluding that this matches the desired pattern, the function
	//    will return the pair {NewAddRec, SmallPredsVec} where:
	//    The returned pair means that SymbolicPHI can be rewritten into NewAddRec
	//    under the predicates {P1,P2,P3}.
	//    This predicated rewrite will be cached in PredicatedSCEVRewrites:
	//
	// TODO's:
	//
	// 1) Extend the Induction descriptor to also support inductions that involve
	//    casts: When needed (namely, when we are called in the context of the
	//    vectorizer induction analysis), a Set of cast instructions will be
	//    populated by this method, and provided back to isInductionPHI. This is
	//    needed to allow the vectorizer to properly record them to be ignored by
	//    the cost model and to avoid vectorizing them (otherwise these casts,
	//    which are redundant under the runtime overflow checks, will be
	//    vectorized, which can be costly).
	//
	// 2) Support additional induction/PHISCEV patterns: We also want to support
	//    inductions where the sext-trunc / zext-trunc operations (partly) occur
	//    after the induction update operation (the induction increment):
	//
	//      (Trunc iy (SExt/ZExt ix (%SymbolicPHI + InvariantAccum) to iy) to ix)
	//    which correspond to a phi->add->trunc->sext/zext->phi update chain.
	//
	//      (Trunc iy ((SExt/ZExt ix (%SymbolicPhi) to iy) + InvariantAccum) to ix)
	//    which correspond to a phi->trunc->add->sext/zext->phi update chain.
	//
	// 3) Outline common code with createAddRecFromPHI to avoid duplication.
	public (SCEV value, Span<SCEVPredicate> predicates)? CreateAddRecFromPHIWithCastsImpl(SCEVUnknown symbolicPHI)
	{
		var symbolicPHI;
		let predicates = scope List<SCEVPredicate>();

		// *** Part1: Analyze if we have a phi-with-cast pattern for which we can
		// return an AddRec expression under some predicate.
		let pn = (PHINode)symbolicPHI.mValue;
		var l = IsIntegerLoopHeaderPHI(pn, mLI);

		// The loop may have multiple entrances or multiple exits; we can analyze
		// this phi as an addrec if it has a unique entry value and a unique
		// backedge value.
		Value beValueV = null;
		Value startValueV = null;
		for (int i = 0, int e = pn.NumIncoming; i != e; i++)
		{
			let v = pn.GetIncomingValue(i);
			if (l.Contains(pn.GetIncomingBlock(i)))
			{
				if (beValueV == null)
					beValueV = v;
				else if (beValueV != v)
				{
					beValueV = null;
					break;
				}
			}
			else if (startValueV == null)
				startValueV = v;
			else if (startValueV != v)
			{
				startValueV = null;
				break;
			}
		}
		if (beValueV == null || startValueV == null)
			return null;

		let beValue = GetSCEV(beValueV);

		// If the value coming around the backedge is an add with the symbolic
		// value we just inserted, possibly with casts that we can ignore under
		// an appropriate runtime guard, then we found a simple induction variable!
		let add = beValue as SCEVAddExpr;
		if (add == null)
			return null;

		// If there is a single occurrence of the symbolic value, possibly
		// casted, replace it with a recurrence.
		int foundIndex = add.mOperands.Length;
		IRType truncTy = null;
		bool signed = false;
		for (int i = 0, int e = add.mOperands.Length; i != e; i++)
		{
			if ((truncTy = IsSimpleCastedPHI(add.mOperands[i], symbolicPHI, ref signed, this)) != null)
			{
				if (foundIndex == e)
				{
					foundIndex = i;
					break;
				}
			}
		}

		if (foundIndex == add.mOperands.Length)
			return null;

		// Create an add with everything but the specified operand.
		let ops = scope List<SCEV>();
		for (int i = 0, int e = add.mOperands.Length; i != e; i++)
		{
			if (i != foundIndex)
				ops.Add(add.mOperands[i]);
		}
		let accum = GetAddExpr(ops);

		// The runtime checks will not be valid if the step amount is
		// varying inside the loop.
		if (!IsLoopInvariant(accum, l))
			return null;

		// *** Part2: Create the predicates
		// Analysis was successful: we have a phi-with-cast pattern for which we
		// can return an AddRec expression under the following predicates:
		//
		// P1: A Wrap predicate that guarantees that Trunc(Start) + i*Trunc(Accum)
		//     fits within the truncated type (does not overflow) for i = 0 to n-1.
		// P2: An Equal predicate that guarantees that
		//     Start = (Ext ix (Trunc iy (Start) to ix) to iy)
		// P3: An Equal predicate that guarantees that
		//     Accum = (Ext ix (Trunc iy (Accum) to ix) to iy)
		//
		// As we next prove, the above predicates guarantee that:
		//     Start + i*Accum = (Ext ix (Trunc iy ( Start + i*Accum ) to ix) to iy)
		//
		//
		// More formally, we want to prove that:
		//     Expr(i+1) = Start + (i+1) * Accum
		//
		// Given that:
		// 1) Expr(0) = Start
		// 2) Expr(1) = Start + Accum
		// 3) Induction hypothesis (step i):
		//    Expr(i) = (Ext ix (Trunc iy (Expr(i-1)) to ix) to iy) + Accum
		//
		// Proof:
		//  Expr(i+1) =
		//   = Start + (i+1)*Accum
		//   = (Start + i*Accum) + Accum
		//   = Expr(i) + Accum
		//   = (Ext ix (Trunc iy (Expr(i-1)) to ix) to iy) + Accum + Accum
		//
		//   = (Ext ix (Trunc iy (Start + (i-1)*Accum) to ix) to iy) + Accum + Accum
		//
		//   = (Ext ix (Trunc iy (Start + (i-1)*Accum) to ix) to iy)
		//     + (Ext ix (Trunc iy (Accum) to ix) to iy)
		//     + Accum                                                     :: from P3
		//
		//   = (Ext ix (Trunc iy ((Start + (i-1)*Accum) + Accum) to ix) to iy)
		//     + Accum                            :: from P1: Ext(x)+Ext(y)=>Ext(x+y)
		//
		//   = (Ext ix (Trunc iy (Start + i*Accum) to ix) to iy) + Accum
		//   = (Ext ix (Trunc iy (Expr(i)) to ix) to iy) + Accum
		//
		// By induction, the same applies to all iterations 1<=i<n:
		//
		// Create a truncated addrec for which we will add a no overflow check (P1).
		let startVal = GetSCEV(startValueV);
		let phiscev = GetAddRecExpr(GetTruncateExpr(startVal, truncTy), GetTruncateExpr(accum, truncTy), l, .AnyWrap);

		// PHISCEV can be either a SCEVConstant or a SCEVAddRecExpr.
		// ex: If truncated Accum is 0 and StartVal is a constant, then PHISCEV
		// will be constant.
		//
		//  If PHISCEV is a constant, then P1 degenerates into P2 or P3, so we don't
		// add P1.
		if (let ar = phiscev as SCEVAddRecExpr)
		{
			IncrementWrapFlags addedFlags = signed ? IncrementWrapFlags.NSSW : IncrementWrapFlags.NUSW;
			let addRecPred = GetWrapPredicate(ar, addedFlags);
			predicates.Add(addRecPred);
		}

		// Create the Equal Predicates P2,P3:
		// It is possible that the predicates P2 and/or P3 are computable at
		// compile time due to StartVal and/or Accum being constants.
		// If either one is, then we can check that now and escape if either P2
		// or P3 is false.
		// Construct the extended SCEV: (Ext ix (Trunc iy (Expr) to ix) to iy)
		// for each of StartVal and Accum
		SCEV GetExtendedExpr(SCEV expr, bool createSignExtend)
		{
			let truncatedExpr = GetTruncateExpr(expr, truncTy);
			let extendedExpr = createSignExtend ? GetSignExtendExpr(truncatedExpr, expr.mType) : GetZeroExtendExpr(truncatedExpr, expr.mType);
			return extendedExpr;
		}

		// Given:
		//  ExtendedExpr = (Ext ix (Trunc iy (Expr) to ix) to iy
		// Determine whether the predicate P: Expr == ExtendedExpr
		// is known to be false at compile time
		bool PredIsKnownFalse(SCEV expr, SCEV extendedExpr)
		{
			return expr != extendedExpr && IsKnownPredicate(.INE, expr, extendedExpr);
		}

		let startExtended = GetExtendedExpr(startVal, signed);
		if (PredIsKnownFalse(startVal, startExtended))
			return null;

		// The Step is always Signed (because the overflow checks are either
		// NSSW or NUSW)
		let accumExtended = GetExtendedExpr(accum, true);
		if (PredIsKnownFalse(accum, accumExtended))
			return null;

		void AppendPredicate(SCEV expr, SCEV extendedExpr)
		{
			if (expr != extendedExpr && !IsKnownPredicate(.IEQ, expr, extendedExpr))
			{
				let pred = GetEqualPredicate(expr, extendedExpr);
				predicates.Add(pred);
			}
		}

		AppendPredicate(startVal, startExtended);
		AppendPredicate(accum, accumExtended);

		// *** Part3: Predicates are ready. Now go ahead and create the new addrec in
		// which the casts had been folded away. The caller can rewrite SymbolicPHI
		// into NewAR if it will also add the runtime overflow checks specified in
		// Predicates.
		var newAR = GetAddRecExpr(startVal, accum, l, .AnyWrap);

		(SCEV value, Span<SCEVPredicate> predicates) predRewrite = (newAR, CopyPredicates(predicates));
		// Remember the result of the analysis for this SCEV at this locayyytion.
		mPredicatedSCEVRewrites[.(symbolicPHI, l)] = predRewrite;
		return predRewrite;
	}

	/// Checks if \p SymbolicPHI can be rewritten as an AddRecExpr under some
	/// Predicates. If successful return these <AddRecExpr, Predicates>;
	/// The function is intended to be called from PSCEV (the caller will decide
	/// whether to actually add the predicates and carry out the rewrites).
	public (SCEV value, Span<SCEVPredicate> predicates)? CreateAddRecFromPHIWithCasts(SCEVUnknown symbolicPHI)
	{
		var symbolicPHI;
		let pn = (PHINode)symbolicPHI.mValue;
		var l = IsIntegerLoopHeaderPHI(pn, mLI);
		if (l == null)
			return null;

		// Check to see if we already analyzed this PHI.
		if (mPredicatedSCEVRewrites.TryGetValue(.(symbolicPHI, l), let rewrite))
		{
			// Analysis was done before and failed to create an AddRec:
			if (rewrite.value == symbolicPHI)
				return null;
			// Analysis was done before and succeeded to create an AddRec under
			// a predicate:
			return rewrite;
		}

		let rewrite = CreateAddRecFromPHIWithCastsImpl(symbolicPHI);

		// Record in the cache that the analysis failed
		if (!rewrite.HasValue)
		{
			mPredicatedSCEVRewrites[.(symbolicPHI, l)] = (symbolicPHI, default);
			return null;
		}

		return rewrite;
	}

	/// A helper function for createAddRecFromPHI to handle simple cases.
	///
	/// This function tries to find an AddRec expression for the simplest (yet most
	/// common) cases: PN = PHI(Start, OP(Self, LoopInvariant)).
	/// If it fails, createAddRecFromPHI will use a more general, but slow,
	/// technique for finding the AddRec expression.
	public SCEV CreateSimpleAffineAddRec(PHINode pn, Value beValueV, Value startValueV)
	{
		let l = mLI.GetLoop(pn.mParent);

		BinaryOp? bo = MatchBinaryOp(beValueV, this.DataLayout, mAssumptions, mTree, pn);
		if (!bo.HasValue)
			return null;

		if (bo.Value.mOpcode != .Add)
			return null;

		SCEV accum = null;
		if (bo.Value.mLHS == pn && l.IsInvariant(bo.Value.mRHS))
			accum = GetSCEV(bo.Value.mRHS);
		else if (bo.Value.mRHS == pn && l.IsInvariant(bo.Value.mLHS))
			accum = GetSCEV(bo.Value.mLHS);

		if (accum == null)
			return null;

		SCEVFlags flags = .AnyWrap;
		if (bo.Value.mIsNUW)
			flags = ScalarEvolution.SetFlags(flags, .NUW);
		if (bo.Value.mIsNSW)
			flags = ScalarEvolution.SetFlags(flags, .NSW);

		let startVal = GetSCEV(startValueV);
		let phiscev = GetAddRecExpr(startVal, accum, l, flags);
		InsertValueToMap(pn, phiscev);

		if (let ar = phiscev as SCEVAddRecExpr)
			SetNoWrapFlags((SCEVAddRecExpr)ar, (SCEVFlags)(ar.mFlags | ProveNoWrapViaConstantRanges(ar)));

		// We can add Flags to the post-inc expression only if we
		// know that it is *undefined behavior* for BEValueV to
		// overflow.
		if (let beInst = beValueV as Instruction)
		{
			if (IsAddRecNeverPoison(beInst, l))
				GetAddRecExpr(GetAddExpr(startVal, accum), accum, l, flags);
		}

		return phiscev;
	}

	/// Helper function called from createNodeForPHI.
	public SCEV CreateAddRecFromPHI(PHINode pn)
	{
		let l = mLI.GetLoop(pn.mParent);
		if (l == null || l.Header != pn.mParent)
			return null;

		// The loop may have multiple entrances or multiple exits; we can analyze
		// this phi as an addrec if it has a unique entry value and a unique
		// backedge value.
		Value beValueV = null;
		Value startValueV = null;
		for (int i = 0, int e = pn.NumIncoming; i != e; i++)
		{
			let v = pn.GetIncomingValue(i);
			if (l.Contains(pn.GetIncomingBlock(i)))
			{
				if (beValueV == null)
					beValueV = v;
				else if (beValueV != v)
				{
					beValueV = null;
					break;
				}
			}
			else if (startValueV == null)
				startValueV = v;
			else if (startValueV != v)
			{
				startValueV = null;
				break;
			}
		}
		if (beValueV == null || startValueV == null)
			return null;

		// First, try to find AddRec expression without creating a fictituos symbolic
		// value for PN.
		if (let s = CreateSimpleAffineAddRec(pn, beValueV, startValueV))
			return s;

		// Handle PHI node value symbolically.
		let symbolicName = GetUnknown(pn);
		InsertValueToMap(pn, symbolicName);

		// Using this symbolic name for the PHI, analyze the value coming around
		// the back-edge.
		let beValue = GetSCEV(beValueV);

		// NOTE: If BEValue is loop invariant, we know that the PHI node just
		// has a special value for the first iteration of the loop.
		// If the value coming around the backedge is an add with the symbolic
		// value we just inserted, then we found a simple induction variable!
		if (let add = beValue as SCEVAddExpr)
		{
			// If there is a single occurrence of the symbolic value, replace it
			// with a recurrence.
			int foundIndex = add.mOperands.Length;
			for (int i = 0, int e = add.mOperands.Length; i != e; i++)
			{
				if (add.mOperands[i] == symbolicName)
				{
					if (foundIndex == e)
					{
						foundIndex = i;
						break;
					}
				}
			}

			if (foundIndex != add.mOperands.Length)
			{
				// Create an add with everything but the specified operand.
				let ops = scope List<SCEV>();
				for (int i = 0, int e = add.mOperands.Length; i != e; i++)
				{
					if (i != foundIndex)
						ops.Add(SCEVBackedgeConditionFolder.Rewrite(add.mOperands[i], l, this));
				}
				let accum = GetAddExpr(ops);

				// This is not a valid addrec if the step amount is varying each
				// loop iteration, but is not itself an addrec in this loop.
				if (IsLoopInvariant(accum, l) || ((accum is SCEVAddRecExpr) && (((SCEVAddRecExpr)accum).mLoop == l)))
				{
					SCEVFlags flags = .AnyWrap;

					if (let bo = MatchBinaryOp(beValueV, this.DataLayout, mAssumptions, mTree, pn))
					{
						if (bo.mOpcode == .Add && bo.mLHS == pn)
						{
							if (bo.mIsNUW)
								flags = ScalarEvolution.SetFlags(flags, .NUW);
							if (bo.mIsNSW)
								flags = ScalarEvolution.SetFlags(flags, .NSW);
						}
					}
					else if (let gep = AsGEPOperator(beValueV))
					{
						if (gep.GetOperand(0) == pn)
						{
							let nw = gep.GEPFlags;
							// If the increment has any nowrap flags, then we know the address
							// space cannot be wrapped around.
							if (nw != GEPNoWrapFlags.None())
								flags = ScalarEvolution.SetFlags(flags, .NW);
							// If the GEP is nuw or nusw with non-negative offset, we know that
							// no unsigned wrap occurs. We cannot set the nsw flag as only the
							// offset is treated as signed, while the base is unsigned.
							if (nw.HasNoUnsignedWrap || (nw.HasNoUnsignedSignedWrap && IsKnownNonNegative(accum)))
								flags = ScalarEvolution.SetFlags(flags, .NUW);
						}
						// We cannot transfer nuw and nsw flags from subtraction
						// operations -- sub nuw X, Y is not the same as add nuw X, -Y
						// for instance.
					}

					let startVal = GetSCEV(startValueV);
					let phiscev = GetAddRecExpr(startVal, accum, l, flags);

					// Okay, for the entire analysis of this edge we assumed the PHI
					// to be symbolic.  We now need to go back and purge all of the
					// entries for the scalars that use the symbolic expression.
					ForgetMemoizedResults(scope SCEV[](symbolicName));
					InsertValueToMap(pn, phiscev);

					if (let ar = phiscev as SCEVAddRecExpr)
						SetNoWrapFlags((SCEVAddRecExpr)ar, (SCEVFlags)(ar.mFlags | ProveNoWrapViaConstantRanges(ar)));

					// We can add Flags to the post-inc expression only if we
					// know that it is *undefined behavior* for BEValueV to
					// overflow.
					if (let beInst = beValueV as Instruction)
					{
						if (IsLoopInvariant(accum, l) && IsAddRecNeverPoison(beInst, l))
							GetAddRecExpr(GetAddExpr(startVal, accum), accum, l, flags);
					}

					return phiscev;
				}
			}
		}
		else
		{
			// Otherwise, this could be a loop like this:
			//     i = 0;  for (j = 1; ..; ++j) { ....  i = j; }
			// In this case, j = {1,+,1}  and BEValue is j.
			// Because the other in-value of i (0) fits the evolution of BEValue
			// i really is an addrec evolution.
			//
			// We can generalize this saying that i is the shifted value of BEValue
			// by one iteration:
			//   PHI(f(0), f({1,+,1})) --> f({0,+,1})
			// Do not allow refinement in rewriting of BEValue.
			let shifted = SCEVShiftRewriter.Rewrite(beValue, l, this);
			let start = SCEVInitRewriter.Rewrite(shifted, l, this, false);
			if (shifted != CouldNotCompute && start != CouldNotCompute && IsGuaranteedNotToCauseUB(shifted) && ImpliesPoison(shifted, start))
			{
				let startVal = GetSCEV(startValueV);
				if (start == startVal)
				{
					// Okay, for the entire analysis of this edge we assumed the PHI
					// to be symbolic.  We now need to go back and purge all of the
					// entries for the scalars that use the symbolic expression.
					ForgetMemoizedResults(scope SCEV[](symbolicName));
					InsertValueToMap(pn, shifted);
					return shifted;
				}
			}
		}

		// Remove the temporary PHI node SCEV that has been inserted while intending
		// to create an AddRecExpr for this PHI node. We can not keep this temporary
		// as it will prevent later (possibly simpler) SCEV expressions to be added
		// to the ValueExprMap.
		EraseValueFromMap(pn);

		return null;
	}

	/// Helper function called from createNodeForPHI.
	public SCEV CreateNodeFromSelectLikePHI(PHINode pn)
	{
		if (pn.NumIncoming == 2 && mTree.IsReachable(pn.GetIncomingBlock(0)) && mTree.IsReachable(pn.GetIncomingBlock(1)))
		{
			// Try to match
			//
			//  br %cond, label %left, label %right
			// left:
			//  br label %merge
			// right:
			//  br label %merge
			// merge:
			//  V = phi [ %x, %left ], [ %y, %right ]
			//
			// as "select %cond, %x, %y"
			let iDom = mTree.GetNode(pn.mParent).mIDom.mBlock;

			let bi = AsBranchInst(iDom.Terminator);
			Value cond = null;
			Value lhs = null;
			Value rhs = null;

			if (bi != null && bi.IsConditional && BrPHIToSelect(mTree, bi, pn, ref cond, ref lhs, ref rhs) &&
				ProperlyDominates(GetSCEV(lhs), pn.mParent) && ProperlyDominates(GetSCEV(rhs), pn.mParent))
				return CreateNodeForSelectOrPHI(pn, cond, lhs, rhs);
		}

		return null;
	}

	/// Returns SCEV for the first operand of a phi if all phi operands have
	/// identical opcodes and operands
	/// eg.
	/// a: %add = %a + %b
	///    br %c
	/// b: %add1 = %a + %b
	///    br %c
	/// c: %phi = phi [%add, a], [%add1, b]
	/// scev(%phi) => scev(%add)
	public SCEV CreateNodeForPHIWithIdenticalOperands(PHINode pn)
	{
		Instruction commonInst = null;
		// Check if instructions are identical.
		for (let incoming in pn.IncomingValues)
		{
			let incomingInst = AsBinaryOperator(incoming);
			if (incomingInst == null)
				return null;
			if (commonInst != null)
			{
				if (!commonInst.IsIdenticalToWhenDefined(incomingInst))
					return null;
				// Not identical, give up
			}
			else
			{
				// Remember binary operator
				commonInst = incomingInst;
			}
		}
		if (commonInst == null)
			return null;

		// Check if SCEV exprs for instructions are identical.
		let commonSCEV = GetSCEV(commonInst);
		for (int i = 1; i < pn.NumIncoming; i++)
		{
			if (GetSCEV(pn.GetIncomingValue(i)) != commonSCEV)
				return null;
		}
		return commonSCEV;
	}

	/// Provide the special handling we need to analyze PHI SCEVs.
	public SCEV CreateNodeForPHI(PHINode pn)
	{
		if (let s = CreateAddRecFromPHI(pn))
			return s;

		// We do not allow simplifying phi (undef, X) to X here, to avoid reusing the
		// phi node for X.
		if (let v = InstructionSimplify.Simplify(pn, SimplifyQuery(this.DataLayout, mLibrary, mTree, mAssumptions, null, true, false)))
			return GetSCEV(v);

		if (let s = CreateNodeForPHIWithIdenticalOperands(pn))
			return s;

		if (let s = CreateNodeFromSelectLikePHI(pn))
			return s;

		// If it's not a loop phi, we can't handle it yet.
		return GetUnknown(pn);
	}

	/// Provide special handling for a select-like instruction (currently this
	/// is either a select instruction or a phi node).  \p Ty is the type of the
	/// instruction being processed, that is assumed equivalent to
	/// "Cond ? TrueVal : FalseVal".
	public SCEV CreateNodeForSelectOrPHIInstWithICmpInstCond(IRType ty, CmpInst cond, Value trueVal, Value falseVal)
	{
		var trueVal;
		var falseVal;
		// Try to match some simple smax or umax patterns.
		let ici = cond;

		var lhs = ici.GetOperand(0);
		var rhs = ici.GetOperand(1);

		switch (ici.mPredicate)
		{
		case .ISLT, .ISLE, .IULT, .IULE:
			Swap!(lhs, rhs);
			fallthrough;
		case .ISGT, .ISGE, .IUGT, .IUGE:
			// a > b ? a+x : b+x  ->  max(a, b)+x
			// a > b ? b+x : a+x  ->  min(a, b)+x
			if (GetTypeSizeInBits(lhs.mType) <= GetTypeSizeInBits(ty))
			{
				bool signed = ici.mPredicate.IsSigned;
				let la = GetSCEV(trueVal);
				let ra = GetSCEV(falseVal);
				var ls = GetSCEV(lhs);
				var rs = GetSCEV(rhs);
				if (la.mType.IsPointer)
				{
					// FIXME: Handle cases where LS/RS are pointers not equal to LA/RA.
					// Need to make sure we can't produce weird expressions involving
					// negated pointers.
					if (la == ls && ra == rs)
						return signed ? GetSMaxExpr(ls, rs) : GetUMaxExpr(ls, rs);
					if (la == rs && ra == ls)
						return signed ? GetSMinExpr(ls, rs) : GetUMinExpr(ls, rs);
				}
				SCEV CoerceOperand(SCEV op)
				{
					var op;
					if (op.mType.IsPointer)
					{
						op = GetLosslessPtrToIntExpr(op);
						if (op is SCEVCouldNotCompute)
							return op;
					}
					if (signed)
						op = GetNoopOrSignExtend(op, ty);
					else
						op = GetNoopOrZeroExtend(op, ty);
					return op;
				}
				ls = CoerceOperand(ls);
				rs = CoerceOperand(rs);
				if ((ls is SCEVCouldNotCompute) || (rs is SCEVCouldNotCompute))
					break;
				var lDiff = GetMinusSCEV(la, ls);
				var rDiff = GetMinusSCEV(ra, rs);
				if (lDiff == rDiff)
					return GetAddExpr(signed ? GetSMaxExpr(ls, rs) : GetUMaxExpr(ls, rs), lDiff);
				lDiff = GetMinusSCEV(la, rs);
				rDiff = GetMinusSCEV(ra, ls);
				if (lDiff == rDiff)
					return GetAddExpr(signed ? GetSMinExpr(ls, rs) : GetUMinExpr(ls, rs), lDiff);
			}
		case .INE:
			// x != 0 ? x+y : C+y  ->  x == 0 ? C+y : x+y
			Swap!(trueVal, falseVal);
			fallthrough;
		case .IEQ:
			// x == 0 ? C+y : x+y  ->  umax(x, C)+y   iff C u<= 1
			if ((GetTypeSizeInBits(lhs.mType) <= GetTypeSizeInBits(ty)) && (rhs is ConstantInt) && ((ConstantInt)rhs).mValue.IsZero)
			{
				let x = GetNoopOrZeroExtend(GetSCEV(lhs), ty);
				let trueValExpr = GetSCEV(trueVal);
				// C+y
				let falseValExpr = GetSCEV(falseVal);
				// x+y
				let y = GetMinusSCEV(falseValExpr, x);
				// y = (x+y)-x
				let c = GetMinusSCEV(trueValExpr, y);
				// C = (C+y)-y
				if ((c is SCEVConstant) && ((SCEVConstant)c).mValue.mValue.ULe(1))
					return GetAddExpr(GetUMaxExpr(x, c), y);
			}
			// x == 0 ? 0 : umin    (..., x, ...)  ->  umin_seq(x, umin    (...))
			// x == 0 ? 0 : umin_seq(..., x, ...)  ->  umin_seq(x, umin_seq(...))
			// x == 0 ? 0 : umin    (..., umin_seq(..., x, ...), ...)
			if ((rhs is ConstantInt) && ((ConstantInt)rhs).mValue.IsZero && (trueVal is ConstantInt) && ((ConstantInt)trueVal).mValue.IsZero)
			{
				var x = GetSCEV(lhs);
				while (true)
				{
					let zExt = x as SCEVZeroExtendExpr;
					if (zExt == null)
						break;
					x = zExt.mOperands[0];
				}
				if (GetTypeSizeInBits(x.mType) <= GetTypeSizeInBits(ty))
				{
					let falseValExpr = GetSCEV(falseVal);
					if (SCEVMinMaxExprContains(falseValExpr, x, .SequentialUMin))
						return GetUMinExpr(GetNoopOrZeroExtend(x, ty), falseValExpr, true);
				}
			}
		default:
			break;
		}

		return null;
	}

	/// See if we can model this select-like instruction via umin_seq expression.
	public SCEV CreateNodeForSelectOrPHIViaUMinSeq(Value v, Value cond, Value trueVal, Value falseVal)
	{
		// For now, only deal with i1-typed `select`s.
		if (!v.mType.IsIntegerOf(1))
			return GetUnknown(v);

		if (let s = CreateNodeForSelectViaUMinSeq(this, cond, trueVal, falseVal))
			return s;

		return GetUnknown(v);
	}

	/// Given a value \p V, which is a select-like instruction (currently this is
	/// either a select instruction or a phi node), which is assumed equivalent to
	///   Cond ? TrueVal : FalseVal
	/// see if we can model it as a SCEV expression.
	public SCEV CreateNodeForSelectOrPHI(Value v, Value cond, Value trueVal, Value falseVal)
	{
		// Handle "constant" branch or select. This can occur for instance when a
		// loop pass transforms an inner loop and moves on to process the outer loop.
		if (let ci = cond as ConstantInt)
			return GetSCEV(ci.mValue.IsOne ? trueVal : falseVal);

		if (let inst = v as Instruction)
		{
			if (let ici = AsICmpInst(cond))
			{
				if (let s = CreateNodeForSelectOrPHIInstWithICmpInstCond(inst.mType, ici, trueVal, falseVal))
					return s;
			}
		}

		return CreateNodeForSelectOrPHIViaUMinSeq(v, cond, trueVal, falseVal);
	}

	/// Expand GEP instructions into add and multiply operations. This allows them
	/// to be analyzed by regular SCEV code.
	public SCEV CreateNodeForGEP(User gep)
	{
		let indexExprs = scope List<SCEV>();
		for (let index in gep.Indices)
			indexExprs.Add(GetSCEV(index));
		return GetGEPExpr(gep, indexExprs);
	}

	/// Return SCEV no-wrap flags that can be proven based on reasoning about
	/// how poison produced from no-wrap flags on this value (e.g. a nuw add)
	/// would trigger undefined behavior on overflow.
	public SCEVFlags GetNoWrapFlagsFromUB(Value v)
	{
		if (v is ConstantExpr)
			return .AnyWrap;
		let binOp = (Instruction)v;

		// Return early if there are no flags to propagate to the SCEV.
		SCEVFlags flags = .AnyWrap;
		if (binOp.HasNoUnsignedWrap)
			flags = ScalarEvolution.SetFlags(flags, .NUW);
		if (binOp.HasNoSignedWrap)
			flags = ScalarEvolution.SetFlags(flags, .NSW);
		if (flags == .AnyWrap)
			return .AnyWrap;

		return IsSCEVExprNeverPoison(binOp) ? flags : SCEVFlags.AnyWrap;
	}

	/// Return a scope which provides an upper bound on the defining scope of
	/// 'S'. Specifically, return the first instruction in said bounding scope.
	/// Return nullptr if the scope is trivial (function entry).
	/// (See scope definition rules associated with flag discussion above)
	public Instruction GetNonTrivialDefiningScopeBound(SCEV s)
	{
		if (let addRec = s as SCEVAddRecExpr)
			return addRec.mLoop.Header.mFirst;
		if (let u = s as SCEVUnknown)
		{
			if (let inst = u.mValue as Instruction)
				return inst;
		}
		return null;
	}

	/// Return a scope which provides an upper bound on the defining scope for
	/// a SCEV with the operands in Ops.  The outparam Precise is set if the
	/// bound found is a precise bound (i.e. must be the defining scope.)
	public Instruction GetDefiningScopeBound(Span<SCEV> ops, ref bool precise)
	{
		precise = true;
		// Do a bounded search of the def relation of the requested SCEVs.
		let visited = scope HashSet<SCEV>();
		let worklist = scope List<SCEV>();
		void PushOp(SCEV s)
		{
			if (!visited.Add(s))
				return;
			// Threshold of 30 here is arbitrary.
			if (visited.Count > 30)
			{
				precise = false;
				return;
			}
			worklist.Add(s);
		}

		for (let s in ops)
			PushOp(s);

		Instruction bound = null;
		while (!worklist.IsEmpty)
		{
			let s = worklist.PopBack();
			if (let defI = GetNonTrivialDefiningScopeBound(s))
			{
				if (bound == null || mTree.Dominates(bound, defI))
					bound = defI;
			}
			else
			{
				for (let op in s.mOperands)
					PushOp(op);
			}
		}
		return (bound != null) ? bound : mFunc.mFirst.mFirst;
	}

	/// Wrapper around the above for cases which don't care if the bound
	/// is precise.
	public Instruction GetDefiningScopeBound(Span<SCEV> ops)
	{
		bool discard = false;
		return GetDefiningScopeBound(ops, ref discard);
	}

	/// Given two instructions in the same function, return true if we can
	/// prove B must execute given A executes.
	public bool IsGuaranteedToTransferExecutionTo(Instruction a, Instruction b)
	{
		if (a.mParent == b.mParent && IsGuaranteedToTransferExecutionToSuccessor(InstRange(a, b)))
			return true;

		let bLoop = mLI.GetLoop(b.mParent);
		if (bLoop != null && bLoop.Header == b.mParent && bLoop.Preheader == a.mParent &&
			IsGuaranteedToTransferExecutionToSuccessor(InstRange(a, null)) && IsGuaranteedToTransferExecutionToSuccessor(InstRange(b.mParent.mFirst, b)))
			return true;
		return false;
	}

	/// Returns true if \p Op is guaranteed to not be poison.
	public static bool IsGuaranteedNotToBePoison(SCEV op)
	{
		let maybePoison = scope HashSet<SCEVUnknown>();
		CollectMaybePoison(op, true, maybePoison);
		return maybePoison.IsEmpty;
	}

	/// Returns true if \p Op is guaranteed not to cause immediate UB.
	public bool IsGuaranteedNotToCauseUB(SCEV op)
	{
		return !SCEVTraversal.Contains(op, scope [&] (s) =>
			{
				SCEV op1 = null;
				bool m = Match(s, m_scev_UDiv(m_SCEV(), m_SCEV(ref op1)));
				// The UDiv may be UB if the divisor is poison or zero. Unless the divisor
				// is a non-zero constant, we have to assume the UDiv may be UB.
				return m && (!IsKnownNonZero(op1) || !IsGuaranteedNotToBePoison(op1));
			});
	}

	/// Return true if the SCEV corresponding to \p I is never poison.  Proving
	/// this is more complex than proving that just \p I is never poison, since
	/// SCEV commons expressions across control flow, and you can have cases
	/// like:
	///
	///   idx0 = a + b;
	///   ptr[idx0] = 100;
	///   if (<condition>) {
	///     idx1 = a +nsw b;
	///     ptr[idx1] = 200;
	///   }
	///
	/// where the SCEV expression (+ a b) is guaranteed to not be poison (and
	/// hence not sign-overflow) only if "<condition>" is true.  Since both
	/// `idx0` and `idx1` will be mapped to the same SCEV expression, (+ a b),
	/// it is not okay to annotate (+ a b) with <nsw> in the above example.
	public bool IsSCEVExprNeverPoison(Instruction inst)
	{
		// Only proceed if we can prove that I does not yield poison.
		if (!ProgramUndefinedIfPoison(inst))
			return false;

		// At this point we know that if I is executed, then it does not wrap
		// according to at least one of NSW or NUW. If I is not executed, then we do
		// not know if the calculation that I represents would wrap. Multiple
		// instructions can map to the same SCEV. If we apply NSW or NUW from I to
		// the SCEV, we must guarantee no wrapping for that SCEV also when it is
		// derived from other instructions that map to the same SCEV. We cannot make
		// that guarantee for cases where I is not executed. So we need to find a
		// upper bound on the defining scope for the SCEV, and prove that I is
		// executed every time we enter that scope.  When the bounding scope is a
		// loop (the common case), this is equivalent to proving I executes on every
		// iteration of that loop.
		let scevOps = scope List<SCEV>();
		for (let op in inst.OperandUses)
		{
			// I could be an extractvalue from a call to an overflow intrinsic.
			// TODO: We can do better here in some cases.
			if (IsSCEVable(op.mValue.mType))
				scevOps.Add(GetSCEV(op.mValue));
		}
		let defI = GetDefiningScopeBound(scevOps);
		return IsGuaranteedToTransferExecutionTo(defI, inst);
	}

	/// This is like \c isSCEVExprNeverPoison but it specifically works for
	/// instructions that will get mapped to SCEV add recurrences.  Return true
	/// if \p I will never generate poison under the assumption that \p I is an
	/// add recurrence on the loop \p L.
	public bool IsAddRecNeverPoison(Instruction inst, Loop l)
	{
		// If we know that I can never be poison period, then that's enough.
		if (IsSCEVExprNeverPoison(inst))
			return true;

		// If the loop only has one exit, then we know that, if the loop is entered,
		// any instruction dominating that exit will be executed. If any such
		// instruction would result in UB, the addrec cannot be poison.
		//
		// This is basically the same reasoning as in isSCEVExprNeverPoison(), but
		// also handles uses outside the loop header (they just need to dominate the
		// single exit).
		let exitingBB = l.ExitingBlock;
		if (exitingBB == null || !LoopHasNoAbnormalExits(l))
			return false;

		let knownPoison = scope HashSet<Value>();
		let worklist = scope List<Instruction>();

		// We start by assuming I, the post-inc add recurrence, is poison.  Only
		// things that are known to be poison under that assumption go on the
		// Worklist.
		knownPoison.Add(inst);
		worklist.Add(inst);

		while (!worklist.IsEmpty)
		{
			let poison = worklist.PopBack();

			for (let u in poison.Uses)
			{
				let poisonUser = (Instruction)u.mUser;
				if (MustTriggerUB(poisonUser, knownPoison) && mTree.Dominates(poisonUser.mParent, exitingBB))
					return true;

				if (PropagatesPoison(u) && l.Contains(((Instruction)poisonUser).mParent))
				{
					if (knownPoison.Add(poisonUser))
						worklist.Add(poisonUser);
				}
			}
		}

		return false;
	}

	/// Return a \c LoopProperties instance for \p L, creating one if necessary.
	LoopProperties GetLoopProperties(Loop l)
	{
		if (mLoopPropertiesCache.TryGetValue(l, let known))
			return known;

		bool HasSideEffects(Instruction inst)
		{
			if (let si = AsStoreInst(inst))
				return !si.IsSimple;
			if (inst.MayThrow)
				return true;
			// Non-volatile memset / memcpy do not count as side-effect for forward
			// progress.
			if (IsMemIntrinsic(inst) && !inst.IsVolatile)
				return false;
			return inst.MayWriteMemory;
		}

		LoopProperties lp = default;
		lp.mHasNoAbnormalExits = true;
		lp.mHasNoSideEffects = true;
		for (let bb in l.mBlocks)
		{
			for (var inst = bb.mFirst; inst != null; inst = inst.mNext)
			{
				if (!IsGuaranteedToTransferExecutionToSuccessor(inst))
					lp.mHasNoAbnormalExits = false;
				if (HasSideEffects(inst))
					lp.mHasNoSideEffects = false;
			}
			// We're already as pessimistic as we can get.
			if (!lp.mHasNoAbnormalExits && !lp.mHasNoSideEffects)
				break;
		}
		mLoopPropertiesCache[l] = lp;
		return lp;
	}

	/// Return true if this loop is finite by assumption.  That is,
	/// to be infinite, it must also be undefined.
	public bool LoopIsFiniteByAssumption(Loop l)
	{
		// A mustprogress loop without side effects must be finite.
		// TODO: The check used here is very conservative.  It's only *specific*
		// side effects which are well defined in infinite loops.
		return mFunc.HasFnAttribute(.WillReturn) || ((mFunc.HasFnAttribute(.MustProgress) || l.HasMustProgress) && LoopHasNoSideEffects(l));
	}

	/// We know that there is no SCEV for the specified value. Create a new SCEV
	/// for \p V iteratively.
	public SCEV CreateSCEVIter(Value v)
	{
		// Worklist item with a Value and a bool indicating whether all operands have
		// been visited already.
		let stack = scope List<(Value value, bool operandsVisited)>();

		stack.Add((v, true));
		stack.Add((v, false));
		while (!stack.IsEmpty)
		{
			let e = stack.PopBack();
			let curV = e.value;

			if (GetExistingSCEV(curV) != null)
				continue;

			let ops = scope List<Value>();
			SCEV createdSCEV = null;
			// If all operands have been visited already, create the SCEV.
			if (e.operandsVisited)
				createdSCEV = CreateSCEV(curV);
			else
			{
				// Otherwise get the operands we need to create SCEV's for before creating
				// the SCEV for CurV. If the SCEV for CurV can be constructed trivially,
				// just use it.
				createdSCEV = GetOperandsToCreate(curV, ops);
			}

			if (createdSCEV != null)
				InsertValueToMap(curV, createdSCEV);
			else
			{
				// Queue CurV for SCEV creation, followed by its's operands which need to
				// be constructed first.
				stack.Add((curV, true));
				for (let op in ops)
					stack.Add((op, false));
			}
		}

		return GetExistingSCEV(v);
	}

	/// Collect operands of \p V for which SCEV expressions should be constructed
	/// first. Returns a SCEV directly if it can be constructed trivially for \p
	/// V.
	public SCEV GetOperandsToCreate(Value v, List<Value> ops)
	{
		if (!IsSCEVable(v.mType))
			return GetUnknown(v);

		if (let inst = v as Instruction)
		{
			// Don't attempt to analyze instructions in blocks that aren't
			// reachable. Such instructions don't matter, and they aren't required
			// to obey basic rules for definitions dominating uses which this
			// analysis depends on.
			if (!mTree.IsReachable(inst.mParent))
				return GetUnknown(PoisonValue.Get(v.mType));
		}
		else if (let ci = v as ConstantInt)
			return GetConstant(ci);
		else if (IsGlobalAlias(v))
			return GetUnknown(v);
		else if (!(v is ConstantExpr))
			return GetUnknown(v);

		let u = (User)v;
		if (var bo = MatchBinaryOp(u, this.DataLayout, mAssumptions, mTree, v as Instruction))
		{
			bool isConstArg = bo.mRHS is ConstantInt;
			switch (bo.mOpcode)
			{
			case .Add, .Mul:
				// For additions and multiplications, traverse add/mul chains for which we
				// can potentially create a single SCEV, to reduce the number of
				// get{Add,Mul}Expr calls.
				repeat
				{
					if (bo.mOp != null)
					{
						if (bo.mOp != v && (GetExistingSCEV(bo.mOp) != null))
						{
							ops.Add(bo.mOp);
							break;
						}
					}
					ops.Add(bo.mRHS);
					BinaryOp? newBO = MatchBinaryOp(bo.mLHS, this.DataLayout, mAssumptions, mTree, v as Instruction);
					if (!newBO.HasValue || (bo.mOpcode == .Add && (newBO.Value.mOpcode != .Add && newBO.Value.mOpcode != .Sub)) ||
						(bo.mOpcode == .Mul && newBO.Value.mOpcode != .Mul))
					{
						ops.Add(bo.mLHS);
						break;
					}
					// CreateSCEV calls getNoWrapFlagsFromUB, which under certain conditions
					// requires a SCEV for the LHS.
					if (bo.mOp != null && (bo.mIsNSW || bo.mIsNUW))
					{
						let inst = bo.mOp as Instruction;
						if (inst != null && ProgramUndefinedIfPoison(inst))
						{
							ops.Add(bo.mLHS);
							break;
						}
					}
					bo = newBO.Value;
				}
				while (true);
				return null;
			case .Sub, .UDiv, .URem:
				break;
			case .AShr, .Shl, .Xor:
				if (!isConstArg)
					return null;
			case .And, .Or:
				if (!isConstArg && !bo.mLHS.mType.IsIntegerOf(1))
					return null;
			case .LShr:
				return GetUnknown(v);
			default:
				Runtime.FatalError("Unhandled binop");
			}

			ops.Add(bo.mLHS);
			ops.Add(bo.mRHS);
			return null;
		}

		switch (u.AnyOpcode)
		{
		case .Trunc, .ZExt, .SExt, .PtrToInt:
			ops.Add(u.GetOperand(0));
			return null;
		case .BitCast:
			if (IsSCEVable(u.mType) && IsSCEVable(u.GetOperand(0).mType))
			{
				ops.Add(u.GetOperand(0));
				return null;
			}
			return GetUnknown(v);
		case .SDiv, .SRem:
			ops.Add(u.GetOperand(0));
			ops.Add(u.GetOperand(1));
			return null;
		case .GetElementPtr:
			ops.AddRange(u.Operands);
			return null;
		case .IntToPtr:
			return GetUnknown(v);
		case .PHI:
			// Keep constructing SCEVs' for phis recursively for now.
			return null;
		case .Select:
			// Check if U is a select that can be simplified to a SCEVUnknown.
			bool CanSimplifyToUnknown()
			{
				if (u.mType.IsIntegerOf(1) || (u.GetOperand(0) is ConstantInt))
					return false;

				let ici = AsICmpInst(u.GetOperand(0));
				if (ici == null)
					return false;
				let lhs = ici.GetOperand(0);
				let rhs = ici.GetOperand(1);
				if (ici.mPredicate == .IEQ || ici.mPredicate == .INE)
				{
					if (!((rhs is ConstantInt) && ((ConstantInt)rhs).mValue.IsZero))
						return true;
				}
				else if (GetTypeSizeInBits(lhs.mType) > GetTypeSizeInBits(u.mType))
					return true;
				return false;
			}
			if (CanSimplifyToUnknown())
				return GetUnknown(u);

			ops.AddRange(u.Operands);
			return null;
		case .Call, .Invoke:
			if (let rv = ((CallBase)u).ReturnedArgOperand)
			{
				ops.Add(rv);
				return null;
			}

			if (let ii = AsIntrinsicInst(u))
			{
				switch (ii.IntrinsicID)
				{
				case .Abs:
					ops.Add(ii.GetOperand(0));
					return null;
				case .Umax, .Umin, .Smax, .Smin, .UsubSat, .UaddSat:
					ops.Add(ii.GetOperand(0));
					ops.Add(ii.GetOperand(1));
					return null;
				case .StartLoopIterations, .Annotation, .PtrAnnotation:
					ops.Add(ii.GetOperand(0));
					return null;
				default:
					break;
				}
			}
		default:
		}

		return null;
	}

	/// We know that there is no SCEV for the specified value.  Analyze the
	/// expression recursively.
	public SCEV CreateSCEV(Value v)
	{
		if (!IsSCEVable(v.mType))
			return GetUnknown(v);

		if (let inst = v as Instruction)
		{
			// Don't attempt to analyze instructions in blocks that aren't
			// reachable. Such instructions don't matter, and they aren't required
			// to obey basic rules for definitions dominating uses which this
			// analysis depends on.
			if (!mTree.IsReachable(inst.mParent))
				return GetUnknown(PoisonValue.Get(v.mType));
		}
		else if (let ci = v as ConstantInt)
			return GetConstant(ci);
		else if (IsGlobalAlias(v))
			return GetUnknown(v);
		else if (!(v is ConstantExpr))
			return GetUnknown(v);

		SCEV lhs = null;
		SCEV rhs = null;

		let u = (User)v;
		if (var bo = MatchBinaryOp(u, this.DataLayout, mAssumptions, mTree, v as Instruction))
		{
			switch (bo.mOpcode)
			{
			case .Add:
				// The simple thing to do would be to just call getSCEV on both operands
				// and call getAddExpr with the result. However if we're looking at a
				// bunch of things all added together, this can be quite inefficient,
				// because it leads to N-1 getAddExpr calls for N ultimate operands.
				// Instead, gather up all the operands and make a single getAddExpr call.
				// LLVM IR canonical form means we need only traverse the left operands.
				let addOps = scope List<SCEV>();
				repeat
				{
					if (bo.mOp != null)
					{
						if (let opSCEV = GetExistingSCEV(bo.mOp))
						{
							addOps.Add(opSCEV);
							break;
						}

						// If a NUW or NSW flag can be applied to the SCEV for this
						// addition, then compute the SCEV for this addition by itself
						// with a separate call to getAddExpr. We need to do that
						// instead of pushing the operands of the addition onto AddOps,
						// since the flags are only known to apply to this particular
						// addition - they may not apply to other additions that can be
						// formed with operands from AddOps.
						let rhs = GetSCEV(bo.mRHS);
						SCEVFlags flags = GetNoWrapFlagsFromUB(bo.mOp);
						if (flags != .AnyWrap)
						{
							let lhs = GetSCEV(bo.mLHS);
							if (bo.mOpcode == .Sub)
								addOps.Add(GetMinusSCEV(lhs, rhs, flags));
							else
								addOps.Add(GetAddExpr(lhs, rhs, flags));
							break;
						}
					}

					if (bo.mOpcode == .Sub)
						addOps.Add(GetNegativeSCEV(GetSCEV(bo.mRHS)));
					else
						addOps.Add(GetSCEV(bo.mRHS));

					BinaryOp? newBO = MatchBinaryOp(bo.mLHS, this.DataLayout, mAssumptions, mTree, v as Instruction);
					if (!newBO.HasValue || (newBO.Value.mOpcode != .Add && newBO.Value.mOpcode != .Sub))
					{
						addOps.Add(GetSCEV(bo.mLHS));
						break;
					}
					bo = newBO.Value;
				}
				while (true);

				return GetAddExpr(addOps);
			case .Mul:
				let mulOps = scope List<SCEV>();
				repeat
				{
					if (bo.mOp != null)
					{
						if (let opSCEV = GetExistingSCEV(bo.mOp))
						{
							mulOps.Add(opSCEV);
							break;
						}

						SCEVFlags flags = GetNoWrapFlagsFromUB(bo.mOp);
						if (flags != .AnyWrap)
						{
							lhs = GetSCEV(bo.mLHS);
							rhs = GetSCEV(bo.mRHS);
							mulOps.Add(GetMulExpr(lhs, rhs, flags));
							break;
						}
					}

					mulOps.Add(GetSCEV(bo.mRHS));
					BinaryOp? newBO = MatchBinaryOp(bo.mLHS, this.DataLayout, mAssumptions, mTree, v as Instruction);
					if (!newBO.HasValue || newBO.Value.mOpcode != .Mul)
					{
						mulOps.Add(GetSCEV(bo.mLHS));
						break;
					}
					bo = newBO.Value;
				}
				while (true);

				return GetMulExpr(mulOps);
			case .UDiv:
				lhs = GetSCEV(bo.mLHS);
				rhs = GetSCEV(bo.mRHS);
				return GetUDivExpr(lhs, rhs);
			case .URem:
				lhs = GetSCEV(bo.mLHS);
				rhs = GetSCEV(bo.mRHS);
				return GetURemExpr(lhs, rhs);
			case .Sub:
				SCEVFlags flags = .AnyWrap;
				if (bo.mOp != null)
					flags = GetNoWrapFlagsFromUB(bo.mOp);
				lhs = GetSCEV(bo.mLHS);
				rhs = GetSCEV(bo.mRHS);
				return GetMinusSCEV(lhs, rhs, flags);
			case .And:
				// For an expression like x&255 that merely masks off the high bits,
				// use zext(trunc(x)) as the SCEV expression.
				if (let ci = bo.mRHS as ConstantInt)
				{
					if (ci.mValue.IsZero)
						return GetSCEV(bo.mRHS);
					if (ci.mValue.IsAllOnes)
						return GetSCEV(bo.mLHS);
					let a = ci.mValue;

					// Instcombine's ShrinkDemandedConstant may strip bits out of
					// constants, obscuring what would otherwise be a low-bits mask.
					// Use computeKnownBits to compute what ShrinkDemandedConstant
					// knew about to reconstruct a low-bits mask value.
					int lz = a.CountLeadingZeros();
					int tz = a.CountTrailingZeros();
					int bitWidth = a.Width;
					var known = KnownBits(bitWidth);
					ValueTracking.ComputeKnownBits(bo.mLHS, ref known, this.DataLayout, mAssumptions, null, mTree);

					let effectiveMask = APInt.LowBitsSet(bitWidth, (bitWidth - lz) - tz).Shl(tz);
					if ((lz != 0 || tz != 0) && (((~a) & (~known.mZero)) & effectiveMask).IsZero)
					{
						let mulCount = GetConstant(APInt.OneBit(bitWidth, tz));
						let lhs = GetSCEV(bo.mLHS);
						SCEV shiftedLHS = null;
						if (let lhsMul = lhs as SCEVMulExpr)
						{
							if (let opC = lhsMul.mOperands[0] as SCEVConstant)
							{
								// For an expression like (x * 8) & 8, simplify the multiply.
								int mulZeros = opC.mValue.mValue.CountTrailingZeros();
								int gcd = Math.Min(mulZeros, tz);
								let divAmt = APInt.OneBit(bitWidth, tz - gcd);
								let mulOps = scope List<SCEV>();
								mulOps.Add(GetConstant(opC.mValue.mValue.AShr(gcd)));
								mulOps.AddRange(lhsMul.mOperands.Slice(1));
								let newMul = GetMulExpr(mulOps, lhsMul.mFlags);
								shiftedLHS = GetUDivExpr(newMul, GetConstant(divAmt));
							}
						}
						if (shiftedLHS == null)
							shiftedLHS = GetUDivExpr(lhs, mulCount);
						return GetMulExpr(GetZeroExtendExpr(GetTruncateExpr(shiftedLHS, this.Context.GetInt((bitWidth - lz) - tz)), bo.mLHS.mType),
							mulCount);
					}
				}
				// Binary `and` is a bit-wise `umin`.
				if (bo.mLHS.mType.IsIntegerOf(1))
				{
					lhs = GetSCEV(bo.mLHS);
					rhs = GetSCEV(bo.mRHS);
					return GetUMinExpr(lhs, rhs);
				}
			case .Or:
				// Binary `or` is a bit-wise `umax`.
				if (bo.mLHS.mType.IsIntegerOf(1))
				{
					lhs = GetSCEV(bo.mLHS);
					rhs = GetSCEV(bo.mRHS);
					return GetUMaxExpr(lhs, rhs);
				}
			case .Xor:
				if (let ci = bo.mRHS as ConstantInt)
				{
					// If the RHS of xor is -1, then this is a not operation.
					if (ci.mValue.IsAllOnes)
						return GetNotSCEV(GetSCEV(bo.mLHS));

					// Model xor(and(x, C), C) as and(~x, C), if C is a low-bits mask.
					// This is a variant of the check for xor with -1, and it handles
					// the case where instcombine has trimmed non-demanded bits out
					// of an xor with -1.
					if (let lbo = AsBinaryOperator(bo.mLHS))
					{
						if (let lci = lbo.GetOperand(1) as ConstantInt)
						{
							if (lbo.mOpcode == .And && lci.mValue == ci.mValue)
							{
								if (let z = GetSCEV(bo.mLHS) as SCEVZeroExtendExpr)
								{
									let uTy = bo.mLHS.mType;
									let z0 = z.mOperands[0];
									let z0Ty = z0.mType;
									int z0TySize = (int)GetTypeSizeInBits(z0Ty);

									// If C is a low-bits mask, the zero extend is serving to
									// mask off the high bits. Complement the operand and
									// re-apply the zext.
									if (ci.mValue.IsMaskOf(z0TySize))
										return GetZeroExtendExpr(GetNotSCEV(z0), uTy);

									// If C is a single bit, it may be in the sign-bit position
									// before the zero-extend. In this case, represent the xor
									// using an add, which is equivalent, and re-apply the zext.
									let trunc = ci.mValue.Trunc(z0TySize);
									if ((trunc.ZExt((int)GetTypeSizeInBits(uTy)) == ci.mValue) && trunc.IsSignedMin)
										return GetZeroExtendExpr(GetAddExpr(z0, GetConstant(trunc)), uTy);
								}
							}
						}
					}
				}
			case .Shl:
				// Turn shift left of a constant amount into a multiply.
				if (let sa = bo.mRHS as ConstantInt)
				{
					int bitWidth = sa.mType.BitWidth;

					// If the shift count is not less than the bitwidth, the result of
					// the shift is undefined. Don't try to analyze it, because the
					// resolution chosen here may differ from the resolution chosen in
					// other parts of the compiler.
					if (sa.mValue.UGe((uint64)bitWidth))
						break;

					// We can safely preserve the nuw flag in all cases. It's also safe to
					// turn a nuw nsw shl into a nuw nsw mul. However, nsw in isolation
					// requires special handling. It can be preserved as long as we're not
					// left shifting by bitwidth - 1.
					SCEVFlags flags = .AnyWrap;
					if (bo.mOp != null)
					{
						SCEVFlags mulFlags = GetNoWrapFlagsFromUB(bo.mOp);
						if (((mulFlags & SCEVFlags.NSW) != 0) && (((mulFlags & SCEVFlags.NUW) != 0) || sa.mValue.ULt((uint64)(bitWidth - 1))))
							flags = (SCEVFlags)(flags | SCEVFlags.NSW);
						if ((mulFlags & SCEVFlags.NUW) != 0)
							flags = (SCEVFlags)(flags | SCEVFlags.NUW);
					}

					let x = ConstantInt.Get(this.Context, APInt.OneBit(bitWidth, (int)sa.ZExtValue));
					return GetMulExpr(GetSCEV(bo.mLHS), GetConstant(x), flags);
				}
			case .AShr:
				// AShr X, C, where C is a constant.
				let ci = bo.mRHS as ConstantInt;
				if (ci == null)
					break;

				let outerTy = bo.mLHS.mType;
				uint64 bitWidth = GetTypeSizeInBits(outerTy);
				// If the shift count is not less than the bitwidth, the result of
				// the shift is undefined. Don't try to analyze it, because the
				// resolution chosen here may differ from the resolution chosen in
				// other parts of the compiler.
				if (ci.mValue.UGe(bitWidth))
					break;

				if (ci.mValue.IsZero)
					return GetSCEV(bo.mLHS);

				// shift by zero --> noop
				uint64 aShrAmt = ci.ZExtValue;
				let truncTy = this.Context.GetInt((int)(bitWidth - aShrAmt));

				let l = AsOperator(bo.mLHS);
				SCEV addTruncateExpr = null;
				ConstantInt shlAmtCI = null;
				SCEV addConstant = null;

				if (l != null && l.AnyOpcode == .Add)
				{
					// X = Shl A, n
					// Y = Add X, c
					// Z = AShr Y, m
					// n, c and m are constants.
					let lShift = AsOperator(l.GetOperand(0));
					let addOperandCI = l.GetOperand(1) as ConstantInt;
					if (lShift != null && lShift.AnyOpcode == .Shl)
					{
						if (addOperandCI != null)
						{
							let shlOp0SCEV = GetSCEV(lShift.GetOperand(0));
							shlAmtCI = lShift.GetOperand(1) as ConstantInt;
							// since we truncate to TruncTy, the AddConstant should be of the
							// same type, so create a new Constant with type same as TruncTy.
							// Also, the Add constant should be shifted right by AShr amount.
							let addOperand = addOperandCI.mValue.AShr((int)aShrAmt);
							addConstant = GetConstant(addOperand.Trunc((int)(bitWidth - aShrAmt)));
							// we model the expression as sext(add(trunc(A), c << n)), since the
							// sext(trunc) part is already handled below, we create a
							// AddExpr(TruncExp) which will be used later.
							addTruncateExpr = GetTruncateExpr(shlOp0SCEV, truncTy);
						}
					}
				}
				else if (l != null && l.AnyOpcode == .Shl)
				{
					// X = Shl A, n
					// Y = AShr X, m
					// Both n and m are constant.
					let shlOp0SCEV = GetSCEV(l.GetOperand(0));
					shlAmtCI = l.GetOperand(1) as ConstantInt;
					addTruncateExpr = GetTruncateExpr(shlOp0SCEV, truncTy);
				}

				if (addTruncateExpr != null && shlAmtCI != null)
				{
					// We can merge the two given cases into a single SCEV statement,
					// incase n = m, the mul expression will be 2^0, so it gets resolved to
					// a simpler case. The following code handles the two cases:
					//
					// 1) For a two-shift sext-inreg, i.e. n = m,
					//    use sext(trunc(x)) as the SCEV expression.
					//
					// 2) When n > m, use sext(mul(trunc(x), 2^(n-m)))) as the SCEV
					//    expression. We already checked that ShlAmt < BitWidth, so
					//    the multiplier, 1 << (ShlAmt - AShrAmt), fits into TruncTy as
					//    ShlAmt - AShrAmt < Amt.
					let shlAmt = shlAmtCI.mValue;
					if (shlAmt.ULt(bitWidth) && shlAmt.UGe(aShrAmt))
					{
						let mul = APInt.OneBit((int)(bitWidth - aShrAmt), (int)(shlAmtCI.ZExtValue - aShrAmt));
						var compositeExpr = GetMulExpr(addTruncateExpr, GetConstant(mul));
						if (l.AnyOpcode != .Shl)
							compositeExpr = GetAddExpr(compositeExpr, addConstant);

						return GetSignExtendExpr(compositeExpr, outerTy);
					}
				}
			default:
			}
		}

		switch (u.AnyOpcode)
		{
		case .Trunc:
			return GetTruncateExpr(GetSCEV(u.GetOperand(0)), u.mType);
		case .ZExt:
			return GetZeroExtendExpr(GetSCEV(u.GetOperand(0)), u.mType);
		case .SExt:
			if (let bo = MatchBinaryOp(u.GetOperand(0), this.DataLayout, mAssumptions, mTree, v as Instruction))
			{
				// The NSW flag of a subtract does not always survive the conversion to
				// A + (-1)*B.  By pushing sign extension onto its operands we are much
				// more likely to preserve NSW and allow later AddRec optimisations.
				//
				// NOTE: This is effectively duplicating this logic from getSignExtend:
				//   sext((A + B + ...)<nsw>) --> (sext(A) + sext(B) + ...)<nsw>
				// but by that point the NSW information has potentially been lost.
				if (bo.mOpcode == .Sub && bo.mIsNSW)
				{
					let ty = u.mType;
					let v1 = GetSignExtendExpr(GetSCEV(bo.mLHS), ty);
					let v2 = GetSignExtendExpr(GetSCEV(bo.mRHS), ty);
					return GetMinusSCEV(v1, v2, .NSW);
				}
			}
			return GetSignExtendExpr(GetSCEV(u.GetOperand(0)), u.mType);
		case .BitCast:
			// BitCasts are no-op casts so we just eliminate the cast.
			if (IsSCEVable(u.mType) && IsSCEVable(u.GetOperand(0).mType))
				return GetSCEV(u.GetOperand(0));
		case .PtrToInt:
			// Pointer to integer cast is straight-forward, so do model it.
			let op = GetSCEV(u.GetOperand(0));
			let dstIntTy = u.mType;
			// But only if effective SCEV (integer) type is wide enough to represent
			// all possible pointer values.
			let intOp = GetPtrToIntExpr(op, dstIntTy);
			if (intOp is SCEVCouldNotCompute)
				return GetUnknown(v);
			return intOp;
		case .IntToPtr:
			// Just don't deal with inttoptr casts.
			return GetUnknown(v);
		case .SDiv:
			// If both operands are non-negative, this is just an udiv.
			if (IsKnownNonNegative(GetSCEV(u.GetOperand(0))) && IsKnownNonNegative(GetSCEV(u.GetOperand(1))))
				return GetUDivExpr(GetSCEV(u.GetOperand(0)), GetSCEV(u.GetOperand(1)));
		case .SRem:
			// If both operands are non-negative, this is just an urem.
			if (IsKnownNonNegative(GetSCEV(u.GetOperand(0))) && IsKnownNonNegative(GetSCEV(u.GetOperand(1))))
				return GetURemExpr(GetSCEV(u.GetOperand(0)), GetSCEV(u.GetOperand(1)));
		case .GetElementPtr:
			return CreateNodeForGEP((User)u);
		case .PHI:
			return CreateNodeForPHI((PHINode)u);
		case .Select:
			return CreateNodeForSelectOrPHI(u, u.GetOperand(0), u.GetOperand(1), u.GetOperand(2));
		case .Call, .Invoke:
			if (let rv = ((CallBase)u).ReturnedArgOperand)
				return GetSCEV(rv);

			if (let ii = AsIntrinsicInst(u))
			{
				switch (ii.IntrinsicID)
				{
				case .Abs:
					return GetAbsExpr(GetSCEV(ii.GetOperand(0)), ((ConstantInt)ii.GetOperand(1)).mValue.IsOne);
				case .Umax:
					lhs = GetSCEV(ii.GetOperand(0));
					rhs = GetSCEV(ii.GetOperand(1));
					return GetUMaxExpr(lhs, rhs);
				case .Umin:
					lhs = GetSCEV(ii.GetOperand(0));
					rhs = GetSCEV(ii.GetOperand(1));
					return GetUMinExpr(lhs, rhs);
				case .Smax:
					lhs = GetSCEV(ii.GetOperand(0));
					rhs = GetSCEV(ii.GetOperand(1));
					return GetSMaxExpr(lhs, rhs);
				case .Smin:
					lhs = GetSCEV(ii.GetOperand(0));
					rhs = GetSCEV(ii.GetOperand(1));
					return GetSMinExpr(lhs, rhs);
				case .UsubSat:
					let x = GetSCEV(ii.GetOperand(0));
					let y = GetSCEV(ii.GetOperand(1));
					let clampedY = GetUMinExpr(x, y);
					return GetMinusSCEV(x, clampedY, .NUW);
				case .UaddSat:
					let x = GetSCEV(ii.GetOperand(0));
					let y = GetSCEV(ii.GetOperand(1));
					let clampedX = GetUMinExpr(x, GetNotSCEV(y));
					return GetAddExpr(clampedX, y, .NUW);
				case .StartLoopIterations, .Annotation, .PtrAnnotation:
					// A start_loop_iterations or llvm.annotation or llvm.prt.annotation is
					// just eqivalent to the first operand for SCEV purposes.
					return GetSCEV(ii.GetOperand(0));
				case .Vscale:
					return GetVScale(ii.mType);
				default:
					break;
				}
			}
		default:
		}

		return GetUnknown(v);
	}
}
