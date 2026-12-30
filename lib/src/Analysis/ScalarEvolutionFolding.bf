// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/ScalarEvolution.cpp (construction and folding of expressions)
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
	/// Options of the command line, by which tests change the limits below.
	public static readonly StringView[?] cOptions = .("scalar-evolution-classify-expressions", "scalar-evolution-max-iterations", "scev-mulops-inline-threshold",
		"scev-addops-inline-threshold", "scalar-evolution-max-arith-depth", "scalar-evolution-max-cast-depth", "scalar-evolution-max-add-rec-size", "scalar-evolution-huge-expr-threshold", "scev-range-iter-threshold");

	/// Iterations to execute symbolically for the exit count of a loop.
	int mMaxBruteForceIterations = 100;
	int mMulOpsInlineThreshold = 32;
	int mAddOpsInlineThreshold = 500;
	int mMaxArithDepth = 32;
	int mMaxCastDepth = 8;
	/// Operands of a recurrence.
	int mMaxAddRecSize = 8;
	/// Expressions of this size are not simplified further.
	int mHugeExprThreshold = 4096;
	/// Depth from which on ranges are computed iteratively.
	int mRangeIterThreshold = 32;

	/// The other limits have the names of options as well (scalar-evolution-max-...).
	const int cMaxSCEVCompareDepth = 32;
	const int cMaxValueCompareDepth = 2;
	const int cMaxSCEVOperationsImplicationDepth = 2;
	const int cMaxConstantEvolvingDepth = 32;
	public const int cMaxLoopGuardCollectionDepth = 1;
	/// Phis to look at when searching strongly connected ones.
	const int cMaxPhiSCCAnalysisSize = 8;

	void SetOptions(AnalysisManager analyses)
	{
		mClassifyExpressions = analyses.GetOption("scalar-evolution-classify-expressions", 1) != 0;
		mMaxBruteForceIterations = analyses.GetOption("scalar-evolution-max-iterations", mMaxBruteForceIterations);
		mMulOpsInlineThreshold = analyses.GetOption("scev-mulops-inline-threshold", mMulOpsInlineThreshold);
		mAddOpsInlineThreshold = analyses.GetOption("scev-addops-inline-threshold", mAddOpsInlineThreshold);
		mMaxArithDepth = analyses.GetOption("scalar-evolution-max-arith-depth", mMaxArithDepth);
		mMaxCastDepth = analyses.GetOption("scalar-evolution-max-cast-depth", mMaxCastDepth);
		mMaxAddRecSize = analyses.GetOption("scalar-evolution-max-add-rec-size", mMaxAddRecSize);
		mHugeExprThreshold = analyses.GetOption("scalar-evolution-huge-expr-threshold", mHugeExprThreshold);
		mRangeIterThreshold = analyses.GetOption("scev-range-iter-threshold", mRangeIterThreshold);
	}

	/// The position of the class in Value::ValueTy, by which upstream sorts values.
	static int ValueClassOrder(Value value)
	{
		if (let inst = value as Instruction)
			return 100 + (int)inst.mOpcode;
		if (value is Argument)
			return 90;
		if (value is IRFunction)
			return 20;
		if (let indirect = value as GlobalIndirect)
			return IsGlobalAlias(indirect) ? 21 : 22;
		if (value is GlobalVariable)
			return 23;
		if (value is BlockAddress)
			return 24;
		if (value is ConstantExpr)
			return 25;
		if (value is GlobalWrapper)
			return 26;
		if (value is ConstantPtrAuth)
			return 28;
		if (value is PoisonValue)
			return 2;
		if (value is UndefValue)
			return 1;
		if (value is ConstantInt)
			return 6;
		if (value is ConstantPointerNull)
			return 9;
		return 10;
	}

	/// Compare the two values LV and RV in terms of their "complexity" where
	/// "complexity" is a partial (and somewhat ad-hoc) relation used to order
	/// operands in SCEV expressions.
	static int CompareValueComplexity(LoopInfo li, Value lv, Value rv, int depth)
	{
		if (depth > cMaxValueCompareDepth)
			return 0;

		// Order pointer values after integer values. This helps SCEVExpander form
		// GEPs.
		bool lIsPointer = lv.mType.IsPointer;
		bool rIsPointer = rv.mType.IsPointer;
		if (lIsPointer != rIsPointer)
			return (lIsPointer ? 1 : 0) - (rIsPointer ? 1 : 0);

		// Compare getValueID values.
		int lid = ValueClassOrder(lv);
		int rid = ValueClassOrder(rv);
		if (lid != rid)
			return ((int)lid) - ((int)rid);

		// Sort arguments by their position.
		if (let la = lv as Argument)
		{
			let ra = (Argument)rv;
			int lArgNo = la.mIndex;
			int rArgNo = ra.mIndex;
			return ((int)lArgNo) - ((int)rArgNo);
		}

		if (let lgv = lv as GlobalValue)
		{
			let rgv = (GlobalValue)rv;

			{
				int l = (int)lgv.mLinkage - (int)rgv.mLinkage;
				if (l != 0)
					return l;
			}

			// Use the names to distinguish the two values, but only if the
			// names are semantically important.
			if (!lgv.mLinkage.IsLocal && !rgv.mLinkage.IsLocal)
				return String.Compare(lgv.mName, rgv.mName, false);
		}

		// For instructions, compare their loop depth, and their operand count.  This
		// is pretty loose.
		if (let lInst = lv as Instruction)
		{
			let rInst = (Instruction)rv;

			// Compare loop depths.
			let lParent = lInst.mParent;
			let rParent = rInst.mParent;
			if (lParent != rParent)
			{
				int lDepth = li.GetDepth(lParent);
				int rDepth = li.GetDepth(rParent);
				if (lDepth != rDepth)
					return ((int)lDepth) - ((int)rDepth);
			}

			// Compare the number of operands.
			int lNumOps = lInst.NumOperands;
			int rNumOps = rInst.NumOperands;
			if (lNumOps != rNumOps)
				return ((int)lNumOps) - ((int)rNumOps);

			for (int idx = 0; idx < lNumOps; idx += (lInst is PHINode) ? 2 : 1)
			{
				int result = CompareValueComplexity(li, lInst.GetOperand(idx), rInst.GetOperand(idx), depth + 1);
				if (result != 0)
					return result;
			}
		}

		return 0;
	}

	// Return negative, zero, or positive, if LHS is less than, equal to, or greater
	// than RHS, respectively. A three-way result allows recursive comparisons to be
	// more efficient.
	// If the max analysis depth was reached, return std::nullopt, assuming we do
	// not know if they are equivalent for sure.
	static int? CompareSCEVComplexity(LoopInfo li, SCEV lhs, SCEV rhs, DominatorTree dt, int depth = 0)
	{
		// Fast-path: SCEVs are uniqued so we can do a quick equality check.
		if (lhs == rhs)
			return 0;

		// Primarily, sort the SCEVs by their getSCEVType().
		SCEVKind lType = lhs.mKind;
		SCEVKind rType = rhs.mKind;
		if (lType != rType)
			return ((int)lType) - ((int)rType);

		if (depth > cMaxSCEVCompareDepth)
			return null;

		// Aside from the getSCEVType() ordering, the particular ordering
		// isn't very important except that it's beneficial to be consistent,
		// so that (a + b) and (b + a) don't end up as different expressions.
		switch (lType)
		{
		case .Unknown:
			let lu = (SCEVUnknown)lhs;
			let ru = (SCEVUnknown)rhs;

			int x = CompareValueComplexity(li, lu.mValue, ru.mValue, depth + 1);
			return x;
		case .Constant:
			let lc = (SCEVConstant)lhs;
			let rc = (SCEVConstant)rhs;

			// Compare constant values.
			let la = lc.mValue.mValue;
			let ra = rc.mValue.mValue;
			int lBitWidth = la.Width;
			int rBitWidth = ra.Width;
			if (lBitWidth != rBitWidth)
				return ((int)lBitWidth) - ((int)rBitWidth);
			return la.ULt(ra) ? -1 : 1;
		case .VScale:
			let lTy = ((SCEVVScale)lhs).mType;
			let rTy = ((SCEVVScale)rhs).mType;
			return lTy.BitWidth - rTy.BitWidth;
		case .AddRec:
			let la = (SCEVAddRecExpr)lhs;
			let ra = (SCEVAddRecExpr)rhs;

			// There is always a dominance between two recs that are used by one SCEV,
			// so we can safely sort recs by loop header dominance. We require such
			// order in getAddExpr.
			let lLoop = la.mLoop;
			let rLoop = ra.mLoop;
			if (lLoop != rLoop)
			{
				let lHead = lLoop.Header;
				let rHead = rLoop.Header;
				if (dt.Dominates(lHead, rHead))
					return 1;
				return -1;
			}

			fallthrough;
		case .Truncate, .ZeroExtend, .SignExtend, .PtrToInt, .Add, .Mul, .UDiv, .SMax, .UMax, .SMin, .UMin, .SequentialUMin:
			let lOps = lhs.mOperands;
			let rOps = rhs.mOperands;

			// Lexicographically compare n-ary-like expressions.
			int lNumOps = lOps.Length;
			int rNumOps = rOps.Length;
			if (lNumOps != rNumOps)
				return ((int)lNumOps) - ((int)rNumOps);

			for (int i = 0; i != lNumOps; i++)
			{
				int? x = CompareSCEVComplexity(li, lOps[i], rOps[i], dt, depth + 1);
				if (x != 0)
					return x;
			}
			return 0;
		case .CouldNotCompute:
			Runtime.FatalError("Attempt to use a SCEVCouldNotCompute object!");
		default:
		}
		Runtime.FatalError("Unknown SCEV kind!");
	}

	/// Given a list of SCEV objects, order them by their complexity, and group
	/// objects of the same complexity together by value.  When this routine is
	/// finished, we know that any duplicates in the vector are consecutive and that
	/// complexity is monotonically increasing.
	///
	/// Note that we go take special precautions to ensure that we get deterministic
	/// results from this routine.  In other words, we don't want the results of
	/// this to depend on where the addresses of various SCEV objects happened to
	/// land in memory.
	static void GroupByComplexity(List<SCEV> ops, LoopInfo li, DominatorTree dt)
	{
		if (ops.Count < 2)
			return;

		// Noop
		// Whether LHS has provably less complexity than RHS.
		bool IsLessComplex(SCEV lhs, SCEV rhs)
		{
			int? complexity = CompareSCEVComplexity(li, lhs, rhs, dt);
			return complexity.HasValue && complexity.Value < 0;
		}
		if (ops.Count == 2)
		{
			// This is the common case, which also happens to be trivially simple.
			// Special case it.
			var lhs = ref ops[0];
			var rhs = ref ops[1];
			if (IsLessComplex(rhs, lhs))
				Swap!(lhs, rhs);
			return;
		}

		// Do the rough sort by complexity.
		// Insert each operand behind those that are not more complex, which keeps the order of the others.
		for (int i = 1; i < ops.Count; i++)
		{
			let op = ops[i];
			if (!IsLessComplex(op, ops[i - 1]))
				continue;
			int low = 0;
			int high = i - 1;
			while (low < high)
			{
				let middle = (low + high) / 2;
				if (IsLessComplex(op, ops[middle]))
					high = middle;
				else
					low = middle + 1;
			}
			ops.RemoveAt(i);
			ops.Insert(low, op);
		}

		// Now that we are sorted by complexity, group elements of the same
		// complexity.  Note that this is, at worst, N^2, but the vector is likely to
		// be extremely short in practice.  Note that we take this approach because we
		// do not want to depend on the addresses of the objects we are grouping.
		for (int i = 0, int e = ops.Count; i != (e - 2); i++)
		{
			let s = ops[i];
			let complexity = s.mKind;

			// If there are any objects of the same complexity and same value as this
			// one, group them.
			for (int j = i + 1; j != e && ops[j].mKind == complexity; j++)
			{
				if (ops[j] == s)
				{
					// Found a duplicate.
					// Move it to immediately after i'th element.
					Swap!(ops[i + 1], ops[j]);
					++i;
					// no need to rescan it.
					if (i == (e - 2))
						return;
					// Done!
				}
			}
		}
	}

	/// Returns true if Ops contains a huge SCEV (the subtree of S contains at
	/// least HugeExprThreshold nodes).
	bool HasHugeExpression(Span<SCEV> ops)
	{
		var ops;
		return AnyOf(ops, scope (s) => s.mSize >= mHugeExprThreshold);
	}

	/// Performs a number of common optimizations on the passed Ops. If the
	/// whole expression reduces down to a single operand, it will be returned.
	///
	/// The following optimizations are performed:
	///  * Fold constants using the Fold function.
	///  * Remove identity constants satisfying IsIdentity.
	///  * If a constant satisfies IsAbsorber, return it.
	///  * Sort operands by complexity.
	SCEV ConstantFoldAndGroupOps(List<SCEV> ops, delegate APInt(APInt a, APInt b) fold, delegate bool(APInt value) isIdentity,
		delegate bool(APInt value) isAbsorber)
	{
		SCEVConstant folded = null;
		for (let op in ops)
		{
			let constant = op as SCEVConstant;
			if (constant == null)
				continue;
			folded = (folded == null) ? constant : (SCEVConstant)GetConstant(fold(folded.mValue.mValue, constant.mValue.mValue));
			@op.Remove();
		}
		if (ops.IsEmpty)
			return folded;
		if (folded != null && isAbsorber(folded.mValue.mValue))
			return folded;

		GroupByComplexity(ops, mLI, mTree);
		if (folded != null && !isIdentity(folded.mValue.mValue))
			ops.Insert(0, folded);
		return (ops.Count == 1) ? ops[0] : null;
	}

	/// Compute BC(It, K).  The result has width W.  Assume, K > 0.
	public static SCEV BinomialCoefficient(SCEV it, int k, ScalarEvolution se, IRType resultTy)
	{
		// Handle the simplest case efficiently.
		if (k == 1)
			return se.GetTruncateOrZeroExtend(it, resultTy);

		// We are using the following formula for BC(It, K):
		//
		//   BC(It, K) = (It * (It - 1) * ... * (It - K + 1)) / K!
		//
		// Suppose, W is the bitwidth of the return value.  We must be prepared for
		// overflow.  Hence, we must assure that the result of our computation is
		// equal to the accurate one modulo 2^W.  Unfortunately, division isn't
		// safe in modular arithmetic.
		//
		// However, this code doesn't use exactly that formula; the formula it uses
		// is something like the following, where T is the number of factors of 2 in
		// K! (i.e. trailing zeros in the binary representation of K!), and ^ is
		// exponentiation:
		//
		//   BC(It, K) = (It * (It - 1) * ... * (It - K + 1)) / 2^T / (K! / 2^T)
		//
		// This formula is trivially equivalent to the previous formula.  However,
		// this formula can be implemented much more efficiently.  The trick is that
		// K! / 2^T is odd, and exact division by an odd number *is* safe in modular
		// arithmetic.  To do exact division in modular arithmetic, all we have
		// to do is multiply by the inverse.  Therefore, this step can be done at
		// width W.
		//
		// The next issue is how to safely do the division by 2^T.  The way this
		// is done is by doing the multiplication step at a width of at least W + T
		// bits.  This way, the bottom W+T bits of the product are accurate. Then,
		// when we perform the division by 2^T (which is equivalent to a right shift
		// by T), the bottom W bits are accurate.  Extra bits are okay; they'll get
		// truncated out after the division by 2^T.
		//
		// In comparison to just directly using the first formula, this technique
		// is much more efficient; using the first formula requires W * K bits,
		// but this formula less than W + K bits. Also, the first formula requires
		// a division step, whereas this formula only requires multiplies and shifts.
		//
		// It doesn't matter whether the subtraction step is done in the calculation
		// width or the input iteration count's width; if the subtraction overflows,
		// the result must be zero anyway.  We prefer here to do it in the width of
		// the induction variable because it helps a lot for certain cases; CodeGen
		// isn't smart enough to ignore the overflow, which leads to much less
		// efficient code if the width of the subtraction is wider than the native
		// register width.
		//
		// (It's possible to not widen at all by pulling out factors of 2 before
		// the multiplication; for example, K=2 can be calculated as
		// It/2*(It+(It*INT_MIN/INT_MIN)+-1). However, it requires
		// extra arithmetic, so it's not an obvious win, and it gets
		// much more complicated for K > 3.)
		// Protection from insane SCEVs; this bound is conservative,
		// but it probably doesn't matter.
		if (k > 1000)
			return se.CouldNotCompute;

		int w = (int)se.GetTypeSizeInBits(resultTy);

		// Calculate K! / 2^T and T; we divide out the factors of two before
		// multiplying for calculating K! / 2^T to avoid overflow.
		// Other overflow doesn't matter because we only care about the bottom
		// W bits of the result.
		var oddFactorial = APInt(w, 1);
		int t = 1;
		for (int i = 3; i <= k; i++)
		{
			int twoFactors = (int)MathExtras.CountTrailingZeros((uint64)i);
			t += twoFactors;
			oddFactorial *= APInt(oddFactorial.Width, (uint64)(i >> twoFactors));
		}

		// We need at least W + T bits for the multiplication step
		int calculationBits = w + t;

		// Calculate 2^T, at width T+W.
		let divFactor = APInt.OneBit(calculationBits, t);

		// Calculate the multiplicative inverse of K! / 2^T;
		// this multiplication factor will perform the exact division by
		// K! / 2^T.
		let multiplyFactor = oddFactorial.MultiplicativeInverse();

		// Calculate the product, at width T+W
		let calculationTy = se.Context.GetInt(calculationBits);
		var dividend = se.GetTruncateOrZeroExtend(it, calculationTy);
		for (int i = 1; i != k; i++)
		{
			let s = se.GetMinusSCEV(it, se.GetConstant(it.mType, (uint64)i));
			dividend = se.GetMulExpr(dividend, se.GetTruncateOrZeroExtend(s, calculationTy));
		}

		// Divide by 2^T
		let divResult = se.GetUDivExpr(dividend, se.GetConstant(divFactor));

		// Truncate the result, and divide by K! / 2^T.
		return se.GetMulExpr(se.GetConstant(multiplyFactor), se.GetTruncateOrZeroExtend(divResult, resultTy));
	}

	/// The SCEVCastSinkingRewriter takes a scalar evolution expression,
	/// which computes a pointer-typed value, and rewrites the whole expression
	/// tree so that *all* the computations are done on integers, and the only
	/// pointer-typed operands in the expression are SCEVUnknown.
	/// The CreatePtrCast callback is invoked to create the actual conversion
	/// (ptrtoint or ptrtoaddr) at the SCEVUnknown leaves.
	class SCEVCastSinkingRewriter : SCEVRewriteVisitor
	{
		IRType mTargetType;
		delegate SCEV(SCEVUnknown) mCreatePtrCast;

		public this(ScalarEvolution se, IRType targetType, delegate SCEV(SCEVUnknown) createPtrCast) : base(se)
		{
			mTargetType = targetType;
			mCreatePtrCast = createPtrCast;
		}

		/// If the expression is not a pointer, keeps it as it is.
		public override SCEV Visit(SCEV s) => s.mType.IsPointer ? base.Visit(s) : s;

		protected override SCEV VisitAddExpr(SCEVAddExpr s)
		{
			// Preserve wrap flags, which the default implementation drops.
			let operands = scope List<SCEV>();
			return VisitOperands(s, operands) ? mSE.GetAddExpr(operands, s.mFlags) : s;
		}

		protected override SCEV VisitMulExpr(SCEVMulExpr s)
		{
			let operands = scope List<SCEV>();
			return VisitOperands(s, operands) ? mSE.GetMulExpr(operands, s.mFlags) : s;
		}

		protected override SCEV VisitUnknown(SCEVUnknown s)
		{
			// A null pointer becomes a zero constant.
			if (s.mValue is ConstantPointerNull)
				return mSE.GetZero(mTargetType);
			return mCreatePtrCast(s);
		}
	}

	// Get the limit of a recurrence such that incrementing by Step cannot cause
	// signed overflow as long as the value of the recurrence within the
	// loop does not exceed this limit before incrementing.
	static SCEV GetSignedOverflowLimitForStep(SCEV step, ref CmpPredicate pred, ScalarEvolution se)
	{
		int bitWidth = (int)se.GetTypeSizeInBits(step.mType);
		if (se.IsKnownPositive(step))
		{
			pred = .ISLT;
			return se.GetConstant(APInt.SignedMin(bitWidth) - se.GetSignedRangeMax(step));
		}
		if (se.IsKnownNegative(step))
		{
			pred = .ISGT;
			return se.GetConstant(APInt.SignedMax(bitWidth) - se.GetSignedRangeMin(step));
		}
		return null;
	}

	// Get the limit of a recurrence such that incrementing by Step cannot cause
	// unsigned overflow as long as the value of the recurrence within the loop does
	// not exceed this limit before incrementing.
	static SCEV GetUnsignedOverflowLimitForStep(SCEV step, ref CmpPredicate pred, ScalarEvolution se)
	{
		int bitWidth = (int)se.GetTypeSizeInBits(step.mType);
		pred = .IULT;

		return se.GetConstant(APInt.Zero(bitWidth) - se.GetUnsignedRangeMax(step));
	}

	static SCEV GetOverflowLimitForStep(bool signed, SCEV step, ref CmpPredicate pred, ScalarEvolution se) =>
		signed ? GetSignedOverflowLimitForStep(step, ref pred, se) : GetUnsignedOverflowLimitForStep(step, ref pred, se);

	SCEV GetExtendExpr(bool signed, SCEV op, IRType type, int depth) =>
		signed ? GetSignExtendExpr(op, type, depth) : GetZeroExtendExpr(op, type, depth);

	// The recurrence AR has been shown to have no signed/unsigned wrap or something
	// close to it. Typically, if we can prove NSW/NUW for AR, then we can just as
	// easily prove NSW/NUW for its preincrement or postincrement sibling. This
	// allows normalizing a sign/zero extended AddRec as such: {sext/zext(Step +
	// Start),+,Step} => {(Step + sext/zext(Start),+,Step} As a result, the
	// expression "Step + sext/zext(PreIncAR)" is congruent with
	// "sext/zext(PostIncAR)"
	SCEV GetPreStartForExtend(SCEVAddRecExpr ar, IRType ty, int depth, bool signed)
	{
		let wrapType = signed ? SCEVFlags.NSW : SCEVFlags.NUW;
		let l = ar.mLoop;
		let start = ar.mOperands[0];
		let step = ar.GetStepRecurrence(this);

		// Check for a simple looking step prior to loop entry.
		let sum = start as SCEVAddExpr;
		if (sum == null)
			return null;

		// Create an AddExpr for "PreStart" after subtracting Step. Full SCEV subtraction is expensive. For this purpose, perform a
		// quick and dirty difference, by checking for Step in the operand list. Note, that the sum might have repeated ops, like
		// %a + %a + ..., so only remove one.
		let diffOps = scope List<SCEV>()..AddRange(sum.mOperands);
		if (!diffOps.Remove(step))
			return null;

		// Try to prove `WrapType` (NSW or NUW) on `PreStart` + `Step`:

		// 1. NSW/NUW flags on the step increment.
		let preStartFlags = sum.GetFlags(.NUW);
		let preStart = GetAddExpr(diffOps, preStartFlags);
		let preAR = GetAddRecExpr(preStart, step, l, .AnyWrap) as SCEVAddRecExpr;

		// "{S,+,X} is <nsw>/<nuw>" and "the backedge is taken at least once" implies "S+X does not sign/unsign-overflow".
		let beCount = GetBackedgeTakenCount(l);
		if (preAR != null && preAR.HasFlag(wrapType) && !(beCount is SCEVCouldNotCompute) && IsKnownPositive(beCount))
			return preStart;

		// 2. Direct overflow check on the step operation's expression.
		int bitWidth = (int)GetTypeSizeInBits(ar.mType);
		let wideTy = Context.GetInt(bitWidth * 2);
		let operandExtendedStart = GetAddExpr(GetExtendExpr(signed, preStart, wideTy, depth), GetExtendExpr(signed, step, wideTy, depth));
		if (GetExtendExpr(signed, start, wideTy, depth) == operandExtendedStart)
		{
			// If we know `AR` == {`PreStart`+`Step`,+,`Step`} is `WrapType` and that `PreStart` + `Step` is `WrapType` too, then
			// `PreAR` == {`PreStart`,+,`Step`} is also `WrapType`. Cache this fact.
			if (preAR != null && ar.HasFlag(wrapType))
				SetNoWrapFlags(preAR, wrapType);
			return preStart;
		}

		// 3. Loop precondition.
		CmpPredicate pred = .FFalse;
		let overflowLimit = GetOverflowLimitForStep(signed, step, ref pred, this);
		if (overflowLimit != null && IsLoopEntryGuardedByCond(l, pred, preStart, overflowLimit))
			return preStart;
		return null;
	}

	// Get the normalized zero or sign extended expression for this AddRec's Start.
	SCEV GetExtendAddRecStart(SCEVAddRecExpr ar, IRType ty, int depth, bool signed)
	{
		let preStart = GetPreStartForExtend(ar, ty, depth, signed);
		if (preStart == null)
			return GetExtendExpr(signed, ar.mOperands[0], ty, depth);
		return GetAddExpr(GetExtendExpr(signed, ar.GetStepRecurrence(this), ty, depth), GetExtendExpr(signed, preStart, ty, depth));
	}

	// Try to prove away overflow by looking at "nearby" add recurrences.  A
	// motivating example for this rule: if we know `{0,+,4}` is `ult` `-1` and it
	// does not itself wrap then we can conclude that `{1,+,4}` is `nuw`.
	//
	// Formally:
	//
	//     {S,+,X} == {S-T,+,X} + T
	//  => Ext({S,+,X}) == Ext({S-T,+,X} + T)
	//
	// If ({S-T,+,X} + T) does not overflow  ... (1)
	//
	//  RHS == Ext({S-T,+,X} + T) == Ext({S-T,+,X}) + Ext(T)
	//
	// If {S-T,+,X} does not overflow  ... (2)
	//
	//  RHS == Ext({S-T,+,X}) + Ext(T) == {Ext(S-T),+,Ext(X)} + Ext(T)
	//      == {Ext(S-T)+Ext(T),+,Ext(X)}
	//
	// If (S-T)+T does not overflow  ... (3)
	//
	//  RHS == {Ext(S-T)+Ext(T),+,Ext(X)} == {Ext(S-T+T),+,Ext(X)}
	//      == {Ext(S),+,Ext(X)} == LHS
	//
	// Thus, if (1), (2) and (3) are true for some T, then
	//   Ext({S,+,X}) == {Ext(S),+,Ext(X)}
	//
	// (3) is implied by (1) -- "(S-T)+T does not overflow" is simply "({S-T,+,X}+T)
	// does not overflow" restricted to the 0th iteration.  Therefore we only need
	// to check for (1) and (2).
	//
	// In the current context, S is `Start`, X is `Step`, Ext is `ExtendOpTy` and T
	// is `Delta` (defined below).
	bool ProveNoWrapByVaryingStart(SCEV start, SCEV step, Loop l, bool signed)
	{
		let wrapType = signed ? SCEVFlags.NSW : SCEVFlags.NUW;

		// We restrict `Start` to a constant to prevent SCEV from spending too much time here. It is correct (but more expensive) to
		// continue with a non-constant `Start` and do a general SCEV subtraction to compute `PreStart` below.
		let startC = start as SCEVConstant;
		if (startC == null)
			return false;
		let startAI = startC.mValue.mValue;

		for (let delta in int32[?](-2, -1, 1, 2))
		{
			// The delta is an unsigned 32-bit number, as upstream subtracts it.
			let preStart = GetConstant(startAI - APInt(startAI.Width, (uint64)(uint32)delta));

			// Give up if we don't already have the add recurrence we need because actually constructing an add recurrence is
			// relatively expensive.
			let preAR = FindSCEV(.(.AddRec, scope SCEV[](preStart, step), l)) as SCEVAddRecExpr;
			if (preAR != null && preAR.HasFlag(wrapType)) // proves (2)
			{
				let deltaS = GetConstant(startC.mType, (uint64)(uint32)delta);
				CmpPredicate pred = .FFalse;
				let limit = GetOverflowLimitForStep(signed, deltaS, ref pred, this);
				if (limit != null && IsKnownPredicate(pred, preAR, limit)) // proves (1)
					return true;
			}
		}
		return false;
	}

	// Finds an integer D for an expression (C + x + y + ...) such that the top
	// level addition in (D + (C - D + x + y + ...)) would not wrap (signed or
	// unsigned) and the number of trailing zeros of (C - D + x + y + ...) is
	// maximized, where C is the ConstantTerm, x, y, ... are arbitrary SCEVs, and
	// the (C + x + y + ...) expression is WholeAddExpr.
	static APInt ExtractConstantWithoutWrapping(ScalarEvolution se, SCEVConstant constantTerm, SCEVAddExpr wholeAddExpr)
	{
		let c = constantTerm.mValue.mValue;
		int bitWidth = c.Width;
		// Find number of trailing zeros of (x + y + ...) w/o the C first:
		int tz = bitWidth;
		for (int i = 1, int end = wholeAddExpr.mOperands.Length; i < end && tz != 0; i++)
			tz = Math.Min(tz, se.GetMinTrailingZeros(wholeAddExpr.mOperands[i]));
		if (tz != 0)
		{
			// Set D to be as many least significant bits of C as possible while still
			// guaranteeing that adding D to (C - D + x + y + ...) won't cause a wrap:
			return (tz < bitWidth) ? c.Trunc(tz).ZExt(bitWidth) : c;
		}
		return APInt(bitWidth, 0);
	}

	// Finds an integer D for an affine AddRec expression {C,+,x} such that the top
	// level addition in (D + {C-D,+,x}) would not wrap (signed or unsigned) and the
	// number of trailing zeros of (C - D + x * n) is maximized, where C is the 
	// ConstantStart, x is an arbitrary Step, and n is the loop trip count.
	static APInt ExtractConstantWithoutWrapping(ScalarEvolution se, APInt constantStart, SCEV step)
	{
		int bitWidth = constantStart.Width;
		int tz = se.GetMinTrailingZeros(step);
		if (tz != 0)
			return (tz < bitWidth) ? constantStart.Trunc(tz).ZExt(bitWidth) : constantStart;
		return APInt(bitWidth, 0);
	}

	void InsertFoldCacheEntry(FoldID id, SCEV s)
	{
		if (mFoldCache.TryAdd(id, let keyPtr, let valuePtr))
			*valuePtr = s;
		else
		{
			// Remove FoldCacheUser entry for ID when replacing an existing FoldCache entry.
			if (mFoldCacheUser.TryGetValue(*valuePtr, let ids))
				ids.Remove(id);
			*valuePtr = s;
		}
		GetList(mFoldCacheUser, s).Add(id);
	}

	/// Process the given Ops list, which is a list of operands to be added under
	/// the given scale, update the given map. This is a helper function for
	/// getAddRecExpr. As an example of what it does, given a sequence of operands
	/// that would form an add expression like this:
	///
	///    m + n + 13 + (A * (o + p + (B * (q + m + 29)))) + r + (-1 * r)
	///
	/// where A and B are constants, update the map with these values:
	///
	///    (m, 1+A*B), (n, 1), (o, A), (p, A), (q, A*B), (r, 0)
	///
	/// and add 13 + A*B*29 to AccumulatedConstant.
	/// This will allow getAddRecExpr to produce this:
	///
	///    13+A*B*29 + n + (m * (1+A*B)) + ((o + p) * A) + (q * A*B)
	///
	/// This form often exposes folding opportunities that are hidden in
	/// the original operand list.
	///
	/// Return true iff it appears that any interesting folding opportunities
	/// may be exposed. This helps getAddRecExpr short-circuit extra work in
	/// the common case where no interesting opportunities are present, and
	/// is also used as a check to avoid infinite recursion.
	static bool CollectAddOperandsWithScales(Dictionary<SCEV, APInt> m, List<SCEV> newOps, ref APInt accumulatedConstant, Span<SCEV> ops,
		APInt scale, ScalarEvolution se)
	{
		bool interesting = false;

		// Iterate over the add operands. They are sorted, with constants first.
		int i = 0;
		while (true)
		{
			let c = ops[i] as SCEVConstant;
			if (c == null)
				break;
			++i;
			// Pull a buried constant out to the outside.
			if (!scale.IsValue(1) || !accumulatedConstant.IsValue(0) || c.mValue.mValue.IsZero)
				interesting = true;
			accumulatedConstant += scale * c.mValue.mValue;
		}

		// Next comes everything else. We're especially interested in multiplies
		// here, but they're in the middle, so just visit the rest with one loop.
		for (; i != ops.Length; i++)
		{
			let mul = ops[i] as SCEVMulExpr;
			if (mul != null && (mul.mOperands[0] is SCEVConstant))
			{
				var newScale = scale * ((SCEVConstant)mul.mOperands[0]).mValue.mValue;
				if (mul.mOperands.Length == 2 && (mul.mOperands[1] is SCEVAddExpr))
				{
					// A multiplication of a constant with another add; recurse.
					let add = (SCEVAddExpr)mul.mOperands[1];
					interesting |= CollectAddOperandsWithScales(m, newOps, ref accumulatedConstant, add.mOperands, newScale, se);
				}
				else
				{
					// A multiplication of a constant with some other value. Update
					// the map.
					let mulOps = scope List<SCEV>()..AddRange(mul.mOperands.Slice(1));
					var key = se.GetMulExpr(mulOps);
					if (m.TryAdd(key, ?, let entry))
					{
						*entry = newScale;
						newOps.Add(key);
					}
					else
					{
						*entry += newScale;
						// The map already had an entry for this value, which may indicate
						// a folding opportunity.
						interesting = true;
					}
				}
			}
			else
			{
				// An ordinary operand. Update the map.
				if (m.TryAdd(ops[i], ?, let entry))
				{
					*entry = scale;
					newOps.Add(ops[i]);
				}
				else
				{
					*entry += scale;
					// The map already had an entry for this value, which may indicate
					// a folding opportunity.
					interesting = true;
				}
			}
		}

		return interesting;
	}

	// We're trying to construct a SCEV of type `Type' with `Ops' as operands and
	// `OldFlags' as can't-wrap behavior.  Infer a more aggressive set of
	// can't-overflow flags for the operation if possible.
	static SCEVFlags StrengthenNoWrapFlags(ScalarEvolution se, SCEVKind type, Span<SCEV> ops, SCEVFlags flags)
	{
		var ops;
		var flags;

		bool canAnalyze = type == .Add || type == .AddRec || type == .Mul;

		const SCEVFlags signOrUnsignMask = .NUW | .NSW;
		SCEVFlags signOrUnsignWrap = ScalarEvolution.MaskFlags(flags, signOrUnsignMask);

		// If FlagNSW is true and all the operands are non-negative, infer FlagNUW.
		if (signOrUnsignWrap == .NSW && AllOf(ops, scope (op) => se.IsKnownNonNegative(op)))
			flags = ScalarEvolution.SetFlags(flags, (SCEVFlags)signOrUnsignMask);

		signOrUnsignWrap = ScalarEvolution.MaskFlags(flags, signOrUnsignMask);

		if (signOrUnsignWrap != signOrUnsignMask && (type == .Add || type == .Mul) && ops.Length == 2 && (ops[0] is SCEVConstant))
		{
			let opcode = (type == .Add) ? Opcode.Add : Opcode.Mul;

			let c = ((SCEVConstant)ops[0]).mValue.mValue;

			// (A <opcode> C) --> (A <opcode> C)<nsw> if the op doesn't sign overflow.
			if ((signOrUnsignWrap & SCEVFlags.NSW) == 0)
			{
				let nswRegion = ConstantRange.MakeGuaranteedNoWrapRegion(opcode, ConstantRange(c), InstFlags.NSW);
				if (nswRegion.Contains(se.GetSignedRange(ops[1])))
					flags = ScalarEvolution.SetFlags(flags, .NSW);
			}

			// (A <opcode> C) --> (A <opcode> C)<nuw> if the op doesn't unsign overflow.
			if ((signOrUnsignWrap & SCEVFlags.NUW) == 0)
			{
				let nuwRegion = ConstantRange.MakeGuaranteedNoWrapRegion(opcode, ConstantRange(c), InstFlags.NUW);
				if (nuwRegion.Contains(se.GetUnsignedRange(ops[1])))
					flags = ScalarEvolution.SetFlags(flags, .NUW);
			}
		}

		// <0,+,nonnegative><nw> is also nuw
		// TODO: Add corresponding nsw case
		if (type == .AddRec && ScalarEvolution.HasFlags(flags, .NW) && !ScalarEvolution.HasFlags(flags, .NUW) && ops.Length == 2 &&
			ops[0].IsZero && se.IsKnownNonNegative(ops[1]))
			flags = ScalarEvolution.SetFlags(flags, .NUW);

		// both (udiv X, Y) * Y and Y * (udiv X, Y) are always NUW
		if (type == .Mul && !ScalarEvolution.HasFlags(flags, .NUW) && ops.Length == 2)
		{
			if (let uDiv = ops[0] as SCEVUDivExpr)
			{
				if (uDiv.mOperands[1] == ops[1])
					flags = ScalarEvolution.SetFlags(flags, .NUW);
			}
			if (let uDiv = ops[1] as SCEVUDivExpr)
			{
				if (uDiv.mOperands[1] == ops[0])
					flags = ScalarEvolution.SetFlags(flags, .NUW);
			}
		}

		return flags;
	}

	static uint64 UmulOv(uint64 i, uint64 j, ref bool overflow)
	{
		uint64 k = i * j;
		if (j > 1 && ((k / j) != i))
			overflow = true;
		return k;
	}

	/// Compute the result of "n choose k", the binomial coefficient.  If an
	/// intermediate computation overflows, Overflow will be set and the return will
	/// be garbage. Overflow is not cleared on absence of overflow.
	public static uint64 Choose(uint64 n, uint64 k, ref bool overflow)
	{
		var k;

		// We use the multiplicative formula:
		//     n(n-1)(n-2)...(n-(k-1)) / k(k-1)(k-2)...1 .
		// At each iteration, we take the n-th term of the numeral and divide by the
		// (k-n)th term of the denominator.  This division will always produce an
		// integral result, and helps reduce the chance of overflow in the
		// intermediate computations. However, we can still overflow even when the
		// final result would fit.
		if (n == 0 || n == k)
			return 1;
		if (k > n)
			return 0;

		if (k > (n / 2))
			k = n - k;

		uint64 r = 1;
		for (uint64 i = 1; i <= k; i++)
		{
			r = UmulOv(r, n - (i - 1), ref overflow);
			r /= i;
		}
		return r;
	}

	/// Determine if any of the operands in this SCEV are a constant or if
	/// any of the add or multiply expressions in this SCEV contain a constant.
	static bool ContainsConstantInAddMulChain(SCEV startExpr)
	{
		bool found = false;
		SCEVTraversal.VisitAll(startExpr, scope [&] (s) =>
			{
				found |= s is SCEVConstant;
				return s is SCEVAddExpr || s is SCEVMulExpr;
			}, scope [&] () => found);
		return found;
	}

	public static APInt Gcd(SCEVConstant c1, SCEVConstant c2)
	{
		var a = c1.mValue.mValue.Abs();
		var b = c2.mValue.mValue.Abs();
		int abw = a.Width;
		int bbw = b.Width;

		if (abw > bbw)
			b = b.ZExt(abw);
		else if (abw < bbw)
			a = a.ZExt(bbw);

		return a.GreatestCommonDivisor(b);
	}

	class SCEVSequentialMinMaxDeduplicatingVisitor
	{
		ScalarEvolution mSE;
		/// Must be a sequential min/max expression.
		SCEVKind mRootKind;
		SCEVKind mNonSequentialRootKind;
		HashSet<SCEV> mSeenOps = new .() ~ delete _;

		public this(ScalarEvolution se, SCEVKind rootKind)
		{
			mSE = se;
			mRootKind = rootKind;
			mNonSequentialRootKind = SCEVSequentialMinMaxExpr.GetEquivalentNonSequentialSCEVType(rootKind);
		}

		/// Null if the expression occurred before.
		SCEV Visit(SCEV s)
		{
			if (!mSeenOps.Add(s))
				return null;
			// We can only recurse into the SCEV expression of the same effective type as the type of our root SCEV expression.
			let kind = s.mKind;
			if (kind != mRootKind && kind != mNonSequentialRootKind)
				return s;
			let newOps = scope List<SCEV>();
			if (!Visit(s.mOperands, newOps))
				return s;
			if (newOps.IsEmpty)
				return null;
			return (s is SCEVSequentialMinMaxExpr) ? mSE.GetSequentialMinMaxExpr(kind, newOps) : mSE.GetMinMaxExpr(kind, newOps);
		}

		/// Whether something was removed. The rest is added to newOps.
		public bool Visit(Span<SCEV> origOps, List<SCEV> newOps)
		{
			bool changed = false;
			for (let op in origOps)
			{
				let newOp = Visit(op);
				changed |= newOp != op;
				if (newOp != null)
					newOps.Add(newOp);
			}
			return changed;
		}
	}

	static bool ScevUnconditionallyPropagatesPoisonFromOperands(SCEVKind kind)
	{
		switch (kind)
		{
		case .Constant, .VScale, .Truncate, .ZeroExtend, .SignExtend, .PtrToInt, .Add, .Mul, .UDiv, .AddRec, .UMax, .SMax, .UMin, .SMin, .Unknown:
			// If any operand is poison, the whole expression is poison.
			return true;
		case .SequentialUMin:
			// FIXME: if the *first* operand is poison, the whole expression is poison.
			return false;
		// Pessimistically, say that it does not propagate poison.
		case .CouldNotCompute:
			Runtime.FatalError("Attempt to use a SCEVCouldNotCompute object!");
		default:
		}
		Runtime.FatalError("Unknown SCEV kind!");
	}

	/// Collects the unknowns that make s poison when they are, or that may do so when looking through operands that can block poison.
	static void CollectMaybePoison(SCEV root, bool lookThroughMaybePoisonBlocking, HashSet<SCEVUnknown> maybePoison)
	{
		SCEVTraversal.VisitAll(root, scope (s) =>
			{
				if (!lookThroughMaybePoisonBlocking && !ScevUnconditionallyPropagatesPoisonFromOperands(s.mKind))
					return false;
				if (let unknown = s as SCEVUnknown)
				{
					if (!ValueTracking.IsGuaranteedNotToBePoison(unknown.mValue))
						maybePoison.Add(unknown);
				}
				return true;
			}, scope () => false);
	}

	/// Return true if V is poison given that AssumedPoison is already poison.
	static bool ImpliesPoison(SCEV assumedPoison, SCEV s)
	{
		// First collect all SCEVs that might result in AssumedPoison to be poison. We need to look through potentially
		// poison-blocking operations here, because we want to find all SCEVs that *might* result in poison, not only those that
		// are *required* to.
		let first = scope HashSet<SCEVUnknown>();
		CollectMaybePoison(assumedPoison, true, first);
		// AssumedPoison is never poison. As the assumption is false, the implication is true.
		if (first.IsEmpty)
			return true;

		// Collect all SCEVs in S that, if poison, *will* result in S being poison as well. We cannot look through potentially
		// poison-blocking operations here, as their arguments only *may* make the result poison.
		let second = scope HashSet<SCEVUnknown>();
		CollectMaybePoison(s, false, second);
		// Make sure that no matter which SCEV in the first set is actually poison, it will also make S poison.
		for (let unknown in first)
		{
			if (!second.Contains(unknown))
				return false;
		}
		return true;
	}

	/// If Expr computes ~A, return A else return nullptr
	static SCEV MatchNotExpr(SCEV expr)
	{
		SCEV mulOp = null;
		if (Match(expr, m_scev_Add(m_scev_AllOnes(), m_scev_Mul(m_scev_AllOnes(), m_SCEV(ref mulOp)))))
			return mulOp;
		return null;
	}
	public SCEV GetConstant(ConstantInt v)
	{
		let id = SCEVKey(.Constant, default, v);
		if (let s = FindSCEV(id))
			return s;
		let s = Intern(new:mAlloc SCEVConstant(v));
		return s;
	}

	public SCEV GetConstant(APInt val)
	{
		return GetConstant(ConstantInt.Get(this.Context, val));
	}

	public SCEV GetConstant(IRType ty, uint64 v, bool isSigned = false)
	{
		let iTy = GetEffectiveSCEVType(ty);
		// TODO: Avoid implicit trunc?
		// See https://github.com/llvm/llvm-project/issues/112510.
		return GetConstant(APInt(iTy.BitWidth, v, isSigned));
	}

	public SCEV GetVScale(IRType ty)
	{
		let id = SCEVKey(.VScale, default, ty);
		if (let s = FindSCEV(id))
			return s;
		let s = Intern(new:mAlloc SCEVVScale(ty));
		return s;
	}

	public SCEV GetElementCount(IRType ty, ElementCount ec, SCEVFlags flags = .AnyWrap)
	{
		var res = GetConstant(ty, (uint64)ec);
		if (ec.IsScalable)
			res = GetMulExpr(res, GetVScale(ty), flags);
		return res;
	}

	public SCEV GetLosslessPtrToIntExpr(SCEV op)
	{
		// It isn't legal for optimizations to construct new ptrtoint expressions
		// for non-integral pointers.
		if (this.DataLayout.IsNonIntegralPointerType(op.mType))
			return CouldNotCompute;

		let intPtrTy = this.DataLayout.GetIntPtrType(op.mType);

		// We can only trivially model ptrtoint if SCEV's effective (integer) type
		// is sufficiently wide to represent all possible pointer values.
		// We could theoretically teach SCEV to truncate wider pointers, but
		// that isn't implemented for now.
		if (this.DataLayout.TypeSizeInBits(GetEffectiveSCEVType(op.mType)) != this.DataLayout.TypeSizeInBits(intPtrTy))
			return CouldNotCompute;

		// Use the rewriter to sink the cast down to SCEVUnknown leaves.
		return scope SCEVCastSinkingRewriter(this, intPtrTy, scope (u) =>
			{
				SCEV[1] operand = .(u);
				if (let s = FindSCEV(.(.PtrToInt, operand, intPtrTy)))
					return s;
				return Intern(new:mAlloc SCEVPtrToIntExpr(CopyOperands(operand), intPtrTy));
			}).Visit(op);
	}

	public SCEV GetPtrToIntExpr(SCEV op, IRType ty)
	{
		let intOp = GetLosslessPtrToIntExpr(op);
		if (intOp is SCEVCouldNotCompute)
			return intOp;

		return GetTruncateOrZeroExtend(intOp, ty);
	}

	public SCEV GetTruncateExpr(SCEV op, IRType ty, int depth = 0)
	{
		var ty;
		ty = GetEffectiveSCEVType(ty);

		let id = SCEVKey(.Truncate, scope SCEV[](op), ty);
		if (let s = FindSCEV(id))
			return s;

		// Fold if the operand is constant.
		if (let sc = op as SCEVConstant)
			return GetConstant((ConstantInt)ConstantExpr.Trunc(sc.mValue, ty));

		// trunc(trunc(x)) --> trunc(x)
		if (let st = op as SCEVTruncateExpr)
			return GetTruncateExpr(st.mOperands[0], ty, depth + 1);

		// trunc(sext(x)) --> sext(x) if widening or trunc(x) if narrowing
		if (let ss = op as SCEVSignExtendExpr)
			return GetTruncateOrSignExtend(ss.mOperands[0], ty, depth + 1);

		// trunc(zext(x)) --> zext(x) if widening or trunc(x) if narrowing
		if (let sz = op as SCEVZeroExtendExpr)
			return GetTruncateOrZeroExtend(sz.mOperands[0], ty, depth + 1);

		if (depth > mMaxCastDepth)
		{
			let s = Intern(new:mAlloc SCEVTruncateExpr(CopyOperands(scope SCEV[](op)), ty));
			return s;
		}

		// trunc(x1 + ... + xN) --> trunc(x1) + ... + trunc(xN) and
		// trunc(x1 * ... * xN) --> trunc(x1) * ... * trunc(xN),
		// if after transforming we have at most one truncate, not counting truncates
		// that replace other casts.
		if ((op is SCEVAddExpr) || (op is SCEVMulExpr))
		{
			let commOp = (SCEVCommutativeExpr)op;
			let operands = scope List<SCEV>();
			int numTruncs = 0;
			for (int i = 0, int e = commOp.mOperands.Length; i != e && numTruncs < 2; i++)
			{
				let s = GetTruncateExpr(commOp.mOperands[i], ty, depth + 1);
				if (!(commOp.mOperands[i] is SCEVIntegralCastExpr) && (s is SCEVTruncateExpr))
					numTruncs++;
				operands.Add(s);
			}
			if (numTruncs < 2)
			{
				if (op is SCEVAddExpr)
					return GetAddExpr(operands);
				if (op is SCEVMulExpr)
					return GetMulExpr(operands);
				Runtime.FatalError("Unexpected SCEV type for Op.");
			}
			// Although we checked in the beginning that ID is not in the cache, it is
			// possible that during recursion and different modification ID was inserted
			// into the cache. So if we find it, just return it.
			if (let s = FindSCEV(id))
				return s;
		}

		// If the input value is a chrec scev, truncate the chrec's operands.
		if (let addRec = op as SCEVAddRecExpr)
		{
			let operands = scope List<SCEV>();
			for (let op in addRec.mOperands)
				operands.Add(GetTruncateExpr(op, ty, depth + 1));
			return GetAddRecExpr(operands, addRec.mLoop, .AnyWrap);
		}

		// Return zero if truncating to known zeros.
		int minTrailingZeros = GetMinTrailingZeros(op);
		if (((uint64)minTrailingZeros) >= GetTypeSizeInBits(ty))
			return GetZero(ty);

		// The cast wasn't folded; create an explicit cast node. We can reuse
		// the existing insert position since if we get here, we won't have
		// made any changes which would invalidate it.
		let s = Intern(new:mAlloc SCEVTruncateExpr(CopyOperands(scope SCEV[](op)), ty));
		return s;
	}

	public SCEV GetZeroExtendExpr(SCEV op, IRType ty, int depth = 0)
	{
		var ty;
		ty = GetEffectiveSCEVType(ty);

		let id = FoldID(.ZeroExtend, op, ty);
		if (let s = mFoldCache.GetValueOrDefault(id))
			return s;

		let s = GetZeroExtendExprImpl(op, ty, depth);
		if (!(s is SCEVZeroExtendExpr))
			InsertFoldCacheEntry(id, s);
		return s;
	}

	public SCEV GetZeroExtendExprImpl(SCEV op, IRType ty, int depth = 0)
	{
		// Fold if the operand is constant.
		if (let sc = op as SCEVConstant)
			return GetConstant(sc.mValue.mValue.ZExt((int)GetTypeSizeInBits(ty)));

		// zext(zext(x)) --> zext(x)
		if (let sz = op as SCEVZeroExtendExpr)
			return GetZeroExtendExpr(sz.mOperands[0], ty, depth + 1);

		// Before doing any expensive analysis, check to see if we've already
		// computed a SCEV for this Op and Ty.
		let id = SCEVKey(.ZeroExtend, scope SCEV[](op), ty);
		if (let s = FindSCEV(id))
			return s;
		if (depth > mMaxCastDepth)
		{
			let s = Intern(new:mAlloc SCEVZeroExtendExpr(CopyOperands(scope SCEV[](op)), ty));
			return s;
		}

		// zext(trunc(x)) --> zext(x) or x or trunc(x)
		if (let st = op as SCEVTruncateExpr)
		{
			// It's possible the bits taken off by the truncate were all zero bits. If
			// so, we should be able to simplify this further.
			let x = st.mOperands[0];
			let cr = GetUnsignedRange(x);
			int truncBits = (int)GetTypeSizeInBits(st.mType);
			int newBits = (int)GetTypeSizeInBits(ty);
			if (cr.Truncate(truncBits).ZeroExtend(newBits).Contains(cr.ZExtOrTrunc(newBits)))
				return GetTruncateOrZeroExtend(x, ty, depth);
		}

		// If the input value is a chrec scev, and we can prove that the value
		// did not overflow the old, smaller, value, we can zero extend all of the
		// operands (often constants).  This allows analysis of something like
		// this:  for (unsigned char X = 0; X < 100; ++X) { int Y = X; }
		if (let ar = op as SCEVAddRecExpr)
		{
			if (ar.IsAffine)
			{
				var start = ar.mOperands[0];
				var step = ar.GetStepRecurrence(this);
				int bitWidth = (int)GetTypeSizeInBits(ar.mType);
				let l = ar.mLoop;

				// If we have special knowledge that this addrec won't overflow,
				// we don't need to do any further analysis.
				if (ar.HasFlag(.NUW))
				{
					start = GetExtendAddRecStart(ar, ty, depth + 1, false);
					step = GetZeroExtendExpr(step, ty, depth + 1);
					return GetAddRecExpr(start, step, l, ar.mFlags);
				}

				// Check whether the backedge-taken count is SCEVCouldNotCompute.
				// Note that this serves two purposes: It filters out loops that are
				// simply not analyzable, and it covers the case where this code is
				// being called from within backedge-taken count analysis, such that
				// attempting to ask for the backedge-taken count would likely result
				// in infinite recursion. In the later case, the analysis code will
				// cope with a conservative value, and it will take care to purge
				// that value once it has finished.
				let maxBECount = GetConstantMaxBackedgeTakenCount(l);
				if (!(maxBECount is SCEVCouldNotCompute))
				{
					// Manually compute the final value for AR, checking for overflow.
					// Check whether the backedge-taken count can be losslessly casted to
					// the addrec's type. The count is always unsigned.
					let castedMaxBECount = GetTruncateOrZeroExtend(maxBECount, start.mType, depth);
					let recastedMaxBECount = GetTruncateOrZeroExtend(castedMaxBECount, maxBECount.mType, depth);
					if (maxBECount == recastedMaxBECount)
					{
						let wideTy = this.Context.GetInt(bitWidth * 2);
						// Check whether Start+Step*MaxBECount has no unsigned overflow.
						let zMul = GetMulExpr(castedMaxBECount, step, .AnyWrap, depth + 1);
						let zAdd = GetZeroExtendExpr(GetAddExpr(start, zMul, .AnyWrap, depth + 1), wideTy, depth + 1);
						let wideStart = GetZeroExtendExpr(start, wideTy, depth + 1);
						let wideMaxBECount = GetZeroExtendExpr(castedMaxBECount, wideTy, depth + 1);
						var operandExtendedAdd =
							GetAddExpr(wideStart, GetMulExpr(wideMaxBECount, GetZeroExtendExpr(step, wideTy, depth + 1), .AnyWrap, depth + 1),
							.AnyWrap, depth + 1);
						if (zAdd == operandExtendedAdd)
						{
							// Cache knowledge of AR NUW, which is propagated to this AddRec.
							SetNoWrapFlags((SCEVAddRecExpr)ar, .NUW);
							// Return the expression with the addrec on the outside.
							start = GetExtendAddRecStart(ar, ty, depth + 1, false);
							step = GetZeroExtendExpr(step, ty, depth + 1);
							return GetAddRecExpr(start, step, l, ar.mFlags);
						}
						// Similar to above, only this time treat the step value as signed.
						// This covers loops that count down.
						operandExtendedAdd = GetAddExpr(wideStart,
							GetMulExpr(wideMaxBECount, GetSignExtendExpr(step, wideTy, depth + 1), .AnyWrap, depth + 1), .AnyWrap, depth + 1);
						if (zAdd == operandExtendedAdd)
						{
							// Cache knowledge of AR NW, which is propagated to this AddRec.
							// Negative step causes unsigned wrap, but it still can't self-wrap.
							SetNoWrapFlags((SCEVAddRecExpr)ar, .NW);
							// Return the expression with the addrec on the outside.
							start = GetExtendAddRecStart(ar, ty, depth + 1, false);
							step = GetSignExtendExpr(step, ty, depth + 1);
							return GetAddRecExpr(start, step, l, ar.mFlags);
						}
					}
				}

				// Normally, in the cases we can prove no-overflow via a
				// backedge guarding condition, we can also compute a backedge
				// taken count for the loop.  The exceptions are assumptions and
				// guards present in the loop -- SCEV is not great at exploiting
				// these to compute max backedge taken counts, but can still use
				// these to prove lack of overflow.  Use this fact to avoid
				// doing extra work that may not pay off.
				if (!(maxBECount is SCEVCouldNotCompute) || mHasGuards || (mAssumptions.HasAssumptions))
				{
					SCEVFlags newFlags = ProveNoUnsignedWrapViaInduction(ar);
					SetNoWrapFlags((SCEVAddRecExpr)ar, newFlags);
					if (ar.HasFlag(.NUW))
					{
						// Same as nuw case above - duplicated here to avoid a compile time
						// issue.  It's not clear that the order of checks does matter, but
						// it's one of two issue possible causes for a change which was
						// reverted.  Be conservative for the moment.
						start = GetExtendAddRecStart(ar, ty, depth + 1, false);
						step = GetZeroExtendExpr(step, ty, depth + 1);
						return GetAddRecExpr(start, step, l, ar.mFlags);
					}

					// For a negative step, we can extend the operands iff doing so only
					// traverses values in the range zext([0,UINT_MAX]).
					if (IsKnownNegative(step))
					{
						let n = GetConstant(APInt.AllOnes(bitWidth) - GetSignedRangeMin(step));
						if (IsLoopBackedgeGuardedByCond(l, .IUGT, ar, n) ||
							IsKnownOnEveryIteration(.IUGT, ar, n))
						{
							// Cache knowledge of AR NW, which is propagated to this
							// AddRec.  Negative step causes unsigned wrap, but it
							// still can't self-wrap.
							SetNoWrapFlags((SCEVAddRecExpr)ar, .NW);
							// Return the expression with the addrec on the outside.
							start = GetExtendAddRecStart(ar, ty, depth + 1, false);
							step = GetSignExtendExpr(step, ty, depth + 1);
							return GetAddRecExpr(start, step, l, ar.mFlags);
						}
					}
				}

				// zext({C,+,Step}) --> (zext(D) + zext({C-D,+,Step}))<nuw><nsw>
				// if D + (C - D + Step * n) could be proven to not unsigned wrap
				// where D maximizes the number of trailing zeros of (C - D + Step * n)
				if (let sc = start as SCEVConstant)
				{
					let c = sc.mValue.mValue;
					let d = ExtractConstantWithoutWrapping(this, c, step);
					if (!d.IsValue(0))
					{
						let szExtD = GetZeroExtendExpr(GetConstant(d), ty, depth);
						let sResidual = GetAddRecExpr(GetConstant(c - d), step, l, ar.mFlags);
						let szExtR = GetZeroExtendExpr(sResidual, ty, depth + 1);
						return GetAddExpr(szExtD, szExtR, SCEVFlags.NSW | SCEVFlags.NUW, depth + 1);
					}
				}

				if (ProveNoWrapByVaryingStart(start, step, l, false))
				{
					SetNoWrapFlags((SCEVAddRecExpr)ar, .NUW);
					start = GetExtendAddRecStart(ar, ty, depth + 1, false);
					step = GetZeroExtendExpr(step, ty, depth + 1);
					return GetAddRecExpr(start, step, l, ar.mFlags);
				}
			}
		}

		{
			// zext(A % B) --> zext(A) % zext(B)
			SCEV lhs = null;
			SCEV rhs = null;
			if (Match(op, m_scev_URem(m_SCEV(ref lhs), m_SCEV(ref rhs), this)))
				return GetURemExpr(GetZeroExtendExpr(lhs, ty, depth + 1), GetZeroExtendExpr(rhs, ty, depth + 1));
		}

		// zext(A / B) --> zext(A) / zext(B).
		if (let div = op as SCEVUDivExpr)
			return GetUDivExpr(GetZeroExtendExpr(div.mOperands[0], ty, depth + 1), GetZeroExtendExpr(div.mOperands[1], ty, depth + 1));

		if (let sa = op as SCEVAddExpr)
		{
			// zext((A + B + ...)<nuw>) --> (zext(A) + zext(B) + ...)<nuw>
			if (sa.HasFlag(.NUW))
			{
				// If the addition does not unsign overflow then we can, by definition,
				// commute the zero extension with the addition operation.
				let ops = scope List<SCEV>();
				for (let op in sa.mOperands)
					ops.Add(GetZeroExtendExpr(op, ty, depth + 1));
				return GetAddExpr(ops, .NUW, depth + 1);
			}

			// zext(C + x + y + ...) --> (zext(D) + zext((C - D) + x + y + ...))
			// if D + (C - D + x + y + ...) could be proven to not unsigned wrap
			// where D maximizes the number of trailing zeros of (C - D + x + y + ...)
			//
			// Often address arithmetics contain expressions like
			// (zext (add (shl X, C1), C2)), for instance, (zext (5 + (4 * X))).
			// This transformation is useful while proving that such expressions are
			// equal or differ by a small constant amount, see LoadStoreVectorizer pass.
			if (let sc = sa.mOperands[0] as SCEVConstant)
			{
				let d = ExtractConstantWithoutWrapping(this, sc, sa);
				if (!d.IsValue(0))
				{
					let szExtD = GetZeroExtendExpr(GetConstant(d), ty, depth);
					let sResidual = GetAddExpr(GetConstant(-d), sa, .AnyWrap, depth);
					let szExtR = GetZeroExtendExpr(sResidual, ty, depth + 1);
					return GetAddExpr(szExtD, szExtR, SCEVFlags.NSW | SCEVFlags.NUW, depth + 1);
				}
			}
		}

		if (let sm = op as SCEVMulExpr)
		{
			// zext((A * B * ...)<nuw>) --> (zext(A) * zext(B) * ...)<nuw>
			if (sm.HasFlag(.NUW))
			{
				// If the multiply does not unsign overflow then we can, by definition,
				// commute the zero extension with the multiply operation.
				let ops = scope List<SCEV>();
				for (let op in sm.mOperands)
					ops.Add(GetZeroExtendExpr(op, ty, depth + 1));
				return GetMulExpr(ops, .NUW, depth + 1);
			}

			// zext(2^K * (trunc X to iN)) to iM ->
			// 2^K * (zext(trunc X to i{N-K}) to iM)<nuw>
			//
			// Proof:
			//
			//     zext(2^K * (trunc X to iN)) to iM
			//   = zext((trunc X to iN) << K) to iM
			//   = zext((trunc X to i{N-K}) << K)<nuw> to iM
			//     (because shl removes the top K bits)
			//   = zext((2^K * (trunc X to i{N-K}))<nuw>) to iM
			//   = (2^K * (zext(trunc X to i{N-K}) to iM))<nuw>.
			//
			APInt c = default;
			SCEV truncRHS = null;
			if (Match(sm, m_scev_Mul(m_scev_APInt(ref c), m_scev_Trunc(m_SCEV(ref truncRHS)))) && c.IsPowerOf2)
			{
				int newTruncBits = (int)(GetTypeSizeInBits(sm.mOperands[1].mType) - ((uint64)c.LogBase2));
				let newTruncTy = this.Context.GetInt(newTruncBits);
				return GetMulExpr(GetZeroExtendExpr(sm.mOperands[0], ty), GetZeroExtendExpr(GetTruncateExpr(truncRHS, newTruncTy), ty), .NUW,
					depth + 1);
			}
		}

		// zext(umin(x, y)) -> umin(zext(x), zext(y))
		// zext(umax(x, y)) -> umax(zext(x), zext(y))
		if ((op is SCEVUMinExpr) || (op is SCEVUMaxExpr))
		{
			let minMax = (SCEVMinMaxExpr)op;
			let operands = scope List<SCEV>();
			for (let operand in minMax.mOperands)
				operands.Add(GetZeroExtendExpr(operand, ty));
			if (minMax is SCEVUMinExpr)
				return GetUMinExpr(operands);
			return GetUMaxExpr(operands);
		}

		// zext(umin_seq(x, y)) -> umin_seq(zext(x), zext(y))
		if (let minMax = op as SCEVSequentialMinMaxExpr)
		{
			let operands = scope List<SCEV>();
			for (let operand in minMax.mOperands)
				operands.Add(GetZeroExtendExpr(operand, ty));
			return GetUMinExpr(operands, true);
		}

		// The cast wasn't folded; create an explicit cast node.
		// Recompute the insert position, as it may have been invalidated.
		if (let s = FindSCEV(id))
			return s;
		let s = Intern(new:mAlloc SCEVZeroExtendExpr(CopyOperands(scope SCEV[](op)), ty));
		return s;
	}

	public SCEV GetSignExtendExpr(SCEV op, IRType ty, int depth = 0)
	{
		var ty;
		ty = GetEffectiveSCEVType(ty);

		let id = FoldID(.SignExtend, op, ty);
		if (let s = mFoldCache.GetValueOrDefault(id))
			return s;

		let s = GetSignExtendExprImpl(op, ty, depth);
		if (!(s is SCEVSignExtendExpr))
			InsertFoldCacheEntry(id, s);
		return s;
	}

	public SCEV GetSignExtendExprImpl(SCEV op, IRType ty, int depth = 0)
	{
		var ty;
		ty = GetEffectiveSCEVType(ty);

		// Fold if the operand is constant.
		if (let sc = op as SCEVConstant)
			return GetConstant(sc.mValue.mValue.SExt((int)GetTypeSizeInBits(ty)));

		// sext(sext(x)) --> sext(x)
		if (let ss = op as SCEVSignExtendExpr)
			return GetSignExtendExpr(ss.mOperands[0], ty, depth + 1);

		// sext(zext(x)) --> zext(x)
		if (let sz = op as SCEVZeroExtendExpr)
			return GetZeroExtendExpr(sz.mOperands[0], ty, depth + 1);

		// Before doing any expensive analysis, check to see if we've already
		// computed a SCEV for this Op and Ty.
		let id = SCEVKey(.SignExtend, scope SCEV[](op), ty);
		if (let s = FindSCEV(id))
			return s;
		// Limit recursion depth.
		if (depth > mMaxCastDepth)
		{
			let s = Intern(new:mAlloc SCEVSignExtendExpr(CopyOperands(scope SCEV[](op)), ty));
			return s;
		}

		// sext(trunc(x)) --> sext(x) or x or trunc(x)
		if (let st = op as SCEVTruncateExpr)
		{
			// It's possible the bits taken off by the truncate were all sign bits. If
			// so, we should be able to simplify this further.
			let x = st.mOperands[0];
			let cr = GetSignedRange(x);
			int truncBits = (int)GetTypeSizeInBits(st.mType);
			int newBits = (int)GetTypeSizeInBits(ty);
			if (cr.Truncate(truncBits).SignExtend(newBits).Contains(cr.SExtOrTrunc(newBits)))
				return GetTruncateOrSignExtend(x, ty, depth);
		}

		if (let sa = op as SCEVAddExpr)
		{
			// sext((A + B + ...)<nsw>) --> (sext(A) + sext(B) + ...)<nsw>
			if (sa.HasFlag(.NSW))
			{
				// If the addition does not sign overflow then we can, by definition,
				// commute the sign extension with the addition operation.
				let ops = scope List<SCEV>();
				for (let op in sa.mOperands)
					ops.Add(GetSignExtendExpr(op, ty, depth + 1));
				return GetAddExpr(ops, .NSW, depth + 1);
			}

			// sext(C + x + y + ...) --> (sext(D) + sext((C - D) + x + y + ...))
			// if D + (C - D + x + y + ...) could be proven to not signed wrap
			// where D maximizes the number of trailing zeros of (C - D + x + y + ...)
			//
			// For instance, this will bring two seemingly different expressions:
			//     1 + sext(5 + 20 * %x + 24 * %y)  and
			// to the same form:
			//     2 + sext(4 + 20 * %x + 24 * %y)
			if (let sc = sa.mOperands[0] as SCEVConstant)
			{
				let d = ExtractConstantWithoutWrapping(this, sc, sa);
				if (!d.IsValue(0))
				{
					let ssExtD = GetSignExtendExpr(GetConstant(d), ty, depth);
					let sResidual = GetAddExpr(GetConstant(-d), sa, .AnyWrap, depth);
					let ssExtR = GetSignExtendExpr(sResidual, ty, depth + 1);
					return GetAddExpr(ssExtD, ssExtR, SCEVFlags.NSW | SCEVFlags.NUW, depth + 1);
				}
			}
		}
		// If the input value is a chrec scev, and we can prove that the value
		// did not overflow the old, smaller, value, we can sign extend all of the
		// operands (often constants).  This allows analysis of something like
		// this:  for (signed char X = 0; X < 100; ++X) { int Y = X; }
		if (let ar = op as SCEVAddRecExpr)
		{
			if (ar.IsAffine)
			{
				var start = ar.mOperands[0];
				var step = ar.GetStepRecurrence(this);
				int bitWidth = (int)GetTypeSizeInBits(ar.mType);
				let l = ar.mLoop;

				// If we have special knowledge that this addrec won't overflow,
				// we don't need to do any further analysis.
				if (ar.HasFlag(.NSW))
				{
					start = GetExtendAddRecStart(ar, ty, depth + 1, true);
					step = GetSignExtendExpr(step, ty, depth + 1);
					return GetAddRecExpr(start, step, l, .NSW);
				}

				// Check whether the backedge-taken count is SCEVCouldNotCompute.
				// Note that this serves two purposes: It filters out loops that are
				// simply not analyzable, and it covers the case where this code is
				// being called from within backedge-taken count analysis, such that
				// attempting to ask for the backedge-taken count would likely result
				// in infinite recursion. In the later case, the analysis code will
				// cope with a conservative value, and it will take care to purge
				// that value once it has finished.
				let maxBECount = GetConstantMaxBackedgeTakenCount(l);
				if (!(maxBECount is SCEVCouldNotCompute))
				{
					// Manually compute the final value for AR, checking for
					// overflow.
					// Check whether the backedge-taken count can be losslessly casted to
					// the addrec's type. The count is always unsigned.
					let castedMaxBECount = GetTruncateOrZeroExtend(maxBECount, start.mType, depth);
					let recastedMaxBECount = GetTruncateOrZeroExtend(castedMaxBECount, maxBECount.mType, depth);
					if (maxBECount == recastedMaxBECount)
					{
						let wideTy = this.Context.GetInt(bitWidth * 2);
						// Check whether Start+Step*MaxBECount has no signed overflow.
						let sMul = GetMulExpr(castedMaxBECount, step, .AnyWrap, depth + 1);
						let sAdd = GetSignExtendExpr(GetAddExpr(start, sMul, .AnyWrap, depth + 1), wideTy, depth + 1);
						let wideStart = GetSignExtendExpr(start, wideTy, depth + 1);
						let wideMaxBECount = GetZeroExtendExpr(castedMaxBECount, wideTy, depth + 1);
						var operandExtendedAdd =
							GetAddExpr(wideStart, GetMulExpr(wideMaxBECount, GetSignExtendExpr(step, wideTy, depth + 1), .AnyWrap, depth + 1),
							.AnyWrap, depth + 1);
						if (sAdd == operandExtendedAdd)
						{
							// Cache knowledge of AR NSW, which is propagated to this AddRec.
							SetNoWrapFlags((SCEVAddRecExpr)ar, .NSW);
							// Return the expression with the addrec on the outside.
							start = GetExtendAddRecStart(ar, ty, depth + 1, true);
							step = GetSignExtendExpr(step, ty, depth + 1);
							return GetAddRecExpr(start, step, l, ar.mFlags);
						}
						// Similar to above, only this time treat the step value as unsigned.
						// This covers loops that count up with an unsigned step.
						operandExtendedAdd = GetAddExpr(wideStart,
							GetMulExpr(wideMaxBECount, GetZeroExtendExpr(step, wideTy, depth + 1), .AnyWrap, depth + 1), .AnyWrap, depth + 1);
						if (sAdd == operandExtendedAdd)
						{
							// If AR wraps around then
							// => SAdd != OperandExtendedAdd
							// (SAdd == OperandExtendedAdd => AR is NW)
							SetNoWrapFlags((SCEVAddRecExpr)ar, .NW);

							// Return the expression with the addrec on the outside.
							start = GetExtendAddRecStart(ar, ty, depth + 1, true);
							step = GetZeroExtendExpr(step, ty, depth + 1);
							return GetAddRecExpr(start, step, l, ar.mFlags);
						}
					}
				}

				SCEVFlags newFlags = ProveNoSignedWrapViaInduction(ar);
				SetNoWrapFlags((SCEVAddRecExpr)ar, newFlags);
				if (ar.HasFlag(.NSW))
				{
					// Same as nsw case above - duplicated here to avoid a compile time
					// issue.  It's not clear that the order of checks does matter, but
					// it's one of two issue possible causes for a change which was
					// reverted.  Be conservative for the moment.
					start = GetExtendAddRecStart(ar, ty, depth + 1, true);
					step = GetSignExtendExpr(step, ty, depth + 1);
					return GetAddRecExpr(start, step, l, ar.mFlags);
				}

				// sext({C,+,Step}) --> (sext(D) + sext({C-D,+,Step}))<nuw><nsw>
				// if D + (C - D + Step * n) could be proven to not signed wrap
				// where D maximizes the number of trailing zeros of (C - D + Step * n)
				if (let sc = start as SCEVConstant)
				{
					let c = sc.mValue.mValue;
					let d = ExtractConstantWithoutWrapping(this, c, step);
					if (!d.IsValue(0))
					{
						let ssExtD = GetSignExtendExpr(GetConstant(d), ty, depth);
						let sResidual = GetAddRecExpr(GetConstant(c - d), step, l, ar.mFlags);
						let ssExtR = GetSignExtendExpr(sResidual, ty, depth + 1);
						return GetAddExpr(ssExtD, ssExtR, SCEVFlags.NSW | SCEVFlags.NUW, depth + 1);
					}
				}

				if (ProveNoWrapByVaryingStart(start, step, l, true))
				{
					SetNoWrapFlags((SCEVAddRecExpr)ar, .NSW);
					start = GetExtendAddRecStart(ar, ty, depth + 1, true);
					step = GetSignExtendExpr(step, ty, depth + 1);
					return GetAddRecExpr(start, step, l, ar.mFlags);
				}
			}
		}

		// If the input value is provably positive and we could not simplify
		// away the sext build a zext instead.
		if (IsKnownNonNegative(op))
			return GetZeroExtendExpr(op, ty, depth + 1);

		// sext(smin(x, y)) -> smin(sext(x), sext(y))
		// sext(smax(x, y)) -> smax(sext(x), sext(y))
		if ((op is SCEVSMinExpr) || (op is SCEVSMaxExpr))
		{
			let minMax = (SCEVMinMaxExpr)op;
			let operands = scope List<SCEV>();
			for (let operand in minMax.mOperands)
				operands.Add(GetSignExtendExpr(operand, ty));
			if (minMax is SCEVSMinExpr)
				return GetSMinExpr(operands);
			return GetSMaxExpr(operands);
		}

		// The cast wasn't folded; create an explicit cast node.
		// Recompute the insert position, as it may have been invalidated.
		if (let s = FindSCEV(id))
			return s;
		let s = Intern(new:mAlloc SCEVSignExtendExpr(CopyOperands(scope SCEV[](op)), ty));
		return s;
	}

	public SCEV GetCastExpr(SCEVKind kind, SCEV op, IRType ty)
	{
		switch (kind)
		{
		case .Truncate:
			return GetTruncateExpr(op, ty);
		case .ZeroExtend:
			return GetZeroExtendExpr(op, ty);
		case .SignExtend:
			return GetSignExtendExpr(op, ty);
		case .PtrToInt:
			return GetPtrToIntExpr(op, ty);
		default:
			Runtime.FatalError("Not a SCEV cast expression!");
		}
	}

	/// getAnyExtendExpr - Return a SCEV for the given operand extended with
	/// unspecified bits out to the given type.
	public SCEV GetAnyExtendExpr(SCEV op, IRType ty)
	{
		var ty;
		ty = GetEffectiveSCEVType(ty);

		// Sign-extend negative constants.
		if (let sc = op as SCEVConstant)
		{
			if (sc.mValue.mValue.IsNegative)
				return GetSignExtendExpr(op, ty);
		}

		// Peel off a truncate cast.
		if (let t = op as SCEVTruncateExpr)
		{
			let newOp = t.mOperands[0];
			if (GetTypeSizeInBits(newOp.mType) < GetTypeSizeInBits(ty))
				return GetAnyExtendExpr(newOp, ty);
			return GetTruncateOrNoop(newOp, ty);
		}

		// Next try a zext cast. If the cast is folded, use it.
		let zExt = GetZeroExtendExpr(op, ty);
		if (!(zExt is SCEVZeroExtendExpr))
			return zExt;

		// Next try a sext cast. If the cast is folded, use it.
		let sExt = GetSignExtendExpr(op, ty);
		if (!(sExt is SCEVSignExtendExpr))
			return sExt;

		// Force the cast to be folded into the operands of an addrec.
		if (let ar = op as SCEVAddRecExpr)
		{
			let ops = scope List<SCEV>();
			for (let op in ar.mOperands)
				ops.Add(GetAnyExtendExpr(op, ty));
			return GetAddRecExpr(ops, ar.mLoop, .NW);
		}

		// If the expression is obviously signed, use the sext cast value.
		if (op is SCEVSMaxExpr)
			return sExt;

		// Absent any other information, use the zext cast value.
		return zExt;
	}

	/// Is operation \p BinOp between \p LHS and \p RHS provably does not have
	/// a signed/unsigned overflow (\p Signed)? If \p CtxI is specified, the
	/// no-overflow fact should be true in the context of this instruction.
	public bool WillNotOverflow(Opcode binOp, bool signed, SCEV lhs, SCEV rhs, Instruction ctxI = null)
	{
		SCEV Operation(SCEV lhs, SCEV rhs)
		{
			switch (binOp)
			{
			case .Add: return GetAddExpr(lhs, rhs);
			case .Sub: return GetMinusSCEV(lhs, rhs);
			case .Mul: return GetMulExpr(lhs, rhs);
			default: Runtime.FatalError("Unsupported binary op");
			}
		}

		// Check ext(LHS op RHS) == ext(LHS) op ext(RHS)
		let narrowTy = lhs.mType;
		let wideTy = narrowTy.mContext.GetInt(narrowTy.BitWidth * 2);

		let a = GetExtendExpr(signed, Operation(lhs, rhs), wideTy, 0);
		let b = Operation(GetExtendExpr(signed, lhs, wideTy, 0), GetExtendExpr(signed, rhs, wideTy, 0));
		if (a == b)
			return true;
		// Can we use context to prove the fact we need?
		if (ctxI == null)
			return false;
		// TODO: Support mul.
		if (binOp == .Mul)
			return false;
		let rhsc = rhs as SCEVConstant;
		// TODO: Lift this limitation.
		if (rhsc == null)
			return false;
		let c = rhsc.mValue.mValue;
		int numBits = c.Width;
		bool isSub = binOp == .Sub;
		bool isNegativeConst = signed && c.IsNegative;
		// Compute the direction and magnitude by which we need to check overflow.
		bool overflowDown = isSub != isNegativeConst;
		var magnitude = c;
		if (isNegativeConst)
		{
			if (c == APInt.SignedMin(numBits))
			{
				// TODO: SINT_MIN on inversion gives the same negative value, we don't
				// want to deal with that.
				return false;
			}
			magnitude = -c;
		}

		CmpPredicate pred = signed ? CmpPredicate.ISLE : CmpPredicate.IULE;
		if (overflowDown)
		{
			// To avoid overflow down, we need to make sure that MIN + Magnitude <= LHS.
			let min = signed ? APInt.SignedMin(numBits) : APInt.Zero(numBits);
			let limit = min + magnitude;
			return IsKnownPredicateAt(SameSignPredicate(pred), GetConstant(limit), lhs, ctxI);
		}
		else
		{
			// To avoid overflow up, we need to make sure that LHS <= MAX - Magnitude.
			let max = signed ? APInt.SignedMax(numBits) : APInt.AllOnes(numBits);
			let limit = max - magnitude;
			return IsKnownPredicateAt(SameSignPredicate(pred), lhs, GetConstant(limit), ctxI);
		}
	}

	/// Parse NSW/NUW flags from add/sub/mul IR binary operation \p Op into
	/// SCEV no-wrap flags, and deduce flag[s] that aren't known yet.
	/// Does not mutate the original instruction. Returns std::nullopt if it could
	/// not deduce more precise flags than the instruction already has, otherwise
	/// returns proven flags.
	public SCEVFlags? GetStrengthenedNoWrapFlagsFromBinOp(User obo)
	{
		// It cannot be done any better.
		if (obo.HasNoUnsignedWrap && obo.HasNoSignedWrap)
			return null;

		SCEVFlags flags = .AnyWrap;

		if (obo.HasNoUnsignedWrap)
			flags = ScalarEvolution.SetFlags(flags, .NUW);
		if (obo.HasNoSignedWrap)
			flags = ScalarEvolution.SetFlags(flags, .NSW);

		bool deduced = false;

		if (obo.AnyOpcode != .Add && obo.AnyOpcode != .Sub && obo.AnyOpcode != .Mul)
			return null;

		let lhs = GetSCEV(obo.GetOperand(0));
		let rhs = GetSCEV(obo.GetOperand(1));

		let ctxI = obo as Instruction;
		if (!obo.HasNoUnsignedWrap && WillNotOverflow((Opcode)obo.AnyOpcode, false, lhs, rhs, ctxI))
		{
			flags = ScalarEvolution.SetFlags(flags, .NUW);
			deduced = true;
		}

		if (!obo.HasNoSignedWrap && WillNotOverflow((Opcode)obo.AnyOpcode, true, lhs, rhs, ctxI))
		{
			flags = ScalarEvolution.SetFlags(flags, .NSW);
			deduced = true;
		}

		if (deduced)
			return flags;
		return null;
	}

	/// Determine if the SCEV can be evaluated at loop's entry. It is true if it
	/// doesn't depend on a SCEVUnknown of an instruction which is dominated by
	/// the header of loop L.
	public bool IsAvailableAtLoopEntry(SCEV s, Loop l)
	{
		return IsLoopInvariant(s, l) && ProperlyDominates(s, l.Header);
	}

	/// Get a canonical add expression, or something simpler if possible.
	public SCEV GetAddExpr(List<SCEV> ops, SCEVFlags origFlags = .AnyWrap, int depth = 0)
	{
		if (ops.Count == 1)
			return ops[0];

		let folded = ConstantFoldAndGroupOps(ops, scope (c1, c2) => c1 + c2, scope (c) => c.IsZero, scope (c) => false);
		if (folded != null)
			return folded;

		int idx = (ops[0] is SCEVConstant) ? 1 : 0;

		// Delay expensive flag strengthening until necessary.
		SCEVFlags ComputeFlags(Span<SCEV> ops)
		{
			return StrengthenNoWrapFlags(this, .Add, ops, origFlags);
		}

		// Limit recursion calls depth.
		if (depth > mMaxArithDepth || HasHugeExpression(ops))
			return GetOrCreateAddExpr(ops, ComputeFlags(ops));

		if (let s = FindExistingSCEVInCache(.Add, ops))
		{
			// Don't strengthen flags if we have no new information.
			let add = (SCEVAddExpr)s;
			if (add.GetFlags(origFlags) != origFlags)
				add.SetFlags(ComputeFlags(ops));
			return s;
		}

		// Okay, check to see if the same value occurs in the operand list more than
		// once.  If so, merge them together into an multiply expression.  Since we
		// sorted the list, these values are required to be adjacent.
		let ty = ops[0].mType;
		bool foundMatch = false;
		for (int i = 0, int e = ops.Count; i != (e - 1); i++)
		{
			if (ops[i] == ops[i + 1])
			{
				//  X + Y + Y  -->  X + Y*2
				// Scan ahead to count how many equal operands there are.
				int count = 2;
				while (((i + count) != e) && (ops[i + count] == ops[i]))
					++count;
				// Merge the values into a multiply.
				let scale = GetConstant(ty, (uint64)count);
				let mul = GetMulExpr(scale, ops[i], .AnyWrap, depth + 1);
				if (ops.Count == count)
					return mul;
				ops[i] = mul;
				ops.RemoveRange(i + 1, count - 1);
				--i;
				e -= count - 1;
				foundMatch = true;
			}
		}
		if (foundMatch)
			return GetAddExpr(ops, origFlags, depth + 1);

		// Check for truncates. If all the operands are truncated from the same
		// type, see if factoring out the truncate would permit the result to be
		// folded. eg., n*trunc(x) + m*trunc(y) --> trunc(trunc(m)*x + trunc(n)*y)
		// if the contents of the resulting outer trunc fold to something simple.
		IRType FindTruncSrcType()
		{
			// We're ultimately looking to fold an addrec of truncs and muls of only
			// constants and truncs, so if we find any other types of SCEV
			// as operands of the addrec then we bail and return nullptr here.
			// Otherwise, we return the type of the operand of a trunc that we find.
			if (let t = ops[idx] as SCEVTruncateExpr)
				return t.mOperands[0].mType;
			if (let mul = ops[idx] as SCEVMulExpr)
			{
				let lastOp = mul.mOperands[mul.mOperands.Length - 1];
				if (let t = lastOp as SCEVTruncateExpr)
					return t.mOperands[0].mType;
			}
			return null;
		}
		if (let srcType = FindTruncSrcType())
		{
			let largeOps = scope List<SCEV>();
			bool ok = true;
			// Check all the operands to see if they can be represented in the
			// source type of the truncate.
			for (let op in ops)
			{
				if (let t = op as SCEVTruncateExpr)
				{
					if (t.mOperands[0].mType != srcType)
					{
						ok = false;
						break;
					}
					largeOps.Add(t.mOperands[0]);
				}
				else if (let c = op as SCEVConstant)
					largeOps.Add(GetAnyExtendExpr(c, srcType));
				else if (let m = op as SCEVMulExpr)
				{
					let largeMulOps = scope List<SCEV>();
					for (int j = 0, int f = m.mOperands.Length; j != f && ok; j++)
					{
						if (let t = m.mOperands[j] as SCEVTruncateExpr)
						{
							if (t.mOperands[0].mType != srcType)
							{
								ok = false;
								break;
							}
							largeMulOps.Add(t.mOperands[0]);
						}
						else if (let c = m.mOperands[j] as SCEVConstant)
							largeMulOps.Add(GetAnyExtendExpr(c, srcType));
						else
						{
							ok = false;
							break;
						}
					}
					if (ok)
						largeOps.Add(GetMulExpr(largeMulOps, .AnyWrap, depth + 1));
				}
				else
				{
					ok = false;
					break;
				}
			}
			if (ok)
			{
				// Evaluate the expression in the larger type.
				let fold = GetAddExpr(largeOps, .AnyWrap, depth + 1);
				// If it folds to something simple, use it. Otherwise, don't.
				if ((fold is SCEVConstant) || (fold is SCEVUnknown))
					return GetTruncateExpr(fold, ty);
			}
		}

		if (ops.Count == 2)
		{
			// Check if we have an expression of the form ((X + C1) - C2), where C1 and
			// C2 can be folded in a way that allows retaining wrapping flags of (X +
			// C1).
			let a = ops[0];
			let b = ops[1];
			let addExpr = b as SCEVAddExpr;
			let c = a as SCEVConstant;
			if (addExpr != null && c != null && (addExpr.mOperands[0] is SCEVConstant))
			{
				let c1 = ((SCEVConstant)addExpr.mOperands[0]).mValue.mValue;
				let c2 = c.mValue.mValue;
				SCEVFlags preservedFlags = .AnyWrap;

				let constAdd = c1 + c2;
				SCEVFlags addFlags = addExpr.mFlags;
				// Adding a smaller constant is NUW if the original AddExpr was NUW.
				if (ScalarEvolution.HasFlags(addFlags, .NUW) && constAdd.ULe(c1))
					preservedFlags = ScalarEvolution.SetFlags(preservedFlags, .NUW);

				// Adding a constant with the same sign and small magnitude is NSW, if the
				// original AddExpr was NSW.
				if (ScalarEvolution.HasFlags(addFlags, .NSW) && c1.IsNegative == constAdd.IsNegative && constAdd.Abs().ULe(c1.Abs()))
					preservedFlags = ScalarEvolution.SetFlags(preservedFlags, .NSW);

				if (preservedFlags != .AnyWrap)
				{
					let newOps = scope List<SCEV>()..AddRange(addExpr.mOperands);
					newOps[0] = GetConstant(constAdd);
					return GetAddExpr(newOps, preservedFlags);
				}
			}

			// Try to push the constant operand into a ZExt: A + zext (-A + B) -> zext
			// (B), if trunc (A) + -A + B  does not unsigned-wrap.
			SCEVAddExpr innerAdd = null;
			if (Match(b, m_scev_ZExt(m_scev_Add(ref innerAdd))))
			{
				let narrowA = GetTruncateExpr(a, innerAdd.mType);
				if ((narrowA == GetNegativeSCEV(innerAdd.mOperands[0])) && (GetZeroExtendExpr(narrowA, b.mType) == a) &&
					ScalarEvolution.HasFlags(StrengthenNoWrapFlags(this, .Add, scope SCEV[](narrowA, innerAdd), .AnyWrap), .NUW))
					return GetZeroExtendExpr(GetAddExpr(narrowA, innerAdd), b.mType);
			}
		}

		// Canonicalize (-1 * urem X, Y) + X --> (Y * X/Y)
		SCEV y = null;
		if (ops.Count == 2 && Match(ops[0], m_scev_Mul(m_scev_AllOnes(), m_scev_URem(m_scev_Specific(ops[1]), m_SCEV(ref y), this))))
			return GetMulExpr(y, GetUDivExpr(ops[1], y));

		// Skip past any other cast SCEVs.
		while (idx < ops.Count && ops[idx].mKind < SCEVKind.Add)
			++idx;

		// If there are add operands they would be next.
		if (idx < ops.Count)
		{
			bool deletedAdd = false;
			// If the original flags and all inlined SCEVAddExprs are NUW, use the
			// common NUW flag for expression after inlining. Other flags cannot be
			// preserved, because they may depend on the original order of operations.
			SCEVFlags commonFlags = ScalarEvolution.MaskFlags(origFlags, SCEVFlags.NUW);
			while (true)
			{
				let add = ops[idx] as SCEVAddExpr;
				if (add == null)
					break;
				if (ops.Count > mAddOpsInlineThreshold || add.mOperands.Length > mAddOpsInlineThreshold)
					break;
				// If we have an add, expand the add operands onto the end of the operands
				// list.
				ops.RemoveAt(idx);
				ops.AddRange(add.mOperands);
				deletedAdd = true;
				commonFlags = ScalarEvolution.MaskFlags(commonFlags, add.mFlags);
			}

			// If we deleted at least one add, we added operands to the end of the list,
			// and they are not necessarily sorted.  Recurse to resort and resimplify
			// any operands we just acquired.
			if (deletedAdd)
				return GetAddExpr(ops, commonFlags, depth + 1);
		}

		// Skip over the add expression until we get to a multiply.
		while (idx < ops.Count && ops[idx].mKind < SCEVKind.Mul)
			++idx;

		// Check to see if there are any folding opportunities present with
		// operands multiplied by constant values.
		if (idx < ops.Count && (ops[idx] is SCEVMulExpr))
		{
			uint64 bitWidth = GetTypeSizeInBits(ty);
			let m = scope Dictionary<SCEV, APInt>();
			let newOps = scope List<SCEV>();
			var accumulatedConstant = APInt((int)bitWidth, 0);
			if (CollectAddOperandsWithScales(m, newOps, ref accumulatedConstant, ops, APInt((int)bitWidth, 1), this))
			{
				// Some interesting folding opportunity is present, so its worthwhile to
				// re-generate the operands list. Group the operands by constant scale,
				// to avoid multiplying by the same constant scale multiple times.
				let mulOpLists = scope List<(APInt scale, List<SCEV> ops)>();
				defer
				{
					for (let entry in mulOpLists)
						delete entry.ops;
				}
				for (let newOp in newOps)
				{
					let scale = m[newOp];
					int pos = 0;
					while (pos < mulOpLists.Count && mulOpLists[pos].scale.ULt(scale))
						pos++;
					if (pos == mulOpLists.Count || mulOpLists[pos].scale != scale)
						mulOpLists.Insert(pos, (scale, new .()));
					mulOpLists[pos].ops.Add(newOp);
				}
				// Re-generate the operands list.
				ops.Clear();
				if (!accumulatedConstant.IsZero)
					ops.Add(GetConstant(accumulatedConstant));
				for (let entry in mulOpLists)
				{
					if (entry.scale.IsOne)
						ops.Add(GetAddExpr(entry.ops, .AnyWrap, depth + 1));
					else if (!entry.scale.IsZero)
						ops.Add(GetMulExpr(GetConstant(entry.scale), GetAddExpr(entry.ops, .AnyWrap, depth + 1), .AnyWrap, depth + 1));
				}
				if (ops.IsEmpty)
					return GetZero(ty);
				if (ops.Count == 1)
					return ops[0];
				return GetAddExpr(ops, .AnyWrap, depth + 1);
			}
		}

		// If we are adding something to a multiply expression, make sure the
		// something is not already an operand of the multiply.  If so, merge it into
		// the multiply.
		for (; idx < ops.Count && (ops[idx] is SCEVMulExpr); idx++)
		{
			let mul = (SCEVMulExpr)ops[idx];
			for (int mulOp = 0, int e = mul.mOperands.Length; mulOp != e; mulOp++)
			{
				let mulOpSCEV = mul.mOperands[mulOp];
				if (mulOpSCEV is SCEVConstant)
					continue;
				for (int addOp = 0, int e = ops.Count; addOp != e; addOp++)
				{
					if (mulOpSCEV == ops[addOp])
					{
						// Fold W + X + (X * Y * Z)  -->  W + (X * ((Y*Z)+1))
						var innerMul = mul.mOperands[(mulOp == 0) ? 1 : 0];
						if (mul.mOperands.Length != 2)
						{
							// If the multiply has more than two operands, we must get the
							// Y*Z term.
							let mulOps = scope List<SCEV>()..AddRange(mul.mOperands.Slice(0, mulOp));
							mulOps.AddRange(mul.mOperands.Slice(mulOp + 1));
							innerMul = GetMulExpr(mulOps, .AnyWrap, depth + 1);
						}
						let twoOps = scope List<SCEV>()..AddRange(scope SCEV[](GetOne(ty), innerMul));
						let addOne = GetAddExpr(twoOps, .AnyWrap, depth + 1);
						let outerMul = GetMulExpr(addOne, mulOpSCEV, .AnyWrap, depth + 1);
						if (ops.Count == 2)
							return outerMul;
						if (addOp < idx)
						{
							ops.RemoveAt(addOp);
							ops.RemoveAt(idx - 1);
						}
						else
						{
							ops.RemoveAt(idx);
							ops.RemoveAt(addOp - 1);
						}
						ops.Add(outerMul);
						return GetAddExpr(ops, .AnyWrap, depth + 1);
					}
				}

				// Check this multiply against other multiplies being added together.
				for (int otherMulIdx = idx + 1; otherMulIdx < ops.Count && (ops[otherMulIdx] is SCEVMulExpr); otherMulIdx++)
				{
					let otherMul = (SCEVMulExpr)ops[otherMulIdx];
					// If MulOp occurs in OtherMul, we can fold the two multiplies
					// together.
					for (int oMulOp = 0, int e = otherMul.mOperands.Length; oMulOp != e; oMulOp++)
					{
						if (otherMul.mOperands[oMulOp] == mulOpSCEV)
						{
							// Fold X + (A*B*C) + (A*D*E) --> X + (A*(B*C+D*E))
							var innerMul1 = mul.mOperands[(mulOp == 0) ? 1 : 0];
							if (mul.mOperands.Length != 2)
							{
								let mulOps = scope List<SCEV>()..AddRange(mul.mOperands.Slice(0, mulOp));
								mulOps.AddRange(mul.mOperands.Slice(mulOp + 1));
								innerMul1 = GetMulExpr(mulOps, .AnyWrap, depth + 1);
							}
							var innerMul2 = otherMul.mOperands[(oMulOp == 0) ? 1 : 0];
							if (otherMul.mOperands.Length != 2)
							{
								let mulOps = scope List<SCEV>()..AddRange(otherMul.mOperands.Slice(0, oMulOp));
								mulOps.AddRange(otherMul.mOperands.Slice(oMulOp + 1));
								innerMul2 = GetMulExpr(mulOps, .AnyWrap, depth + 1);
							}
							let twoOps = scope List<SCEV>()..AddRange(scope SCEV[](innerMul1, innerMul2));
							let innerMulSum = GetAddExpr(twoOps, .AnyWrap, depth + 1);
							let outerMul = GetMulExpr(mulOpSCEV, innerMulSum, .AnyWrap, depth + 1);
							if (ops.Count == 2)
								return outerMul;
							ops.RemoveAt(idx);
							ops.RemoveAt(otherMulIdx - 1);
							ops.Add(outerMul);
							return GetAddExpr(ops, .AnyWrap, depth + 1);
						}
					}
				}
			}
		}

		// If there are any add recurrences in the operands list, see if any other
		// added values are loop invariant.  If so, we can fold them into the
		// recurrence.
		while (idx < ops.Count && ops[idx].mKind < SCEVKind.AddRec)
			++idx;

		// Scan over all recurrences, trying to fold loop invariants into them.
		for (; idx < ops.Count && (ops[idx] is SCEVAddRecExpr); idx++)
		{
			// Scan all of the other operands to this add and add them to the vector if
			// they are loop invariant w.r.t. the recurrence.
			let liOps = scope List<SCEV>();
			let addRec = (SCEVAddRecExpr)ops[idx];
			let addRecLoop = addRec.mLoop;
			for (int i = 0, int e = ops.Count; i != e; i++)
			{
				if (IsAvailableAtLoopEntry(ops[i], addRecLoop))
				{
					liOps.Add(ops[i]);
					ops.RemoveAt(i);
					--i;
					--e;
				}
			}

			// If we found some loop invariants, fold them into the recurrence.
			if (!liOps.IsEmpty)
			{
				// Compute nowrap flags for the addition of the loop-invariant ops and
				// the addrec. Temporarily push it as an operand for that purpose. These
				// flags are valid in the scope of the addrec only.
				liOps.Add(addRec);
				SCEVFlags flags = ComputeFlags(liOps);
				liOps.PopBack();

				//  NLI + LI + {Start,+,Step}  -->  NLI + {LI+Start,+,Step}
				liOps.Add(addRec.mOperands[0]);

				let addRecOps = scope List<SCEV>()..AddRange(addRec.mOperands);

				// It is not in general safe to propagate flags valid on an add within
				// the addrec scope to one outside it.  We must prove that the inner
				// scope is guaranteed to execute if the outer one does to be able to
				// safely propagate.  We know the program is undefined if poison is
				// produced on the inner scoped addrec.  We also know that *for this use*
				// the outer scoped add can't overflow (because of the flags we just
				// computed for the inner scoped add) without the program being undefined.
				// Proving that entry to the outer scope neccesitates entry to the inner
				// scope, thus proves the program undefined if the flags would be violated
				// in the outer scope.
				SCEVFlags addFlags = flags;
				if (addFlags != .AnyWrap)
				{
					let defI = GetDefiningScopeBound(liOps);
					let reachI = addRecLoop.Header.mFirst;
					if (!IsGuaranteedToTransferExecutionTo(defI, reachI))
						addFlags = .AnyWrap;
				}
				addRecOps[0] = GetAddExpr(liOps, addFlags, depth + 1);

				// Build the new addrec. Propagate the NUW and NSW flags if both the
				// outer add and the inner addrec are guaranteed to have no overflow.
				// Always propagate NW.
				flags = addRec.GetFlags(ScalarEvolution.SetFlags(flags, .NW));
				let newRec = GetAddRecExpr(addRecOps, addRecLoop, flags);

				// If all of the other operands were loop invariant, we are done.
				if (ops.Count == 1)
					return newRec;

				// Otherwise, add the folded AddRec by the non-invariant parts.
				for (int i = 0; ; i++)
				{
					if (ops[i] == addRec)
					{
						ops[i] = newRec;
						break;
					}
				}
				return GetAddExpr(ops, .AnyWrap, depth + 1);
			}

			// Okay, if there weren't any loop invariants to be folded, check to see if
			// there are multiple AddRec's with the same loop induction variable being
			// added together.  If so, we can fold them.
			for (int otherIdx = idx + 1; otherIdx < ops.Count && (ops[otherIdx] is SCEVAddRecExpr); otherIdx++)
			{
				// We expect the AddRecExpr's to be sorted in reverse dominance order,
				// so that the 1st found AddRecExpr is dominated by all others.
				if (addRecLoop == ((SCEVAddRecExpr)ops[otherIdx]).mLoop)
				{
					// Other + {A,+,B}<L> + {C,+,D}<L>  -->  Other + {A+C,+,B+D}<L>
					let addRecOps = scope List<SCEV>()..AddRange(addRec.mOperands);
					for (; otherIdx != ops.Count && (ops[otherIdx] is SCEVAddRecExpr); otherIdx++)
					{
						let otherAddRec = (SCEVAddRecExpr)ops[otherIdx];
						if (otherAddRec.mLoop == addRecLoop)
						{
							for (int i = 0, int e = otherAddRec.mOperands.Length; i != e; i++)
							{
								if (i >= addRecOps.Count)
								{
									addRecOps.AddRange(otherAddRec.mOperands.Slice(i));
									break;
								}
								let twoOps = scope List<SCEV>()..AddRange(scope SCEV[](addRecOps[i], otherAddRec.mOperands[i]));
								addRecOps[i] = GetAddExpr(twoOps, .AnyWrap, depth + 1);
							}
							ops.RemoveAt(otherIdx);
							--otherIdx;
						}
					}
					// Step size has changed, so we cannot guarantee no self-wraparound.
					ops[idx] = GetAddRecExpr(addRecOps, addRecLoop, .AnyWrap);
					return GetAddExpr(ops, .AnyWrap, depth + 1);
				}
			}
			// Otherwise couldn't fold anything into this recurrence.  Move onto the
			// next one.
		}

		// Okay, it looks like we really DO need an add expr.  Check to see if we
		// already have one, otherwise create a new one.
		return GetOrCreateAddExpr(ops, ComputeFlags(ops));
	}

	/// Get add expr already created or create a new one.
	public SCEV GetOrCreateAddExpr(Span<SCEV> ops, SCEVFlags flags)
	{
		var ops;
		let id = SCEVKey(.Add, ops);
		var s = (SCEVAddExpr)FindSCEV(id);
		if (s == null)
		{
			s = Intern(new:mAlloc SCEVAddExpr(CopyOperands(ops)));
		}
		s.SetFlags(flags);
		return s;
	}

	public SCEV GetOrCreateAddRecExpr(Span<SCEV> ops, Loop l, SCEVFlags flags)
	{
		var ops;
		let id = SCEVKey(.AddRec, ops, l);
		var s = (SCEVAddRecExpr)FindSCEV(id);
		if (s == null)
		{
			s = Intern(new:mAlloc SCEVAddRecExpr(CopyOperands(ops), l));
			GetList(mLoopUsers, l).Add(s);
		}
		SetNoWrapFlags(s, flags);
		return s;
	}

	/// Get mul expr already created or create a new one.
	public SCEV GetOrCreateMulExpr(Span<SCEV> ops, SCEVFlags flags)
	{
		var ops;
		let id = SCEVKey(.Mul, ops);
		var s = (SCEVMulExpr)FindSCEV(id);
		if (s == null)
		{
			s = Intern(new:mAlloc SCEVMulExpr(CopyOperands(ops)));
		}
		s.SetFlags(flags);
		return s;
	}

	/// Get a canonical multiply expression, or something simpler if possible.
	public SCEV GetMulExpr(List<SCEV> ops, SCEVFlags origFlags = .AnyWrap, int depth = 0)
	{
		if (ops.Count == 1)
			return ops[0];

		let folded = ConstantFoldAndGroupOps(ops, scope (c1, c2) => c1 * c2, scope (c) => c.IsOne, scope (c) => c.IsZero);
		if (folded != null)
			return folded;

		// Delay expensive flag strengthening until necessary.
		SCEVFlags ComputeFlags(Span<SCEV> ops)
		{
			return StrengthenNoWrapFlags(this, .Mul, ops, origFlags);
		}

		// Limit recursion calls depth.
		if (depth > mMaxArithDepth || HasHugeExpression(ops))
			return GetOrCreateMulExpr(ops, ComputeFlags(ops));

		if (let s = FindExistingSCEVInCache(.Mul, ops))
		{
			// Don't strengthen flags if we have no new information.
			let mul = (SCEVMulExpr)s;
			if (mul.GetFlags(origFlags) != origFlags)
				mul.SetFlags(ComputeFlags(ops));
			return s;
		}

		if (let lhsc = ops[0] as SCEVConstant)
		{
			if (ops.Count == 2)
			{
				// C1*(C2+V) -> C1*C2 + C1*V
				// If any of Add's ops are Adds or Muls with a constant, apply this
				// transformation as well.
				//
				// TODO: There are some cases where this transformation is not
				// profitable; for example, Add = (C0 + X) * Y + Z.  Maybe the scope of
				// this transformation should be narrowed down.
				SCEV op0 = null;
				SCEV op1 = null;
				if (Match(ops[1], m_scev_Add(m_SCEV(ref op0), m_SCEV(ref op1))) && ContainsConstantInAddMulChain(ops[1]))
				{
					let lhs = GetMulExpr(lhsc, op0, .AnyWrap, depth + 1);
					let rhs = GetMulExpr(lhsc, op1, .AnyWrap, depth + 1);
					return GetAddExpr(lhs, rhs, .AnyWrap, depth + 1);
				}

				if (ops[0].IsAllOnesValue)
				{
					// If we have a mul by -1 of an add, try distributing the -1 among the
					// add operands.
					if (let add = ops[1] as SCEVAddExpr)
					{
						let newOps = scope List<SCEV>();
						bool anyFolded = false;
						for (let addOp in add.mOperands)
						{
							let mul = GetMulExpr(ops[0], addOp, .AnyWrap, depth + 1);
							if (!(mul is SCEVMulExpr))
								anyFolded = true;
							newOps.Add(mul);
						}
						if (anyFolded)
							return GetAddExpr(newOps, .AnyWrap, depth + 1);
					}
					else if (let addRec = ops[1] as SCEVAddRecExpr)
					{
						// Negation preserves a recurrence's no self-wrap property.
						let operands = scope List<SCEV>();
						for (let addRecOp in addRec.mOperands)
							operands.Add(GetMulExpr(ops[0], addRecOp, .AnyWrap, depth + 1));
						// Let M be the minimum representable signed value. AddRec with nsw
						// multiplied by -1 can have signed overflow if and only if it takes a
						// value of M: M * (-1) would stay M and (M + 1) * (-1) would be the
						// maximum signed value. In all other cases signed overflow is
						// impossible.
						SCEVFlags flagsMask = .NW;
						if (ScalarEvolution.HasFlags(addRec.mFlags, .NSW))
						{
							let minInt = APInt.SignedMin((int)GetTypeSizeInBits(addRec.mType));
							if (GetSignedRangeMin(addRec) != minInt)
								flagsMask = ScalarEvolution.SetFlags(flagsMask, .NSW);
						}
						return GetAddRecExpr(operands, addRec.mLoop, addRec.GetFlags(flagsMask));
					}
				}

				// Try to push the constant operand into a ZExt: C * zext (A + B) ->
				// zext (C*A + C*B) if trunc (C) * (A + B)  does not unsigned-wrap.
				SCEVAddExpr innerAdd = null;
				if (Match(ops[1], m_scev_ZExt(m_scev_Add(ref innerAdd))))
				{
					let narrowC = GetTruncateExpr(lhsc, innerAdd.mType);
					if ((innerAdd.mOperands[0] is SCEVConstant) && (GetZeroExtendExpr(narrowC, ops[1].mType) == lhsc) &&
						ScalarEvolution.HasFlags(StrengthenNoWrapFlags(this, .Mul, scope SCEV[](narrowC, innerAdd), .AnyWrap), .NUW))
					{
						let res = GetMulExpr(narrowC, innerAdd, .NUW, depth + 1);
						return GetZeroExtendExpr(res, ops[1].mType, depth + 1);
					}
				}

				// Try to fold (C1 * D /u C2) -> C1/C2 * D, if C1 and C2 are powers-of-2,
				// D is a multiple of C2, and C1 is a multiple of C2. If C2 is a multiple
				// of C1, fold to (D /u (C2 /u C1)).
				SCEV d = null;
				var c1V = lhsc.mValue.mValue;
				// (C1 * D /u C2) == -1 * -C1 * D /u C2 when C1 != INT_MIN. Don't treat -1
				// as -1 * 1, as it won't enable additional folds.
				if (c1V.IsNegative && !c1V.IsSignedMin && !c1V.IsAllOnes)
					c1V = c1V.Abs();
				SCEVConstant c2 = null;
				if (c1V.IsPowerOf2 && Match(ops[1], m_scev_UDiv(m_SCEV(ref d), m_SCEVConstant(ref c2))) && c2.mValue.mValue.IsPowerOf2 &&
					(c1V.LogBase2 <= GetMinTrailingZeros(d)))
				{
					SCEV newMul = null;
					if (c1V.UGe(c2.mValue.mValue))
						newMul = GetMulExpr(GetUDivExpr(GetConstant(c1V), c2), d);
					else if (c2.mValue.mValue.LogBase2 <= GetMinTrailingZeros(d))
						newMul = GetUDivExpr(d, GetUDivExpr(c2, GetConstant(c1V)));
					if (newMul != null)
						return (c1V == lhsc.mValue.mValue) ? newMul : GetNegativeSCEV(newMul);
				}
			}
		}

		// Skip over the add expression until we get to a multiply.
		int idx = 0;
		while (idx < ops.Count && ops[idx].mKind < SCEVKind.Mul)
			++idx;

		// If there are mul operands inline them all into this expression.
		if (idx < ops.Count)
		{
			bool deletedMul = false;
			while (true)
			{
				let mul = ops[idx] as SCEVMulExpr;
				if (mul == null)
					break;
				if (ops.Count > mMulOpsInlineThreshold)
					break;
				// If we have an mul, expand the mul operands onto the end of the
				// operands list.
				ops.RemoveAt(idx);
				ops.AddRange(mul.mOperands);
				deletedMul = true;
			}

			// If we deleted at least one mul, we added operands to the end of the
			// list, and they are not necessarily sorted.  Recurse to resort and
			// resimplify any operands we just acquired.
			if (deletedMul)
				return GetMulExpr(ops, .AnyWrap, depth + 1);
		}

		// If there are any add recurrences in the operands list, see if any other
		// added values are loop invariant.  If so, we can fold them into the
		// recurrence.
		while (idx < ops.Count && ops[idx].mKind < SCEVKind.AddRec)
			++idx;

		// Scan over all recurrences, trying to fold loop invariants into them.
		for (; idx < ops.Count && (ops[idx] is SCEVAddRecExpr); idx++)
		{
			// Scan all of the other operands to this mul and add them to the vector
			// if they are loop invariant w.r.t. the recurrence.
			let liOps = scope List<SCEV>();
			var addRec = (SCEVAddRecExpr)ops[idx];
			for (int i = 0, int e = ops.Count; i != e; i++)
			{
				if (IsAvailableAtLoopEntry(ops[i], addRec.mLoop))
				{
					liOps.Add(ops[i]);
					ops.RemoveAt(i);
					--i;
					--e;
				}
			}

			// If we found some loop invariants, fold them into the recurrence.
			if (!liOps.IsEmpty)
			{
				//  NLI * LI * {Start,+,Step}  -->  NLI * {LI*Start,+,LI*Step}
				let newOps = scope List<SCEV>();
				newOps.Reserve(addRec.mOperands.Length);
				let scale = GetMulExpr(liOps, .AnyWrap, depth + 1);

				// If both the mul and addrec are nuw, we can preserve nuw.
				// If both the mul and addrec are nsw, we can only preserve nsw if either
				// a) they are also nuw, or
				// b) all multiplications of addrec operands with scale are nsw.
				SCEVFlags flags = addRec.GetFlags(ComputeFlags(scope SCEV[](scale, addRec)));

				for (int i = 0, int e = addRec.mOperands.Length; i != e; i++)
				{
					newOps.Add(GetMulExpr(scale, addRec.mOperands[i], .AnyWrap, depth + 1));

					if (ScalarEvolution.HasFlags(flags, .NSW) && !ScalarEvolution.HasFlags(flags, .NUW))
					{
						let nswRegion = ConstantRange.MakeGuaranteedNoWrapRegion(.Mul, GetSignedRange(scale), InstFlags.NSW);
						if (!nswRegion.Contains(GetSignedRange(addRec.mOperands[i])))
							flags = ScalarEvolution.ClearFlags(flags, .NSW);
					}
				}

				let newRec = GetAddRecExpr(newOps, addRec.mLoop, flags);

				// If all of the other operands were loop invariant, we are done.
				if (ops.Count == 1)
					return newRec;

				// Otherwise, multiply the folded AddRec by the non-invariant parts.
				for (int i = 0; ; i++)
				{
					if (ops[i] == addRec)
					{
						ops[i] = newRec;
						break;
					}
				}
				return GetMulExpr(ops, .AnyWrap, depth + 1);
			}

			// Okay, if there weren't any loop invariants to be folded, check to see
			// if there are multiple AddRec's with the same loop induction variable
			// being multiplied together.  If so, we can fold them.
			// {A1,+,A2,+,...,+,An}<L> * {B1,+,B2,+,...,+,Bn}<L>
			// = {x=1 in [ sum y=x..2x [ sum z=max(y-x, y-n)..min(x,n) [
			//       choose(x, 2x)*choose(2x-y, x-z)*A_{y-z}*B_z
			//   ]]],+,...up to x=2n}.
			// Note that the arguments to choose() are always integers with values
			// known at compile time, never SCEV objects.
			//
			// The implementation avoids pointless extra computations when the two
			// addrec's are of different length (mathematically, it's equivalent to
			// an infinite stream of zeros on the right).
			bool opsModified = false;
			for (int otherIdx = idx + 1; otherIdx != ops.Count && (ops[otherIdx] is SCEVAddRecExpr); otherIdx++)
			{
				let otherAddRec = ops[otherIdx] as SCEVAddRecExpr;
				if (otherAddRec == null || otherAddRec.mLoop != addRec.mLoop)
					continue;

				// Limit max number of arguments to avoid creation of unreasonably big
				// SCEVAddRecs with very complex operands.
				if ((((addRec.mOperands.Length + otherAddRec.mOperands.Length) - 1) > mMaxAddRecSize) ||
					HasHugeExpression(scope SCEV[](addRec, otherAddRec)))
					continue;

				bool overflow = false;
				let ty = addRec.mType;
				bool largerThan64Bits = GetTypeSizeInBits(ty) > 64;
				let addRecOps = scope List<SCEV>();
				for (int x = 0, int xe = (addRec.mOperands.Length + otherAddRec.mOperands.Length) - 1; x != xe && !overflow; x++)
				{
					let sumOps = scope List<SCEV>();
					for (int y = x, int ye = (2 * x) + 1; y != ye && !overflow; y++)
					{
						int rest = 2 * x - y;
						uint64 coeff1 = Choose((uint64)x, (uint64)rest, ref overflow);
						for (int z = Math.Max(y - x, (y - ((int)addRec.mOperands.Length)) + 1),
							int ze = Math.Min(x + 1, (int)otherAddRec.mOperands.Length); z < ze && !overflow; z++)
						{
							uint64 coeff2 = Choose((uint64)rest, (uint64)(x - z), ref overflow);
							uint64 coeff = 0;
							if (largerThan64Bits)
								coeff = UmulOv(coeff1, coeff2, ref overflow);
							else
								coeff = coeff1 * coeff2;
							let coeffTerm = GetConstant(ty, coeff);
							let term1 = addRec.mOperands[y - z];
							let term2 = otherAddRec.mOperands[z];
							sumOps.Add(GetMulExpr(coeffTerm, term1, term2, .AnyWrap, depth + 1));
						}
					}
					if (sumOps.IsEmpty)
						sumOps.Add(GetZero(ty));
					addRecOps.Add(GetAddExpr(sumOps, .AnyWrap, depth + 1));
				}
				if (!overflow)
				{
					let newAddRec = GetAddRecExpr(addRecOps, addRec.mLoop, .AnyWrap);
					if (ops.Count == 2)
						return newAddRec;
					ops[idx] = newAddRec;
					ops.RemoveAt(otherIdx);
					--otherIdx;
					opsModified = true;
					addRec = newAddRec as SCEVAddRecExpr;
					if (addRec == null)
						break;
				}
			}
			if (opsModified)
				return GetMulExpr(ops, .AnyWrap, depth + 1);
			// Otherwise couldn't fold anything into this recurrence.  Move onto the
			// next one.
		}

		// Okay, it looks like we really DO need an mul expr.  Check to see if we
		// already have one, otherwise create a new one.
		return GetOrCreateMulExpr(ops, ComputeFlags(ops));
	}

	/// Represents an unsigned remainder expression based on unsigned division.
	public SCEV GetURemExpr(SCEV lhs, SCEV rhs)
	{
		// Short-circuit easy cases
		if (let rhsc = rhs as SCEVConstant)
		{
			// If constant is one, the result is trivial
			if (rhsc.mValue.mValue.IsOne)
				return GetZero(lhs.mType);

			// X urem 1 --> 0
			// If constant is a power of two, fold into a zext(trunc(LHS)).
			if (rhsc.mValue.mValue.IsPowerOf2)
			{
				let fullTy = lhs.mType;
				let truncTy = this.Context.GetInt(rhsc.mValue.mValue.LogBase2);
				return GetZeroExtendExpr(GetTruncateExpr(lhs, truncTy), fullTy);
			}
		}

		// Fallback to %a == %x urem %y == %x -<nuw> ((%x udiv %y) *<nuw> %y)
		let uDiv = GetUDivExpr(lhs, rhs);
		let mult = GetMulExpr(uDiv, rhs, .NUW);
		return GetMinusSCEV(lhs, mult, .NUW);
	}

	/// Get a canonical unsigned division expression, or something simpler if
	/// possible.
	public SCEV GetUDivExpr(SCEV lhs, SCEV rhs)
	{
		var lhs;
		var rhs;

		let id = SCEVKey(.UDiv, scope SCEV[](lhs, rhs));
		if (let s = FindSCEV(id))
			return s;

		// 0 udiv Y == 0
		if (Match(lhs, m_scev_Zero()))
			return lhs;

		if (let rhsc = rhs as SCEVConstant)
		{
			if (rhsc.mValue.mValue.IsOne)
				return lhs;
			// X udiv 1 --> x
			// If the denominator is zero, the result of the udiv is undefined. Don't
			// try to analyze it, because the resolution chosen here may differ from
			// the resolution chosen in other parts of the compiler.
			if (!rhsc.mValue.mValue.IsZero)
			{
				// Determine if the division can be folded into the operands of
				// its operands.
				// TODO: Generalize this to non-constants by using known-bits information.
				let ty = lhs.mType;
				int lz = rhsc.mValue.mValue.CountLeadingZeros();
				int maxShiftAmt = (int)((GetTypeSizeInBits(ty) - ((uint64)lz)) - 1);
				// For non-power-of-two values, effectively round the value up to the
				// nearest power of two.
				if (!rhsc.mValue.mValue.IsPowerOf2)
					++maxShiftAmt;
				let extTy = this.Context.GetInt((int)(GetTypeSizeInBits(ty) + ((uint64)maxShiftAmt)));
				if (let ar = lhs as SCEVAddRecExpr)
				{
					if (let step = ar.GetStepRecurrence(this) as SCEVConstant)
					{
						// {X,+,N}/C --> {X/C,+,N/C} if safe and N/C can be folded.
						let stepInt = step.mValue.mValue;
						let divInt = rhsc.mValue.mValue;
						if (stepInt.URem(divInt).IsZero &&
							(GetZeroExtendExpr(ar, extTy) == GetAddRecExpr(GetZeroExtendExpr(ar.mOperands[0], extTy), GetZeroExtendExpr(step, extTy),
							ar.mLoop, .AnyWrap)))
						{
							let operands = scope List<SCEV>();
							for (let op in ar.mOperands)
								operands.Add(GetUDivExpr(op, rhs));
							return GetAddRecExpr(operands, ar.mLoop, .NW);
						}
						// Get a canonical UDivExpr for a recurrence.
						// {X,+,N}/C => {Y,+,N}/C where Y=X-(X%N). Safe when C%N=0.
						APInt startRem = default;
						if (divInt.URem(stepInt).IsZero && Match(GetURemExpr(ar.mOperands[0], step), m_scev_APInt(ref startRem)))
						{
							bool noWrap = GetZeroExtendExpr(ar, extTy) == GetAddRecExpr(GetZeroExtendExpr(ar.mOperands[0], extTy),
								GetZeroExtendExpr(step, extTy), ar.mLoop, .AnyWrap);

							// With N <= C and both N, C as powers-of-2, the transformation
							// {X,+,N}/C => {(X - X%N),+,N}/C preserves division results even
							// if wrapping occurs, as the division results remain equivalent for
							// all offsets in [[(X - X%N), X).
							bool canFoldWithWrap = stepInt.ULe(divInt) && stepInt.IsPowerOf2 && divInt.IsPowerOf2;
							// N <= C
							// Only fold if the subtraction can be folded in the start
							// expression.
							let newStart = GetMinusSCEV(ar.mOperands[0], GetConstant(startRem));
							if (!startRem.IsValue(0) && (noWrap || canFoldWithWrap) && !(newStart is SCEVAddExpr))
							{
								let newLHS = GetAddRecExpr(newStart, step, ar.mLoop, noWrap ? SCEVFlags.NW : SCEVFlags.AnyWrap);
								if (lhs != newLHS)
								{
									lhs = newLHS;

									// Reset the ID to include the new LHS, and check if it is
									// already cached.
									if (let s = FindSCEV(.(.UDiv, scope SCEV[](lhs, rhs))))
										return s;
								}
							}
						}
					}
				}
				// (A*B)/C --> A*(B/C) if safe and B/C can be folded.
				if (let m = lhs as SCEVMulExpr)
				{
					let operands = scope List<SCEV>();
					for (let op in m.mOperands)
						operands.Add(GetZeroExtendExpr(op, extTy));
					if (GetZeroExtendExpr(m, extTy) == GetMulExpr(operands))
					{
						// Find an operand that's safely divisible.
						for (int i = 0, int e = m.mOperands.Length; i != e; i++)
						{
							let op = m.mOperands[i];
							let div = GetUDivExpr(op, rhsc);
							if (!(div is SCEVUDivExpr) && (GetMulExpr(div, rhsc) == op))
							{
								operands.Clear();
								operands.AddRange(m.mOperands);
								operands[i] = div;
								return GetMulExpr(operands);
							}
						}
					}
				}

				// (A/B)/C --> A/(B*C) if safe and B*C can be folded.
				if (let otherDiv = lhs as SCEVUDivExpr)
				{
					if (let divisorConstant = otherDiv.mOperands[1] as SCEVConstant)
					{
						bool overflow = false;
						let newRHS = divisorConstant.mValue.mValue.UMulOv(rhsc.mValue.mValue, out overflow);
						if (overflow)
							return GetConstant(rhsc.mType, 0, false);
						return GetUDivExpr(otherDiv.mOperands[0], GetConstant(newRHS));
					}
				}

				// (A+B)/C --> (A/C + B/C) if safe and A/C and B/C can be folded.
				if (let a = lhs as SCEVAddExpr)
				{
					let operands = scope List<SCEV>();
					for (let op in a.mOperands)
						operands.Add(GetZeroExtendExpr(op, extTy));
					if (GetZeroExtendExpr(a, extTy) == GetAddExpr(operands))
					{
						operands.Clear();
						for (int i = 0, int e = a.mOperands.Length; i != e; i++)
						{
							let op = GetUDivExpr(a.mOperands[i], rhs);
							if ((op is SCEVUDivExpr) || (GetMulExpr(op, rhs) != a.mOperands[i]))
								break;
							operands.Add(op);
						}
						if (operands.Count == a.mOperands.Length)
							return GetAddExpr(operands);
					}
				}

				// Fold if both operands are constant.
				if (let lhsc = lhs as SCEVConstant)
					return GetConstant(lhsc.mValue.mValue.UDiv(rhsc.mValue.mValue));
			}
		}

		// ((-C + (C smax %x)) /u %x) evaluates to zero, for any positive constant C.
		APInt negC = default;
		APInt c = default;
		if (Match(lhs, m_scev_Add(m_scev_APInt(ref negC), m_scev_SMax(m_scev_APInt(ref c), m_scev_Deferred(ref rhs)))) && negC.IsNegative &&
			!negC.IsSignedMin && (c == (-negC)))
			return GetZero(lhs.mType);

		// TODO: Generalize to handle any common factors.
		// udiv (mul nuw a, vscale), (mul nuw b, vscale) --> udiv a, b
		SCEV newLHS = null;
		SCEV newRHS = null;
		if (Match(lhs, m_scev_c_NUWMul(m_SCEV(ref newLHS), m_SCEVVScale())) && Match(rhs, m_scev_c_NUWMul(m_SCEV(ref newRHS), m_SCEVVScale())))
			return GetUDivExpr(newLHS, newRHS);

		SCEV[2] finalOps = .(lhs, rhs);
		if (let s = FindSCEV(.(.UDiv, finalOps)))
			return s;
		return Intern(new:mAlloc SCEVUDivExpr(CopyOperands(finalOps)));
	}

	/// Get a canonical unsigned division expression, or something simpler if
	/// possible. There is no representation for an exact udiv in SCEV IR, but we
	/// can attempt to remove factors from the LHS and RHS.  We can't do this when
	/// it's not exact because the udiv may be clearing bits.
	public SCEV GetUDivExactExpr(SCEV lhs, SCEV rhs)
	{
		var lhs;
		var rhs;

		// TODO: we could try to find factors in all sorts of things, but for now we
		// just deal with u/exact (multiply, constant). See SCEVDivision towards the
		// end of this file for inspiration.
		var mul = lhs as SCEVMulExpr;
		if (mul == null || !mul.HasFlag(.NUW))
			return GetUDivExpr(lhs, rhs);

		if (var rhsCst = rhs as SCEVConstant)
		{
			// If the mulexpr multiplies by a constant, then that constant must be the
			// first element of the mulexpr.
			if (var lhsCst = mul.mOperands[0] as SCEVConstant)
			{
				if (lhsCst == rhsCst)
				{
					let operands = scope List<SCEV>()..AddRange(mul.mOperands.Slice(1));
					return GetMulExpr(operands);
				}

				// We can't just assume that LHSCst divides RHSCst cleanly, it could be
				// that there's a factor provided by one of the other terms. We need to
				// check.
				let factor = Gcd(lhsCst, rhsCst);
				if (!factor.IsIntN(1))
				{
					lhsCst = (SCEVConstant)GetConstant(lhsCst.mValue.mValue.UDiv(factor));
					rhsCst = (SCEVConstant)GetConstant(rhsCst.mValue.mValue.UDiv(factor));
					let operands = scope List<SCEV>();
					operands.Add(lhsCst);
					operands.AddRange(mul.mOperands.Slice(1));
					lhs = GetMulExpr(operands);
					rhs = rhsCst;
					mul = lhs as SCEVMulExpr;
					if (mul == null)
						return GetUDivExactExpr(lhs, rhs);
				}
			}
		}

		for (int i = 0, int e = mul.mOperands.Length; i != e; i++)
		{
			if (mul.mOperands[i] == rhs)
			{
				let operands = scope List<SCEV>();
				operands.AddRange(mul.mOperands.Slice(0, i));
				operands.AddRange(mul.mOperands.Slice(i + 1));
				return GetMulExpr(operands);
			}
		}

		return GetUDivExpr(lhs, rhs);
	}

	/// Get an add recurrence expression for the specified loop.  Simplify the
	/// expression as much as possible.
	public SCEV GetAddRecExpr(SCEV start, SCEV step, Loop l, SCEVFlags flags)
	{
		let operands = scope List<SCEV>();
		operands.Add(start);
		if (let stepChrec = step as SCEVAddRecExpr)
		{
			if (stepChrec.mLoop == l)
			{
				operands.AddRange(stepChrec.mOperands);
				return GetAddRecExpr(operands, l, ScalarEvolution.MaskFlags(flags, SCEVFlags.NW));
			}
		}

		operands.Add(step);
		return GetAddRecExpr(operands, l, flags);
	}

	/// Get an add recurrence expression for the specified loop.  Simplify the
	/// expression as much as possible.
	public SCEV GetAddRecExpr(List<SCEV> operands, Loop l, SCEVFlags flags)
	{
		var flags;
		if (operands.Count == 1)
			return operands[0];

		if (operands.Back.IsZero)
		{
			operands.PopBack();
			return GetAddRecExpr(operands, l, .AnyWrap);
			// {X,+,0}  -->  X
		}

		// It's tempting to want to call getConstantMaxBackedgeTakenCount count here and
		// use that information to infer NUW and NSW flags. However, computing a
		// BE count requires calling getAddRecExpr, so we may not yet have a
		// meaningful BE count at this point (and if we don't, we'd be stuck
		// with a SCEVCouldNotCompute as the cached BE count).
		flags = StrengthenNoWrapFlags(this, .AddRec, operands, flags);

		// Canonicalize nested AddRecs in by nesting them in order of loop depth.
		if (let nestedAR = operands[0] as SCEVAddRecExpr)
		{
			let nestedLoop = nestedAR.mLoop;
			if (l.Contains(nestedLoop) ? l.Depth < nestedLoop.Depth : !nestedLoop.Contains(l) && mTree.Dominates(l.Header, nestedLoop.Header))
			{
				let nestedOperands = scope List<SCEV>()..AddRange(nestedAR.mOperands);
				operands[0] = nestedAR.mOperands[0];
				// AddRecs require their operands be loop-invariant with respect to their
				// loops. Don't perform this transformation if it would break this
				// requirement.
				bool allInvariant = AllOf(operands, scope (op) => IsLoopInvariant(op, l));

				if (allInvariant)
				{
					// Create a recurrence for the outer loop with the same step size.
					//
					// The outer recurrence keeps its NW flag but only keeps NUW/NSW if the
					// inner recurrence has the same property.
					SCEVFlags outerFlags = ScalarEvolution.MaskFlags(flags, SCEVFlags.NW | nestedAR.mFlags);

					nestedOperands[0] = GetAddRecExpr(operands, l, outerFlags);
					allInvariant = AllOf(nestedOperands, scope (op) => IsLoopInvariant(op, nestedLoop));

					if (allInvariant)
					{
						// Ok, both add recurrences are valid after the transformation.
						//
						// The inner recurrence keeps its NW flag but only keeps NUW/NSW if
						// the outer recurrence has the same property.
						SCEVFlags innerFlags = ScalarEvolution.MaskFlags(nestedAR.mFlags, SCEVFlags.NW | flags);
						return GetAddRecExpr(nestedOperands, nestedLoop, innerFlags);
					}
				}
				// Reset Operands to its original state.
				operands[0] = nestedAR;
			}
		}

		// Okay, it looks like we really DO need an addrec expr.  Check to see if we
		// already have one, otherwise create a new one.
		return GetOrCreateAddRecExpr(operands, l, flags);
	}

	/// Returns an expression for a GEP
	///
	/// \p GEP The GEP. The indices contained in the GEP itself are ignored,
	/// instead we use IndexExprs.
	/// \p IndexExprs The expressions for the indices.
	public SCEV GetGEPExpr(User gep, Span<SCEV> indexExprs)
	{
		let baseExpr = GetSCEV(gep.GetOperand(0));
		// getSCEV(Base)->getType() has the same address space as Base->getType()
		// because SCEV::getType() preserves the address space.
		var nw = gep.GEPFlags;
		if (nw != GEPNoWrapFlags.None())
		{
			// We'd like to propagate flags from the IR to the corresponding SCEV nodes,
			// but to do that, we have to ensure that said flag is valid in the entire
			// defined scope of the SCEV.
			// TODO: non-instructions have global scope.  We might be able to prove
			// some global scope cases
			let gepi = gep as Instruction;
			if (gepi == null || !IsSCEVExprNeverPoison(gepi))
				nw = GEPNoWrapFlags.None();
		}

		return GetGEPExpr(baseExpr, indexExprs, gep.GEPSourceType, nw);
	}

	public SCEV GetGEPExpr(SCEV baseExpr, Span<SCEV> indexExprs, IRType srcElementTy, GEPNoWrapFlags nw = GEPNoWrapFlags.None())
	{
		SCEVFlags offsetWrap = .AnyWrap;
		if (nw.HasNoUnsignedSignedWrap)
			offsetWrap = ScalarEvolution.SetFlags(offsetWrap, .NSW);
		if (nw.HasNoUnsignedWrap)
			offsetWrap = ScalarEvolution.SetFlags(offsetWrap, .NUW);

		var curTy = baseExpr.mType;
		let intIdxTy = GetEffectiveSCEVType(baseExpr.mType);
		bool firstIter = true;
		let offsets = scope List<SCEV>();
		for (var indexExpr in indexExprs)
		{
			// Compute the (potentially symbolic) offset in bytes for this index.
			if (let sTy = curTy.AsStruct)
			{
				// For a struct, add the member offset.
				let index = ((SCEVConstant)indexExpr).mValue;
				int fieldNo = (int)index.ZExtValue;
				let fieldOffset = GetOffsetOfExpr(intIdxTy, sTy, fieldNo);
				offsets.Add(fieldOffset);

				// Update CurTy to the type of the field at Index.
				curTy = sTy.GetTypeAtIndex(index.ZExtValue);
			}
			else
			{
				// Update CurTy to its element type.
				if (firstIter)
				{
					curTy = srcElementTy;
					firstIter = false;
				}
				else
					curTy = curTy.GetTypeAtIndex(0);
				// For an array, add the element offset, explicitly scaled.
				let elementSize = GetSizeOfExpr(intIdxTy, curTy);
				// Getelementptr indices are signed.
				indexExpr = GetTruncateOrSignExtend(indexExpr, intIdxTy);

				// Multiply the index by the element size to compute the element offset.
				let localOffset = GetMulExpr(indexExpr, elementSize, offsetWrap);
				offsets.Add(localOffset);
			}
		}

		// Handle degenerate case of GEP without offsets.
		if (offsets.IsEmpty)
			return baseExpr;

		// Add the offsets together, assuming nsw if inbounds.
		let offset = GetAddExpr(offsets, offsetWrap);
		// Add the base address and the offset. We cannot use the nsw flag, as the
		// base address is unsigned. However, if we know that the offset is
		// non-negative, we can use nuw.
		bool nuw = nw.HasNoUnsignedWrap || (nw.HasNoUnsignedSignedWrap && IsKnownNonNegative(offset));
		SCEVFlags baseWrap = nuw ? SCEVFlags.NUW : SCEVFlags.AnyWrap;
		let gepExpr = GetAddExpr(baseExpr, offset, baseWrap);
		return gepExpr;
	}

	/// Look for a SCEV expression with type `SCEVType` and operands `Ops` in
	/// `UniqueSCEVs`.  Return if found, else nullptr.
	public SCEV FindExistingSCEVInCache(SCEVKind scevType, Span<SCEV> ops)
	{
		let id = SCEVKey(scevType, ops);
		return FindSCEV(id);
	}

	public SCEV GetAbsExpr(SCEV op, bool isNSW)
	{
		SCEVFlags flags = isNSW ? SCEVFlags.NSW : SCEVFlags.AnyWrap;
		return GetSMaxExpr(op, GetNegativeSCEV(op, flags));
	}

	public SCEV GetMinMaxExpr(SCEVKind kind, List<SCEV> ops)
	{
		if (ops.Count == 1)
			return ops[0];

		bool isSigned = kind == .SMax || kind == .SMin;
		bool isMax = kind == .SMax || kind == .UMax;

		let folded = ConstantFoldAndGroupOps(ops, scope [&] (c1, c2) =>
			{
				switch (kind)
				{
				case .SMax:
					return APInt.SMax(c1, c2);
				case .SMin:
					return APInt.SMin(c1, c2);
				case .UMax:
					return APInt.UMax(c1, c2);
				case .UMin:
					return APInt.UMin(c1, c2);
				default:
					Runtime.FatalError("Unknown SCEV min/max opcode");
				}
			}, scope [&] (c) =>
			{
				// identity
				if (isMax)
					return isSigned ? c.IsSignedMin : c.IsZero;
				else
					return isSigned ? c.IsSignedMax : c.IsAllOnes;
			}, scope [&] (c) =>
			{
				// absorber
				if (isMax)
					return isSigned ? c.IsSignedMax : c.IsAllOnes;
				else
					return isSigned ? c.IsSignedMin : c.IsZero;
			});
		if (folded != null)
			return folded;

		// Check if we have created the same expression before.
		if (let s = FindExistingSCEVInCache(kind, ops))
			return s;

		// Find the first operation of the same kind
		int idx = 0;
		while (idx < ops.Count && ops[idx].mKind < kind)
			++idx;

		// Check to see if one of the operands is of the same kind. If so, expand its
		// operands onto our operand list, and recurse to simplify.
		if (idx < ops.Count)
		{
			bool deletedAny = false;
			while (ops[idx].mKind == kind)
			{
				let smme = (SCEVMinMaxExpr)ops[idx];
				ops.RemoveAt(idx);
				ops.AddRange(smme.mOperands);
				deletedAny = true;
			}

			if (deletedAny)
				return GetMinMaxExpr(kind, ops);
		}

		// Okay, check to see if the same value occurs in the operand list twice.  If
		// so, delete one.  Since we sorted the list, these values are required to
		// be adjacent.
		CmpPredicate gePred = isSigned ? CmpPredicate.ISGE : CmpPredicate.IUGE;
		CmpPredicate lePred = isSigned ? CmpPredicate.ISLE : CmpPredicate.IULE;
		CmpPredicate firstPred = isMax ? gePred : lePred;
		CmpPredicate secondPred = isMax ? lePred : gePred;
		for (int i = 0, int e = ops.Count - 1; i != e; i++)
		{
			if ((ops[i] == ops[i + 1]) || IsKnownViaNonRecursiveReasoning(SameSignPredicate(firstPred), ops[i], ops[i + 1]))
			{
				//  X op Y op Y  -->  X op Y
				//  X op Y       -->  X, if we know X, Y are ordered appropriately
				ops.RemoveAt(i + 1);
				--i;
				--e;
			}
			else if (IsKnownViaNonRecursiveReasoning(SameSignPredicate(secondPred), ops[i], ops[i + 1]))
			{
				//  X op Y       -->  Y, if we know X, Y are ordered appropriately
				ops.RemoveAt(i);
				--i;
				--e;
			}
		}

		if (ops.Count == 1)
			return ops[0];

		// Okay, it looks like we really DO need an expr.  Check to see if we
		// already have one, otherwise create a new one.
		let id = SCEVKey(kind, ops);
		let existingSCEV = FindSCEV(id);
		if (existingSCEV != null)
			return existingSCEV;
		let s = Intern(SCEVMinMaxExpr.Create(mAlloc, kind, CopyOperands(ops)));

		return s;
	}

	/// Return the set of Values that, if poison, will definitively result in S
	/// being poison as well. The returned set may be incomplete, i.e. there can
	/// be additional Values that also result in S being poison.
	public void GetPoisonGeneratingValues(HashSet<Value> result, SCEV s)
	{
		let maybePoison = scope HashSet<SCEVUnknown>();
		CollectMaybePoison(s, false, maybePoison);
		for (let su in maybePoison)
			result.Add(su.mValue);
	}

	/// Check whether it is poison-safe to represent the expression S using the
	/// instruction I. If such a replacement is performed, the poison flags of
	/// instructions in DropPoisonGeneratingInsts must be dropped.
	public bool CanReuseInstruction(SCEV s, Instruction inst, List<Instruction> dropPoisonGeneratingInsts)
	{
		// If the instruction cannot be poison, it's always safe to reuse.
		if (ProgramUndefinedIfPoison(inst))
			return true;

		// Otherwise, it is possible that I is more poisonous that S. Collect the
		// poison-contributors of S, and then check whether I has any additional
		// poison-contributors. Poison that is contributed through poison-generating
		// flags is handled by dropping those flags instead.
		let poisonVals = scope HashSet<Value>();
		GetPoisonGeneratingValues(poisonVals, s);

		let worklist = scope List<Value>();
		let visited = scope HashSet<Value>();
		worklist.Add(inst);
		while (!worklist.IsEmpty)
		{
			let v = worklist.PopBack();
			if (!visited.Add(v))
				continue;

			// Avoid walking large instruction graphs.
			if (visited.Count > 16)
				return false;

			// Either the value can't be poison, or the S would also be poison if it
			// is.
			if (poisonVals.Contains(v) || ValueTracking.IsGuaranteedNotToBePoison(v))
				continue;

			let inst = v as Instruction;
			if (inst == null)
				return false;

			// Disjoint or instructions are interpreted as adds by SCEV. However, we
			// can't replace an arbitrary add with disjoint or, even if we drop the
			// flag. We would need to convert the or into an add.
			if (let pdi = AsPossiblyDisjointInst(inst))
			{
				if (pdi.IsDisjoint)
					return false;
			}

			// FIXME: Ignore vscale, even though it technically could be poison. Do this
			// because SCEV currently assumes it can't be poison. Remove this special
			// case once we proper model when vscale can be poison.
			{
				let ii = AsIntrinsicInst(inst);
				if (ii != null && ii.IntrinsicID == .Vscale)
					continue;
			}

			if (CanCreatePoison((User)inst, false))
				return false;

			// If the instruction can't create poison, we can recurse to its operands.
			if (inst.HasPoisonGeneratingAnnotations)
				dropPoisonGeneratingInsts.Add(inst);

			for (let use in inst.OperandUses)
				worklist.Add(use.mValue);
		}
		return true;
	}

	public SCEV GetSequentialMinMaxExpr(SCEVKind kind, List<SCEV> ops)
	{
		if (ops.Count == 1)
			return ops[0];

		// Note that SCEVSequentialMinMaxExpr is *NOT* commutative,
		// so we can *NOT* do any kind of sorting of the expressions!
		// Check if we have created the same expression before.
		if (let s = FindExistingSCEVInCache(kind, ops))
			return s;

		{
			// FIXME: there are *some* simplifications that we can do here.
			// Keep only the first instance of an operand.
			let newOps = scope List<SCEV>();
			if (scope SCEVSequentialMinMaxDeduplicatingVisitor(this, kind).Visit(ops, newOps))
				return GetSequentialMinMaxExpr(kind, newOps);
		}

		{
			// Check to see if one of the operands is of the same kind. If so, expand its
			// operands onto our operand list, and recurse to simplify.
			int idx = 0;
			bool deletedAny = false;
			while (idx < ops.Count)
			{
				if (ops[idx].mKind != kind)
				{
					++idx;
					continue;
				}
				let smme = (SCEVSequentialMinMaxExpr)ops[idx];
				ops.RemoveAt(idx);
				ops.Insert(idx, smme.mOperands);
				deletedAny = true;
			}

			if (deletedAny)
				return GetSequentialMinMaxExpr(kind, ops);
		}

		SCEV saturationPoint = null;
		CmpPredicate pred = default;
		switch (kind)
		{
		case .SequentialUMin:
			saturationPoint = GetZero(ops[0].mType);
			pred = .IULE;
		default:
			Runtime.FatalError("Not a sequential min/max type.");
		}

		for (int i = 1, int e = ops.Count; i != e; i++)
		{
			if (!IsGuaranteedNotToCauseUB(ops[i]))
				continue;
			// We can replace %x umin_seq %y with %x umin %y if either:
			//  * %y being poison implies %x is also poison.
			//  * %x cannot be the saturating value (e.g. zero for umin).
			if (ImpliesPoison(ops[i], ops[i - 1]) || IsKnownViaNonRecursiveReasoning(.INE, ops[i - 1], saturationPoint))
			{
				let seqOps = scope List<SCEV>()..AddRange(scope SCEV[](ops[i - 1], ops[i]));
				ops[i - 1] = GetMinMaxExpr(SCEVSequentialMinMaxExpr.GetEquivalentNonSequentialSCEVType(kind), seqOps);
				ops.RemoveAt(i);
				return GetSequentialMinMaxExpr(kind, ops);
			}
			// Fold %x umin_seq %y to %x if %x ule %y.
			// TODO: We might be able to prove the predicate for a later operand.
			if (IsKnownViaNonRecursiveReasoning(SameSignPredicate(pred), ops[i - 1], ops[i]))
			{
				ops.RemoveAt(i);
				return GetSequentialMinMaxExpr(kind, ops);
			}
		}

		// Okay, it looks like we really DO need an expr.  Check to see if we
		// already have one, otherwise create a new one.
		let id = SCEVKey(kind, ops);
		let existingSCEV = FindSCEV(id);
		if (existingSCEV != null)
			return existingSCEV;

		let s = Intern(new:mAlloc SCEVSequentialUMinExpr(CopyOperands(ops)));

		return s;
	}

	public SCEV GetSMaxExpr(SCEV lhs, SCEV rhs)
	{
		let ops = scope List<SCEV>()..AddRange(scope SCEV[](lhs, rhs));
		return GetSMaxExpr(ops);
	}

	public SCEV GetSMaxExpr(List<SCEV> ops)
	{
		return GetMinMaxExpr(.SMax, ops);
	}

	public SCEV GetUMaxExpr(SCEV lhs, SCEV rhs)
	{
		let ops = scope List<SCEV>()..AddRange(scope SCEV[](lhs, rhs));
		return GetUMaxExpr(ops);
	}

	public SCEV GetUMaxExpr(List<SCEV> ops)
	{
		return GetMinMaxExpr(.UMax, ops);
	}

	public SCEV GetSMinExpr(SCEV lhs, SCEV rhs)
	{
		let ops = scope List<SCEV>()..AddRange(scope SCEV[](lhs, rhs));
		return GetSMinExpr(ops);
	}

	public SCEV GetSMinExpr(List<SCEV> ops)
	{
		return GetMinMaxExpr(.SMin, ops);
	}

	public SCEV GetUMinExpr(SCEV lhs, SCEV rhs, bool sequential = false)
	{
		let ops = scope List<SCEV>()..AddRange(scope SCEV[](lhs, rhs));
		return GetUMinExpr(ops, sequential);
	}

	public SCEV GetUMinExpr(List<SCEV> ops, bool sequential = false)
	{
		return sequential ? GetSequentialMinMaxExpr(.SequentialUMin, ops) : GetMinMaxExpr(.UMin, ops);
	}

	/// Return an expression for a TypeSize.
	public SCEV GetSizeOfExpr(IRType intTy, TypeSize size)
	{
		var res = GetConstant(intTy, size);
		if (size.IsScalable)
			res = GetMulExpr(res, GetVScale(intTy));
		return res;
	}

	/// Return an expression for the alloc size of AllocTy that is type IntTy
	public SCEV GetSizeOfExpr(IRType intTy, IRType allocTy)
	{
		return GetSizeOfExpr(intTy, this.DataLayout.TypeAllocSize(allocTy));
	}

	/// Return an expression for the store size of StoreTy that is type IntTy
	public SCEV GetStoreSizeOfExpr(IRType intTy, IRType storeTy)
	{
		return GetSizeOfExpr(intTy, this.DataLayout.TypeStoreSize(storeTy));
	}

	/// Return an expression for offsetof on the given field with type IntTy
	public SCEV GetOffsetOfExpr(IRType intTy, IRType sTy, int fieldNo)
	{
		// We can bypass creating a target-independent constant expression and then
		// folding it back into a ConstantInt. This is just a compile-time
		// optimization.
		let sl = this.DataLayout.GetStructLayout(sTy);
		return GetConstant(intTy, sl.mOffsets[fieldNo]);
	}

	//
	/// Test if values of the given type are analyzable within the SCEV
	/// framework. This primarily includes integer types, and it can optionally
	/// include pointer types if the ScalarEvolution class has access to
	/// target-specific information.
	public bool IsSCEVable(IRType ty)
	{
		// Integers and pointers are always SCEVable.
		return (ty.IsInteger || ty.IsPointer);
	}

	/// Return the size in bits of the specified type, for which isSCEVable must
	/// return true.
	public uint64 GetTypeSizeInBits(IRType ty)
	{
		if (ty.IsPointer)
			return (uint64)this.DataLayout.IndexBits(ty.AddressSpace);
		return this.DataLayout.TypeSizeInBits(ty);
	}

	/// Return a type with the same bitwidth as the given type and which represents
	/// how SCEV will treat the given type, for which isSCEVable must return
	/// true. For pointer types, this is the pointer index sized integer type.
	public IRType GetEffectiveSCEVType(IRType ty)
	{
		if (ty.IsInteger)
			return ty;

		// The only other support type is pointer.
		return this.DataLayout.GetIndexType(ty);
	}

	public IRType GetWiderType(IRType t1, IRType t2)
	{
		return (GetTypeSizeInBits(t1) >= GetTypeSizeInBits(t2)) ? t1 : t2;
	}

	/// Return true if there exists a point in the program at which both
	/// A and B could be operands to the same instruction.
	/// SCEV expressions are generally assumed to correspond to instructions
	/// which could exists in IR.  In general, this requires that there exists
	/// a use point in the program where all operands dominate the use.
	///
	/// Example:
	/// loop {
	///   if
	///     loop { v1 = load @global1; }
	///   else
	///     loop { v2 = load @global2; }
	/// }
	/// No SCEV with operand V1, and v2 can exist in this program.
	public bool InstructionCouldExistWithOperands(SCEV a, SCEV b)
	{
		// For a valid use point to exist, the defining scope of one operand
		// must dominate the other.
		bool preciseA = false;
		bool preciseB = false;
		let scopeA = GetDefiningScopeBound(scope SCEV[](a), ref preciseA);
		let scopeB = GetDefiningScopeBound(scope SCEV[](b), ref preciseB);
		if (!preciseA || !preciseB)
		{
			// Can't tell.
			return false;
		}
		return scopeA == scopeB || mTree.Dominates(scopeA, scopeB) || mTree.Dominates(scopeB, scopeA);
	}

	/// Return false iff given SCEV contains a SCEVUnknown with NULL value-
	/// pointer.
	public bool CheckValidity(SCEV s)
	{
		bool containsNulls = SCEVTraversal.Contains(s, scope [&] (s) =>
			{
				let su = s as SCEVUnknown;
				return su != null && su.mValue == null;
			});

		return !containsNulls;
	}

	/// Return a SCEV corresponding to -V = -1*V
	public SCEV GetNegativeSCEV(SCEV v, SCEVFlags flags = .AnyWrap)
	{
		if (let vc = v as SCEVConstant)
			return GetConstant((ConstantInt)ConstantExpr.Neg(vc.mValue));

		var ty = v.mType;
		ty = GetEffectiveSCEVType(ty);
		return GetMulExpr(v, GetMinusOne(ty), flags);
	}

	/// Return a SCEV corresponding to ~V = -1-V
	public SCEV GetNotSCEV(SCEV v)
	{
		if (let vc = v as SCEVConstant)
			return GetConstant((ConstantInt)ConstantExpr.Not(vc.mValue));

		// Fold ~(u|s)(min|max)(~x, ~y) to (u|s)(max|min)(x, y)
		if (let mme = v as SCEVMinMaxExpr)
		{
			SCEV MatchMinMaxNegation(SCEVMinMaxExpr mme)
			{
				let matchedOperands = scope List<SCEV>();
				for (let operand in mme.mOperands)
				{
					let matched = MatchNotExpr(operand);
					if (matched == null)
						return (SCEV)null;
					matchedOperands.Add(matched);
				}
				return GetMinMaxExpr(SCEVMinMaxExpr.Negate(mme.mKind), matchedOperands);
			}
			if (let replaced = MatchMinMaxNegation(mme))
				return replaced;
		}

		var ty = v.mType;
		ty = GetEffectiveSCEVType(ty);
		return GetMinusSCEV(GetMinusOne(ty), v);
	}

	/// Compute an expression equivalent to S - getPointerBase(S).
	public SCEV RemovePointerBase(SCEV p)
	{
		if (let addRec = p as SCEVAddRecExpr)
		{
			// The base of an AddRec is the first operand.
			let ops = scope List<SCEV>()..AddRange(addRec.mOperands);
			ops[0] = RemovePointerBase(ops[0]);
			// Don't try to transfer nowrap flags for now. We could in some cases
			// (for example, if pointer operand of the AddRec is a SCEVUnknown).
			return GetAddRecExpr(ops, addRec.mLoop, .AnyWrap);
		}
		if (let add = p as SCEVAddExpr)
		{
			// The base of an Add is the pointer operand.
			let ops = scope List<SCEV>()..AddRange(add.mOperands);
			SCEV* ptrOp = null;
			for (var addOp in ref ops)
			{
				if (addOp.mType.IsPointer)
					ptrOp = &addOp;
			}
			*ptrOp = RemovePointerBase(*ptrOp);
			// Don't try to transfer nowrap flags for now. We could in some cases
			// (for example, if the pointer operand of the Add is a SCEVUnknown).
			return GetAddExpr(ops);
		}
		// Any other expression must be a pointer base.
		return GetZero(p.mType);
	}

	/// Return LHS-RHS.  Minus is represented in SCEV as A+B*-1.
	///
	/// If the LHS and RHS are pointers which don't share a common base
	/// (according to getPointerBase()), this returns a SCEVCouldNotCompute.
	/// To compute the difference between two unrelated pointers, you can
	/// explicitly convert the arguments using getPtrToIntExpr(), for pointer
	/// types that support it.
	public SCEV GetMinusSCEV(SCEV lhs, SCEV rhs, SCEVFlags flags = .AnyWrap, int depth = 0)
	{
		var lhs;
		var rhs;
		// Fast path: X - X --> 0.
		if (lhs == rhs)
			return GetZero(lhs.mType);

		// If we subtract two pointers with different pointer bases, bail.
		// Eventually, we're going to add an assertion to getMulExpr that we
		// can't multiply by a pointer.
		if (rhs.mType.IsPointer)
		{
			if (!lhs.mType.IsPointer || (GetPointerBase(lhs) != GetPointerBase(rhs)))
				return CouldNotCompute;
			lhs = RemovePointerBase(lhs);
			rhs = RemovePointerBase(rhs);
		}

		// We represent LHS - RHS as LHS + (-1)*RHS. This transformation
		// makes it so that we cannot make much use of NUW.
		SCEVFlags addFlags = .AnyWrap;
		bool rhsIsNotMinSigned = !GetSignedRangeMin(rhs).IsSignedMin;
		if (ScalarEvolution.HasFlags(flags, .NSW))
		{
			// Let M be the minimum representable signed value. Then (-1)*RHS
			// signed-wraps if and only if RHS is M. That can happen even for
			// a NSW subtraction because e.g. (-1)*M signed-wraps even though
			// -1 - M does not. So to transfer NSW from LHS - RHS to LHS +
			// (-1)*RHS, we need to prove that RHS != M.
			//
			// If LHS is non-negative and we know that LHS - RHS does not
			// signed-wrap, then RHS cannot be M. So we can rule out signed-wrap
			// either by proving that RHS > M or that LHS >= 0.
			if (rhsIsNotMinSigned || IsKnownNonNegative(lhs))
				addFlags = .NSW;
		}

		// FIXME: Find a correct way to transfer NSW to (-1)*M when LHS -
		// RHS is NSW and LHS >= 0.
		//
		// The difficulty here is that the NSW flag may have been proven
		// relative to a loop that is to be found in a recurrence in LHS and
		// not in RHS. Applying NSW to (-1)*M may then let the NSW have a
		// larger scope than intended.
		SCEVFlags negFlags = rhsIsNotMinSigned ? SCEVFlags.NSW : SCEVFlags.AnyWrap;

		return GetAddExpr(lhs, GetNegativeSCEV(rhs, negFlags), addFlags, depth);
	}

	/// Return a SCEV corresponding to a conversion of the input value to the
	/// specified type.  If the type must be extended, it is zero extended.
	public SCEV GetTruncateOrZeroExtend(SCEV v, IRType ty, int depth = 0)
	{
		let srcTy = v.mType;
		if (GetTypeSizeInBits(srcTy) == GetTypeSizeInBits(ty))
			return v;
		// No conversion
		if (GetTypeSizeInBits(srcTy) > GetTypeSizeInBits(ty))
			return GetTruncateExpr(v, ty, depth);
		return GetZeroExtendExpr(v, ty, depth);
	}

	/// Return a SCEV corresponding to a conversion of the input value to the
	/// specified type.  If the type must be extended, it is sign extended.
	public SCEV GetTruncateOrSignExtend(SCEV v, IRType ty, int depth = 0)
	{
		let srcTy = v.mType;
		if (GetTypeSizeInBits(srcTy) == GetTypeSizeInBits(ty))
			return v;
		// No conversion
		if (GetTypeSizeInBits(srcTy) > GetTypeSizeInBits(ty))
			return GetTruncateExpr(v, ty, depth);
		return GetSignExtendExpr(v, ty, depth);
	}

	/// Return a SCEV corresponding to a conversion of the input value to the
	/// specified type.  If the type must be extended, it is zero extended.  The
	/// conversion must not be narrowing.
	public SCEV GetNoopOrZeroExtend(SCEV v, IRType ty)
	{
		let srcTy = v.mType;
		if (GetTypeSizeInBits(srcTy) == GetTypeSizeInBits(ty))
			return v;
		// No conversion
		return GetZeroExtendExpr(v, ty);
	}

	/// Return a SCEV corresponding to a conversion of the input value to the
	/// specified type.  If the type must be extended, it is sign extended.  The
	/// conversion must not be narrowing.
	public SCEV GetNoopOrSignExtend(SCEV v, IRType ty)
	{
		let srcTy = v.mType;
		if (GetTypeSizeInBits(srcTy) == GetTypeSizeInBits(ty))
			return v;
		// No conversion
		return GetSignExtendExpr(v, ty);
	}

	/// Return a SCEV corresponding to a conversion of the input value to the
	/// specified type. If the type must be extended, it is extended with
	/// unspecified bits. The conversion must not be narrowing.
	public SCEV GetNoopOrAnyExtend(SCEV v, IRType ty)
	{
		let srcTy = v.mType;
		if (GetTypeSizeInBits(srcTy) == GetTypeSizeInBits(ty))
			return v;
		// No conversion
		return GetAnyExtendExpr(v, ty);
	}

	/// Return a SCEV corresponding to a conversion of the input value to the
	/// specified type.  The conversion must not be widening.
	public SCEV GetTruncateOrNoop(SCEV v, IRType ty)
	{
		let srcTy = v.mType;
		if (GetTypeSizeInBits(srcTy) == GetTypeSizeInBits(ty))
			return v;
		// No conversion
		return GetTruncateExpr(v, ty);
	}

	/// Promote the operands to the wider of the types using zero-extension, and
	/// then perform a umax operation with them.
	public SCEV GetUMaxFromMismatchedTypes(SCEV lhs, SCEV rhs)
	{
		var promotedLHS = lhs;
		var promotedRHS = rhs;

		if (GetTypeSizeInBits(lhs.mType) > GetTypeSizeInBits(rhs.mType))
			promotedRHS = GetZeroExtendExpr(rhs, lhs.mType);
		else
			promotedLHS = GetNoopOrZeroExtend(lhs, rhs.mType);

		return GetUMaxExpr(promotedLHS, promotedRHS);
	}

	/// Promote the operands to the wider of the types using zero-extension, and
	/// then perform a umin operation with them.
	public SCEV GetUMinFromMismatchedTypes(SCEV lhs, SCEV rhs, bool sequential = false)
	{
		let ops = scope List<SCEV>()..AddRange(scope SCEV[](lhs, rhs));
		return GetUMinFromMismatchedTypes(ops, sequential);
	}

	/// Promote the operands to the wider of the types using zero-extension, and
	/// then perform a umin operation with them. N-ary function.
	public SCEV GetUMinFromMismatchedTypes(List<SCEV> ops, bool sequential = false)
	{
		// Trivial case.
		if (ops.Count == 1)
			return ops[0];

		// Find the max type first.
		IRType maxType = null;
		for (let s in ops)
		{
			if (maxType != null)
				maxType = GetWiderType(maxType, s.mType);
			else
				maxType = s.mType;
		}

		// Extend all ops to max type.
		let promotedOps = scope List<SCEV>();
		for (let s in ops)
			promotedOps.Add(GetNoopOrZeroExtend(s, maxType));

		// Generate umin.
		return GetUMinExpr(promotedOps, sequential);
	}

	/// Transitively follow the chain of pointer-type operands until reaching a
	/// SCEV that does not have a single pointer operand. This returns a
	/// SCEVUnknown pointer for well-formed pointer-type expressions, but corner
	/// cases do exist.
	public SCEV GetPointerBase(SCEV v)
	{
		var v;
		// A pointer operand may evaluate to a nonpointer expression, such as null.
		if (!v.mType.IsPointer)
			return v;

		while (true)
		{
			if (let addRec = v as SCEVAddRecExpr)
				v = addRec.mOperands[0];
			else if (let add = v as SCEVAddExpr)
			{
				SCEV ptrOp = null;
				for (let addOp in add.mOperands)
				{
					if (addOp.mType.IsPointer)
						ptrOp = addOp;
				}
				v = ptrOp;
			}
			else
			{
				// Not something we can look further into.
				return v;
			}
		}
	}
}
