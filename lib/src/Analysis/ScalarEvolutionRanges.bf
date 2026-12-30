// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/ScalarEvolution.cpp (ranges of expressions)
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
	/// Helper method to assign a range to V from metadata present in the IR.
	static ConstantRange? GetRangeFromMetadata(Value v)
	{
		if (let inst = v as Instruction)
		{
			if (let md = inst.GetMetadata((int)MDKind.Range))
				return ConstantRange.GetConstantRangeFromMetadata(md);
			if (let cb = v as CallBase)
			{
				if (let range = cb.Range)
					return range;
			}
		}
		if (let a = v as Argument)
		{
			if (let range = a.Range)
				return range;
		}

		return null;
	}

	// Given a StartRange, Step and MaxBECount for an expression compute a range of
	// values that the expression can take. Initially, the expression has a value
	// from StartRange and then is changed by Step up to MaxBECount times. Signed
	// argument defines if we treat Step as signed or unsigned.
	static ConstantRange GetRangeForAffineARHelper(APInt step, ConstantRange startRange, APInt maxBECount, bool signed)
	{
		var step;
		int bitWidth = step.Width;
		// If either Step or MaxBECount is 0, then the expression won't change, and we
		// just need to return the initial range.
		if (step.IsValue(0) || maxBECount.IsValue(0))
			return startRange;

		// If we don't know anything about the initial value (i.e. StartRange is
		// FullRange), then we don't know anything about the final range either.
		// Return FullRange.
		if (startRange.IsFullSet)
			return ConstantRange.GetFull(bitWidth);

		// If Step is signed and negative, then we use its absolute value, but we also
		// note that we're moving in the opposite direction.
		bool descending = signed && step.IsNegative;

		if (signed)
		{
			// This is correct even for INT_SMIN. Let's look at i8 to illustrate this:
			// abs(INT_SMIN) = abs(-128) = abs(0x80) = -0x80 = 0x80 = 128.
			// This equations hold true due to the well-defined wrap-around behavior of
			// APInt.
			step = step.Abs();
		}

		// Check if Offset is more than full span of BitWidth. If it is, the
		// expression is guaranteed to overflow.
		if (APInt.AllOnes(startRange.BitWidth).UDiv(step).ULt(maxBECount))
			return ConstantRange.GetFull(bitWidth);

		// Offset is by how much the expression can change. Checks above guarantee no
		// overflow here.
		var offset = step * maxBECount;

		// Minimum value of the final range will match the minimal value of StartRange
		// if the expression is increasing and will be decreased by Offset otherwise.
		// Maximum value of the final range will match the maximal value of StartRange
		// if the expression is decreasing and will be increased by Offset otherwise.
		var startLower = startRange.Lower;
		var startUpper = startRange.Upper - APInt(startRange.Upper.Width, 1);
		var movedBoundary = descending ? startLower - offset : startUpper + offset;

		// It's possible that the new minimum/maximum value will fall into the initial
		// range (due to wrap around). This means that the expression can take any
		// value in this bitwidth, and we have to return full range.
		if (startRange.Contains(movedBoundary))
			return ConstantRange.GetFull(bitWidth);

		var newLower = descending ? movedBoundary : startLower;
		var newUpper = descending ? startUpper : movedBoundary;
		newUpper += APInt(newUpper.Width, 1);

		// No overflow detected, return [StartLower, StartUpper + Offset + 1) range.
		return ConstantRange.GetNonEmpty(newLower, newUpper);
	}

	/// Private helper method for the getConstantMultiple method. If \p CtxI is
	/// not nullptr, return a constant multiple valid at \p CtxI.
	public APInt GetConstantMultipleImpl(SCEV s, Instruction ctxI = null)
	{
		var ctxI;
		uint64 bitWidth = GetTypeSizeInBits(s.mType);
		APInt GetShiftedByZeros(int trailingZeros)
		{
			return (((uint64)trailingZeros) >= bitWidth) ? APInt.Zero((int)bitWidth) : APInt.OneBit((int)bitWidth, trailingZeros);
		}
		APInt GetGCDMultiple(SCEVNAryExpr n)
		{
			// The result is GCD of all operands results.
			var res = GetConstantMultiple(n.mOperands[0], ctxI);
			for (int i = 1, int end = n.mOperands.Length; i < end && !res.IsValue(1); i++)
				res = res.GreatestCommonDivisor(GetConstantMultiple(n.mOperands[i], ctxI));
			return res;
		}

		switch (s.mKind)
		{
		case .Constant:
			return ((SCEVConstant)s).mValue.mValue;
		case .PtrToInt:
			return GetConstantMultiple(((SCEVPtrToIntExpr)s).mOperands[0], ctxI);
		case .UDiv, .VScale:
			return APInt((int)bitWidth, 1);
		case .Truncate:
			// Only multiples that are a power of 2 will hold after truncation.
			let t = (SCEVTruncateExpr)s;
			int tz = GetMinTrailingZeros(t.mOperands[0], ctxI);
			return GetShiftedByZeros(tz);
		case .ZeroExtend:
			let z = (SCEVZeroExtendExpr)s;
			return GetConstantMultiple(z.mOperands[0], ctxI).ZExt((int)bitWidth);
		case .SignExtend:
			// Only multiples that are a power of 2 will hold after sext.
			let e = (SCEVSignExtendExpr)s;
			int tz = GetMinTrailingZeros(e.mOperands[0], ctxI);
			return GetShiftedByZeros(tz);
		case .Mul:
			let m = (SCEVMulExpr)s;
			if (m.HasFlag(.NUW))
			{
				// The result is the product of all operand results.
				var res = GetConstantMultiple(m.mOperands[0], ctxI);
				for (let operand in m.mOperands.Slice(1))
					res = res * GetConstantMultiple(operand, ctxI);
				return res;
			}

			// If there are no wrap guarentees, find the trailing zeros, which is the
			// sum of trailing zeros for all its operands.
			int tz = 0;
			for (let operand in m.mOperands)
				tz += GetMinTrailingZeros(operand, ctxI);
			return GetShiftedByZeros(tz);
		case .Add, .AddRec:
			let n = (SCEVNAryExpr)s;
			if (n.HasFlag(.NUW))
				return GetGCDMultiple(n);
			// Find the trailing bits, which is the minimum of its operands.
			int tz = GetMinTrailingZeros(n.mOperands[0], ctxI);
			for (let operand in n.mOperands.Slice(1))
				tz = Math.Min(tz, GetMinTrailingZeros(operand, ctxI));
			return GetShiftedByZeros(tz);
		case .UMax, .SMax, .UMin, .SMin, .SequentialUMin:
			return GetGCDMultiple((SCEVNAryExpr)s);
		case .Unknown:
			// Ask ValueTracking for known bits. SCEVUnknown only become available at
			// the point their underlying IR instruction has been defined. If CtxI was
			// not provided, use:
			// * the first instruction in the entry block if it is an argument
			// * the instruction itself otherwise.
			let u = (SCEVUnknown)s;
			if (ctxI == null)
			{
				if (u.mValue is Argument)
					ctxI = mFunc.mFirst.mFirst;
				else if (let inst = u.mValue as Instruction)
					ctxI = inst;
			}
			int known = ValueTracking.ComputeKnownBits(u.mValue, this.DataLayout, mAssumptions, ctxI, mTree).CountMinTrailingZeros;
			return GetShiftedByZeros(known);
		case .CouldNotCompute:
			Runtime.FatalError("Attempt to use a SCEVCouldNotCompute object!");
		default:
		}
		Runtime.FatalError("Unknown SCEV kind!");
	}

	/// Returns the max constant multiple of S. If \p CtxI is not nullptr, return
	/// a constant multiple valid at \p CtxI.
	public APInt GetConstantMultiple(SCEV s, Instruction ctxI = null)
	{
		var s;
		// Skip looking up and updating the cache if there is a context instruction,
		// as the result will only be valid in the specified context.
		if (ctxI != null)
			return GetConstantMultipleImpl(s, ctxI);

		if (mConstantMultipleCache.TryGetValue(s, let known))
			return known;
		let result = GetConstantMultipleImpl(s, ctxI);
		mConstantMultipleCache[s] = result;
		return result;
	}

	public APInt GetNonZeroConstantMultiple(SCEV s)
	{
		let multiple = GetConstantMultiple(s);
		return multiple.IsValue(0) ? APInt(multiple.Width, 1) : multiple;
	}

	/// Determine the minimum number of zero bits that S is guaranteed to end in
	/// (at every loop iteration).  It is, at the same time, the minimum number
	/// of times S is divisible by 2.  For example, given {4,+,8} it returns 2.
	/// If S is guaranteed to be 0, it returns the bitwidth of S.
	/// If \p CtxI is not nullptr, return a constant multiple valid at \p CtxI.
	public int GetMinTrailingZeros(SCEV s, Instruction ctxI = null)
	{
		return Math.Min(GetConstantMultiple(s, ctxI).CountTrailingZeros(), (int)GetTypeSizeInBits(s.mType));
	}

	/// Update no-wrap flags of an AddRec. This may drop the cached info about
	/// this AddRec (such as range info) in case if new flags may potentially
	/// sharpen it.
	public void SetNoWrapFlags(SCEVAddRecExpr addRec, SCEVFlags flags)
	{
		if (addRec.GetFlags(flags) != flags)
		{
			addRec.SetFlags(flags);
			mUnsignedRanges.Remove(addRec);
			mSignedRanges.Remove(addRec);
			mConstantMultipleCache.Remove(addRec);
		}
	}

	/// If the unknown expression U corresponds to a simple recurrence, return
	/// a constant range which represents the entire recurrence.  Note that
	/// *add* recurrences with loop invariant steps aren't represented by
	/// SCEVUnknowns and thus don't use this mechanism.
	public ConstantRange GetRangeForUnknownRecurrence(SCEVUnknown u)
	{
		let dl = this.DataLayout;

		int bitWidth = (int)GetTypeSizeInBits(u.mType);
		let fullSet = ConstantRange(bitWidth, true);

		// Match a simple recurrence of the form: <start, ShiftOp, Step>, and then
		// use information about the trip count to improve our available range.  Note
		// that the trip count independent cases are already handled by known bits.
		// WARNING: The definition of recurrence used here is subtly different than
		// the one used by AddRec (and thus most of this file).  Step is allowed to
		// be arbitrarily loop varying here, where AddRec allows only loop invariant
		// and other addrecs in the same loop (for non-affine addrecs).  The code
		// below intentionally handles the case where step is not loop invariant.
		let p = u.mValue as PHINode;
		if (p == null)
			return fullSet;

		// Make sure that no Phi input comes from an unreachable block. Otherwise,
		// even the values that are not available in these blocks may come from them,
		// and this leads to false-positive recurrence test.
		for (let pred in p.mParent.GetPredecessors(.. scope .()))
		{
			if (!mTree.IsReachable(pred))
				return fullSet;
		}

		Instruction bo = null;
		Value start = null;
		Value step = null;
		if (!MatchSimpleRecurrence(p, ref bo, ref start, ref step))
			return fullSet;

		// If we found a recurrence in reachable code, we must be in a loop. Note
		// that BO might be in some subloop of L, and that's completely okay.
		let l = mLI.GetLoop(p.mParent);
		if (!l.Contains(bo.mParent))
		{
			// NOTE: This bailout should be an assert instead.  However, asserting
			// the condition here exposes a case where LoopFusion is querying SCEV
			// with malformed loop information during the midst of the transform.
			// There doesn't appear to be an obvious fix, so for the moment bailout
			// until the caller issue can be fixed.  PR49566 tracks the bug.
			return fullSet;
		}

		// TODO: Extend to other opcodes such as mul, and div
		switch (bo.mOpcode)
		{
		case .AShr, .LShr, .Shl:
			break;
		default:
			return fullSet;
		}

		if (bo.GetOperand(0) != p)
		{
			// TODO: Handle the power function forms some day.
			return fullSet;
		}

		int tc = GetSmallConstantMaxTripCount(l);
		if (tc == 0 || tc >= bitWidth)
			return fullSet;

		let knownStart = ValueTracking.ComputeKnownBits(start, dl, mAssumptions, null, mTree);
		let knownStep = ValueTracking.ComputeKnownBits(step, dl, mAssumptions, null, mTree);

		// Compute total shift amount, being careful of overflow and bitwidths.
		let maxShiftAmt = knownStep.MaxValue;
		let tcap = APInt(bitWidth, (uint64)(tc - 1));
		bool overflow = false;
		let totalShift = maxShiftAmt.UMulOv(tcap, out overflow);
		if (overflow)
			return fullSet;

		switch (bo.mOpcode)
		{
		case .AShr:
			// For each ashr, three cases:
			//   shift = 0 => unchanged value
			//   saturation => 0 or -1
			//   other => a value closer to zero (of the same sign)
			// Thus, the end value is closer to zero than the start.
			let knownEnd = KnownBits.AShr(knownStart, KnownBits.MakeConstant(totalShift));
			if (knownStart.IsNonNegative)
			{
				// Analogous to lshr (simply not yet canonicalized)
				return ConstantRange.GetNonEmpty(knownEnd.MinValue, knownStart.MaxValue + APInt(knownStart.MaxValue.Width, 1));
			}
			if (knownStart.IsNegative)
			{
				// End >=u Start && End <=s Start
				return ConstantRange.GetNonEmpty(knownStart.MinValue, knownEnd.MaxValue + APInt(knownEnd.MaxValue.Width, 1));
			}
		case .LShr:
			// For each lshr, three cases:
			//   shift = 0 => unchanged value
			//   saturation => 0
			//   other => a smaller positive number
			// Thus, the low end of the unsigned range is the last value produced.
			let knownEnd = KnownBits.LShr(knownStart, KnownBits.MakeConstant(totalShift));
			return ConstantRange.GetNonEmpty(knownEnd.MinValue, knownStart.MaxValue + APInt(knownStart.MaxValue.Width, 1));
		case .Shl:
			// Iff no bits are shifted out, value increases on every shift.
			let knownEnd = KnownBits.Shl(knownStart, KnownBits.MakeConstant(totalShift));
			if (totalShift.ULt((uint64)knownStart.CountMinLeadingZeros))
				return ConstantRange(knownStart.MinValue, knownEnd.MaxValue + APInt(knownEnd.MaxValue.Width, 1));
		default:
			Runtime.FatalError("filtered out above");
		}
		return fullSet;
	}

	/// Determine the range for a particular SCEV, but evaluates ranges for
	/// operands iteratively first.
	public ConstantRange GetRangeRefIter(SCEV s, RangeSignHint signHint)
	{
		let cache = (signHint == .Unsigned) ? mUnsignedRanges : mSignedRanges;
		let workList = scope List<SCEV>();
		let seen = scope HashSet<SCEV>();

		// Add Expr to the worklist, if Expr is either an N-ary expression or a
		// SCEVUnknown PHI node.
		void AddToWorklist(SCEV expr)
		{
			if (!seen.Add(expr))
				return;
			if (cache.ContainsKey(expr))
				return;
			switch (expr.mKind)
			{
			case .Unknown:
				if (!(((SCEVUnknown)expr).mValue is PHINode))
					break;
				fallthrough;
			case .Constant, .VScale, .Truncate, .ZeroExtend, .SignExtend, .PtrToInt, .Add, .Mul, .UDiv, .AddRec, .UMax, .SMax, .UMin, .SMin,
				.SequentialUMin:
				workList.Add(expr);
			case .CouldNotCompute:
				Runtime.FatalError("Attempt to use a SCEVCouldNotCompute object!");
			default:
			}
		}
		AddToWorklist(s);

		// Build worklist by queuing operands of N-ary expressions and phi nodes.
		for (int i = 0; i != workList.Count; i++)
		{
			let p = workList[i];
			let unknownS = p as SCEVUnknown;
			// If it is not a `SCEVUnknown`, just recurse into operands.
			if (unknownS == null)
			{
				for (let op in p.mOperands)
					AddToWorklist(op);
				continue;
			}
			// `SCEVUnknown`'s require special treatment.
			if (let p = unknownS.mValue as PHINode)
			{
				if (!mPendingPhiRangesIter.Add(p))
					continue;
				for (int op = p.NumIncoming - 1; op >= 0; op--)
					AddToWorklist(GetSCEV(p.GetIncomingValue(op)));
			}
		}

		if (!workList.IsEmpty)
		{
			// Use getRangeRef to compute ranges for items in the worklist in reverse
			// order. This will force ranges for earlier operands to be computed before
			// their users in most cases.
			for (int i = workList.Count - 1; i > 0; i--)
			{
				let p = workList[i];
				GetRangeRef(p, signHint);

				if (let unknownS = p as SCEVUnknown)
				{
					if (let p = unknownS.mValue as PHINode)
						mPendingPhiRangesIter.Remove(p);
				}
			}
		}

		return GetRangeRef(s, signHint, 0);
	}

	/// Determine the range for a particular SCEV.  If SignHint is
	/// HINT_RANGE_UNSIGNED (resp. HINT_RANGE_SIGNED) then getRange prefers ranges
	/// with a "cleaner" unsigned (resp. signed) representation.
	public ConstantRange GetRangeRef(SCEV s, RangeSignHint signHint, int depth = 0)
	{
		let cache = (signHint == .Unsigned) ? mUnsignedRanges : mSignedRanges;
		ConstantRange.PreferredRangeType rangeType = (signHint == .Unsigned) ? .Unsigned : .Signed;

		// See if we've computed this range already.
		if (cache.TryGetValue(s, let known))
			return known;

		if (let c = s as SCEVConstant)
			return SetRange(c, signHint, ConstantRange(c.mValue.mValue));

		// Switch to iteratively computing the range for S, if it is part of a deeply
		// nested expression.
		if (depth > mRangeIterThreshold)
			return GetRangeRefIter(s, signHint);

		int bitWidth = (int)GetTypeSizeInBits(s.mType);
		var conservativeResult = ConstantRange(bitWidth, true);

		// If the value has known zeros, the maximum value will have those known zeros
		// as well.
		if (signHint == .Unsigned)
		{
			let multiple = GetNonZeroConstantMultiple(s);
			let remainder = APInt.AllOnes(bitWidth).URem(multiple);
			if (!remainder.IsZero)
				conservativeResult = ConstantRange(APInt.Zero(bitWidth),
					(APInt.AllOnes(bitWidth) - remainder) + APInt((APInt.AllOnes(bitWidth) - remainder).Width, 1));
		}
		else
		{
			int tz = GetMinTrailingZeros(s);
			if (tz != 0)
				conservativeResult = ConstantRange(APInt.SignedMin(bitWidth),
					APInt.SignedMax(bitWidth).AShr(tz).Shl(tz) + APInt(APInt.SignedMax(bitWidth).AShr(tz).Shl(tz).Width, 1));
		}

		switch (s.mKind)
		{
		case .Constant:
			Runtime.FatalError("Already handled above.");
		case .VScale:
			return SetRange(s, signHint, GetVScaleRange(mFunc, bitWidth));
		case .Truncate:
			let trunc = (SCEVTruncateExpr)s;
			let x = GetRangeRef(trunc.mOperands[0], signHint, depth + 1);
			return SetRange(trunc, signHint, conservativeResult.IntersectWith(x.Truncate(bitWidth), rangeType));
		case .ZeroExtend:
			let zExt = (SCEVZeroExtendExpr)s;
			let x = GetRangeRef(zExt.mOperands[0], signHint, depth + 1);
			return SetRange(zExt, signHint, conservativeResult.IntersectWith(x.ZeroExtend(bitWidth), rangeType));
		case .SignExtend:
			let sExt = (SCEVSignExtendExpr)s;
			let x = GetRangeRef(sExt.mOperands[0], signHint, depth + 1);
			return SetRange(sExt, signHint, conservativeResult.IntersectWith(x.SignExtend(bitWidth), rangeType));
		case .PtrToInt:
			let ptrToInt = (SCEVPtrToIntExpr)s;
			let x = GetRangeRef(ptrToInt.mOperands[0], signHint, depth + 1);
			return SetRange(ptrToInt, signHint, x);
		case .Add:
			let add = (SCEVAddExpr)s;
			// Check if this is a URem pattern: A - (A / B) * B, which is always < B.
			SCEV uRemLHS = null;
			SCEV uRemRHS = null;
			if (signHint == .Unsigned && Match(s, m_scev_URem(m_SCEV(ref uRemLHS), m_SCEV(ref uRemRHS), this)))
			{
				let lhsRange = GetRangeRef(uRemLHS, signHint, depth + 1);
				let rhsRange = GetRangeRef(uRemRHS, signHint, depth + 1);
				conservativeResult = conservativeResult.IntersectWith(lhsRange.URem(rhsRange), rangeType);
			}
			var x = GetRangeRef(add.mOperands[0], signHint, depth + 1);
			InstFlags wrapType = InstFlags.None;
			if (add.HasFlag(.NSW))
				wrapType |= InstFlags.NSW;
			if (add.HasFlag(.NUW))
				wrapType |= InstFlags.NUW;
			for (let op in add.mOperands.Slice(1))
				x = x.AddWithNoWrap(GetRangeRef(op, signHint, depth + 1), wrapType, rangeType);
			return SetRange(add, signHint, conservativeResult.IntersectWith(x, rangeType));
		case .Mul:
			let mul = (SCEVMulExpr)s;
			var x = GetRangeRef(mul.mOperands[0], signHint, depth + 1);
			for (let op in mul.mOperands.Slice(1))
				x = x.Multiply(GetRangeRef(op, signHint, depth + 1));
			return SetRange(mul, signHint, conservativeResult.IntersectWith(x, rangeType));
		case .UDiv:
			let uDiv = (SCEVUDivExpr)s;
			let x = GetRangeRef(uDiv.mOperands[0], signHint, depth + 1);
			let y = GetRangeRef(uDiv.mOperands[1], signHint, depth + 1);
			return SetRange(uDiv, signHint, conservativeResult.IntersectWith(x.UDiv(y), rangeType));
		case .AddRec:
			let addRec = (SCEVAddRecExpr)s;
			// If there's no unsigned wrap, the value will never be less than its
			// initial value.
			if (addRec.HasFlag(.NUW))
			{
				let unsignedMinValue = GetUnsignedRangeMin(addRec.mOperands[0]);
				if (!unsignedMinValue.IsZero)
					conservativeResult = conservativeResult.IntersectWith(ConstantRange(unsignedMinValue, APInt(bitWidth, 0)), rangeType);
			}

			// If there's no signed wrap, and all the operands except initial value have
			// the same sign or zero, the value won't ever be:
			// 1: smaller than initial value if operands are non negative,
			// 2: bigger than initial value if operands are non positive.
			// For both cases, value can not cross signed min/max boundary.
			if (addRec.HasFlag(.NSW))
			{
				bool allNonNeg = true;
				bool allNonPos = true;
				for (int i = 1, int e = addRec.mOperands.Length; i != e; i++)
				{
					if (!IsKnownNonNegative(addRec.mOperands[i]))
						allNonNeg = false;
					if (!IsKnownNonPositive(addRec.mOperands[i]))
						allNonPos = false;
				}
				if (allNonNeg)
					conservativeResult = conservativeResult.IntersectWith(ConstantRange.GetNonEmpty(GetSignedRangeMin(addRec.mOperands[0]),
						APInt.SignedMin(bitWidth)), rangeType);
				else if (allNonPos)
					conservativeResult = conservativeResult.IntersectWith(ConstantRange.GetNonEmpty(APInt.SignedMin(bitWidth),
						GetSignedRangeMax(addRec.mOperands[0]) + APInt(GetSignedRangeMax(addRec.mOperands[0]).Width, 1)), rangeType);
			}

			// TODO: non-affine addrec
			if (addRec.IsAffine)
			{
				let maxBEScev = GetConstantMaxBackedgeTakenCount(addRec.mLoop);
				if (!(maxBEScev is SCEVCouldNotCompute))
				{
					var maxBECount = ((SCEVConstant)maxBEScev).mValue.mValue;

					// Adjust MaxBECount to the same bitwidth as AddRec. We can truncate if
					// MaxBECount's active bits are all <= AddRec's bit width.
					if (maxBECount.Width > bitWidth && maxBECount.ActiveBits <= bitWidth)
						maxBECount = maxBECount.Trunc(bitWidth);
					else if (maxBECount.Width < bitWidth)
						maxBECount = maxBECount.ZExt(bitWidth);

					if (maxBECount.Width == bitWidth)
					{
						let rangeFromAffine = GetRangeForAffineAR(addRec.mOperands[0], addRec.GetStepRecurrence(this), maxBECount);
						conservativeResult = conservativeResult.IntersectWith(rangeFromAffine, rangeType);

						let rangeFromFactoring = GetRangeViaFactoring(addRec.mOperands[0], addRec.GetStepRecurrence(this), maxBECount);
						conservativeResult = conservativeResult.IntersectWith(rangeFromFactoring, rangeType);
					}
				}
			}

			return SetRange(addRec, signHint, conservativeResult);
		case .UMax, .SMax, .UMin, .SMin, .SequentialUMin:
			IntrinsicID id;
			switch (s.mKind)
			{
			case .UMax:
				id = IntrinsicID.Umax;
			case .SMax:
				id = IntrinsicID.Smax;
			case .UMin, .SequentialUMin:
				id = IntrinsicID.Umin;
			case .SMin:
				id = IntrinsicID.Smin;
			default:
				Runtime.FatalError("Unknown SCEVMinMaxExpr/SCEVSequentialMinMaxExpr.");
			}

			let nAry = (SCEVNAryExpr)s;
			var x = GetRangeRef(nAry.mOperands[0], signHint, depth + 1);
			for (int i = 1, int e = nAry.mOperands.Length; i != e; i++)
				x = ConstantRange.Intrinsic(id, scope ConstantRange[](x, GetRangeRef(nAry.mOperands[i], signHint, depth + 1)));
			return SetRange(s, signHint, conservativeResult.IntersectWith(x, rangeType));
		case .Unknown:
			let u = (SCEVUnknown)s;
			let v = u.mValue;

			// Check if the IR explicitly contains !range metadata.
			ConstantRange? mdRange = GetRangeFromMetadata(v);
			if (mdRange.HasValue)
				conservativeResult = conservativeResult.IntersectWith(mdRange.Value, rangeType);

			// Use facts about recurrences in the underlying IR.  Note that add
			// recurrences are AddRecExprs and thus don't hit this path.  This
			// primarily handles shift recurrences.
			let cr = GetRangeForUnknownRecurrence(u);
			conservativeResult = conservativeResult.IntersectWith(cr);

			// See if ValueTracking can give us a useful range.
			let dl = this.DataLayout;
			var known = ValueTracking.ComputeKnownBits(v, dl, mAssumptions, null, mTree);
			if (known.BitWidth != bitWidth)
				known = known.ZExtOrTrunc(bitWidth);

			// ValueTracking may be able to compute a tighter result for the number of
			// sign bits than for the value of those sign bits.
			int ns = ValueTracking.ComputeNumSignBits(v, dl, mAssumptions, null, mTree);
			if (u.mType.IsPointer)
			{
				// If the pointer size is larger than the index size type, this can cause
				// NS to be larger than BitWidth. So compensate for this.
				int ptrSize = dl.PointerBits(u.mType.AddressSpace);
				int ptrIdxDiff = ptrSize - bitWidth;
				if (ptrIdxDiff > 0 && ptrSize > bitWidth && (ns > ((int)ptrIdxDiff)))
					ns -= ptrIdxDiff;
				// Upstream shifts by too much in this case. The known bits may all be outside of the index.
				if (ns > bitWidth)
					ns = 1;
			}

			if (ns > 1)
			{
				// If we know any of the sign bits, we know all of the sign bits.
				if (!known.mZero.GetHiBits(ns).IsZero)
					known.mZero.SetHighBits(ns);
				if (!known.mOne.GetHiBits(ns).IsZero)
					known.mOne.SetHighBits(ns);
			}

			if (known.MinValue != (known.MaxValue + APInt(known.MaxValue.Width, 1)))
				conservativeResult = conservativeResult.IntersectWith(ConstantRange(known.MinValue, known.MaxValue + APInt(known.MaxValue.Width, 1)),
					rangeType);
			if (ns > 1)
				conservativeResult = conservativeResult.IntersectWith(ConstantRange(APInt.SignedMin(bitWidth).AShr(ns - 1),
					APInt.SignedMax(bitWidth).AShr(ns - 1) + APInt(APInt.SignedMax(bitWidth).AShr(ns - 1).Width, 1)), rangeType);

			if (u.mType.IsPointer && signHint == .Unsigned)
			{
				// Strengthen the range if the underlying IR value is a
				// global/alloca/heap allocation using the size of the object.
				uint64 derefBytes = v.GetDereferenceableBytes(dl, ?);
				if (derefBytes > 1 && (bitWidth >= 64 || (derefBytes >> bitWidth) == 0))
				{
					// The highest address the object can start is DerefBytes bytes before
					// the end (unsigned max value). If this value is not a multiple of the
					// alignment, the last possible start value is the next lowest multiple
					// of the alignment. Note: The computations below cannot overflow,
					// because if they would there's no possible start address for the
					// object.
					var maxVal = APInt.AllOnes(bitWidth) - APInt(bitWidth, derefBytes);
					uint64 align = u.mValue.GetPointerAlignment(dl);
					uint64 rem = maxVal.URem(APInt(bitWidth, align)).ZExtValue;
					maxVal -= APInt(bitWidth, rem);
					var minVal = APInt.Zero(bitWidth);
					if (ValueTracking.IsKnownNonZero(v, SimplifyQuery(dl)))
						minVal = APInt(bitWidth, align);
					conservativeResult = conservativeResult.IntersectWith(ConstantRange.GetNonEmpty(minVal, maxVal + APInt(maxVal.Width, 1)),
						rangeType);
				}
			}

			// A range of Phi is a subset of union of all ranges of its input.
			if (let phi = v as PHINode)
			{
				// Make sure that we do not run over cycled Phis.
				if (mPendingPhiRanges.Add(phi))
				{
					var rangeFromOps = ConstantRange(bitWidth, false);

					for (let op in phi.OperandUses)
					{
						let opRange = GetRangeRef(GetSCEV(op.mValue), signHint, depth + 1);
						rangeFromOps = rangeFromOps.UnionWith(opRange);
						// No point to continue if we already have a full set.
						if (rangeFromOps.IsFullSet)
							break;
					}
					conservativeResult = conservativeResult.IntersectWith(rangeFromOps, rangeType);
					bool erased = mPendingPhiRanges.Remove(phi);
				}
			}

			// vscale can't be equal to zero
			if (let ii = AsIntrinsicInst(v))
			{
				if (ii.IntrinsicID == .Vscale)
				{
					let disallowed = ConstantRange(APInt.Zero(bitWidth));
					conservativeResult = conservativeResult.Difference(disallowed);
				}
			}

			return SetRange(u, signHint, conservativeResult);
		case .CouldNotCompute:
			Runtime.FatalError("Attempt to use a SCEVCouldNotCompute object!");
		default:
		}

		return SetRange(s, signHint, conservativeResult);
	}

	/// Determines the range for the affine SCEVAddRecExpr {\p Start,+,\p Step}.
	/// Helper for \c getRange.
	public ConstantRange GetRangeForAffineAR(SCEV start, SCEV step, APInt maxBECount)
	{
		// First, consider step signed.
		let startSRange = GetSignedRange(start);
		let stepSRange = GetSignedRange(step);

		// If Step can be both positive and negative, we need to find ranges for the
		// maximum absolute step values in both directions and union them.
		var sr = GetRangeForAffineARHelper(stepSRange.SignedMin, startSRange, maxBECount, true);
		sr = sr.UnionWith(GetRangeForAffineARHelper(stepSRange.SignedMax, startSRange, maxBECount, true));

		// Next, consider step unsigned.
		let ur = GetRangeForAffineARHelper(GetUnsignedRangeMax(step), GetUnsignedRange(start), maxBECount, false);

		// Finally, intersect signed and unsigned ranges.
		return sr.IntersectWith(ur, .Smallest);
	}

	/// Determines the range for the affine non-self-wrapping SCEVAddRecExpr {\p
	/// Start,+,\p Step}<nw>.
	public ConstantRange GetRangeForAffineNoSelfWrappingAR(SCEVAddRecExpr addRec, SCEV maxBECount, int bitWidth, RangeSignHint signHint)
	{
		var maxBECount;
		bool isSigned = signHint == .Signed;
		let step = addRec.GetStepRecurrence(this);
		// Only deal with constant step to save compile time.
		if (!(step is SCEVConstant))
			return ConstantRange.GetFull(bitWidth);
		// Let's make sure that we can prove that we do not self-wrap during
		// MaxBECount iterations. We need this because MaxBECount is a maximum
		// iteration count estimate, and we might infer nw from some exit for which we
		// do not know max exit count (or any other side reasoning).
		// TODO: Turn into assert at some point.
		if (GetTypeSizeInBits(maxBECount.mType) > GetTypeSizeInBits(addRec.mType))
			return ConstantRange.GetFull(bitWidth);
		maxBECount = GetNoopOrZeroExtend(maxBECount, addRec.mType);
		let rangeWidth = GetMinusOne(addRec.mType);
		let stepAbs = GetUMinExpr(step, GetNegativeSCEV(step));
		let maxItersWithoutWrap = GetUDivExpr(rangeWidth, stepAbs);
		if (!IsKnownPredicateViaConstantRanges(.IULE, maxBECount, maxItersWithoutWrap))
			return ConstantRange.GetFull(bitWidth);

		CmpPredicate lePred = isSigned ? CmpPredicate.ISLE : CmpPredicate.IULE;
		CmpPredicate gePred = isSigned ? CmpPredicate.ISGE : CmpPredicate.IUGE;
		let end = addRec.EvaluateAtIteration(maxBECount, this);

		// We know that there is no self-wrap. Let's take Start and End values and
		// look at all intermediate values V1, V2, ..., Vn that IndVar takes during
		// the iteration. They either lie inside the range [Min(Start, End),
		// Max(Start, End)] or outside it:
		//
		// Case 1:   RangeMin    ...    Start V1 ... VN End ...           RangeMax;
		// Case 2:   RangeMin Vk ... V1 Start    ...    End Vn ... Vk + 1 RangeMax;
		//
		// No self wrap flag guarantees that the intermediate values cannot be BOTH
		// outside and inside the range [Min(Start, End), Max(Start, End)]. Using that
		// knowledge, let's try to prove that we are dealing with Case 1. It is so if
		// Start <= End and step is positive, or Start >= End and step is negative.
		let start = ApplyLoopGuards(addRec.mOperands[0], addRec.mLoop);
		let startRange = GetRangeRef(start, signHint);
		let endRange = GetRangeRef(end, signHint);
		let rangeBetween = startRange.UnionWith(endRange);
		// If they already cover full iteration space, we will know nothing useful
		// even if we prove what we want to prove.
		if (rangeBetween.IsFullSet)
			return rangeBetween;
		// Only deal with ranges that do not wrap (i.e. RangeMin < RangeMax).
		bool isWrappedSet = isSigned ? rangeBetween.IsSignWrappedSet : rangeBetween.IsWrappedSet;
		if (isWrappedSet)
			return ConstantRange.GetFull(bitWidth);

		if (IsKnownPositive(step) && IsKnownPredicateViaConstantRanges(SameSignPredicate(lePred), start, end))
			return rangeBetween;
		if (IsKnownNegative(step) && IsKnownPredicateViaConstantRanges(SameSignPredicate(gePred), start, end))
			return rangeBetween;
		return ConstantRange.GetFull(bitWidth);
	}

	/// A choice between two constants, possibly with a cast and an offset around it.
	struct SelectPattern
	{
		/// Null if the expression has a different form.
		public Value mCondition;
		public APInt mTrueValue;
		public APInt mFalseValue;

		public this(int bitWidth, SCEV expr)
		{
			var s = expr;
			mCondition = null;
			mTrueValue = default;
			mFalseValue = default;

			// Peel off a constant offset. In the future we could consider being smarter here and handle {Start+Step,+,Step} too.
			var offset = APInt(bitWidth, 0);
			SCEVPatternMatch.Match(s, m_scev_Add(m_scev_APInt(ref offset), m_SCEV(ref s)));

			// Peel off a cast operation
			SCEVKind? castOp = null;
			if (s is SCEVIntegralCastExpr)
			{
				castOp = s.mKind;
				s = s.mOperands[0];
			}

			let unknown = s as SCEVUnknown;
			Value condition = null;
			if (unknown == null ||
				!PatternMatch.Match(unknown.mValue, m_Select(m_Value(ref condition), m_APInt(ref mTrueValue), m_APInt(ref mFalseValue))))
				return;
			mCondition = condition;

			// Re-apply the cast we peeled off earlier
			if (castOp.HasValue)
			{
				switch (castOp.Value)
				{
				case .Truncate:
					mTrueValue = mTrueValue.Trunc(bitWidth);
					mFalseValue = mFalseValue.Trunc(bitWidth);
				case .ZeroExtend:
					mTrueValue = mTrueValue.ZExt(bitWidth);
					mFalseValue = mFalseValue.ZExt(bitWidth);
				default:
					mTrueValue = mTrueValue.SExt(bitWidth);
					mFalseValue = mFalseValue.SExt(bitWidth);
				}
			}
			// Re-apply the constant offset we peeled off earlier
			mTrueValue += offset;
			mFalseValue += offset;
		}

		public bool IsRecognized => mCondition != null;
	}

	/// Try to compute a range for the affine SCEVAddRecExpr {\p Start,+,\p
	/// Step} by "factoring out" a ternary expression from the add recurrence.
	/// Helper called by \c getRange.
	public ConstantRange GetRangeViaFactoring(SCEV start, SCEV step, APInt maxBECount)
	{
		//    RangeOf({C?A:B,+,C?P:Q}) == RangeOf(C?{A,+,P}:{B,+,Q})
		// == RangeOf({A,+,P}) union RangeOf({B,+,Q})
		int bitWidth = maxBECount.Width;

		var startPattern = SelectPattern(bitWidth, start);
		if (!startPattern.IsRecognized)
			return ConstantRange.GetFull(bitWidth);

		var stepPattern = SelectPattern(bitWidth, step);
		if (!stepPattern.IsRecognized)
			return ConstantRange.GetFull(bitWidth);

		if (startPattern.mCondition != stepPattern.mCondition)
		{
			// We don't handle this case today; but we could, by considering four
			// possibilities below instead of two. I'm not sure if there are cases where
			// that will help over what getRange already does, though.
			return ConstantRange.GetFull(bitWidth);
		}

		// NB! Calling ScalarEvolution::getConstant is fine, but we should not try to
		// construct arbitrary general SCEV expressions here.  This function is called
		// from deep in the call stack, and calling getSCEV (on a sext instruction,
		// say) can end up caching a suboptimal value.
		// FIXME: without the explicit `this` receiver below, MSVC errors out with
		// C2352 and C2512 (otherwise it isn't needed).
		let trueStart = GetConstant(startPattern.mTrueValue);
		let trueStep = GetConstant(stepPattern.mTrueValue);
		let falseStart = GetConstant(startPattern.mFalseValue);
		let falseStep = GetConstant(stepPattern.mFalseValue);

		let trueRange = GetRangeForAffineAR(trueStart, trueStep, maxBECount);
		let falseRange = GetRangeForAffineAR(falseStart, falseStep, maxBECount);

		return trueRange.UnionWith(falseRange);
	}
}
