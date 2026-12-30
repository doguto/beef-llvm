// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/InstCombine/InstCombineShifts.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.Analysis.ValueTracking;
using static BeefLLVM.Analysis.VectorUtils;
using static BeefLLVM.IR.Algorithms;
using static BeefLLVM.IR.GepTypes;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.InstCombine;

extension InstCombiner
{
	public static bool CanTryToConstantAddTwoShiftAmounts(Value sh0, Value shAmt0, Value sh1, Value shAmt1)
	{
		// We have two shift amounts from two different shifts. The types of those
		// shift amounts may not match. If that's the case let's bailout now..
		if (shAmt0.mType != shAmt1.mType)
			return false;

		// As input, we have the following pattern:
		//   Sh0 (Sh1 X, Q), K
		// We want to rewrite that as:
		//   Sh x, (Q+K)  iff (Q+K) u< bitwidth(x)
		// While we know that originally (Q+K) would not overflow
		// (because  2 * (N-1) u<= iN -1), we have looked past extensions of
		// shift amounts. so it may now overflow in smaller bitwidth.
		// To ensure that does not happen, we need to ensure that the total maximal
		// shift amount is still representable in that smaller bit width.
		int maximalPossibleTotalShiftAmount = (sh0.mType.ScalarSizeInBits - 1) + (sh1.mType.ScalarSizeInBits - 1);
		let maximalRepresentableShiftAmount = APInt.AllOnes(shAmt0.mType.ScalarSizeInBits);
		return maximalRepresentableShiftAmount.UGe((uint64)maximalPossibleTotalShiftAmount);
	}

	// If we have some pattern that leaves only some low bits set, and then performs
	// left-shift of those bits, if none of the bits that are left after the final
	// shift are modified by the mask, we can omit the mask.
	//
	// There are many variants to this pattern:
	//   a)  (x & ((1 << MaskShAmt) - 1)) << ShiftShAmt
	//   b)  (x & (~(-1 << MaskShAmt))) << ShiftShAmt
	//   c)  (x & (-1 l>> MaskShAmt)) << ShiftShAmt
	//   d)  (x & ((-1 << MaskShAmt) l>> MaskShAmt)) << ShiftShAmt
	//   e)  ((x << MaskShAmt) l>> MaskShAmt) << ShiftShAmt
	//   f)  ((x << MaskShAmt) a>> MaskShAmt) << ShiftShAmt
	// All these patterns can be simplified to just:
	//   x << ShiftShAmt
	// iff:
	//   a,b)     (MaskShAmt+ShiftShAmt) u>= bitwidth(x)
	//   c,d,e,f) (ShiftShAmt-MaskShAmt) s>= 0 (i.e. ShiftShAmt u>= MaskShAmt)
	static Instruction DropRedundantMaskingOfLeftShiftInput(Instruction outerShift, SimplifyQuery q, FoldingBuilder builder)
	{
		Value masked = null;
		Value shiftShAmt = null;
		Match(outerShift, m_Shift(m_Value(ref masked), m_ZExtOrSelf(m_Value(ref shiftShAmt))));

		// *If* there is a truncation between an outer shift and a possibly-mask,
		// then said truncation *must* be one-use, else we can't perform the fold.
		Value trunc = null;
		if (Match(masked, m_CombineAnd(m_Trunc(m_Value(ref masked)), m_Value(ref trunc))) && !trunc.HasOneUse)
			return null;

		let narrowestTy = outerShift.mType;
		let widestTy = masked.mType;
		bool hadTrunc = widestTy != narrowestTy;

		// The mask must be computed in a type twice as wide to ensure
		// that no bits are lost if the sum-of-shifts is wider than the base type.
		let extendedTy = widestTy.ExtendedType;

		Value maskShAmt = null;

		// ((1 << MaskShAmt) - 1)
		var maskA = m_Add(m_Shl(m_One(), m_Value(ref maskShAmt)), m_AllOnes());
		// (~(-1 << maskNbits))
		var maskB = m_Not(m_Shl(m_AllOnes(), m_Value(ref maskShAmt)));
		// (-1 l>> MaskShAmt)
		var maskC = m_LShr(m_AllOnes(), m_Value(ref maskShAmt));
		// ((-1 << MaskShAmt) l>> MaskShAmt)
		var maskD = m_LShr(m_Shl(m_AllOnes(), m_Value(ref maskShAmt)), m_Deferred(ref maskShAmt));

		Value x = null;
		Constant newMask = null;

		if (Match(masked, m_c_And(m_CombineOr(maskA, maskB), m_Value(ref x))))
		{
			// Peek through an optional zext of the shift amount.
			Match(maskShAmt, m_ZExtOrSelf(m_Value(ref maskShAmt)));

			// Verify that it would be safe to try to add those two shift amounts.
			if (!CanTryToConstantAddTwoShiftAmounts(outerShift, shiftShAmt, masked, maskShAmt))
				return null;

			// Can we simplify (MaskShAmt+ShiftShAmt) ?
			var sumOfShAmts = InstructionSimplify.SimplifyAddInst(maskShAmt, shiftShAmt, false, false, q) as Constant;
			if (sumOfShAmts == null)
				return null;

			// Did not simplify.
			// In this pattern SumOfShAmts correlates with the number of low bits
			// that shall remain in the root value (OuterShift).
			// An extend of an undef value becomes zero because the high bits are never
			// completely unknown. Replace the `undef` shift amounts with final
			// shift bitwidth to ensure that the value remains undef when creating the
			// subsequent shift op.
			sumOfShAmts = Constant.ReplaceUndefsWith(sumOfShAmts, ConstantInt.Get(sumOfShAmts.mType.ScalarType, (uint64)extendedTy.ScalarSizeInBits));
			let extendedSumOfShAmts = ConstantFolding.ConstantFoldCastOperand(.ZExt, sumOfShAmts, extendedTy, q.mLayout);
			if (extendedSumOfShAmts == null)
				return null;

			// And compute the mask as usual: ~(-1 << (SumOfShAmts))
			let extendedAllOnes = Constant.AllOnesValue(extendedTy);
			let extendedInvertedMask = ConstantFolding.ConstantFoldBinaryOpOperands(.Shl, extendedAllOnes, extendedSumOfShAmts, q.mLayout);
			if (extendedInvertedMask == null)
				return null;

			newMask = ConstantExpr.Not(extendedInvertedMask);
		}
		else if (Match(masked, m_c_And(m_CombineOr(maskC, maskD), m_Value(ref x))) ||
			Match(masked, m_Shr(m_Shl(m_Value(ref x), m_Value(ref maskShAmt)), m_Deferred(ref maskShAmt))))
		{
			// Peek through an optional zext of the shift amount.
			Match(maskShAmt, m_ZExtOrSelf(m_Value(ref maskShAmt)));

			// Verify that it would be safe to try to add those two shift amounts.
			if (!CanTryToConstantAddTwoShiftAmounts(outerShift, shiftShAmt, masked, maskShAmt))
				return null;

			// Can we simplify (ShiftShAmt-MaskShAmt) ?
			var shAmtsDiff = InstructionSimplify.SimplifySubInst(shiftShAmt, maskShAmt, false, false, q) as Constant;
			if (shAmtsDiff == null)
				return null;

			// Did not simplify.
			// In this pattern ShAmtsDiff correlates with the number of high bits that
			// shall be unset in the root value (OuterShift).
			// An extend of an undef value becomes zero because the high bits are never
			// completely unknown. Replace the `undef` shift amounts with negated
			// bitwidth of innermost shift to ensure that the value remains undef when
			// creating the subsequent shift op.
			int widestTyBitWidth = widestTy.ScalarSizeInBits;
			shAmtsDiff = Constant.ReplaceUndefsWith(shAmtsDiff, ConstantInt.GetSigned(shAmtsDiff.mType.ScalarType, -((int)widestTyBitWidth)));
			let extendedNumHighBitsToClear =
				ConstantFolding.ConstantFoldCastOperand(.ZExt,
				ConstantExpr.Sub(ConstantInt.Get(shAmtsDiff.mType, (uint64)widestTyBitWidth, false), shAmtsDiff), extendedTy, q.mLayout);
			if (extendedNumHighBitsToClear == null)
				return null;

			// And compute the mask as usual: (-1 l>> (NumHighBitsToClear))
			let extendedAllOnes = Constant.AllOnesValue(extendedTy);
			newMask = ConstantFolding.ConstantFoldBinaryOpOperands(.LShr, extendedAllOnes, extendedNumHighBitsToClear, q.mLayout);
			if (newMask == null)
				return null;
		}
		else
			return null;

		// Don't know anything about this pattern.
		newMask = ConstantExpr.Trunc(newMask, narrowestTy);

		// Does this mask has any unset bits? If not then we can just not apply it.
		bool needMask = !Match(newMask, m_AllOnes());

		// If we need to apply a mask, there are several more restrictions we have.
		if (needMask)
		{
			// The old masking instruction must go away.
			if (!masked.HasOneUse)
				return null;
			// The original "masking" instruction must not have been`ashr`.
			if (Match(masked, m_AShr(m_Value(), m_Value())))
				return null;
		}

		// If we need to apply truncation, let's do it first, since we can.
		// We have already ensured that the old truncation will go away.
		if (hadTrunc)
			x = builder.CreateTrunc(x, narrowestTy);

		// No 'NUW'/'NSW'! We no longer know that we won't shift-out non-0 bits.
		// We didn't change the Type of this outermost shift, so we can just do it.
		let newShift = Instruction.CreateBinary(outerShift.mOpcode, x, outerShift.GetOperand(1));
		if (!needMask)
			return newShift;

		builder.Insert(newShift);
		return Instruction.CreateBinary(.And, newShift, newMask);
	}

	/// If we have a shift-by-constant of a bin op (bitwise logic op or add/sub w/
	/// shl) that itself has a shift-by-constant operand with identical opcode, we
	/// may be able to convert that into 2 independent shifts followed by the logic
	/// op. This eliminates a use of an intermediate value (reduces dependency
	/// chain).
	static Instruction FoldShiftOfShiftedBinOp(Instruction inst, FoldingBuilder builder)
	{
		let binInst = AsBinaryOperator(inst.GetOperand(0));
		if ((binInst == null) || (!binInst.IsBitwiseLogicOp && (binInst.mOpcode != .Add) && (binInst.mOpcode != .Sub)) || !binInst.HasOneUse)
			return null;

		Constant c0 = null;
		Constant c1 = null;
		if (!Match(inst.GetOperand(1), m_Constant(ref c1)))
			return null;

		Opcode shiftOpcode = inst.mOpcode;
		// Transform for add/sub only works with shl.
		if (((binInst.mOpcode == .Add) || (binInst.mOpcode == .Sub)) && (shiftOpcode != .Shl))
			return null;

		let ty = inst.mType;

		// Find a matching shift by constant. The fold is not valid if the sum
		// of the shift values equals or exceeds bitwidth.
		Value x = null;
		Value y = null;
		bool MatchFirstShift(Value v, Value w)
		{
			int size = ty.ScalarSizeInBits;
			var threshold = APInt(size, (uint64)size);
			return Match(v, m_BinOp(shiftOpcode, m_Value(ref x), m_Constant(ref c0))) && (v.HasOneUse || Match(w, m_ImmConstant())) &&
				Match(ConstantExpr.Add(c0, c1), m_SpecificInt_ICMP(CmpPredicate.IULT, threshold));
		}

		// Logic ops and Add are commutative, so check each operand for a match. Sub
		// is not so we cannot reoder if we match operand(1) and need to keep the
		// operands in their original positions.
		bool firstShiftIsOp1 = false;
		if (MatchFirstShift(binInst.GetOperand(0), binInst.GetOperand(1)))
			y = binInst.GetOperand(1);
		else if (MatchFirstShift(binInst.GetOperand(1), binInst.GetOperand(0)))
		{
			y = binInst.GetOperand(0);
			firstShiftIsOp1 = binInst.mOpcode == .Sub;
		}
		else
			return null;

		// shift (binop (shift X, C0), Y), C1 -> binop (shift X, C0+C1), (shift Y, C1)
		let shiftSumC = ConstantExpr.Add(c0, c1);
		let newShift1 = builder.CreateBinOp(shiftOpcode, x, shiftSumC);
		let newShift2 = builder.CreateBinOp(shiftOpcode, y, c1);
		let op1 = firstShiftIsOp1 ? newShift2 : newShift1;
		let op2 = firstShiftIsOp1 ? newShift1 : newShift2;
		return Instruction.CreateBinary(binInst.mOpcode, op1, op2);
	}

	/// Return true if we can simplify two logical (either left or right) shifts
	/// that have constant shift amounts: OuterShift (InnerShift X, C1), C2.
	static bool CanEvaluateShiftedShift(int outerShAmt, bool isOuterShl, Instruction innerShift, InstCombiner ic, Instruction cxtI)
	{
		// We need constant scalar or constant splat shifts.
		APInt innerShiftConst = default;
		if (!Match(innerShift.GetOperand(1), m_APInt(ref innerShiftConst)))
			return false;

		// Two logical shifts in the same direction:
		// shl (shl X, C1), C2 -->  shl X, C1 + C2
		// lshr (lshr X, C1), C2 --> lshr X, C1 + C2
		bool isInnerShl = innerShift.mOpcode == .Shl;
		if (isInnerShl == isOuterShl)
			return true;

		// Equal shift amounts in opposite directions become bitwise 'and':
		// lshr (shl X, C), C --> and X, C'
		// shl (lshr X, C), C --> and X, C'
		if (innerShiftConst.IsValue((uint64)outerShAmt))
			return true;

		// If the 2nd shift is bigger than the 1st, we can fold:
		// lshr (shl X, C1), C2 -->  and (shl X, C1 - C2), C3
		// shl (lshr X, C1), C2 --> and (lshr X, C1 - C2), C3
		// but it isn't profitable unless we know the and'd out bits are already zero.
		// Also, check that the inner shift is valid (less than the type width) or
		// we'll crash trying to produce the bit mask for the 'and'.
		int typeWidth = innerShift.mType.ScalarSizeInBits;
		if (innerShiftConst.UGt((uint64)outerShAmt) && innerShiftConst.ULt((uint64)typeWidth))
		{
			int innerShAmt = (int)innerShiftConst.ZExtValue;
			int maskShift = isInnerShl ? typeWidth - innerShAmt : innerShAmt - outerShAmt;
			let mask = APInt.LowBitsSet(typeWidth, outerShAmt).Shl(maskShift);
			if (ic.MaskedValueIsZero(innerShift.GetOperand(0), mask, cxtI))
				return true;
		}

		return false;
	}

	/// See if we can compute the specified value, but shifted logically to the left
	/// or right by some number of bits. This should return true if the expression
	/// can be computed for the same cost as the current expression tree. This is
	/// used to eliminate extraneous shifting from things like:
	///      %C = shl i128 %A, 64
	///      %D = shl i128 %B, 96
	///      %E = or i128 %C, %D
	///      %F = lshr i128 %E, 64
	/// where the client will ask if E can be computed shifted right by 64-bits. If
	/// this succeeds, getShiftedValue() will be called to produce the value.
	static bool CanEvaluateShifted(Value v, int numBits, bool isLeftShift, InstCombiner ic, Instruction cxtI)
	{
		// We can always evaluate immediate constants.
		if (Match(v, m_ImmConstant()))
			return true;

		let inst = v as Instruction;
		if (inst == null)
			return false;

		// We can't mutate something that has multiple uses: doing so would
		// require duplicating the instruction in general, which isn't profitable.
		if (!inst.HasOneUse)
			return false;

		switch (inst.mOpcode)
		{
		case .And, .Or, .Xor:
			// Bitwise operators can all arbitrarily be arbitrarily evaluated shifted.
			return CanEvaluateShifted(inst.GetOperand(0), numBits, isLeftShift, ic, inst) &&
				CanEvaluateShifted(inst.GetOperand(1), numBits, isLeftShift, ic, inst);
		case .Shl, .LShr:
			return CanEvaluateShiftedShift(numBits, isLeftShift, inst, ic, cxtI);
		case .Select:
			let si = inst;
			let trueVal = si.GetOperand(1);
			let falseVal = si.GetOperand(2);
			return CanEvaluateShifted(trueVal, numBits, isLeftShift, ic, si) && CanEvaluateShifted(falseVal, numBits, isLeftShift, ic, si);
		case .PHI:
			// We can change a phi if we can change all operands.  Note that we never
			// get into trouble with cyclic PHIs here because we only consider
			// instructions with a single use.
			let pn = (PHINode)inst;
			for (let incValue in pn.IncomingValues)
			{
				if (!CanEvaluateShifted(incValue, numBits, isLeftShift, ic, pn))
					return false;
			}
			return true;
		case .Mul:
			APInt mulConst = default;
			// We can fold (shr (mul X, -(1 << C)), C) -> (and (neg X), C`)
			return !isLeftShift && Match(inst.GetOperand(1), m_APInt(ref mulConst)) && mulConst.IsNegatedPowerOf2 &&
				(mulConst.CountTrailingZeros() == numBits);
		default:
			return false;
		}
	}

	/// Fold OuterShift (InnerShift X, C1), C2.
	/// See canEvaluateShiftedShift() for the constraints on these instructions.
	static Value FoldShiftedShift(Instruction innerShift, int outerShAmt, bool isOuterShl, FoldingBuilder builder)
	{
		bool isInnerShl = innerShift.mOpcode == .Shl;
		let shType = innerShift.mType;
		int typeWidth = shType.ScalarSizeInBits;

		// We only accept shifts-by-a-constant in canEvaluateShifted().
		APInt c1 = default;
		Match(innerShift.GetOperand(1), m_APInt(ref c1));
		int innerShAmt = (int)c1.ZExtValue;

		// Change the shift amount and clear the appropriate IR flags.
		Instruction NewInnerShift(int shAmt)
		{
			innerShift.SetOperand(1, ConstantInt.Get(shType, (uint64)shAmt));
			if (isInnerShl)
			{
				innerShift.SetHasNoUnsignedWrap(false);
				innerShift.SetHasNoSignedWrap(false);
			}
			else
				innerShift.SetIsExact(false);
			return innerShift;
		}

		// Two logical shifts in the same direction:
		// shl (shl X, C1), C2 -->  shl X, C1 + C2
		// lshr (lshr X, C1), C2 --> lshr X, C1 + C2
		if (isInnerShl == isOuterShl)
		{
			// If this is an oversized composite shift, then unsigned shifts get 0.
			if ((innerShAmt + outerShAmt) >= typeWidth)
				return Constant.NullValue(shType);

			return NewInnerShift(innerShAmt + outerShAmt);
		}

		// Equal shift amounts in opposite directions become bitwise 'and':
		// lshr (shl X, C), C --> and X, C'
		// shl (lshr X, C), C --> and X, C'
		if (innerShAmt == outerShAmt)
		{
			let mask = isInnerShl ? APInt.LowBitsSet(typeWidth, typeWidth - outerShAmt) : APInt.HighBitsSet(typeWidth, typeWidth - outerShAmt);
			let and = builder.CreateAnd(innerShift.GetOperand(0), ConstantInt.Get(shType, mask));
			if (let andI = and as Instruction)
			{
				andI.MoveBefore(innerShift);
				andI.TakeName(innerShift);
			}
			return and;
		}

		// In general, we would need an 'and' for this transform, but
		// canEvaluateShiftedShift() guarantees that the masked-off bits are not used.
		// lshr (shl X, C1), C2 -->  shl X, C1 - C2
		// shl (lshr X, C1), C2 --> lshr X, C1 - C2
		return NewInnerShift(innerShAmt - outerShAmt);
	}

	/// When canEvaluateShifted() returns true for an expression, this function
	/// inserts the new computation that produces the shifted value.
	static Value GetShiftedValue(Value v, int numBits, bool isLeftShift, InstCombiner ic, DataLayout dl)
	{
		// We can always evaluate constants shifted.
		if (let c = v as Constant)
		{
			if (isLeftShift)
				return ic.mBuilder.CreateShl(c, (uint64)numBits);
			else
				return ic.mBuilder.CreateLShr(c, (uint64)numBits);
		}

		let inst = (Instruction)v;
		ic.AddToWorklist(inst);

		switch (inst.mOpcode)
		{
		case .And, .Or, .Xor:
			// Bitwise operators can all arbitrarily be arbitrarily evaluated shifted.
			inst.SetOperand(0, GetShiftedValue(inst.GetOperand(0), numBits, isLeftShift, ic, dl));
			inst.SetOperand(1, GetShiftedValue(inst.GetOperand(1), numBits, isLeftShift, ic, dl));
			return inst;
		case .Shl, .LShr:
			return FoldShiftedShift(inst, numBits, isLeftShift, ic.mBuilder);
		case .Select:
			inst.SetOperand(1, GetShiftedValue(inst.GetOperand(1), numBits, isLeftShift, ic, dl));
			inst.SetOperand(2, GetShiftedValue(inst.GetOperand(2), numBits, isLeftShift, ic, dl));
			return inst;
		case .PHI:
			// We can change a phi if we can change all operands.  Note that we never
			// get into trouble with cyclic PHIs here because we only consider
			// instructions with a single use.
			let pn = (PHINode)inst;
			for (int i = 0, int e = pn.NumIncoming; i != e; i++)
				pn.SetIncomingValue(i, GetShiftedValue(pn.GetIncomingValue(i), numBits, isLeftShift, ic, dl));
			return pn;
		case .Mul:
			let neg = Instruction.CreateNeg(inst.GetOperand(0));
			ic.InsertNewInstWith(neg, inst);
			int typeWidth = inst.mType.ScalarSizeInBits;
			let mask = APInt.LowBitsSet(typeWidth, typeWidth - numBits);
			let and = Instruction.CreateAnd(neg, ConstantInt.Get(inst.mType, mask));
			and.TakeName(inst);
			return ic.InsertNewInstWith(and, inst);
		default:
			Runtime.FatalError("Inconsistency with CanEvaluateShifted");
		}
	}

	// If this is a bitwise operator or add with a constant RHS we might be able
	// to pull it through a shift.
	static bool CanShiftBinOpWithConstantRHS(Instruction shift, Instruction bo)
	{
		switch (bo.mOpcode)
		{
		// Do not perform transform!
		case .Add:
			return shift.mOpcode == .Shl;
		case .Or, .And:
			return true;
		case .Xor:
			// Do not change a 'not' of logical shift because that would create a normal
			// 'xor'. The 'not' is likely better for analysis, SCEV, and codegen.
			return !(shift.IsLogicalShift && Match(bo, m_Not(m_Value())));
		default:
			return false;
		}
	}

	// Try to set nuw/nsw flags on shl or exact flag on lshr/ashr using knownbits.
	static bool SetShiftFlags(Instruction inst, SimplifyQuery q)
	{
		// We already have all the flags.
		if (inst.mOpcode == .Shl)
		{
			if (inst.HasNoUnsignedWrap && inst.HasNoSignedWrap)
				return false;
		}
		else
		{
			if (inst.IsExact)
				return false;

			// shr (shl X, Y), Y
			if (Match(inst.GetOperand(0), m_Shl(m_Value(), m_Specific(inst.GetOperand(1)))))
			{
				inst.SetIsExact();
				return true;
			}
			// Infer 'exact' flag if shift amount is cttz(x) on the same operand.
			if (Match(inst.GetOperand(1), m_Intrinsic(.Cttz, m_Specific(inst.GetOperand(0)), m_Value())))
			{
				inst.SetIsExact();
				return true;
			}
		}

		// Compute what we know about shift count.
		let knownCnt = ValueTracking.ComputeKnownBits(inst.GetOperand(1), q);
		int bitWidth = knownCnt.BitWidth;
		// Since shift produces a poison value if RHS is equal to or larger than the
		// bit width, we can safely assume that RHS is less than the bit width.
		uint64 maxCnt = knownCnt.MaxValue.LimitedValue((uint64)(bitWidth - 1));

		let knownAmt = ValueTracking.ComputeKnownBits(inst.GetOperand(0), q);
		bool changed = false;

		if (inst.mOpcode == .Shl)
		{
			// If we have as many leading zeros than maximum shift cnt we have nuw.
			if (!inst.HasNoUnsignedWrap && (maxCnt <= ((uint64)knownAmt.CountMinLeadingZeros)))
			{
				inst.SetHasNoUnsignedWrap();
				changed = true;
			}
			// If we have more sign bits than maximum shift cnt we have nsw.
			if (!inst.HasNoSignedWrap)
			{
				if ((maxCnt < ((uint64)knownAmt.CountMinSignBits)) ||
					(maxCnt < ((uint64)ValueTracking.ComputeNumSignBits(inst.GetOperand(0), q.mLayout, q.mAssumptions, q.mContext, q.mTree))))
				{
					inst.SetHasNoSignedWrap();
					changed = true;
				}
			}
			return changed;
		}

		// If we have at least as many trailing zeros as maximum count then we have
		// exact.
		changed = maxCnt <= ((uint64)knownAmt.CountMinTrailingZeros);
		inst.SetIsExact(changed);

		return changed;
	}

	// Given pattern:
	//   (x shiftopcode Q) shiftopcode K
	// we should rewrite it as
	//   x shiftopcode (Q+K)  iff (Q+K) u< bitwidth(x) and
	//
	// This is valid for any shift, but they must be identical, and we must be
	// careful in case we have (zext(Q)+zext(K)) and look past extensions,
	// (Q+K) must not overflow or else (Q+K) u< bitwidth(x) is bogus.
	//
	// AnalyzeForSignBitExtraction indicates that we will only analyze whether this
	// pattern has any 2 right-shifts that sum to 1 less than original bit width.
	public Value ReassociateShiftAmtsOfTwoSameDirectionShifts(Instruction sh0, SimplifyQuery sq, bool analyzeForSignBitExtraction = false)
	{
		// Look for a shift of some instruction, ignore zext of shift amount if any.
		Instruction sh0Op0 = null;
		Value shAmt0 = null;
		if (!Match(sh0, m_Shift(m_Instruction(ref sh0Op0), m_ZExtOrSelf(m_Value(ref shAmt0)))))
			return null;

		// If there is a truncation between the two shifts, we must make note of it
		// and look through it. The truncation imposes additional constraints on the
		// transform.
		Instruction sh1 = null;
		Value trunc = null;
		Match(sh0Op0, m_CombineOr(m_CombineAnd(m_Trunc(m_Instruction(ref sh1)), m_Value(ref trunc)), m_Instruction(ref sh1)));

		// Inner shift: (x shiftopcode ShAmt1)
		// Like with other shift, ignore zext of shift amount if any.
		Value x = null;
		Value shAmt1 = null;
		if (!Match(sh1, m_Shift(m_Value(ref x), m_ZExtOrSelf(m_Value(ref shAmt1)))))
			return null;

		// Verify that it would be safe to try to add those two shift amounts.
		if (!CanTryToConstantAddTwoShiftAmounts(sh0, shAmt0, sh1, shAmt1))
			return null;

		// We are only looking for signbit extraction if we have two right shifts.
		bool hadTwoRightShifts = Match(sh0, m_Shr(m_Value(), m_Value())) && Match(sh1, m_Shr(m_Value(), m_Value()));
		// ... and if it's not two right-shifts, we know the answer already.
		if (analyzeForSignBitExtraction && !hadTwoRightShifts)
			return null;

		// The shift opcodes must be identical, unless we are just checking whether
		// this pattern can be interpreted as a sign-bit-extraction.
		Opcode shiftOpcode = sh0.mOpcode;
		bool identicalShOpcodes = sh0.mOpcode == sh1.mOpcode;
		if (!identicalShOpcodes && !analyzeForSignBitExtraction)
			return null;

		// If we saw truncation, we'll need to produce extra instruction,
		// and for that one of the operands of the shift must be one-use,
		// unless of course we don't actually plan to produce any instructions here.
		if ((trunc != null) && !analyzeForSignBitExtraction && (!Match(sh0, m_c_BinOp(m_OneUse(m_Value()), m_Value()))))
			return null;

		// Can we fold (ShAmt0+ShAmt1) ?
		var newShAmt = InstructionSimplify.SimplifyAddInst(shAmt0, shAmt1, false, false, sq.GetWithInstruction(sh0)) as Constant;
		if (newShAmt == null)
			return null;
		// Did not simplify.
		int newShAmtBitWidth = newShAmt.mType.ScalarSizeInBits;
		int xBitWidth = x.mType.ScalarSizeInBits;
		// Is the new shift amount smaller than the bit width of inner/new shift?
		if (!Match(newShAmt, m_SpecificInt_ICMP(CmpPredicate.IULT, APInt(newShAmtBitWidth, (uint64)xBitWidth))))
			return null;

		// FIXME: could perform constant-folding.
		// If there was a truncation, and we have a right-shift, we can only fold if
		// we are left with the original sign bit. Likewise, if we were just checking
		// that this is a sighbit extraction, this is the place to check it.
		// FIXME: zero shift amount is also legal here, but we can't *easily* check
		// more than one predicate so it's not really worth it.
		if (hadTwoRightShifts && ((trunc != null) || analyzeForSignBitExtraction))
		{
			// If it's not a sign bit extraction, then we're done.
			if (!Match(newShAmt, m_SpecificInt_ICMP(CmpPredicate.IEQ, APInt(newShAmtBitWidth, (uint64)(xBitWidth - 1)))))
				return null;
			// If it is, and that was the question, return the base value.
			if (analyzeForSignBitExtraction)
				return x;
		}

		if (newShAmt.mType != x.mType)
		{
			newShAmt = ConstantFolding.ConstantFoldCastOperand(.ZExt, newShAmt, x.mType, sq.mLayout);
			if (newShAmt == null)
				return null;
		}

		// All good, we can do this fold.
		let newShift = Instruction.CreateBinary(shiftOpcode, x, newShAmt);

		// The flags can only be propagated if there wasn't a trunc.
		if (trunc == null)
		{
			// If the pattern did not involve trunc, and both of the original shifts
			// had the same flag set, preserve the flag.
			if (shiftOpcode == .Shl)
			{
				newShift.SetHasNoUnsignedWrap(sh0.HasNoUnsignedWrap && sh1.HasNoUnsignedWrap);
				newShift.SetHasNoSignedWrap(sh0.HasNoSignedWrap && sh1.HasNoSignedWrap);
			}
			else
				newShift.SetIsExact(sh0.IsExact && sh1.IsExact);
		}

		var ret = newShift;
		if (trunc != null)
		{
			mBuilder.Insert(newShift);
			ret = Instruction.CreateCast(.Trunc, newShift, sh0.mType);
		}

		return ret;
	}

	public Instruction CommonShiftTransforms(Instruction inst)
	{
		if (let phi = FoldBinopWithPhiOperands(inst))
			return phi;

		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		let ty = inst.mType;

		// If the shift amount is a one-use `sext`, we can demote it to `zext`.
		Value y = null;
		if (Match(op1, m_OneUse(m_SExt(m_Value(ref y)))))
		{
			let newExt = mBuilder.CreateZExt(y, ty, op1.Name);
			return Instruction.CreateBinary(inst.mOpcode, op0, newExt);
		}

		// See if we can fold away this shift.
		if (SimplifyDemandedInstructionBits(inst))
			return inst;

		// Try to fold constant and into select arguments.
		if (op0 is Constant)
		{
			if (let si = AsSelectInst(op1))
			{
				if (let r = FoldOpIntoSelect(inst, si))
					return r;
			}
		}

		Constant cui = null;
		if (Match(op1, m_ImmConstant(ref cui)))
		{
			if (let res = FoldShiftByConstant(op0, cui, inst))
				return res;
		}

		if (let newShift = (Instruction)ReassociateShiftAmtsOfTwoSameDirectionShifts(inst, mSQ))
			return newShift;

		// Pre-shift a constant shifted by a variable amount with constant offset:
		// C shift (A add nuw C1) --> (C shift C1) shift A
		Value a = null;
		Constant c = null;
		Constant c1 = null;
		if (Match(op0, m_Constant(ref c)) && Match(op1, m_NUWAddLike(m_Value(ref a), m_Constant(ref c1))))
		{
			let newC = mBuilder.CreateBinOp(inst.mOpcode, c, c1);
			let newShiftOp = Instruction.CreateBinary(inst.mOpcode, newC, a);
			if (inst.mOpcode == .Shl)
			{
				newShiftOp.SetHasNoSignedWrap(inst.HasNoSignedWrap);
				newShiftOp.SetHasNoUnsignedWrap(inst.HasNoUnsignedWrap);
			}
			else
				newShiftOp.SetIsExact(inst.IsExact);
			return newShiftOp;
		}

		int bitWidth = ty.ScalarSizeInBits;

		APInt ac = default;
		APInt addC = default;
		// Try to pre-shift a constant shifted by a variable amount added with a
		// negative number:
		// C << (X - AddC) --> (C >> AddC) << X
		// and
		// C >> (X - AddC) --> (C << AddC) >> X
		if (Match(op0, m_APInt(ref ac)) && Match(op1, m_Add(m_Value(ref a), m_APInt(ref addC))) && addC.IsNegative && (-addC).ULt((uint64)bitWidth))
		{
			int posOffset = (int)(-addC).ZExtValue;

			bool IsSuitableForPreShift()
			{
				switch (inst.mOpcode)
				{
				case .Shl:
					return (inst.HasNoSignedWrap || inst.HasNoUnsignedWrap) && (ac == ac.LShr(posOffset).Shl(posOffset));
				case .LShr:
					return inst.IsExact && (ac == ac.Shl(posOffset).LShr(posOffset));
				case .AShr:
					return inst.IsExact && (ac == ac.Shl(posOffset).AShr(posOffset));
				default:
					return false;
				}
			}
			if (IsSuitableForPreShift())
			{
				let newC = ConstantInt.Get(ty, (inst.mOpcode == .Shl) ? ac.LShr(posOffset) : ac.Shl(posOffset));
				let newShiftOp = Instruction.CreateBinary(inst.mOpcode, newC, a);
				if (inst.mOpcode == .Shl)
					newShiftOp.SetHasNoUnsignedWrap(inst.HasNoUnsignedWrap);
				else
					newShiftOp.SetIsExact();
				return newShiftOp;
			}
		}

		// X shift (A srem C) -> X shift (A and (C - 1)) iff C is a power of 2.
		// Because shifts by negative values (which could occur if A were negative)
		// are undefined.
		if (op1.HasOneUse && Match(op1, m_SRem(m_Value(ref a), m_Constant(ref c))) && Match(c, m_Power2()))
		{
			// FIXME: Should this get moved into SimplifyDemandedBits by saying we don't
			// demand the sign bit (and many others) here??
			let mask = ConstantExpr.Sub(c, ConstantInt.Get(ty, 1));
			let rem = mBuilder.CreateAnd(a, mask, op1.Name);
			return ReplaceOperand(inst, 1, rem);
		}

		if (let logic = FoldShiftOfShiftedBinOp(inst, mBuilder))
			return logic;

		if (Match(op1, m_Or(m_Value(), m_SpecificInt((uint64)(bitWidth - 1)))))
			return ReplaceOperand(inst, 1, ConstantInt.Get(ty, (uint64)(bitWidth - 1)));

		Instruction cmpIntr = null;
		if (((inst.mOpcode == .LShr) || (inst.mOpcode == .AShr)) && Match(op0, m_OneUse(m_Instruction(ref cmpIntr))) && IsCmpIntrinsic(cmpIntr) &&
			Match(op1, m_SpecificInt((uint64)(ty.ScalarSizeInBits - 1))))
		{
			let cmp = mBuilder.CreateICmp(((CallBase)cmpIntr).LTPredicate, cmpIntr.GetOperand(0), cmpIntr.GetOperand(1));
			return Instruction.CreateCast((inst.mOpcode == .LShr) ? Opcode.ZExt : Opcode.SExt, cmp, ty);
		}

		return null;
	}

	public Instruction FoldShiftByConstant(Value op0, Constant c1, Instruction inst)
	{
		// (C2 << X) << C1 --> (C2 << C1) << X
		// (C2 >> X) >> C1 --> (C2 >> C1) >> X
		Constant c2 = null;
		Value x = null;
		bool isLeftShift = inst.mOpcode == .Shl;
		if (Match(op0, m_BinOp(inst.mOpcode, m_ImmConstant(ref c2), m_Value(ref x))))
		{
			let r = Instruction.CreateBinary(inst.mOpcode, mBuilder.CreateBinOp(inst.mOpcode, c2, c1), x);
			let bo0 = (Instruction)op0;
			if (isLeftShift)
			{
				r.SetHasNoUnsignedWrap(inst.HasNoUnsignedWrap && bo0.HasNoUnsignedWrap);
				r.SetHasNoSignedWrap(inst.HasNoSignedWrap && bo0.HasNoSignedWrap);
			}
			else
				r.SetIsExact(inst.IsExact && bo0.IsExact);
			return r;
		}

		let ty = inst.mType;
		int typeBits = ty.ScalarSizeInBits;

		// (X / +DivC) >> (Width - 1) --> ext (X <= -DivC)
		// (X / -DivC) >> (Width - 1) --> ext (X >= +DivC)
		APInt divC = default;
		if (!isLeftShift && Match(c1, m_SpecificIntAllowPoison((uint64)(typeBits - 1))) && Match(op0, m_SDiv(m_Value(ref x), m_APInt(ref divC))) &&
			!divC.IsZero && !divC.IsSignedMin)
		{
			let negDivC = ConstantInt.Get(ty, -divC);
			CmpPredicate pred = divC.IsNegative ? CmpPredicate.ISGE : CmpPredicate.ISLE;
			let cmp = mBuilder.CreateICmp(pred, x, negDivC);
			Opcode extOpcode = (inst.mOpcode == .AShr) ? Opcode.SExt : Opcode.ZExt;
			return Instruction.CreateCast(extOpcode, cmp, ty);
		}

		APInt op1C = default;
		if (!Match(c1, m_APInt(ref op1C)))
			return null;

		// See if we can propagate this shift into the input, this covers the trivial
		// cast of lshr(shl(x,c1),c2) as well as other more complex cases.
		if ((inst.mOpcode != .AShr) && CanEvaluateShifted(op0, (int)op1C.ZExtValue, isLeftShift, this, inst))
			return ReplaceInstUsesWith(inst, GetShiftedValue(op0, (int)op1C.ZExtValue, isLeftShift, this, mLayout));

		if (let foldedShift = FoldBinOpIntoSelectOrPhi(inst))
			return foldedShift;

		if (!op0.HasOneUse)
			return null;

		if (let op0BO = AsBinaryOperator(op0))
		{
			// If the operand is a bitwise operator with a constant RHS, and the
			// shift is the only use, we can pull it out of the shift.
			APInt op0C = default;
			if (Match(op0BO.GetOperand(1), m_APInt(ref op0C)))
			{
				if (CanShiftBinOpWithConstantRHS(inst, op0BO))
				{
					let newRHS = mBuilder.CreateBinOp(inst.mOpcode, op0BO.GetOperand(1), c1);

					let newShift = mBuilder.CreateBinOp(inst.mOpcode, op0BO.GetOperand(0), c1);
					newShift.TakeName(op0BO);

					return Instruction.CreateBinary(op0BO.mOpcode, newShift, newRHS);
				}
			}
		}

		// If we have a select that conditionally executes some binary operator,
		// see if we can pull it the select and operator through the shift.
		//
		// For example, turning:
		//   shl (select C, (add X, C1), X), C2
		// Into:
		//   Y = shl X, C2
		//   select C, (add Y, C1 << C2), Y
		Value cond = null;
		Instruction tbo = null;
		Value falseVal = null;
		if (Match(op0, m_Select(m_Value(ref cond), m_OneUse(m_BinOp(ref tbo)), m_Value(ref falseVal))))
		{
			APInt c = default;
			if ((!(falseVal is Constant)) && (tbo.GetOperand(0) == falseVal) && Match(tbo.GetOperand(1), m_APInt(ref c)) &&
				CanShiftBinOpWithConstantRHS(inst, tbo))
			{
				let newRHS = mBuilder.CreateBinOp(inst.mOpcode, tbo.GetOperand(1), c1);

				let newShift = mBuilder.CreateBinOp(inst.mOpcode, falseVal, c1);
				let newOp = mBuilder.CreateBinOp(tbo.mOpcode, newShift, newRHS);
				return Instruction.CreateSelect(cond, newOp, newShift);
			}
		}

		Instruction fbo = null;
		Value trueVal = null;
		if (Match(op0, m_Select(m_Value(ref cond), m_Value(ref trueVal), m_OneUse(m_BinOp(ref fbo)))))
		{
			APInt c = default;
			if ((!(trueVal is Constant)) && (fbo.GetOperand(0) == trueVal) && Match(fbo.GetOperand(1), m_APInt(ref c)) &&
				CanShiftBinOpWithConstantRHS(inst, fbo))
			{
				let newRHS = mBuilder.CreateBinOp(inst.mOpcode, fbo.GetOperand(1), c1);

				let newShift = mBuilder.CreateBinOp(inst.mOpcode, trueVal, c1);
				let newOp = mBuilder.CreateBinOp(fbo.mOpcode, newShift, newRHS);
				return Instruction.CreateSelect(cond, newShift, newOp);
			}
		}

		return null;
	}

	// Tries to perform
	//    (lshr (add (zext X), (zext Y)), K)
	//      -> (icmp ult (add X, Y), X)
	//    where
	//      - The add's operands are zexts from a K-bits integer to a bigger type.
	//      - The add is only used by the shr, or by iK (or narrower) truncates.
	//      - The lshr type has more than 2 bits (other types are boolean math).
	//      - K > 1
	//    note that
	//      - The resulting add cannot have nuw/nsw, else on overflow we get a
	//        poison value and the transform isn't legal anymore.
	public Instruction FoldLShrOverflowBit(Instruction inst)
	{
		let add = inst.GetOperand(0);
		let shiftAmt = inst.GetOperand(1);
		let ty = inst.mType;

		if (ty.ScalarSizeInBits < 3)
			return null;

		APInt shAmtAPInt = default;
		Value x = null;
		Value y = null;
		if (!Match(shiftAmt, m_APInt(ref shAmtAPInt)) || (!Match(add, m_Add(m_OneUse(m_ZExt(m_Value(ref x))), m_OneUse(m_ZExt(m_Value(ref y)))))))
			return null;

		int shAmt = (int)shAmtAPInt.ZExtValue;
		if (shAmt == 1)
			return null;

		// X/Y are zexts from `ShAmt`-sized ints.
		if ((x.mType.ScalarSizeInBits != shAmt) || (y.mType.ScalarSizeInBits != shAmt))
			return null;

		// Make sure that `Add` is only used by `I` and `ShAmt`-truncates.
		if (!add.HasOneUse)
		{
			for (let u in add.Users)
			{
				if (u == inst)
					continue;

				let trunc = AsTruncInst(u);
				if ((trunc == null) || (trunc.mType.ScalarSizeInBits > shAmt))
					return null;
			}
		}

		// Insert at Add so that the newly created `NarrowAdd` will dominate it's
		// users (i.e. `Add`'s users).
		let addInst = (Instruction)add;
		mBuilder.SetInsertPoint(addInst);

		let narrowAdd = mBuilder.CreateAdd(x, y, "add.narrowed");
		let overflow = mBuilder.CreateICmpULT(narrowAdd, x, "add.narrowed.overflow");

		// Replace the uses of the original add with a zext of the
		// NarrowAdd's result. Note that all users at this stage are known to
		// be ShAmt-sized truncs, or the lshr itself.
		if (!add.HasOneUse)
		{
			ReplaceInstUsesWith(addInst, mBuilder.CreateZExt(narrowAdd, ty));
			EraseInstFromFunction(addInst);
		}

		// Replace the LShr with a zext of the overflow check.
		return Instruction.CreateCast(.ZExt, overflow, ty);
	}

	public Instruction VisitShl(Instruction inst)
	{
		let q = mSQ.GetWithInstruction(inst);

		if (let v = InstructionSimplify.SimplifyShlInst(inst.GetOperand(0), inst.GetOperand(1), inst.HasNoSignedWrap, inst.HasNoUnsignedWrap, q))
			return ReplaceInstUsesWith(inst, v);

		if (let x = FoldVectorBinop(inst))
			return x;

		if (let v = CommonShiftTransforms(inst))
			return v;

		if (let v = DropRedundantMaskingOfLeftShiftInput(inst, q, mBuilder))
			return v;

		let op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		let ty = inst.mType;
		int bitWidth = ty.ScalarSizeInBits;

		APInt c = default;
		if (Match(op1, m_APInt(ref c)))
		{
			int shAmtC = (int)c.ZExtValue;

			// shl (zext X), C --> zext (shl X, C)
			// This is only valid if X would have zeros shifted out.
			Value x = null;
			if (Match(op0, m_OneUse(m_ZExt(m_Value(ref x)))))
			{
				int srcWidth = x.mType.ScalarSizeInBits;
				if ((shAmtC < srcWidth) && MaskedValueIsZero(x, APInt.HighBitsSet(srcWidth, shAmtC), inst))
					return Instruction.CreateCast(.ZExt, mBuilder.CreateShl(x, (uint64)shAmtC), ty);
			}

			// (X >> C) << C --> X & (-1 << C)
			if (Match(op0, m_Shr(m_Value(ref x), m_Specific(op1))))
			{
				let mask = APInt.HighBitsSet(bitWidth, bitWidth - shAmtC);
				return Instruction.CreateAnd(x, ConstantInt.Get(ty, mask));
			}

			APInt c1 = default;
			if (Match(op0, m_Exact(m_Shr(m_Value(ref x), m_APInt(ref c1)))) && c1.ULt((uint64)bitWidth))
			{
				int shrAmt = (int)c1.ZExtValue;
				if (shrAmt < shAmtC)
				{
					// If C1 < C: (X >>?,exact C1) << C --> X << (C - C1)
					let shiftDiff = ConstantInt.Get(ty, (uint64)(shAmtC - shrAmt));
					let newShl = Instruction.CreateShl(x, shiftDiff);
					newShl.SetHasNoUnsignedWrap(inst.HasNoUnsignedWrap ||
						((shrAmt != 0) && (((Instruction)op0).mOpcode == .LShr) && inst.HasNoSignedWrap));
					newShl.SetHasNoSignedWrap(inst.HasNoSignedWrap);
					return newShl;
				}
				if (shrAmt > shAmtC)
				{
					// If C1 > C: (X >>?exact C1) << C --> X >>?exact (C1 - C)
					let shiftDiff = ConstantInt.Get(ty, (uint64)(shrAmt - shAmtC));
					let newShr = Instruction.CreateBinary(((Instruction)op0).mOpcode, x, shiftDiff);
					newShr.SetIsExact(true);
					return newShr;
				}
			}

			if (Match(op0, m_OneUse(m_Shr(m_Value(ref x), m_APInt(ref c1)))) && c1.ULt((uint64)bitWidth))
			{
				int shrAmt = (int)c1.ZExtValue;
				if (shrAmt < shAmtC)
				{
					// If C1 < C: (X >>? C1) << C --> (X << (C - C1)) & (-1 << C)
					let shiftDiff = ConstantInt.Get(ty, (uint64)(shAmtC - shrAmt));
					let newShl = Instruction.CreateShl(x, shiftDiff);
					newShl.SetHasNoUnsignedWrap(inst.HasNoUnsignedWrap ||
						((shrAmt != 0) && (((Instruction)op0).mOpcode == .LShr) && inst.HasNoSignedWrap));
					newShl.SetHasNoSignedWrap(inst.HasNoSignedWrap);
					mBuilder.Insert(newShl);
					let mask = APInt.HighBitsSet(bitWidth, bitWidth - shAmtC);
					return Instruction.CreateAnd(newShl, ConstantInt.Get(ty, mask));
				}
				if (shrAmt > shAmtC)
				{
					// If C1 > C: (X >>? C1) << C --> (X >>? (C1 - C)) & (-1 << C)
					let shiftDiff = ConstantInt.Get(ty, (uint64)(shrAmt - shAmtC));
					let oldShr = (Instruction)op0;
					let newShr = Instruction.CreateBinary(oldShr.mOpcode, x, shiftDiff);
					newShr.SetIsExact(oldShr.IsExact);
					mBuilder.Insert(newShr);
					let mask = APInt.HighBitsSet(bitWidth, bitWidth - shAmtC);
					return Instruction.CreateAnd(newShr, ConstantInt.Get(ty, mask));
				}
			}

			// Similar to above, but look through an intermediate trunc instruction.
			Instruction shr = null;
			if (Match(op0, m_OneUse(m_Trunc(m_OneUse(m_BinOp(ref shr))))) && Match(shr, m_Shr(m_Value(ref x), m_APInt(ref c1))))
			{
				// The larger shift direction survives through the transform.
				int shrAmtC = (int)c1.ZExtValue;
				int shDiff = (shrAmtC > shAmtC) ? shrAmtC - shAmtC : shAmtC - shrAmtC;
				let shiftDiffC = ConstantInt.Get(x.mType, (uint64)shDiff);
				Opcode shiftOpc = (shrAmtC > shAmtC) ? shr.mOpcode : Opcode.Shl;

				// If C1 > C:
				// (trunc (X >> C1)) << C --> (trunc (X >> (C1 - C))) && (-1 << C)
				// If C > C1:
				// (trunc (X >> C1)) << C --> (trunc (X << (C - C1))) && (-1 << C)
				let newShift = mBuilder.CreateBinOp(shiftOpc, x, shiftDiffC, "sh.diff");
				let trunc = mBuilder.CreateTrunc(newShift, ty, "tr.sh.diff");
				let mask = APInt.HighBitsSet(bitWidth, bitWidth - shAmtC);
				return Instruction.CreateAnd(trunc, ConstantInt.Get(ty, mask));
			}

			// If we have an opposite shift by the same amount, we may be able to
			// reorder binops and shifts to eliminate math/logic.
			bool IsSuitableBinOpcode(Opcode binOpcode)
			{
				switch (binOpcode)
				{
				case .Add, .And, .Or, .Xor, .Sub:
					// NOTE: Sub is not commutable and the tranforms below may not be valid
					//       when the shift-right is operand 1 (RHS) of the sub.
					return true;
				default:
					return false;
				}
			}
			Instruction op0BO = null;
			if (Match(op0, m_OneUse(m_BinOp(ref op0BO))) && IsSuitableBinOpcode(op0BO.mOpcode))
			{
				// Commute so shift-right is on LHS of the binop.
				// (Y bop (X >> C)) << C         ->  ((X >> C) bop Y) << C
				// (Y bop ((X >> C) & CC)) << C  ->  (((X >> C) & CC) bop Y) << C
				var shr = op0BO.GetOperand(0);
				var y = op0BO.GetOperand(1);
				Value x = null;
				APInt cc = default;
				if (op0BO.IsCommutative && y.HasOneUse &&
					(Match(y, m_Shr(m_Value(), m_Specific(op1))) || Match(y, m_And(m_OneUse(m_Shr(m_Value(), m_Specific(op1))), m_APInt(ref cc)))))
					Swap!(shr, y);

				// ((X >> C) bop Y) << C  ->  (X bop (Y << C)) & (~0 << C)
				if (Match(shr, m_OneUse(m_Shr(m_Value(ref x), m_Specific(op1)))))
				{
					// Y << C
					let ys = mBuilder.CreateShl(y, op1, op0BO.Name);
					// (X bop (Y << C))
					let b = mBuilder.CreateBinOp(op0BO.mOpcode, x, ys, shr.Name);
					int op1Val = (int)c.LimitedValue((uint64)bitWidth);
					let bits = APInt.HighBitsSet(bitWidth, bitWidth - op1Val);
					let mask = ConstantInt.Get(ty, bits);
					return Instruction.CreateAnd(b, mask);
				}

				// (((X >> C) & CC) bop Y) << C  ->  (X & (CC << C)) bop (Y << C)
				if (Match(shr, m_OneUse(m_And(m_OneUse(m_Shr(m_Value(ref x), m_Specific(op1))), m_APInt(ref cc)))))
				{
					// Y << C
					let ys = mBuilder.CreateShl(y, op1, op0BO.Name);
					// X & (CC << C)
					let m = mBuilder.CreateAnd(x, ConstantInt.Get(ty, cc.Shl(c)), scope $"{x.Name}.mask");
					let newOp = Instruction.CreateBinary(op0BO.mOpcode, m, ys);
					{
						let disjoint = AsPossiblyDisjointInst(op0BO);
						if ((disjoint != null) && disjoint.IsDisjoint)
							newOp.SetIsDisjoint(true);
					}
					return newOp;
				}
			}

			// (C1 - X) << C --> (C1 << C) - (X << C)
			if (Match(op0, m_OneUse(m_Sub(m_APInt(ref c1), m_Value(ref x)))))
			{
				let newLHS = ConstantInt.Get(ty, c1.Shl(c));
				let newShift = mBuilder.CreateShl(x, op1);
				return Instruction.CreateSub(newLHS, newShift);
			}
		}

		if (SetShiftFlags(inst, q))
			return inst;

		// Transform  (x >> y) << y  to  x & (-1 << y)
		// Valid for any type of right-shift.
		Value x = null;
		if (Match(op0, m_OneUse(m_Shr(m_Value(ref x), m_Specific(op1)))))
		{
			let allOnes = Constant.AllOnesValue(ty);
			let mask = mBuilder.CreateShl(allOnes, op1);
			return Instruction.CreateAnd(mask, x);
		}

		// Transform  (-1 >> y) << y  to -1 << y
		if (Match(op0, m_LShr(m_AllOnes(), m_Specific(op1))))
		{
			let allOnes = Constant.AllOnesValue(ty);
			return Instruction.CreateShl(allOnes, op1);
		}

		Constant c1 = null;
		if (Match(op1, m_ImmConstant(ref c1)))
		{
			Constant c2 = null;
			Value x = null;
			// (X * C2) << C1 --> X * (C2 << C1)
			if (Match(op0, m_Mul(m_Value(ref x), m_ImmConstant(ref c2))))
				return Instruction.CreateMul(x, mBuilder.CreateShl(c2, c1));

			// shl (zext i1 X), C1 --> select (X, 1 << C1, 0)
			if (Match(op0, m_ZExt(m_Value(ref x))) && x.mType.IsIntOrIntVectorOf(1))
			{
				let newC = mBuilder.CreateShl(ConstantInt.Get(ty, 1), c1);
				return CreateSelectInstWithUnknownProfile(x, newC, Constant.NullValue(ty));
			}
		}

		if (Match(op0, m_One()))
		{
			// (1 << (C - x)) -> ((1 << C) >> x) if C is bitwidth - 1
			if (Match(op1, m_Sub(m_SpecificInt((uint64)(bitWidth - 1)), m_Value(ref x))))
				return Instruction.CreateLShr(ConstantInt.Get(ty, APInt.SignedMin(bitWidth)), x);

			// Canonicalize "extract lowest set bit" using cttz to and-with-negate:
			// 1 << (cttz X) --> -X & X
			if (Match(op1, m_OneUse(m_Intrinsic(.Cttz, m_Value(ref x), m_Value()))))
			{
				let negX = mBuilder.CreateNeg(x, "neg");
				return Instruction.CreateAnd(negX, x);
			}
		}

		return null;
	}

	public Instruction VisitLShr(Instruction inst)
	{
		if (let v = InstructionSimplify.SimplifyLShrInst(inst.GetOperand(0), inst.GetOperand(1), inst.IsExact, mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (let x = FoldVectorBinop(inst))
			return x;

		if (let r = CommonShiftTransforms(inst))
			return r;

		let op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		let ty = inst.mType;
		Value x = null;
		APInt c = default;
		int bitWidth = ty.ScalarSizeInBits;

		// (iN (~X) u>> (N - 1)) --> zext (X > -1)
		if (Match(op0, m_OneUse(m_Not(m_Value(ref x)))) && Match(op1, m_SpecificIntAllowPoison((uint64)(bitWidth - 1))))
			return Instruction.CreateCast(.ZExt, mBuilder.CreateIsNotNeg(x, "isnotneg"), ty);

		// ((X << nuw Z) sub nuw Y) >>u exact Z --> X sub nuw (Y >>u exact Z)
		Value y = null;
		if (inst.IsExact && Match(op0, m_OneUse(m_NUWSub(m_NUWShl(m_Value(ref x), m_Specific(op1)), m_Value(ref y)))))
		{
			let newLshr = mBuilder.CreateLShr(y, op1, "", true);
			let newSub = Instruction.CreateNUWSub(x, newLshr);
			newSub.SetHasNoSignedWrap(((User)op0).HasNoSignedWrap);
			return newSub;
		}

		// Fold (X + Y) / 2 --> (X & Y) iff (X u<= 1) && (Y u<= 1)
		if (Match(op0, m_Add(m_Value(ref x), m_Value(ref y))) && Match(op1, m_One()) && (ComputeKnownBits(x, inst).CountMaxActiveBits <= 1) &&
			(ComputeKnownBits(y, inst).CountMaxActiveBits <= 1))
			return Instruction.CreateAnd(x, y);

		// (sub nuw X, (Y << nuw Z)) >>u exact Z --> (X >>u exact Z) sub nuw Y
		if (inst.IsExact && Match(op0, m_OneUse(m_NUWSub(m_Value(ref x), m_NUWShl(m_Value(ref y), m_Specific(op1))))))
		{
			let newLshr = mBuilder.CreateLShr(x, op1, "", true);
			let newSub = Instruction.CreateNUWSub(newLshr, y);
			newSub.SetHasNoSignedWrap(((User)op0).HasNoSignedWrap);
			return newSub;
		}

		bool IsSuitableBinOpcode(Opcode binOpcode)
		{
			switch (binOpcode)
			{
			case .Add, .And, .Or, .Xor:
				// Sub is handled separately.
				return true;
			default:
				return false;
			}
		}

		// If both the binop and the shift are nuw, then:
		// ((X << nuw Z) binop nuw Y) >>u Z --> X binop nuw (Y >>u Z)
		if (Match(op0, m_OneUse(m_c_BinOp(m_NUWShl(m_Value(ref x), m_Specific(op1)), m_Value(ref y)))))
		{
			let op0OB = (Instruction)op0;
			if (IsSuitableBinOpcode(op0OB.mOpcode))
			{
				{
					let obo = AsOverflowingBinaryOperator(op0);
					if ((obo == null) || obo.HasNoUnsignedWrap)
					{
						let newLshr = mBuilder.CreateLShr(y, op1, "", inst.IsExact && (op0OB.mOpcode != .And));
						let newBinOp = Instruction.CreateBinary(op0OB.mOpcode, newLshr, x);
						if (obo != null)
						{
							newBinOp.SetHasNoUnsignedWrap(true);
							newBinOp.SetHasNoSignedWrap(obo.HasNoSignedWrap);
						}
						else if (let disjoint = AsPossiblyDisjointInst(op0))
							newBinOp.SetIsDisjoint(disjoint.IsDisjoint);
						return newBinOp;
					}
				}
			}
		}

		if (Match(op1, m_APInt(ref c)))
		{
			int shAmtC = (int)c.ZExtValue;
			let ii = AsIntrinsicInst(op0);
			if ((ii != null) && MathExtras.IsPowerOf2((uint64)bitWidth) && (MathExtras.Log2((uint64)(bitWidth)) == shAmtC) &&
				((ii.IntrinsicID == .Ctlz) || (ii.IntrinsicID == .Cttz) || (ii.IntrinsicID == .Ctpop)))
			{
				// ctlz.i32(x)>>5  --> zext(x == 0)
				// cttz.i32(x)>>5  --> zext(x == 0)
				// ctpop.i32(x)>>5 --> zext(x == -1)
				bool isPop = ii.IntrinsicID == .Ctpop;
				let rhs = ConstantInt.GetSigned(ty, isPop ? -1 : 0);
				let cmp = mBuilder.CreateICmpEQ(ii.GetOperand(0), rhs);
				return Instruction.CreateCast(.ZExt, cmp, ty);
			}

			APInt c1 = default;
			if (Match(op0, m_Shl(m_Value(ref x), m_APInt(ref c1))) && c1.ULt((uint64)bitWidth))
			{
				if (c1.ULt((uint64)shAmtC))
				{
					int shlAmtC = (int)c1.ZExtValue;
					let shiftDiff = ConstantInt.Get(ty, (uint64)(shAmtC - shlAmtC));
					if (((Instruction)op0).HasNoUnsignedWrap)
					{
						// (X <<nuw C1) >>u C --> X >>u (C - C1)
						let newLShr = Instruction.CreateLShr(x, shiftDiff);
						newLShr.SetIsExact(inst.IsExact);
						return newLShr;
					}
					if (op0.HasOneUse)
					{
						// (X << C1) >>u C  --> (X >>u (C - C1)) & (-1 >> C)
						let newLShr = mBuilder.CreateLShr(x, shiftDiff, "", inst.IsExact);
						let mask = APInt.LowBitsSet(bitWidth, bitWidth - shAmtC);
						return Instruction.CreateAnd(newLShr, ConstantInt.Get(ty, mask));
					}
				}
				else if (c1.UGt((uint64)shAmtC))
				{
					int shlAmtC = (int)c1.ZExtValue;
					let shiftDiff = ConstantInt.Get(ty, (uint64)(shlAmtC - shAmtC));
					if (((Instruction)op0).HasNoUnsignedWrap)
					{
						// (X <<nuw C1) >>u C --> X <<nuw/nsw (C1 - C)
						let newShl = Instruction.CreateShl(x, shiftDiff);
						newShl.SetHasNoUnsignedWrap(true);
						newShl.SetHasNoSignedWrap(shAmtC > 0);
						return newShl;
					}
					if (op0.HasOneUse)
					{
						// (X << C1) >>u C  --> X << (C1 - C) & (-1 >> C)
						let newShl = mBuilder.CreateShl(x, shiftDiff);
						let mask = APInt.LowBitsSet(bitWidth, bitWidth - shAmtC);
						return Instruction.CreateAnd(newShl, ConstantInt.Get(ty, mask));
					}
				}
				else
				{
					// (X << C) >>u C --> X & (-1 >>u C)
					let mask = APInt.LowBitsSet(bitWidth, bitWidth - shAmtC);
					return Instruction.CreateAnd(x, ConstantInt.Get(ty, mask));
				}
			}

			// ((X << C) + Y) >>u C --> (X + (Y >>u C)) & (-1 >>u C)
			// TODO: Consolidate with the more general transform that starts from shl
			//       (the shifts are in the opposite order).
			if (Match(op0, m_OneUse(m_c_Add(m_OneUse(m_Shl(m_Value(ref x), m_Specific(op1))), m_Value(ref y)))))
			{
				let newLshr = mBuilder.CreateLShr(y, op1);
				let newAdd = mBuilder.CreateAdd(newLshr, x);
				int op1Val = (int)c.LimitedValue((uint64)bitWidth);
				let bits = APInt.LowBitsSet(bitWidth, bitWidth - op1Val);
				let mask = ConstantInt.Get(ty, bits);
				return Instruction.CreateAnd(newAdd, mask);
			}

			if (Match(op0, m_OneUse(m_ZExt(m_Value(ref x)))) && (!ty.IsInteger || ShouldChangeType(ty, x.mType)))
			{
				// lshr (zext iM X to iN), C --> zext (lshr X, C) to iN
				let newLShr = mBuilder.CreateLShr(x, (uint64)shAmtC);
				return Instruction.CreateCast(.ZExt, newLShr, ty);
			}

			if (Match(op0, m_SExt(m_Value(ref x))))
			{
				int srcTyBitWidth = x.mType.ScalarSizeInBits;
				// lshr (sext i1 X to iN), C --> select (X, -1 >> C, 0)
				if (srcTyBitWidth == 1)
				{
					let newC = ConstantInt.Get(ty, APInt.LowBitsSet(bitWidth, bitWidth - shAmtC));
					return Instruction.CreateSelect(x, newC, Constant.NullValue(ty));
				}

				if ((!ty.IsInteger || ShouldChangeType(ty, x.mType)) && op0.HasOneUse)
				{
					// Are we moving the sign bit to the low bit and widening with high
					// zeros? lshr (sext iM X to iN), N-1 --> zext (lshr X, M-1) to iN
					if (shAmtC == (bitWidth - 1))
					{
						let newLShr = mBuilder.CreateLShr(x, (uint64)(srcTyBitWidth - 1));
						return Instruction.CreateCast(.ZExt, newLShr, ty);
					}

					// lshr (sext iM X to iN), N-M --> zext (ashr X, min(N-M, M-1)) to iN
					if (shAmtC == (bitWidth - srcTyBitWidth))
					{
						// The new shift amount can't be more than the narrow source type.
						int newShAmt = Math.Min(shAmtC, srcTyBitWidth - 1);
						let aShr = mBuilder.CreateAShr(x, (uint64)newShAmt);
						return Instruction.CreateCast(.ZExt, aShr, ty);
					}
				}
			}

			if (shAmtC == (bitWidth - 1))
			{
				// lshr i32 or(X,-X), 31 --> zext (X != 0)
				if (Match(op0, m_OneUse(m_c_Or(m_Neg(m_Value(ref x)), m_Deferred(ref x)))))
					return Instruction.CreateCast(.ZExt, mBuilder.CreateIsNotNull(x), ty);

				// lshr i32 (X -nsw Y), 31 --> zext (X < Y)
				if (Match(op0, m_OneUse(m_NSWSub(m_Value(ref x), m_Value(ref y)))))
					return Instruction.CreateCast(.ZExt, mBuilder.CreateICmpSLT(x, y), ty);

				// Check if a number is negative and odd:
				// lshr i32 (srem X, 2), 31 --> and (X >> 31), X
				if (Match(op0, m_OneUse(m_SRem(m_Value(ref x), m_SpecificInt(2)))))
				{
					let signbit = mBuilder.CreateLShr(x, (uint64)shAmtC);
					return Instruction.CreateAnd(signbit, x);
				}

				// lshr iN (X - 1) & ~X, N-1 --> zext (X == 0)
				if (Match(op0, m_OneUse(m_c_And(m_Add(m_Value(ref x), m_AllOnes()), m_Not(m_Deferred(ref x))))))
					return Instruction.CreateCast(.ZExt, mBuilder.CreateIsNull(x), ty);
			}

			Instruction truncSrc = null;
			if (Match(op0, m_OneUse(m_Trunc(m_Instruction(ref truncSrc)))) && Match(truncSrc, m_LShr(m_Value(ref x), m_APInt(ref c1))))
			{
				int srcWidth = x.mType.ScalarSizeInBits;
				int amtSum = (int)(((uint64)shAmtC) + c1.ZExtValue);

				// If the combined shift fits in the source width:
				// (trunc (X >>u C1)) >>u C --> and (trunc (X >>u (C1 + C)), MaskC
				//
				// If the first shift covers the number of bits truncated, then the
				// mask instruction is eliminated (and so the use check is relaxed).
				if ((amtSum < srcWidth) && (truncSrc.HasOneUse || c1.UGe((uint64)(srcWidth - bitWidth))))
				{
					let sumShift = mBuilder.CreateLShr(x, (uint64)amtSum, "sum.shift");
					let trunc = mBuilder.CreateTrunc(sumShift, ty, inst.Name);

					// If the first shift does not cover the number of bits truncated, then
					// we require a mask to get rid of high bits in the result.
					let maskC = APInt.AllOnes(bitWidth).LShr(shAmtC);
					return Instruction.CreateAnd(trunc, ConstantInt.Get(ty, maskC));
				}
			}

			APInt mulC = default;
			if (Match(op0, m_NUWMul(m_Value(ref x), m_APInt(ref mulC))))
			{
				if ((bitWidth > 2) && (mulC - APInt(mulC.Width, 1)).IsPowerOf2 && (mulC.LogBase2 == shAmtC))
				{
					// Look for a "splat" mul pattern - it replicates bits across each half
					// of a value, so a right shift simplifies back to just X:
					// lshr i[2N] (mul nuw X, (2^N)+1), N --> X
					if ((shAmtC * 2) == bitWidth)
						return ReplaceInstUsesWith(inst, x);

					// lshr (mul nuw (X, 2^N + 1)), N -> add nuw (X, lshr(X, N))
					if (op0.HasOneUse)
					{
						let newAdd = Instruction.CreateNUWAdd(x, mBuilder.CreateLShr(x, ConstantInt.Get(ty, (uint64)shAmtC), "", inst.IsExact));
						newAdd.SetHasNoSignedWrap(((User)op0).HasNoSignedWrap);
						return newAdd;
					}
				}

				// The one-use check is not strictly necessary, but codegen may not be
				// able to invert the transform and perf may suffer with an extra mul
				// instruction.
				if (op0.HasOneUse)
				{
					let newMulC = mulC.LShr(shAmtC);
					// if c is divisible by (1 << ShAmtC):
					// lshr (mul nuw x, MulC), ShAmtC -> mul nuw nsw x, (MulC >> ShAmtC)
					if (mulC == newMulC.Shl(shAmtC))
					{
						let newMul = Instruction.CreateNUWMul(x, ConstantInt.Get(ty, newMulC));
						newMul.SetHasNoSignedWrap(true);
						return newMul;
					}
				}
			}

			// lshr (mul nsw (X, 2^N + 1)), N -> add nsw (X, lshr(X, N))
			if (Match(op0, m_OneUse(m_NSWMul(m_Value(ref x), m_APInt(ref mulC)))))
			{
				if ((bitWidth > 2) && (mulC - APInt(mulC.Width, 1)).IsPowerOf2 && (mulC.LogBase2 == shAmtC))
					return Instruction.CreateNSWAdd(x, mBuilder.CreateLShr(x, ConstantInt.Get(ty, (uint64)shAmtC), "", inst.IsExact));
			}

			// Try to narrow bswap.
			// In the case where the shift amount equals the bitwidth difference, the
			// shift is eliminated.
			if (Match(op0, m_OneUse(m_Intrinsic(.Bswap, m_OneUse(m_ZExt(m_Value(ref x)))))))
			{
				int srcWidth = x.mType.ScalarSizeInBits;
				int widthDiff = bitWidth - srcWidth;
				if ((srcWidth % 16) == 0)
				{
					let narrowSwap = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Bswap, x);
					if (shAmtC >= widthDiff)
					{
						// (bswap (zext X)) >> C --> zext (bswap X >> C')
						let newShift = mBuilder.CreateLShr(narrowSwap, (uint64)(shAmtC - widthDiff));
						return Instruction.CreateCast(.ZExt, newShift, ty);
					}
					else
					{
						// (bswap (zext X)) >> C --> (zext (bswap X)) << C'
						let newZExt = mBuilder.CreateZExt(narrowSwap, ty);
						let shiftDiff = ConstantInt.Get(ty, (uint64)(widthDiff - shAmtC));
						return Instruction.CreateShl(newZExt, shiftDiff);
					}
				}
			}

			// Reduce add-carry of bools to logic:
			// ((zext BoolX) + (zext BoolY)) >> 1 --> zext (BoolX && BoolY)
			Value boolX = null;
			Value boolY = null;
			if ((shAmtC == 1) && Match(op0, m_Add(m_Value(ref x), m_Value(ref y))) && Match(x, m_ZExt(m_Value(ref boolX))) &&
				Match(y, m_ZExt(m_Value(ref boolY))) && boolX.mType.IsIntOrIntVectorOf(1) && boolY.mType.IsIntOrIntVectorOf(1) &&
				(x.HasOneUse || y.HasOneUse || op0.HasOneUse))
			{
				let and = mBuilder.CreateAnd(boolX, boolY);
				return Instruction.CreateCast(.ZExt, and, ty);
			}
		}

		let q = mSQ.GetWithInstruction(inst);
		if (SetShiftFlags(inst, q))
			return inst;

		// Transform  (x << y) >> y  to  x & (-1 >> y)
		if (Match(op0, m_OneUse(m_Shl(m_Value(ref x), m_Specific(op1)))))
		{
			let allOnes = Constant.AllOnesValue(ty);
			let mask = mBuilder.CreateLShr(allOnes, op1);
			return Instruction.CreateAnd(mask, x);
		}

		// Transform  (-1 << y) >> y  to -1 >> y
		if (Match(op0, m_Shl(m_AllOnes(), m_Specific(op1))))
		{
			let allOnes = Constant.AllOnesValue(ty);
			return Instruction.CreateLShr(allOnes, op1);
		}

		if (let overflow = FoldLShrOverflowBit(inst))
			return overflow;

		// Transform ((pow2 << x) >> cttz(pow2 << y)) -> ((1 << x) >> y)
		Value shl0Op0 = null;
		Value shl0Op1 = null;
		Value shl1Op1 = null;
		Instruction shl1 = null;
		if (Match(op0, m_Shl(m_Value(ref shl0Op0), m_Value(ref shl0Op1))) && Match(op1, m_Intrinsic(.Cttz, m_BinOp(ref shl1))) &&
			Match(shl1, m_Shl(m_Specific(shl0Op0), m_Value(ref shl1Op1))) && IsKnownToBeAPowerOfTwo(shl0Op0, true, inst))
		{
			let shl0 = (Instruction)op0;
			bool hasNUW = shl0.HasNoUnsignedWrap && shl1.HasNoUnsignedWrap;
			bool hasNSW = shl0.HasNoSignedWrap && shl1.HasNoSignedWrap;
			if (hasNUW || hasNSW)
			{
				let newShl = mBuilder.CreateShl(ConstantInt.Get(shl1.mType, 1), shl0Op1, "", hasNUW, hasNSW);
				return Instruction.CreateLShr(newShl, shl1Op1);
			}
		}
		return null;
	}

	public Instruction FoldVariableSignZeroExtensionOfVariableHighBitExtract(Instruction oldAShr)
	{
		// Check that constant C is a splat of the element-wise bitwidth of V.
		bool BitWidthSplat(Constant c, Value v)
		{
			return Match(c, m_SpecificInt_ICMP(CmpPredicate.IEQ, APInt(c.mType.ScalarSizeInBits, (uint64)v.mType.ScalarSizeInBits)));
		}

		// It should look like variable-length sign-extension on the outside:
		//   (Val << (bitwidth(Val)-Nbits)) a>> (bitwidth(Val)-Nbits)
		Value nBits = null;
		Instruction maybeTrunc = null;
		Constant c1 = null;
		Constant c2 = null;
		if ((!Match(oldAShr, m_AShr(m_Shl(m_Instruction(ref maybeTrunc), m_ZExtOrSelf(m_Sub(m_Constant(ref c1), m_ZExtOrSelf(m_Value(ref nBits))))),
			m_ZExtOrSelf(m_Sub(m_Constant(ref c2), m_ZExtOrSelf(m_Deferred(ref nBits))))))) || !BitWidthSplat(c1, oldAShr) ||
			!BitWidthSplat(c2, oldAShr))
			return null;

		// There may or may not be a truncation after outer two shifts.
		Instruction highBitExtract = null;
		Match(maybeTrunc, m_TruncOrSelf(m_Instruction(ref highBitExtract)));
		bool hadTrunc = maybeTrunc != highBitExtract;

		// And finally, the innermost part of the pattern must be a right-shift.
		Value x = null;
		Value numLowBitsToSkip = null;
		if (!Match(highBitExtract, m_Shr(m_Value(ref x), m_Value(ref numLowBitsToSkip))))
			return null;

		// Said right-shift must extract high NBits bits - C0 must be it's bitwidth.
		Constant c0 = null;
		if ((!Match(numLowBitsToSkip, m_ZExtOrSelf(m_Sub(m_Constant(ref c0), m_ZExtOrSelf(m_Specific(nBits)))))) ||
			!BitWidthSplat(c0, highBitExtract))
			return null;

		// Since the NBits is identical for all shifts, if the outermost and
		// innermost shifts are identical, then outermost shifts are redundant.
		// If we had truncation, do keep it though.
		if (highBitExtract.mOpcode == oldAShr.mOpcode)
			return ReplaceInstUsesWith(oldAShr, maybeTrunc);

		// Else, if there was a truncation, then we need to ensure that one
		// instruction will go away.
		if (hadTrunc && (!Match(oldAShr, m_c_BinOp(m_OneUse(m_Value()), m_Value()))))
			return null;

		// Finally, bypass two innermost shifts, and perform the outermost shift on
		// the operands of the innermost shift.
		let newAShr = Instruction.CreateBinary(oldAShr.mOpcode, x, numLowBitsToSkip);
		newAShr.CopyIRFlags(highBitExtract);
		// We can preserve 'exact'-ness.
		if (!hadTrunc)
			return newAShr;

		mBuilder.Insert(newAShr);
		return Instruction.CreateTruncOrBitCast(newAShr, oldAShr.mType);
	}

	public Instruction VisitAShr(Instruction inst)
	{
		if (let v = InstructionSimplify.SimplifyAShrInst(inst.GetOperand(0), inst.GetOperand(1), inst.IsExact, mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (let x = FoldVectorBinop(inst))
			return x;

		if (let r = CommonShiftTransforms(inst))
			return r;

		let op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		let ty = inst.mType;
		int bitWidth = ty.ScalarSizeInBits;
		APInt shAmtAPInt = default;
		if (Match(op1, m_APInt(ref shAmtAPInt)) && shAmtAPInt.ULt((uint64)bitWidth))
		{
			int shAmt = (int)shAmtAPInt.ZExtValue;

			// If the shift amount equals the difference in width of the destination
			// and source scalar types:
			// ashr (shl (zext X), C), C --> sext X
			Value x = null;
			if (Match(op0, m_Shl(m_ZExt(m_Value(ref x)), m_Specific(op1))) && (shAmt == (bitWidth - x.mType.ScalarSizeInBits)))
				return Instruction.CreateCast(.SExt, x, ty);

			// We can't handle (X << C1) >>s C2. It shifts arbitrary bits in. However,
			// we can handle (X <<nsw C1) >>s C2 since it only shifts in sign bits.
			APInt shOp1 = default;
			if (Match(op0, m_NSWShl(m_Value(ref x), m_APInt(ref shOp1))) && shOp1.ULt((uint64)bitWidth))
			{
				int shlAmt = (int)shOp1.ZExtValue;
				if (shlAmt < shAmt)
				{
					// (X <<nsw C1) >>s C2 --> X >>s (C2 - C1)
					let shiftDiff = ConstantInt.Get(ty, (uint64)(shAmt - shlAmt));
					let newAShr = Instruction.CreateAShr(x, shiftDiff);
					newAShr.SetIsExact(inst.IsExact);
					return newAShr;
				}
				if (shlAmt > shAmt)
				{
					// (X <<nsw C1) >>s C2 --> X <<nsw (C1 - C2)
					let shiftDiff = ConstantInt.Get(ty, (uint64)(shlAmt - shAmt));
					let newShl = Instruction.CreateBinary(.Shl, x, shiftDiff);
					newShl.SetHasNoSignedWrap(true);
					return newShl;
				}
			}

			if (Match(op0, m_AShr(m_Value(ref x), m_APInt(ref shOp1))) && shOp1.ULt((uint64)bitWidth))
			{
				int amtSum = (int)(((uint64)shAmt) + shOp1.ZExtValue);
				// Oversized arithmetic shifts replicate the sign bit.
				amtSum = Math.Min(amtSum, bitWidth - 1);
				// (X >>s C1) >>s C2 --> X >>s (C1 + C2)
				return Instruction.CreateAShr(x, ConstantInt.Get(ty, (uint64)amtSum));
			}

			if (Match(op0, m_OneUse(m_SExt(m_Value(ref x)))) && (ty.IsVector || ShouldChangeType(ty, x.mType)))
			{
				// ashr (sext X), C --> sext (ashr X, C')
				let srcTy = x.mType;
				shAmt = Math.Min(shAmt, srcTy.ScalarSizeInBits - 1);
				let newSh = mBuilder.CreateAShr(x, ConstantInt.Get(srcTy, (uint64)shAmt));
				return Instruction.CreateCast(.SExt, newSh, ty);
			}

			if (shAmt == (bitWidth - 1))
			{
				// ashr i32 or(X,-X), 31 --> sext (X != 0)
				if (Match(op0, m_OneUse(m_c_Or(m_Neg(m_Value(ref x)), m_Deferred(ref x)))))
					return Instruction.CreateCast(.SExt, mBuilder.CreateIsNotNull(x), ty);

				// ashr i32 (X -nsw Y), 31 --> sext (X < Y)
				Value y = null;
				if (Match(op0, m_OneUse(m_NSWSub(m_Value(ref x), m_Value(ref y)))))
					return Instruction.CreateCast(.SExt, mBuilder.CreateICmpSLT(x, y), ty);

				// ashr iN (X - 1) & ~X, N-1 --> sext (X == 0)
				if (Match(op0, m_OneUse(m_c_And(m_Add(m_Value(ref x), m_AllOnes()), m_Not(m_Deferred(ref x))))))
					return Instruction.CreateCast(.SExt, mBuilder.CreateIsNull(x), ty);
			}

			APInt mulC = default;
			if (Match(op0, m_OneUse(m_NSWMul(m_Value(ref x), m_APInt(ref mulC)))) &&
				((bitWidth > 2) && (mulC - APInt(mulC.Width, 1)).IsPowerOf2 && (mulC.LogBase2 == shAmt) && (shAmt < (bitWidth - 1))))
			{
				// ashr (mul nsw (X, 2^N + 1)), N -> add nsw (X, ashr(X, N))
				let newAdd = Instruction.CreateNSWAdd(x, mBuilder.CreateAShr(x, ConstantInt.Get(ty, (uint64)shAmt), "", inst.IsExact));
				newAdd.SetHasNoUnsignedWrap(((User)op0).HasNoUnsignedWrap);
				return newAdd;
			}
		}

		let q = mSQ.GetWithInstruction(inst);
		if (SetShiftFlags(inst, q))
			return inst;

		// Prefer `-(x & 1)` over `(x << (bitwidth(x)-1)) a>> (bitwidth(x)-1)`
		// as the pattern to splat the lowest bit.
		// FIXME: iff X is already masked, we don't need the one-use check.
		Value x = null;
		if (Match(op1, m_SpecificIntAllowPoison((uint64)(bitWidth - 1))) &&
			Match(op0, m_OneUse(m_Shl(m_Value(ref x), m_SpecificIntAllowPoison((uint64)(bitWidth - 1))))))
		{
			var mask = ConstantInt.Get(ty, 1);
			// Retain the knowledge about the ignored lanes.
			mask = Constant.MergeUndefsWith(Constant.MergeUndefsWith(mask, (Constant)op1), (Constant)((Instruction)op0).GetOperand(1));
			x = mBuilder.CreateAnd(x, mask);
			return Instruction.CreateNeg(x);
		}

		if (let r = FoldVariableSignZeroExtensionOfVariableHighBitExtract(inst))
			return r;

		// See if we can turn a signed shr into an unsigned shr.
		if (MaskedValueIsZero(op0, APInt.SignedMin(bitWidth), inst))
		{
			let lshr = Instruction.CreateLShr(op0, op1);
			lshr.SetIsExact(inst.IsExact);
			return lshr;
		}

		// ashr (xor %x, -1), %y  -->  xor (ashr %x, %y), -1
		if (Match(op0, m_OneUse(m_Not(m_Value(ref x)))))
		{
			// Note that we must drop 'exact'-ness of the shift!
			// Note that we can't keep undef's in -1 vector constant!
			let newAShr = mBuilder.CreateAShr(x, op1, scope $"{op0.Name}.not");
			return Instruction.CreateNot(newAShr);
		}

		return null;
	}
}
