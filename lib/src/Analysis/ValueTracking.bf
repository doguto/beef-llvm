// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/ValueTracking.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Analysis;
using static BeefLLVM.IR.GepTypes;
using static BeefLLVM.Analysis.VectorUtils;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;
using static BeefLLVM.IR.Algorithms;
namespace BeefLLVM.Analysis;

static class ValueTracking
{
	typealias ValuePair = (Value, Value);

	// Controls the number of uses of the value searched for possible
	// dominating comparisons.
	const int cDomConditionsMaxUses = 20;

	/// Maximum number of instructions to check between assume and context
	/// instruction.
	const int cMaxInstrsToCheckForFree = 16;

	/// Returns the bitwidth of the given scalar or pointer type. For vector types,
	/// returns the element type's bitwidth.
	static int GetBitWidth(IRType ty, DataLayout dl)
	{
		{
			int bitWidth = ty.ScalarSizeInBits;
			if (bitWidth != 0)
				return bitWidth;
		}

		return dl.PointerBits(ty.AddressSpace);
	}

	// Given the provided Value and, potentially, a context instruction, return
	// the preferred context instruction (if any).
	static Instruction SafeCxtI(Value v, Instruction cxtI)
	{
		var cxtI;
		// If we've been provided with a context instruction, then use that (provided
		// it has been inserted).
		if ((cxtI != null) && (cxtI.mParent != null))
			return cxtI;

		// If the value is really an already-inserted instruction, then use that.
		cxtI = v as Instruction;
		if ((cxtI != null) && (cxtI.mParent != null))
			return cxtI;

		return null;
	}

	static bool GetShuffleDemandedElts(ShuffleVectorInst shuf, APInt demandedElts, ref APInt demandedLHS, ref APInt demandedRHS)
	{
		if (shuf.mType.IsScalableVector)
		{
			demandedLHS = demandedRHS = demandedElts;
			return true;
		}

		int numElts = (int)shuf.GetOperand(0).mType.NumElements;
		return VectorUtils.GetShuffleDemandedElts(numElts, shuf.mMask, demandedElts, ref demandedLHS, ref demandedRHS);
	}

	public static void ComputeKnownBits(Value v, ref KnownBits known, SimplifyQuery q, int depth = 0)
	{
		// Since the number of lanes in a scalable vector is unknown at compile time,
		// we track one bit which is implicitly broadcast to all lanes.  This means
		// that all lanes in a scalable vector are considered demanded.
		let fvTy = v.mType.AsFixedVector;
		let demandedElts = (fvTy != null) ? APInt.AllOnes((int)fvTy.NumElements) : APInt(1, 1);
		ComputeKnownBits(v, demandedElts, ref known, q, depth);
	}

	/// Determine which bits of V are known to be either zero or one and return
	/// them in the KnownZero/KnownOne bit sets.
	///
	/// This function is defined on values with integer type, values with pointer
	/// type, and vectors of integers.  In the case
	/// where V is a vector, the known zero and known one values are the
	/// same width as the vector element, and the bit is set only if it is true
	/// for all of the elements in the vector.
	public static void ComputeKnownBits(Value v, ref KnownBits known, DataLayout dl, AssumptionCache ac = null, Instruction cxtI = null,
		DominatorTree dt = null, bool useInstrInfo = true, int depth = 0)
	{
		ComputeKnownBits(v, ref known, SimplifyQuery(dl, dt, ac, SafeCxtI(v, cxtI), useInstrInfo), depth);
	}

	/// Returns the known bits rather than passing by reference.
	public static KnownBits ComputeKnownBits(Value v, DataLayout dl, AssumptionCache ac = null, Instruction cxtI = null, DominatorTree dt = null,
		bool useInstrInfo = true, int depth = 0)
	{
		return ComputeKnownBits(v, SimplifyQuery(dl, dt, ac, SafeCxtI(v, cxtI), useInstrInfo), depth);
	}

	/// Returns the known bits rather than passing by reference.
	public static KnownBits ComputeKnownBits(Value v, APInt demandedElts, DataLayout dl, AssumptionCache ac = null, Instruction cxtI = null,
		DominatorTree dt = null, bool useInstrInfo = true, int depth = 0)
	{
		return ComputeKnownBits(v, demandedElts, SimplifyQuery(dl, dt, ac, SafeCxtI(v, cxtI), useInstrInfo), depth);
	}

	static bool HaveNoCommonBitsSetSpecialCases(Value lhs, Value rhs, SimplifyQuery sq)
	{
		var lhs;
		{
			// Look for an inverted mask: (X & ~M) op (Y & M).
			Value m = null;
			if (Match(lhs, m_c_And(m_Not(m_Value(ref m)), m_Value())) && Match(rhs, m_c_And(m_Specific(m), m_Value())) &&
				IsGuaranteedNotToBeUndef(m, sq.mAssumptions, sq.mContext, sq.mTree))
				return true;
		}

		// X op (Y & ~X)
		if (Match(rhs, m_c_And(m_Not(m_Specific(lhs)), m_Value())) && IsGuaranteedNotToBeUndef(lhs, sq.mAssumptions, sq.mContext, sq.mTree))
			return true;

		// X op ((X & Y) ^ Y) -- this is the canonical form of the previous pattern
		// for constant Y.
		Value y = null;
		if (Match(rhs, m_c_Xor(m_c_And(m_Specific(lhs), m_Value(ref y)), m_Deferred(ref y))) &&
			IsGuaranteedNotToBeUndef(lhs, sq.mAssumptions, sq.mContext, sq.mTree) &&
			IsGuaranteedNotToBeUndef(y, sq.mAssumptions, sq.mContext, sq.mTree))
			return true;

		// Peek through extends to find a 'not' of the other side:
		// (ext Y) op ext(~Y)
		if (Match(lhs, m_ZExtOrSExt(m_Value(ref y))) && Match(rhs, m_ZExtOrSExt(m_Not(m_Specific(y)))) &&
			IsGuaranteedNotToBeUndef(y, sq.mAssumptions, sq.mContext, sq.mTree))
			return true;

		{
			// Look for: (A & B) op ~(A | B)
			Value a = null;
			Value b = null;
			if (Match(lhs, m_And(m_Value(ref a), m_Value(ref b))) && Match(rhs, m_Not(m_c_Or(m_Specific(a), m_Specific(b)))) &&
				IsGuaranteedNotToBeUndef(a, sq.mAssumptions, sq.mContext, sq.mTree) &&
				IsGuaranteedNotToBeUndef(b, sq.mAssumptions, sq.mContext, sq.mTree))
				return true;
		}

		{
			// Look for: (X << V) op (Y >> (BitWidth - V))
			// or        (X >> V) op (Y << (BitWidth - V))
			Value v = null;
			APInt r = default;
			if (((Match(rhs, m_Shl(m_Value(), m_Sub(m_APInt(ref r), m_Value(ref v)))) && Match(lhs, m_LShr(m_Value(), m_Specific(v)))) ||
				(Match(rhs, m_LShr(m_Value(), m_Sub(m_APInt(ref r), m_Value(ref v)))) && Match(lhs, m_Shl(m_Value(), m_Specific(v))))) &&
				r.UGe((uint64)lhs.mType.ScalarSizeInBits))
				return true;
		}

		return false;
	}

	/// Return true if LHS and RHS have no common bits set.
	public static bool HaveNoCommonBitsSet(Value lhsCache, Value rhsCache, SimplifyQuery sq)
	{
		let lhs = lhsCache;
		let rhs = rhsCache;

		if (HaveNoCommonBitsSetSpecialCases(lhs, rhs, sq) || HaveNoCommonBitsSetSpecialCases(rhs, lhs, sq))
			return true;

		return KnownBits.HaveNoCommonBitsSet(ValueTracking.ComputeKnownBits(lhsCache, sq), ValueTracking.ComputeKnownBits(rhsCache, sq));
	}

	/// The same with known bits that the caller has already.
	public static bool HaveNoCommonBitsSet(Value lhs, KnownBits lhsKnown, Value rhs, KnownBits rhsKnown, SimplifyQuery sq) =>
		HaveNoCommonBitsSetSpecialCases(lhs, rhs, sq) || HaveNoCommonBitsSetSpecialCases(rhs, lhs, sq) ||
		KnownBits.HaveNoCommonBitsSet(lhsKnown, rhsKnown);

	public static bool IsOnlyUsedInZeroComparison(Instruction inst)
	{
		return (inst.HasUses) && AllOf(inst.Users, scope (user) => Match(user, m_ICmp(m_Value(), m_Zero())));
	}

	public static bool IsOnlyUsedInZeroEqualityComparison(Instruction inst)
	{
		return (!(!inst.HasUses)) && AllOf(inst.Users, scope [&] (u) =>
			{
				SameSignPredicate p = .();
				return Match(u, m_ICmp(ref p, m_Value(), m_Zero())) && p.IsEquality;
			});
	}

	/// Return true if the given value is known to have exactly one bit set when
	/// defined. For vectors return true if every element is known to be a power
	/// of two when defined. Supports values with integer or pointer type and
	/// vectors of integers. If 'OrZero' is set, then return true if the given
	/// value is either a power of two or zero.
	public static bool IsKnownToBeAPowerOfTwo(Value v, DataLayout dl, bool orZero = false, AssumptionCache ac = null, Instruction cxtI = null,
		DominatorTree dt = null, bool useInstrInfo = true, int depth = 0)
	{
		return IsKnownToBeAPowerOfTwo(v, orZero, SimplifyQuery(dl, dt, ac, SafeCxtI(v, cxtI), useInstrInfo), depth);
	}

	/// Returns true if the give value is known to be non-negative.
	public static bool IsKnownNonNegative(Value v, SimplifyQuery sq, int depth = 0)
	{
		return ComputeKnownBits(v, sq, depth).IsNonNegative;
	}

	/// Returns true if the given value is known be positive (i.e. non-negative
	/// and non-zero).
	public static bool IsKnownPositive(Value v, SimplifyQuery sq, int depth = 0)
	{
		if (let ci = v as ConstantInt)
			return ci.mValue.IsStrictlyPositive;

		// If `isKnownNonNegative` ever becomes more sophisticated, make sure to keep
		// this updated.
		let known = ComputeKnownBits(v, sq, depth);
		return known.IsNonNegative && (known.IsNonZero || IsKnownNonZero(v, sq, depth));
	}

	/// Returns true if the given value is known be negative (i.e. non-positive
	/// and non-zero).
	public static bool IsKnownNegative(Value v, SimplifyQuery sq, int depth = 0)
	{
		return ComputeKnownBits(v, sq, depth).IsNegative;
	}

	/// Return true if the given values are known to be non-equal when defined.
	/// Supports scalar integer types only.
	public static bool IsKnownNonEqual(Value v1, Value v2, SimplifyQuery q, int depth = 0)
	{
		// We don't support looking through casts.
		if ((v1 == v2) || (v1.mType != v2.mType))
			return false;
		let fvTy = v1.mType.AsFixedVector;
		let demandedElts = (fvTy != null) ? APInt.AllOnes((int)fvTy.NumElements) : APInt(1, 1);
		return IsKnownNonEqual(v1, v2, demandedElts, q, depth);
	}

	/// Return true if 'V & Mask' is known to be zero. We use this predicate to
	/// simplify operations downstream. Mask is known to be zero for bits that V
	/// cannot have.
	///
	/// This function is defined on values with integer type, values with pointer
	/// type, and vectors of integers.  In the case
	/// where V is a vector, the mask, known zero, and known one values are the
	/// same width as the vector element, and the bit is set only if it is true
	/// for all of the elements in the vector.
	public static bool MaskedValueIsZero(Value v, APInt mask, SimplifyQuery sq, int depth = 0)
	{
		var known = KnownBits(mask.Width);
		ComputeKnownBits(v, ref known, sq, depth);
		return mask.IsSubsetOf(known.mZero);
	}

	static int ComputeNumSignBits(Value v, SimplifyQuery q, int depth = 0)
	{
		let fvTy = v.mType.AsFixedVector;
		let demandedElts = (fvTy != null) ? APInt.AllOnes((int)fvTy.NumElements) : APInt(1, 1);
		return ComputeNumSignBits(v, demandedElts, q, depth);
	}

	/// Return the number of times the sign bit of the register is replicated into
	/// the other bits. We know that at least 1 bit is always equal to the sign
	/// bit (itself), but other cases can give us information. For example,
	/// immediately after an "ashr X, 2", we know that the top 3 bits are all
	/// equal to each other, so we return 3. For vectors, return the number of
	/// sign bits for the vector element with the mininum number of known sign
	/// bits.
	public static int ComputeNumSignBits(Value v, DataLayout dl, AssumptionCache ac = null, Instruction cxtI = null, DominatorTree dt = null,
		bool useInstrInfo = true, int depth = 0)
	{
		return ComputeNumSignBits(v, SimplifyQuery(dl, dt, ac, SafeCxtI(v, cxtI), useInstrInfo), depth);
	}

	/// Get the upper bound on bit size for this Value \p Op as a signed integer.
	/// i.e.  x == sext(trunc(x to MaxSignificantBits) to bitwidth(x)).
	/// Similar to the APInt::getSignificantBits function.
	public static int ComputeMaxSignificantBits(Value v, DataLayout dl, AssumptionCache ac = null, Instruction cxtI = null, DominatorTree dt = null,
		int depth = 0)
	{
		int signBits = ComputeNumSignBits(v, dl, ac, cxtI, dt, depth != 0);
		return (v.mType.ScalarSizeInBits - signBits) + 1;
	}

	/// Try to detect the lerp pattern: a * (b - c) + c * d
	/// where a >= 0, b >= 0, c >= 0, d >= 0, and b >= c.
	///
	/// In that particular case, we can use the following chain of reasoning:
	///
	///   a * (b - c) + c * d <= a' * (b - c) + a' * c = a' * b where a' = max(a, d)
	///
	/// Since that is true for arbitrary a, b, c and d within our constraints, we
	/// can conclude that:
	///
	///   max(a * (b - c) + c * d) <= max(max(a), max(d)) * max(b) = U
	///
	/// Considering that any result of the lerp would be less or equal to U, it
	/// would have at least the number of leading 0s as in U.
	///
	/// While being quite a specific situation, it is fairly common in computer
	/// graphics in the shape of alpha blending.
	///
	/// Modifies given KnownOut in-place with the inferred information.
	static void ComputeKnownBitsFromLerpPattern(Value op0, Value op1, APInt demandedElts, ref KnownBits knownOut, SimplifyQuery q, int depth)
	{
		let ty = op0.mType;
		int bitWidth = ty.ScalarSizeInBits;

		// Only handle scalar types for now
		if (ty.IsVector)
			return;

		// Try to match: a * (b - c) + c * d.
		// When a == 1 => A == nullptr, the same applies to d/D as well.
		Value a = null;
		Value b = null;
		Value c = null;
		Value d = null;
		Instruction subBC = null;

		// There are two forms of (b - c):
		//   1. sub nuw %b, %c
		//   2. xor %c, %b
		// The flag guarantees b >= c. The second one appears when b is known to be a mask for c, which is checked below. A constant b is
		// on the right side.
		bool IsSubBC(Value value) => Match(value, m_Instruction(ref subBC, m_CombineOr(m_NUWSub(m_Value(ref b), m_Value(ref c)),
			m_Xor(m_Value(ref c), m_Value(ref b)))));
		// a * (b - c), (b - c) * a, or just b - c
		bool IsASubBC(Value value) => Match(value, m_CombineOr(m_c_Mul(m_Value(ref a), m_Check(scope => IsSubBC)), m_Check(scope => IsSubBC)));
		// d * c, c * d, or just c. Needs c, so the other operand has to be matched first.
		bool IsCD(Value value) => Match(value, m_CombineOr(m_c_Mul(m_Value(ref d), m_Specific(c)), m_Specific(c)));

		if ((!IsASubBC(op0) || !IsCD(op1)) && (!IsASubBC(op1) || !IsCD(op0)))
			return;

		KnownBits ComputeKnownBitsOrOne(Value v)
		{
			// For some of the values we use the convention of leaving
			// it nullptr to signify an implicit constant 1.
			return (v != null) ? ComputeKnownBits(v, demandedElts, q, depth + 1) : KnownBits.MakeConstant(APInt(bitWidth, 1));
		}

		// Check that all operands are non-negative
		let knownA = ComputeKnownBitsOrOne(a);
		if (!knownA.IsNonNegative)
			return;

		let knownD = ComputeKnownBitsOrOne(d);
		if (!knownD.IsNonNegative)
			return;

		let knownB = ComputeKnownBits(b, demandedElts, q, depth + 1);
		if (!knownB.IsNonNegative)
			return;

		let knownC = ComputeKnownBits(c, demandedElts, q, depth + 1);
		if (!knownC.IsNonNegative)
			return;

		// If we matched subtraction as xor, we need to actually check that xor
		// is semantically equivalent to subtraction.
		//
		// For that to be true, b has to be a mask for c or that b's known
		// ones cover all known and possible ones of c.
		if ((subBC.mOpcode == .Xor) && (!knownC.MaxValue.IsSubsetOf(knownB.MinValue)))
			return;

		let maxA = knownA.MaxValue;
		let maxD = knownD.MaxValue;
		let maxAD = APInt.UMax(maxA, maxD);
		let maxB = knownB.MaxValue;

		// We can't infer leading zeros info if the upper-bound estimate wraps.
		bool overflow = false;
		let upperBound = maxAD.UMulOv(maxB, out overflow);

		if (overflow)
			return;

		// If we know that x <= y and both are positive than x has at least the same
		// number of leading zeros as y.
		int minimumNumberOfLeadingZeros = upperBound.CountLeadingZeros();
		knownOut.mZero.SetHighBits(minimumNumberOfLeadingZeros);
	}

	static void ComputeKnownBitsAddSub(bool add, Value op0, Value op1, bool nsw, bool nuw, APInt demandedElts, ref KnownBits knownOut,
		ref KnownBits known2, SimplifyQuery q, int depth)
	{
		ComputeKnownBits(op1, demandedElts, ref knownOut, q, depth + 1);

		// If one operand is unknown and we have no nowrap information,
		// the result will be unknown independently of the second operand.
		if (knownOut.IsUnknown && (!nsw) && (!nuw))
			return;

		ComputeKnownBits(op0, demandedElts, ref known2, q, depth + 1);
		knownOut = KnownBits.ComputeForAddSub(add, nsw, nuw, known2, knownOut);

		if ((!add) && nsw && (!knownOut.IsNonNegative) &&
			IsImpliedByDomCondition(SameSignPredicate(.ISLE), op1, op0, q.mContext, q.mLayout).GetValueOrDefault(false))
			knownOut.MakeNonNegative();

		if (add)
		{
			// Try to match lerp pattern and combine results
			ComputeKnownBitsFromLerpPattern(op0, op1, demandedElts, ref knownOut, q, depth);
		}
	}

	static void ComputeKnownBitsMul(Value op0, Value op1, bool nsw, bool nuw, APInt demandedElts, ref KnownBits known, ref KnownBits known2,
		SimplifyQuery q, int depth)
	{
		ComputeKnownBits(op1, demandedElts, ref known, q, depth + 1);
		ComputeKnownBits(op0, demandedElts, ref known2, q, depth + 1);

		bool isKnownNegative = false;
		bool isKnownNonNegative = false;
		// If the multiplication is known not to overflow, compute the sign bit.
		if (nsw)
		{
			if (op0 == op1)
			{
				// The product of a number with itself is non-negative.
				isKnownNonNegative = true;
			}
			else
			{
				bool isKnownNonNegativeOp1 = known.IsNonNegative;
				bool isKnownNonNegativeOp0 = known2.IsNonNegative;
				bool isKnownNegativeOp1 = known.IsNegative;
				bool isKnownNegativeOp0 = known2.IsNegative;
				// The product of two numbers with the same sign is non-negative.
				isKnownNonNegative = (isKnownNegativeOp1 && isKnownNegativeOp0) || (isKnownNonNegativeOp1 && isKnownNonNegativeOp0);
				if ((!isKnownNonNegative) && nuw)
				{
					// mul nuw nsw with a factor > 1 is non-negative.
					let one = KnownBits.MakeConstant(APInt(known.BitWidth, 1));
					isKnownNonNegative = KnownBits.Sgt(known, one).GetValueOrDefault(false) || KnownBits.Sgt(known2, one).GetValueOrDefault(false);
				}

				// The product of a negative number and a non-negative number is either
				// negative or zero.
				if (!isKnownNonNegative)
					isKnownNegative = (isKnownNegativeOp1 && isKnownNonNegativeOp0 && known2.IsNonZero) ||
						(isKnownNegativeOp0 && isKnownNonNegativeOp1 && known.IsNonZero);
			}
		}

		bool selfMultiply = op0 == op1;
		if (selfMultiply)
			selfMultiply &= IsGuaranteedNotToBeUndef(op0, q.mAssumptions, q.mContext, q.mTree, depth + 1);
		known = KnownBits.Mul(known, known2, selfMultiply);

		if (selfMultiply)
		{
			int signBits = ComputeNumSignBits(op0, demandedElts, q, depth + 1);
			int tyBits = op0.mType.ScalarSizeInBits;
			int outValidBits = 2 * ((tyBits - signBits) + 1);

			if (outValidBits < tyBits)
			{
				let knownZeroMask = APInt.HighBitsSet(tyBits, (tyBits - outValidBits) + 1);
				known.mZero |= knownZeroMask;
			}
		}

		// Only make use of no-wrap flags if we failed to compute the sign bit
		// directly.  This matters if the multiplication always overflows, in
		// which case we prefer to follow the result of the direct computation,
		// though as the program is invoking undefined behaviour we can choose
		// whatever we like here.
		if (isKnownNonNegative && (!known.IsNegative))
			known.MakeNonNegative();
		else if (isKnownNegative && (!known.IsNonNegative))
			known.MakeNegative();
	}

	/// Compute known bits from the range metadata.
	/// \p KnownZero the set of bits that are known to be zero
	/// \p KnownOne the set of bits that are known to be one
	public static void ComputeKnownBitsFromRangeMetadata(MDNode ranges, ref KnownBits known)
	{
		int bitWidth = known.BitWidth;
		int numRanges = ranges.mOperands.Count / 2;

		known.SetAllConflict();

		for (int i = 0; i < numRanges; i++)
		{
			let lower = MDConst.Extract(ranges.mOperands[(2 * i) + 0]);
			let upper = MDConst.Extract(ranges.mOperands[(2 * i) + 1]);
			let range = ConstantRange(lower.mValue, upper.mValue);
			// BitWidth must equal the Ranges BitWidth for the correct number of high
			// bits to be set.

			// The first CommonPrefixBits of all values in Range are equal.
			int commonPrefixBits = (range.UnsignedMax ^ range.UnsignedMin).CountLeadingZeros();
			let mask = APInt.HighBitsSet(bitWidth, commonPrefixBits);
			let unsignedMax = range.UnsignedMax.ZExtOrTrunc(bitWidth);
			known.mOne &= unsignedMax & mask;
			known.mZero &= (~unsignedMax) & mask;
		}
	}

	static bool IsEphemeralValueOf(Instruction inst, Value e)
	{
		let workSet = scope List<Instruction>()..AddRepeated(1, inst);
		let visited = scope HashSet<Instruction>();
		let ephValues = scope HashSet<Instruction>();

		// The instruction defining an assumption's condition itself is always
		// considered ephemeral to that assumption (even if it has other
		// non-ephemeral users). See r246696's test case for an example.
		if (IsContained(inst.Operands, e))
			return true;

		while (!workSet.IsEmpty)
		{
			let v = workSet.PopBack();
			if (!visited.Add(v))
				continue;

			// If all uses of this value are ephemeral, then so is this value.
			if (AllOf(v.Users, scope (u) => ephValues.Contains((Instruction)u)))
			{
				if (v == e)
					return true;

				if ((v == inst) || ((!v.MayHaveSideEffects) && (!v.IsTerminator)))
				{
					ephValues.Add(v);

					if (let u = v as User)
					{
						for (let u in u.OperandUses)
						{
							if (let inst = u.mValue as Instruction)
								workSet.Add(inst);
						}
					}
				}
			}
		}

		return false;
	}

	// Is this an intrinsic that cannot be speculated but also cannot trap?
	public static bool IsAssumeLikeIntrinsic(Instruction inst)
	{
		if (let ci = AsIntrinsicInst(inst))
			return ci.IsAssumeLikeIntrinsic;

		return false;
	}

	/// Return true if it is valid to use the assumptions provided by an
	/// assume intrinsic, I, at the point in the control-flow identified by the
	/// context instruction, CxtI. By default, ephemeral values of the assumption
	/// are treated as an invalid context, to prevent the assumption from being used
	/// to optimize away its argument. If the caller can ensure that this won't
	/// happen, it can call with AllowEphemerals set to true to get more valid
	/// assumptions.
	public static bool IsValidAssumeForContext(Instruction inv, Instruction cxtI, DominatorTree dt = null, bool allowEphemerals = false)
	{
		// There are two restrictions on the use of an assume:
		//  1. The assume must dominate the context (or the control flow must
		//     reach the assume whenever it reaches the context).
		//  2. The context must not be in the assume's set of ephemeral values
		//     (otherwise we will use the assume to prove that the condition
		//     feeding the assume is trivially true, thus causing the removal of
		//     the assume).
		if (inv.mParent == cxtI.mParent)
		{
			// If Inv and CtxI are in the same block, check if the assume (Inv) is first
			// in the BB.
			if (inv.ComesBefore(cxtI))
				return true;

			// Don't let an assume affect itself - this would cause the problems
			// `isEphemeralValueOf` is trying to prevent, and it would also make
			// the loop below go out of bounds.
			if ((!allowEphemerals) && (inv == cxtI))
				return false;

			// The context comes first, but they're both in the same block.
			// Make sure there is nothing in between that might interrupt
			// the control flow, not even CxtI itself.
			// We limit the scan distance between the assume and its context instruction
			// to avoid a compile-time explosion. This limit is chosen arbitrarily, so
			// it can be adjusted if needed (could be turned into a cl::opt).
			var range = InstRange(cxtI, inv);
			if (!IsGuaranteedToTransferExecutionToSuccessor(range, 15))
				return false;

			return allowEphemerals || (!IsEphemeralValueOf(inv, cxtI));
		}

		// Inv and CxtI are in different blocks.
		if (dt != null)
		{
			if (dt.Dominates(inv, cxtI))
				return true;
		}
		else if ((inv.mParent == cxtI.mParent.SinglePredecessor) || inv.mParent.IsEntry)
		{
			// We don't have a DT, but this trivially dominates.
			return true;
		}

		return false;
	}

	/// Returns true, if no instruction between \p Assume and \p CtxI may free
	/// memory and the function is marked as NoSync. The latter ensures the current
	/// function cannot arrange for another thread to free on its behalf.
	public static bool WillNotFreeBetween(Instruction assume, Instruction ctxI)
	{
		// Helper to check if there are any calls in the range that may free memory.
		bool HasNoFreeCalls(InstRange range)
		{
			int count = 0;
			for (let inst in range)
			{
				if (count++ > cMaxInstrsToCheckForFree)
					return false;
				let call = inst as CallBase;
				if ((call != null) && !call.HasFnAttr(.NoFree))
					return false;
			}
			return true;
		}

		// Make sure the current function cannot arrange for another thread to free on
		// its behalf.
		if (!ctxI.Func.HasNoSync)
			return false;

		// Handle cross-block case: CtxI in a successor of Assume's block.
		let ctxBB = ctxI.mParent;
		let assumeBB = assume.mParent;
		var ctxIter = ctxI;
		if (ctxBB != assumeBB)
		{
			if (ctxBB.SinglePredecessor != assumeBB)
				return false;

			if (!HasNoFreeCalls(InstRange(ctxBB.mFirst, ctxIter)))
				return false;

			ctxIter = null;
		}
		else
		{
			// Same block case: check that Assume comes before CtxI.
			if (!assume.ComesBefore(ctxI))
				return false;
		}

		// Check if there are any calls between Assume and CtxIter that may free
		// memory.
		return HasNoFreeCalls(InstRange(assume, ctxIter));
	}

	// TODO: cmpExcludesZero misses many cases where `RHS` is non-constant but
	// we still have enough information about `RHS` to conclude non-zero. For
	// example Pred=EQ, RHS=isKnownNonZero. cmpExcludesZero is called in loops
	// so the extra compile time may not be worth it, but possibly a second API
	// should be created for use outside of loops.
	static bool CmpExcludesZero(CmpPredicate pred, Value rhs)
	{
		// v u> y implies v != 0.
		if (pred == .IUGT)
			return true;

		// Special-case v != 0 to also handle v != null.
		if (pred == .INE)
			return Match(rhs, m_Zero());

		// All other predicates - rely on generic ConstantRange handling.
		APInt c = default;
		let zero = APInt.Zero(rhs.mType.ScalarSizeInBits);
		if (Match(rhs, m_APInt(ref c)))
		{
			let trueValues = ConstantRange.MakeExactICmpRegion(pred, c);
			return !trueValues.Contains(zero);
		}

		let vc = AsConstantDataVector(rhs);
		if (vc == null)
			return false;

		for (int elemIdx = 0, int nElem = (int)vc.mType.NumElements; elemIdx < nElem; elemIdx++)
		{
			let trueValues = ConstantRange.MakeExactICmpRegion(pred, vc.GetElementAsAPInt(elemIdx));
			if (trueValues.Contains(zero))
				return false;
		}
		return true;
	}

	static void BreakSelfRecursivePHI(Use* u, PHINode phi, ref Value valOut, ref Instruction ctxIOut, PHINode* phiOut = null)
	{
		var phi;
		valOut = u.mValue;
		if (valOut == phi)
			return;
		ctxIOut = phi.GetIncomingBlock(u).Terminator;
		if (phiOut != null)
			*phiOut = phi;
		Value v = null;
		// If the Use is a select of this phi, compute analysis on other arm to break
		// recursion.
		// TODO: Min/Max
		if (Match(valOut, m_Select(m_Value(), m_Specific(phi), m_Value(ref v))) ||
			Match(valOut, m_Select(m_Value(), m_Value(ref v), m_Specific(phi))))
			valOut = v;

		// Same for select, if this phi is 2-operand phi, compute analysis on other
		// incoming value to break recursion.
		// TODO: We could handle any number of incoming edges as long as we only have
		// two unique values.
		{
			let incPhi = valOut as PHINode;
			if ((incPhi != null) && (incPhi.NumIncoming == 2))
			{
				for (int idx = 0; idx < 2; idx++)
				{
					if (incPhi.GetIncomingValue(idx) == phi)
					{
						valOut = incPhi.GetIncomingValue(1 - idx);
						if (phiOut != null)
							*phiOut = incPhi;
						ctxIOut = incPhi.GetIncomingBlock(1 - idx).Terminator;
						break;
					}
				}
			}
		}
	}

	static bool IsKnownNonZeroFromAssume(Value v, SimplifyQuery q)
	{
		var v;
		var q;
		// Use of assumptions is context-sensitive. If we don't have a context, we
		// cannot use them!
		if ((q.mAssumptions == null) || (q.mContext == null))
			return false;

		for (var elem in q.mAssumptions.AssumptionsFor(v))
		{
			if (elem.mAssume == null)
				continue;

			var inst = (CallBase)elem.mAssume;

			if (elem.mIndex != AssumptionCache.cExprResultIndex)
			{
				if (!v.mType.IsPointer)
					continue;
				{
					let rk = AssumeBundles.GetKnowledgeFromBundle(inst, inst.mBundles[elem.mIndex]);
					if (rk.IsValid)
					{
						if ((rk.mWasOn == v) &&
							((rk.mAttrKind == .NonNull) ||
							((rk.mAttrKind == .Dereferenceable) && (!IRFunction.IsNullPointerDefined(q.mContext.Func, v.mType.AddressSpace)))) &&
							IsValidAssumeForContext(inst, q.mContext, q.mTree))
							return true;
					}
				}
				continue;
			}

			// Warning: This loop can end up being somewhat performance sensitive.
			// We're running this loop for once for each value queried resulting in a
			// runtime of ~O(#assumes * #values).
			Value rhs = null;
			SameSignPredicate pred = .();
			var mV = m_CombineOr(m_Specific(v), m_PtrToInt(m_Specific(v)));
			if (!Match(inst.GetOperand(0), m_c_ICmp(ref pred, mV, m_Value(ref rhs))))
				continue;

			if (CmpExcludesZero(pred, rhs) && IsValidAssumeForContext(inst, q.mContext, q.mTree))
				return true;
		}

		return false;
	}

	static void ComputeKnownBitsFromCmp(Value v, CmpPredicate pred, Value lhs, Value rhs, ref KnownBits known, SimplifyQuery q)
	{
		var v;
		var q;
		if (rhs.mType.IsPointer)
		{
			// Handle comparison of pointer to null explicitly, as it will not be
			// covered by the m_APInt() logic below.
			if ((lhs == v) && Match(rhs, m_Zero()))
			{
				switch (pred)
				{
				case .IEQ:
					known.SetAllZero();
				case .ISGE, .ISGT:
					known.MakeNonNegative();
				case .ISLT:
					known.MakeNegative();
				default:
					break;
				}
			}
			return;
		}

		int bitWidth = known.BitWidth;
		var mV = m_CombineOr(m_Specific(v), m_PtrToIntSameSize(q.mLayout, m_Specific(v)));

		Value y = null;
		APInt mask = default;
		APInt c = default;
		if (!Match(rhs, m_APInt(ref c)))
			return;

		uint64 shAmt = 0;
		switch (pred)
		{
		case .IEQ:
			// assume(V = C)
			if (Match(lhs, mV))
			{
				known = known.UnionWith(KnownBits.MakeConstant(c));
				// assume(V & Mask = C)
			}
			else if (Match(lhs, m_c_And(mV, m_Value(ref y))))
			{
				// For one bits in Mask, we can propagate bits from C to V.
				known.mOne |= c;
				if (Match(y, m_APInt(ref mask)))
					known.mZero |= (~c) & mask;
				// assume(V | Mask = C)
			}
			else if (Match(lhs, m_c_Or(mV, m_Value(ref y))))
			{
				// For zero bits in Mask, we can propagate bits from C to V.
				known.mZero |= ~c;
				if (Match(y, m_APInt(ref mask)))
					known.mOne |= c & (~mask);
				// assume(V << ShAmt = C)
			}
			else if (Match(lhs, m_Shl(mV, m_ConstantInt(ref shAmt))) && (shAmt < ((uint64)bitWidth)))
			{
				// For those bits in C that are known, we can propagate them to known
				// bits in V shifted to the right by ShAmt.
				var rhsKnown = KnownBits.MakeConstant(c);
				rhsKnown >>= ((int)shAmt);
				known = known.UnionWith(rhsKnown);
				// assume(V >> ShAmt = C)
			}
			else if (Match(lhs, m_Shr(mV, m_ConstantInt(ref shAmt))) && (shAmt < ((uint64)bitWidth)))
			{
				// For those bits in RHS that are known, we can propagate them to known
				// bits in V shifted to the right by C.
				var rhsKnown = KnownBits.MakeConstant(c);
				rhsKnown <<= ((int)shAmt);
				known = known.UnionWith(rhsKnown);
			}
		case .INE:
			// assume (V & B != 0) where B is a power of 2
			APInt bPow2 = default;
			if (c.IsZero && Match(lhs, m_And(mV, m_Power2(ref bPow2))))
				known.mOne |= bPow2;
		default:
			APInt offset = default;
			if (Match(lhs, m_CombineOr(mV, m_AddLike(mV, m_APInt(ref offset)))))
			{
				var lhsRange = ConstantRange.MakeAllowedICmpRegion(pred, ConstantRange(c));
				if (offset.Width != 0)
					lhsRange = lhsRange.Sub(ConstantRange(offset));
				known = known.UnionWith(lhsRange.ToKnownBits());
			}
			if ((pred == .IUGT) || (pred == .IUGE))
			{
				// X & Y u> C     -> X u> C && Y u> C
				// X nuw- Y u> C  -> X u> C
				if (Match(lhs, m_c_And(mV, m_Value())) || Match(lhs, m_NUWSub(mV, m_Value())))
					known.mOne.SetHighBits((c + APInt(c.Width, (pred == .IUGT) ? 1 : 0)).CountLeadingOnes());
			}
			if ((pred == .IULT) || (pred == .IULE))
			{
				// X | Y u< C    -> X u< C && Y u< C
				// X nuw+ Y u< C -> X u< C && Y u< C
				if (Match(lhs, m_c_Or(mV, m_Value())) || Match(lhs, m_c_NUWAdd(mV, m_Value())))
					known.mZero.SetHighBits((c - APInt(c.Width, (pred == .IULT) ? 1 : 0)).CountLeadingZeros());
			}
		}
	}

	static void ComputeKnownBitsFromICmpCond(Value v, CmpInst cmp, ref KnownBits known, SimplifyQuery sq, bool invert)
	{
		var v;
		CmpPredicate pred = invert ? cmp.mPredicate.Inverse : cmp.mPredicate;
		let lhs = cmp.GetOperand(0);
		let rhs = cmp.GetOperand(1);

		// Handle icmp pred (trunc V), C
		if (Match(lhs, m_Trunc(m_Specific(v))))
		{
			var dstKnown = KnownBits(lhs.mType.ScalarSizeInBits);
			ComputeKnownBitsFromCmp(lhs, pred, lhs, rhs, ref dstKnown, sq);
			if (((Instruction)lhs).HasNoUnsignedWrap)
				known = known.UnionWith(dstKnown.ZExt(known.BitWidth));
			else
				known = known.UnionWith(dstKnown.AnyExt(known.BitWidth));
			return;
		}

		ComputeKnownBitsFromCmp(v, pred, lhs, rhs, ref known, sq);
	}

	static void ComputeKnownBitsFromCond(Value v, Value cond, ref KnownBits known, SimplifyQuery sq, bool invert, int depth)
	{
		var v;
		Value a = null;
		Value b = null;
		if ((depth < cMaxAnalysisRecursionDepth) && Match(cond, m_LogicalOp(m_Value(ref a), m_Value(ref b))))
		{
			var known2 = KnownBits(known.BitWidth);
			var known3 = KnownBits(known.BitWidth);
			ComputeKnownBitsFromCond(v, a, ref known2, sq, invert, depth + 1);
			ComputeKnownBitsFromCond(v, b, ref known3, sq, invert, depth + 1);
			if (invert ? Match(cond, m_LogicalOr(m_Value(), m_Value())) : Match(cond, m_LogicalAnd(m_Value(), m_Value())))
				known2 = known2.UnionWith(known3);
			else
				known2 = known2.IntersectWith(known3);
			known = known.UnionWith(known2);
			return;
		}

		if (let cmp = AsICmpInst(cond))
		{
			ComputeKnownBitsFromICmpCond(v, cmp, ref known, sq, invert);
			return;
		}

		if (Match(cond, m_Trunc(m_Specific(v))))
		{
			var dstKnown = KnownBits(1);
			if (invert)
				dstKnown.SetAllZero();
			else
				dstKnown.SetAllOnes();
			if (((Instruction)cond).HasNoUnsignedWrap)
			{
				known = known.UnionWith(dstKnown.ZExt(known.BitWidth));
				return;
			}
			known = known.UnionWith(dstKnown.AnyExt(known.BitWidth));
			return;
		}

		if ((depth < cMaxAnalysisRecursionDepth) && Match(cond, m_Not(m_Value(ref a))))
			ComputeKnownBitsFromCond(v, a, ref known, sq, !invert, depth + 1);
	}

	/// Merge bits known from context-dependent facts into Known.
	public static void ComputeKnownBitsFromContext(Value v, ref KnownBits known, SimplifyQuery q, int depth = 0)
	{
		var v;
		var q;
		// Handle injected condition.
		if ((q.mConditions != null) && q.mConditions.mAffectedValues.Contains(v))
			ComputeKnownBitsFromCond(v, q.mConditions.mCond, ref known, q, q.mConditions.mInvert, depth);

		if (q.mContext == null)
			return;

		if ((q.mDomConditions != null) && (q.mTree != null))
		{
			// Handle dominating conditions.
			for (var bi in q.mDomConditions.ConditionsFor(v))
			{
				let edge0 = BasicBlockEdge(bi.mParent, bi.GetSuccessor(0));
				if (q.mTree.Dominates(edge0, q.mContext.mParent))
					ComputeKnownBitsFromCond(v, bi.GetOperand(0), ref known, q, false, depth);

				let edge1 = BasicBlockEdge(bi.mParent, bi.GetSuccessor(1));
				if (q.mTree.Dominates(edge1, q.mContext.mParent))
					ComputeKnownBitsFromCond(v, bi.GetOperand(0), ref known, q, true, depth);
			}

			if (known.HasConflict)
				known.ResetAll();
		}

		if (q.mAssumptions == null)
			return;

		int bitWidth = known.BitWidth;

		// Note that the patterns below need to be kept in sync with the code
		// in AssumptionCache::updateAffectedValues.
		for (var elem in q.mAssumptions.AssumptionsFor(v))
		{
			if (elem.mAssume == null)
				continue;

			var inst = (CallBase)elem.mAssume;

			if (elem.mIndex != AssumptionCache.cExprResultIndex)
			{
				if (!v.mType.IsPointer)
					continue;
				{
					let rk = AssumeBundles.GetKnowledgeFromBundle(inst, inst.mBundles[elem.mIndex]);
					if (rk.IsValid)
					{
						// Allow AllowEphemerals in isValidAssumeForContext, as the CxtI might
						// be the producer of the pointer in the bundle. At the moment, align
						// assumptions aren't optimized away.
						if ((rk.mWasOn == v) && (rk.mAttrKind == .Alignment) && MathExtras.IsPowerOf2(rk.mArgValue) &&
							IsValidAssumeForContext(inst, q.mContext, q.mTree, true))
							known.mZero.SetLowBits(MathExtras.Log2(rk.mArgValue));
					}
				}
				continue;
			}

			// Warning: This loop can end up being somewhat performance sensitive.
			// We're running this loop for once for each value queried resulting in a
			// runtime of ~O(#assumes * #values).
			let arg = inst.GetOperand(0);

			if ((arg == v) && IsValidAssumeForContext(inst, q.mContext, q.mTree))
			{
				known.SetAllOnes();
				return;
			}
			if (Match(arg, m_Not(m_Specific(v))) && IsValidAssumeForContext(inst, q.mContext, q.mTree))
			{
				known.SetAllZero();
				return;
			}
			let trunc = AsTruncInst(arg);
			if ((trunc != null) && (trunc.GetOperand(0) == v) && IsValidAssumeForContext(inst, q.mContext, q.mTree))
			{
				if (trunc.HasNoUnsignedWrap)
				{
					known = KnownBits.MakeConstant(APInt(bitWidth, 1));
					return;
				}
				known.mOne.SetBit(0);
				return;
			}

			// The remaining tests are all recursive, so bail out if we hit the limit.
			if (depth == cMaxAnalysisRecursionDepth)
				continue;

			let cmp = AsICmpInst(arg);
			if (cmp == null)
				continue;

			if (!IsValidAssumeForContext(inst, q.mContext, q.mTree))
				continue;

			ComputeKnownBitsFromICmpCond(v, cmp, ref known, q, false);
		}

		// Conflicting assumption: Undefined behavior will occur on this execution
		// path.
		if (known.HasConflict)
			known.ResetAll();
	}

	/// Compute known bits from a shift operator, including those with a
	/// non-constant shift amount. Known is the output of this function. Known2 is a
	/// pre-allocated temporary with the same bit width as Known and on return
	/// contains the known bit of the shift value source. KF is an
	/// operator-specific function that, given the known-bits and a shift amount,
	/// compute the implied known-bits of the shift operator's result respectively
	/// for that shift amount. The results from calling KF are conservatively
	/// combined for all permitted shift amounts.
	static void ComputeKnownBitsFromShiftOperator(User inst, APInt demandedElts, ref KnownBits known, ref KnownBits known2, SimplifyQuery q,
		int depth, delegate KnownBits(KnownBits a0, KnownBits a1, bool a2) kf)
	{
		ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known2, q, depth + 1);
		ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known, q, depth + 1);
		// To limit compile-time impact, only query isKnownNonZero() if we know at
		// least something about the shift amount.
		bool shAmtNonZero = known.IsNonZero ||
			(known.MaxValue.ULt((uint64)known.BitWidth) && IsKnownNonZero(inst.GetOperand(1), demandedElts, q, depth + 1));
		known = kf(known2, known, shAmtNonZero);
	}

	static KnownBits GetKnownBitsFromAndXorOr(User inst, APInt demandedElts, KnownBits knownLHS, KnownBits knownRHS, SimplifyQuery q, int depth)
	{
		int bitWidth = knownLHS.BitWidth;
		var knownOut = KnownBits(bitWidth);
		bool isAnd = false;
		bool hasKnownOne = (!knownLHS.mOne.IsZero) || (!knownRHS.mOne.IsZero);
		Value x = null;
		Value y = null;

		switch (inst.AnyOpcode)
		{
		case .And:
			knownOut = knownLHS & knownRHS;
			isAnd = true;
			// and(x, -x) is common idioms that will clear all but lowest set
			// bit. If we have a single known bit in x, we can clear all bits
			// above it.
			// TODO: instcombine often reassociates independent `and` which can hide
			// this pattern. Try to match and(x, and(-x, y)) / and(and(x, y), -x).
			if (hasKnownOne && Match(inst, m_c_And(m_Value(ref x), m_Neg(m_Deferred(ref x)))))
			{
				// -(-x) == x so using whichever (LHS/RHS) gets us a better result.
				if (knownLHS.CountMaxTrailingZeros <= knownRHS.CountMaxTrailingZeros)
					knownOut = knownLHS.Blsi();
				else
					knownOut = knownRHS.Blsi();
			}
		case .Or:
			knownOut = knownLHS | knownRHS;
		case .Xor:
			knownOut = knownLHS ^ knownRHS;
			// xor(x, x-1) is common idioms that will clear all but lowest set
			// bit. If we have a single known bit in x, we can clear all bits
			// above it.
			// TODO: xor(x, x-1) is often rewritting as xor(x, x-C) where C !=
			// -1 but for the purpose of demanded bits (xor(x, x-C) &
			// Demanded) == (xor(x, x-1) & Demanded). Extend the xor pattern
			// to use arbitrary C if xor(x, x-C) as the same as xor(x, x-1).
			if (hasKnownOne && Match(inst, m_c_Xor(m_Value(ref x), m_Add(m_Deferred(ref x), m_AllOnes()))))
			{
				let xBits = (inst.GetOperand(0) == x) ? knownLHS : knownRHS;
				knownOut = xBits.Blsmsk();
			}
		default:
			Runtime.FatalError("Invalid Op used in 'analyzeKnownBitsFromAndXorOr'");
		}

		// and(x, add (x, -1)) is a common idiom that always clears the low bit;
		// xor/or(x, add (x, -1)) is an idiom that will always set the low bit.
		// here we handle the more general case of adding any odd number by
		// matching the form and/xor/or(x, add(x, y)) where y is odd.
		// TODO: This could be generalized to clearing any bit set in y where the
		// following bit is known to be unset in y.
		if ((!knownOut.mZero[0]) && (!knownOut.mOne[0]) &&
			(Match(inst, m_c_BinOp(m_Value(ref x), m_c_Add(m_Deferred(ref x), m_Value(ref y)))) ||
			Match(inst, m_c_BinOp(m_Value(ref x), m_Sub(m_Deferred(ref x), m_Value(ref y)))) ||
			Match(inst, m_c_BinOp(m_Value(ref x), m_Sub(m_Value(ref y), m_Deferred(ref x))))))
		{
			var knownY = KnownBits(bitWidth);
			ComputeKnownBits(y, demandedElts, ref knownY, q, depth + 1);
			if (knownY.CountMinTrailingOnes > 0)
			{
				if (isAnd)
					knownOut.mZero.SetBit(0);
				else
					knownOut.mOne.SetBit(0);
			}
		}
		return knownOut;
	}

	static KnownBits ComputeKnownBitsForHorizontalOperation(User inst, APInt demandedElts, SimplifyQuery q, int depth,
		delegate KnownBits(KnownBits a0, KnownBits a1) knownBitsFunc)
	{
		APInt demandedEltsLHS = default;
		APInt demandedEltsRHS = default;
		GetHorizDemandedEltsForFirstOperand((int)q.mLayout.TypeSizeInBits(inst.mType), demandedElts, ref demandedEltsLHS, ref demandedEltsRHS);

		KnownBits ComputeForSingleOpFunc(Value op, ref APInt demandedEltsOp)
		{
			return knownBitsFunc(ComputeKnownBits(op, demandedEltsOp, q, depth + 1), ComputeKnownBits(op, demandedEltsOp.Shl(1), q, depth + 1));
		}

		if (demandedEltsRHS.IsZero)
			return ComputeForSingleOpFunc(inst.GetOperand(0), ref demandedEltsLHS);
		if (demandedEltsLHS.IsZero)
			return ComputeForSingleOpFunc(inst.GetOperand(1), ref demandedEltsRHS);

		return ComputeForSingleOpFunc(inst.GetOperand(0),
			ref demandedEltsLHS).IntersectWith(ComputeForSingleOpFunc(inst.GetOperand(1), ref demandedEltsRHS));
	}

	// Public so this can be used in `SimplifyDemandedUseBits`.
	public static KnownBits AnalyzeKnownBitsFromAndXorOr(User inst, KnownBits knownLHS, KnownBits knownRHS, SimplifyQuery sq, int depth = 0)
	{
		let fvTy = inst.mType.AsFixedVector;
		let demandedElts = (fvTy != null) ? APInt.AllOnes((int)fvTy.NumElements) : APInt(1, 1);

		return GetKnownBitsFromAndXorOr(inst, demandedElts, knownLHS, knownRHS, sq, depth);
	}

	/// Determine the possible constant range of vscale with the given bit width,
	/// based on the vscale_range function attribute.
	public static ConstantRange GetVScaleRange(IRFunction f, int bitWidth)
	{
		let attr = f.GetFnAttribute(.VScaleRange);
		// Without vscale_range, we only know that vscale is non-zero.
		if (!(attr != null))
			return ConstantRange(APInt(bitWidth, 1), APInt.Zero(bitWidth));

		int attrMin = attr.VScaleRangeMin;
		// Minimum is larger than vscale width, result is always poison.
		if (((int)MathExtras.BitWidth(attrMin)) > bitWidth)
			return ConstantRange.GetEmpty(bitWidth);

		let min = APInt(bitWidth, (uint64)attrMin);
		int? attrMax = attr.VScaleRangeMax;
		if ((!attrMax.HasValue) || (((int)MathExtras.BitWidth(attrMax.Value)) > bitWidth))
			return ConstantRange(min, APInt.Zero(bitWidth));

		return ConstantRange(min, APInt(bitWidth, (uint64)attrMax.Value) + APInt(APInt(bitWidth, (uint64)attrMax.Value).Width, 1));
	}

	/// Adjust \p Known for the given select \p Arm to include information from the
	/// select \p Cond.
	public static void AdjustKnownBitsForSelectArm(ref KnownBits known, Value cond, Value arm, bool invert, SimplifyQuery q, int depth = 0)
	{
		// If we have a constant arm, we are done.
		if (known.IsConstant)
			return;

		// See what condition implies about the bits of the select arm.
		var condRes = KnownBits(known.BitWidth);
		ComputeKnownBitsFromCond(arm, cond, ref condRes, q, invert, depth + 1);
		// If we don't get any information from the condition, no reason to
		// proceed.
		if (condRes.IsUnknown)
			return;

		// We can have conflict if the condition is dead. I.e if we have
		// (x | 64) < 32 ? (x | 64) : y
		// we will have conflict at bit 6 from the condition/the `or`.
		// In that case just return. Its not particularly important
		// what we do, as this select is going to be simplified soon.
		condRes = condRes.UnionWith(known);
		if (condRes.HasConflict)
			return;

		// Finally make sure the information we found is valid. This is relatively
		// expensive so it's left for the very end.
		if (!IsGuaranteedNotToBeUndef(arm, q.mAssumptions, q.mContext, q.mTree, depth + 1))
			return;

		// Finally, we know we get information from the condition and its valid,
		// so return it.
		known = condRes;
	}

	// Match a signed min+max clamp pattern like smax(smin(In, CHigh), CLow).
	// Returns the input and lower/upper bounds.
	static bool IsSignedMinMaxClamp(Value select, ref Value in_, ref APInt cLow, ref APInt cHigh)
	{
		Value lhs = null;
		Value rhs = null;
		SelectPatternFlavor spf = MatchSelectPattern(select, ref lhs, ref rhs).mFlavor;
		if ((spf != .SMax) && (spf != .SMin))
			return false;

		if (!Match(rhs, m_APInt(ref cLow)))
			return false;

		Value lhs2 = null;
		Value rhs2 = null;
		SelectPatternFlavor spf2 = MatchSelectPattern(lhs, ref lhs2, ref rhs2).mFlavor;
		if (GetInverseMinMaxFlavor(spf) != spf2)
			return false;

		if (!Match(rhs2, m_APInt(ref cHigh)))
			return false;

		if (spf == .SMin)
			Swap!(cLow, cHigh);

		in_ = lhs2;
		return cLow.SLe(cHigh);
	}

	static bool IsSignedMinMaxIntrinsicClamp(CallBase ii, ref APInt cLow, ref APInt cHigh)
	{
		IntrinsicID inverseID = ii.IntrinsicID.InverseMinMax;
		let innerII = AsIntrinsicInst(ii.GetOperand(0));
		if ((innerII == null) || (innerII.IntrinsicID != inverseID) || (!Match(ii.GetOperand(1), m_APInt(ref cLow))) ||
			(!Match(innerII.GetOperand(1), m_APInt(ref cHigh))))
			return false;

		if (ii.IntrinsicID == .Smin)
			Swap!(cLow, cHigh);
		return cLow.SLe(cHigh);
	}

	static void UnionWithMinMaxIntrinsicClamp(CallBase ii, ref KnownBits known)
	{
		APInt cLow = default;
		APInt cHigh = default;
		if (IsSignedMinMaxIntrinsicClamp(ii, ref cLow, ref cHigh))
			known = known.UnionWith(ConstantRange.GetNonEmpty(cLow, cHigh + APInt(cHigh.Width, 1)).ToKnownBits());
	}

	static void ComputeKnownBitsFromOperator(User inst, APInt demandedElts, ref KnownBits known, SimplifyQuery q, int depth)
	{
		int bitWidth = known.BitWidth;

		var known2 = KnownBits(bitWidth);
		switch (inst.AnyOpcode)
		{
		case .Load:
			if (let md = q.mFlagQuery.GetMetadata((MemoryInst)inst, (int)MDKind.Range))
				ComputeKnownBitsFromRangeMetadata(md, ref known);
		case .And:
			ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known, q, depth + 1);
			ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known2, q, depth + 1);

			known = GetKnownBitsFromAndXorOr(inst, demandedElts, known2, known, q, depth);
		case .Or:
			ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known, q, depth + 1);
			ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known2, q, depth + 1);

			known = GetKnownBitsFromAndXorOr(inst, demandedElts, known2, known, q, depth);
		case .Xor:
			ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known, q, depth + 1);
			ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known2, q, depth + 1);

			known = GetKnownBitsFromAndXorOr(inst, demandedElts, known2, known, q, depth);
		case .Mul:
			bool nsw = q.mFlagQuery.HasNoSignedWrap((User)inst);
			bool nuw = q.mFlagQuery.HasNoUnsignedWrap((User)inst);
			ComputeKnownBitsMul(inst.GetOperand(0), inst.GetOperand(1), nsw, nuw, demandedElts, ref known, ref known2, q, depth);
		case .UDiv:
			ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);
			ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known2, q, depth + 1);
			known = KnownBits.UDiv(known, known2, q.mFlagQuery.IsExact((Instruction)inst));
		case .SDiv:
			ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);
			ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known2, q, depth + 1);
			known = KnownBits.SDiv(known, known2, q.mFlagQuery.IsExact((Instruction)inst));
		case .Select:
			KnownBits ComputeForArm(Value arm, bool invert)
			{
				var res = KnownBits(known.BitWidth);
				ComputeKnownBits(arm, demandedElts, ref res, q, depth + 1);
				AdjustKnownBitsForSelectArm(ref res, inst.GetOperand(0), arm, invert, q, depth);
				return res;
			}
			// Only known if known in both the LHS and RHS.
			known = ComputeForArm(inst.GetOperand(1), false).IntersectWith(ComputeForArm(inst.GetOperand(2), true));
		case .FPTrunc, .FPExt, .FPToUI, .FPToSI, .SIToFP, .UIToFP:
			break;
		// Can't work with floating point.
		case .PtrToInt, .PtrToAddr, .IntToPtr:
			// Fall through and handle them the same as zext/trunc.
			fallthrough;
		case .ZExt, .Trunc:
			let srcTy = inst.GetOperand(0).mType;

			int srcBitWidth = 0;
			// Note that we handle pointer operands here because of inttoptr/ptrtoint
			// which fall through here.
			let scalarTy = srcTy.ScalarType;
			srcBitWidth = scalarTy.IsPointer ? q.mLayout.PointerBits(scalarTy.AddressSpace) : (int)q.mLayout.TypeSizeInBits(scalarTy);

			known = known.AnyExtOrTrunc(srcBitWidth);
			ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);
			{
				let inst2 = AsPossiblyNonNegInst(inst);
				if ((inst2 != null) && inst2.HasNonNeg && (!known.IsNegative))
					known.MakeNonNegative();
			}
			known = known.ZExtOrTrunc(bitWidth);
		case .BitCast:
			let srcTy = inst.GetOperand(0).mType;
			if ((srcTy.IsInteger || srcTy.IsPointer) && (!inst.mType.IsVector))
			{
				// TODO: For now, not handling conversions like:
				// (bitcast i64 %x to <2 x i32>)
				ComputeKnownBits(inst.GetOperand(0), ref known, q, depth + 1);
				break;
			}

			Value v = null;
			// Handle bitcast from floating point to integer.
			if (Match(inst, m_ElementWiseBitCast(m_Value(ref v))) && v.mType.IsFPOrFPVector)
			{
				let fpType = v.mType.ScalarType;
				var result = ComputeKnownFPClass(v, demandedElts, .All, q, depth + 1);
				FPClassTest fpClasses = result.mKnownFPClasses;

				// TODO: Treat it as zero/poison if the use of I is unreachable.
				if (fpClasses == .None)
					break;

				if (result.IsKnownNever((FPClassTest.Normal | FPClassTest.Subnormal) | FPClassTest.NaN))
				{
					known.SetAllConflict();

					if ((fpClasses & FPClassTest.Inf) != 0)
						known = known.IntersectWith(KnownBits.MakeConstant(APFloat.Infinity(fpType.FloatKind).mBits));

					if ((fpClasses & FPClassTest.Zero) != 0)
						known = known.IntersectWith(KnownBits.MakeConstant(APInt.Zero(fpType.ScalarSizeInBits)));

					known.mZero.ClearSignBit();
					known.mOne.ClearSignBit();
				}

				if (result.mSignBit.HasValue)
				{
					if (result.mSignBit.Value)
						known.MakeNegative();
					else
						known.MakeNonNegative();
				}

				break;
			}

			// Handle cast from vector integer type to scalar or vector integer.
			let srcVecTy = srcTy.AsFixedVector;
			if ((srcVecTy == null) || (!srcVecTy.ElementType.IsInteger) || (!inst.mType.IsIntOrIntVector) || inst.mType.IsScalableVector)
				break;

			int numElts = demandedElts.Width;
			bool isLE = !q.mLayout.mBigEndian;
			// Look through a cast from narrow vector elements to wider type.
			// Examples: v4i32 -> v2i64, v3i8 -> v24
			int subBitWidth = srcVecTy.ScalarSizeInBits;
			if ((bitWidth % subBitWidth) == 0)
			{
				// Known bits are automatically intersected across demanded elements of a
				// vector. So for example, if a bit is computed as known zero, it must be
				// zero across all demanded elements of the vector.
				//
				// For this bitcast, each demanded element of the output is sub-divided
				// across a set of smaller vector elements in the source vector. To get
				// the known bits for an entire element of the output, compute the known
				// bits for each sub-element sequentially. This is done by shifting the
				// one-set-bit demanded elements parameter across the sub-elements for
				// consecutive calls to computeKnownBits. We are using the demanded
				// elements parameter as a mask operator.
				//
				// The known bits of each sub-element are then inserted into place
				// (dependent on endian) to form the full result of known bits.
				int subScale = bitWidth / subBitWidth;
				var subDemandedElts = APInt.Zero(numElts * subScale);
				for (int i = 0; i != numElts; i++)
				{
					if (demandedElts[i])
						subDemandedElts.SetBit(i * subScale);
				}

				var knownSrc = KnownBits(subBitWidth);
				for (int i = 0; i != subScale; i++)
				{
					ComputeKnownBits(inst.GetOperand(0), subDemandedElts.Shl(i), ref knownSrc, q, depth + 1);
					int shiftElt = isLE ? i : (subScale - 1) - i;
					known.InsertBits(knownSrc, shiftElt * subBitWidth);
				}
			}
			// Look through a cast from wider vector elements to narrow type.
			// Examples: v2i64 -> v4i32
			if ((subBitWidth % bitWidth) == 0)
			{
				int subScale = subBitWidth / bitWidth;
				var knownSrc = KnownBits(subBitWidth);
				let subDemandedElts = APInt.ScaleBitMask(demandedElts, numElts / subScale);
				ComputeKnownBits(inst.GetOperand(0), subDemandedElts, ref knownSrc, q, depth + 1);

				known.SetAllConflict();
				for (int i = 0; i != numElts; i++)
				{
					if (demandedElts[i])
					{
						int shifts = isLE ? i : (numElts - 1) - i;
						int offset = (shifts % subScale) * bitWidth;
						known = known.IntersectWith(knownSrc.ExtractBits(bitWidth, offset));
						if (known.IsUnknown)
							break;
					}
				}
			}
		case .SExt:
			// Compute the bits in the result that are not present in the input.
			int srcBitWidth = inst.GetOperand(0).mType.ScalarSizeInBits;

			known = known.Trunc(srcBitWidth);
			ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);
			// If the sign bit of the input is known set or clear, then we know the
			// top bits of the result.
			known = known.SExt(bitWidth);
		case .Shl:
			bool nuw = q.mFlagQuery.HasNoUnsignedWrap((User)inst);
			bool nsw = q.mFlagQuery.HasNoSignedWrap((User)inst);
			KnownBits Kf(KnownBits knownVal, KnownBits knownAmt, bool shAmtNonZero)
			{
				return KnownBits.Shl(knownVal, knownAmt, nuw, nsw, shAmtNonZero);
			}
			ComputeKnownBitsFromShiftOperator(inst, demandedElts, ref known, ref known2, q, depth, scope => Kf);
			// Trailing zeros of a right-shifted constant never decrease.
			APInt c = default;
			if (Match(inst.GetOperand(0), m_APInt(ref c)))
				known.mZero.SetLowBits(c.CountTrailingZeros());
		case .LShr:
			bool exact = q.mFlagQuery.IsExact((Instruction)inst);
			KnownBits Kf(KnownBits knownVal, KnownBits knownAmt, bool shAmtNonZero)
			{
				return KnownBits.LShr(knownVal, knownAmt, shAmtNonZero, exact);
			}
			ComputeKnownBitsFromShiftOperator(inst, demandedElts, ref known, ref known2, q, depth, scope => Kf);
			// Leading zeros of a left-shifted constant never decrease.
			APInt c = default;
			if (Match(inst.GetOperand(0), m_APInt(ref c)))
				known.mZero.SetHighBits(c.CountLeadingZeros());
		case .AShr:
			bool exact = q.mFlagQuery.IsExact((Instruction)inst);
			KnownBits Kf(KnownBits knownVal, KnownBits knownAmt, bool shAmtNonZero)
			{
				return KnownBits.AShr(knownVal, knownAmt, shAmtNonZero, exact);
			}
			ComputeKnownBitsFromShiftOperator(inst, demandedElts, ref known, ref known2, q, depth, scope => Kf);
		case .Sub:
			bool nsw = q.mFlagQuery.HasNoSignedWrap((User)inst);
			bool nuw = q.mFlagQuery.HasNoUnsignedWrap((User)inst);
			ComputeKnownBitsAddSub(false, inst.GetOperand(0), inst.GetOperand(1), nsw, nuw, demandedElts, ref known, ref known2, q, depth);
		case .Add:
			bool nsw = q.mFlagQuery.HasNoSignedWrap((User)inst);
			bool nuw = q.mFlagQuery.HasNoUnsignedWrap((User)inst);
			ComputeKnownBitsAddSub(true, inst.GetOperand(0), inst.GetOperand(1), nsw, nuw, demandedElts, ref known, ref known2, q, depth);
		case .SRem:
			ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);
			ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known2, q, depth + 1);
			known = KnownBits.SRem(known, known2);
		case .URem:
			ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);
			ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known2, q, depth + 1);
			known = KnownBits.URem(known, known2);
		case .Alloca:
			known.mZero.SetLowBits(MathExtras.Log2(((AllocaInst)inst).mAlign));
		case .GetElementPtr:
			// Analyze all of the subscripts of this getelementptr instruction
			// to determine if we can prove known low zero bits.
			ComputeKnownBits(inst.GetOperand(0), ref known, q, depth + 1);
			// Accumulate the constant indices in a separate variable
			// to minimize the number of calls to computeForAddSub.
			int indexWidth = q.mLayout.IndexBits(inst.mType.AddressSpace);
			var accConstIndices = APInt(indexWidth, 0);

			void AddIndexToKnown(KnownBits indexBits)
			{
				if (indexWidth == bitWidth)
				{
					// Note that inbounds does *not* guarantee nsw for the addition, as only
					// the offset is signed, while the base address is unsigned.
					known = KnownBits.Add(known, indexBits);
				}
				else
				{
					// If the index width is smaller than the pointer width, only add the
					// value to the low bits.
					known.InsertBits(KnownBits.Add(known.Trunc(indexWidth), indexBits), 0);
				}
			}

			var gti = GepTypeBegin(inst);
			for (int i = 1, int e = inst.NumOperands; i != e; ++i , gti++)
			{
				// TrailZ can only become smaller, short-circuit if we hit zero.
				if (known.IsUnknown)
					break;

				var index = inst.GetOperand(i);

				// Handle case when index is zero.
				let cIndex = index as Constant;
				if ((cIndex != null) && cIndex.IsZeroValue)
					continue;

				if (let sTy = gti.StructTypeOrNull)
				{
					// Handle struct member offset arithmetic.

					if (cIndex.mType.IsVector)
						index = cIndex.GetSplatValue();

					int idx = (int)((ConstantInt)index).ZExtValue;
					let sl = q.mLayout.GetStructLayout(sTy);
					uint64 offset = sl.mOffsets[idx];
					accConstIndices += APInt(accConstIndices.Width, offset);
					continue;
				}

				// Handle array index arithmetic.
				let indexedTy = gti.IndexedType;
				if (!indexedTy.IsSized)
				{
					known.ResetAll();
					break;
				}

				let stride = gti.GetSequentialElementStride(q.mLayout);
				uint64 strideInBytes = stride;
				if (!stride.IsScalable)
				{
					// Fast path for constant offset.
					if (let ci = index as ConstantInt)
					{
						accConstIndices += ci.mValue.SExtOrTrunc(indexWidth) * APInt(ci.mValue.SExtOrTrunc(indexWidth).Width, strideInBytes);
						continue;
					}
				}

				let indexBits = (ComputeKnownBits(index, q, depth + 1)).SExtOrTrunc(indexWidth);
				var scalingFactor = KnownBits(indexWidth);
				// Multiply by current sizeof type.
				// &A[i] == A + i * sizeof(*A[i]).
				if (stride.IsScalable)
				{
					// For scalable types the only thing we know about sizeof is
					// that this is a multiple of the minimum size.
					scalingFactor.mZero.SetLowBits(MathExtras.CountTrailingZeros(strideInBytes));
				}
				else
					scalingFactor = KnownBits.MakeConstant(APInt(indexWidth, strideInBytes));
				AddIndexToKnown(KnownBits.Mul(indexBits, scalingFactor));
			}
			if ((!known.IsUnknown) && (!accConstIndices.IsZero))
				AddIndexToKnown(KnownBits.MakeConstant(accConstIndices));
		case .PHI:
			let p = (PHINode)inst;
			Instruction bo = null;
			Value r = null;
			Value l = null;
			if (MatchSimpleRecurrence(p, ref bo, ref r, ref l))
			{
				// Handle the case of a simple two-predecessor recurrence PHI.
				// There's a lot more that could theoretically be done here, but
				// this is sufficient to catch some interesting cases.
				Opcode opcode = bo.mOpcode;

				switch (opcode)
				{
				// If this is a shift recurrence, we know the bits being shifted in. We
				// can combine that with information about the start value of the
				// recurrence to conclude facts about the result. If this is a udiv
				// recurrence, we know that the result can never exceed either the
				// numerator or the start value, whichever is greater.
				case .LShr, .AShr, .Shl, .UDiv:
					if (bo.GetOperand(0) != inst)
						break;
					fallthrough;
				// For a urem recurrence, the result can never exceed the start value. The
				// phi could either be the numerator or the denominator.
				case .URem:

					// We have matched a recurrence of the form:
					// %iv = [R, %entry], [%iv.next, %backedge]
					// %iv.next = shift_op %iv, L
					// Recurse with the phi context to avoid concern about whether facts
					// inferred hold at original context instruction.  TODO: It may be
					// correct to use the original context.  IF warranted, explore and
					// add sufficient tests to cover.
					var recQ = q.WithoutCondContext;
					recQ.mContext = p;
					ComputeKnownBits(r, demandedElts, ref known2, recQ, depth + 1);
					switch (opcode)
					{
					case .Shl:
						// A shl recurrence will only increase the tailing zeros
						known.mZero.SetLowBits(known2.CountMinTrailingZeros);
					case .LShr, .UDiv, .URem:
						// lshr, udiv, and urem recurrences will preserve the leading zeros of
						// the start value.
						known.mZero.SetHighBits(known2.CountMinLeadingZeros);
					case .AShr:
						// An ashr recurrence will extend the initial sign bit
						known.mZero.SetHighBits(known2.CountMinLeadingZeros);
						known.mOne.SetHighBits(known2.CountMinLeadingOnes);
					default:
					}
				// Check for operations that have the property that if
				// both their operands have low zero bits, the result
				// will have low zero bits.
				case .Add, .Sub, .And, .Or, .Mul:
					// Change the context instruction to the "edge" that flows into the
					// phi. This is important because that is where the value is actually
					// "evaluated" even though it is used later somewhere else. (see also
					// D69571).
					var recQ = q.WithoutCondContext;

					int opNum = (p.GetOperand(0) == r) ? 0 : 1;
					let rInst = p.GetIncomingBlock(opNum).Terminator;
					let lInst = p.GetIncomingBlock(1 - opNum).Terminator;

					// Ok, we have a PHI of the form L op= R. Check for low
					// zero bits.
					recQ.mContext = rInst;
					ComputeKnownBits(r, demandedElts, ref known2, recQ, depth + 1);

					// We need to take the minimum number of known bits
					var known3 = KnownBits(bitWidth);
					recQ.mContext = lInst;
					ComputeKnownBits(l, demandedElts, ref known3, recQ, depth + 1);

					known.mZero.SetLowBits(Math.Min(known2.CountMinTrailingZeros, known3.CountMinTrailingZeros));

					let overflowOp = AsOverflowingBinaryOperator(bo);
					if ((overflowOp == null) || (!q.mFlagQuery.HasNoSignedWrap(overflowOp)))
						break;

					switch (opcode)
					{
					// If initial value of recurrence is nonnegative, and we are adding
					// a nonnegative number with nsw, the result can only be nonnegative
					// or poison value regardless of the number of times we execute the
					// add in phi recurrence. If initial value is negative and we are
					// adding a negative number with nsw, the result can only be
					// negative or poison value. Similar arguments apply to sub and mul.
					//
					// (add non-negative, non-negative) --> non-negative
					// (add negative, negative) --> negative
					case .Add:
						if (known2.IsNonNegative && known3.IsNonNegative)
							known.MakeNonNegative();
						else if (known2.IsNegative && known3.IsNegative)
							known.MakeNegative();
					// (sub nsw non-negative, negative) --> non-negative
					// (sub nsw negative, non-negative) --> negative
					case .Sub:
						if (bo.GetOperand(0) != inst)
							break;
						if (known2.IsNonNegative && known3.IsNegative)
							known.MakeNonNegative();
						else if (known2.IsNegative && known3.IsNonNegative)
							known.MakeNegative();
					// (mul nsw non-negative, non-negative) --> non-negative
					case .Mul:
						if (known2.IsNonNegative && known3.IsNonNegative)
							known.MakeNonNegative();
					default:
						break;
					}
				default:
					break;
				}
			}

			// Unreachable blocks may have zero-operand PHI nodes.
			if (p.NumIncoming == 0)
				break;

			// Otherwise take the unions of the known bit sets of the operands,
			// taking conservative care to avoid excessive recursion.
			if ((depth < (cMaxAnalysisRecursionDepth - 1)) && known.IsUnknown)
			{
				// Skip if every incoming value references to ourself.
				if (p.ConstantValue is UndefValue)
					break;

				known.SetAllConflict();
				for (var u in p.OperandUses)
				{
					Value incValue = null;
					PHINode cxtPhi = null;
					Instruction cxtI = null;
					BreakSelfRecursivePHI(u, p, ref incValue, ref cxtI, &cxtPhi);
					// Skip direct self references.
					if (incValue == p)
						continue;

					// Change the context instruction to the "edge" that flows into the
					// phi. This is important because that is where the value is actually
					// "evaluated" even though it is used later somewhere else. (see also
					// D69571).
					let recQ = q.WithoutCondContext.GetWithInstruction(cxtI);

					known2 = KnownBits(bitWidth);

					// Recurse, but cap the recursion to one level, because we don't
					// want to waste time spinning around in loops.
					// TODO: See if we can base recursion limiter on number of incoming phi
					// edges so we don't overly clamp analysis.
					ComputeKnownBits(incValue, demandedElts, ref known2, recQ, cMaxAnalysisRecursionDepth - 1);

					// See if we can further use a conditional branch into the phi
					// to help us determine the range of the value.
					if (!known2.IsConstant)
					{
						SameSignPredicate pred = .();
						APInt rhsc = default;
						BasicBlock trueSucc = null;
						BasicBlock falseSucc = null;
						// TODO: Use RHS Value and compute range from its known bits.
						if (Match(recQ.mContext,
							m_Br(m_c_ICmp(ref pred, m_Specific(incValue), m_APInt(ref rhsc)), m_BasicBlock(ref trueSucc),
							m_BasicBlock(ref falseSucc))))
						{
							// Check for cases of duplicate successors.
							if ((trueSucc == cxtPhi.mParent) != (falseSucc == cxtPhi.mParent))
							{
								// If we're using the false successor, invert the predicate.
								if (falseSucc == cxtPhi.mParent)
									pred = SameSignPredicate(pred.Inverse);
								// Get the knownbits implied by the incoming phi condition.
								let cr = ConstantRange.MakeExactICmpRegion(pred, rhsc);
								let knownUnion = known2.UnionWith(cr.ToKnownBits());
								// We can have conflicts here if we are analyzing deadcode (its
								// impossible for us reach this BB based the icmp).
								if (knownUnion.HasConflict)
								{
									// No reason to continue analyzing in a known dead region, so
									// just resetAll and break. This will cause us to also exit the
									// outer loop.
									known.ResetAll();
									break;
								}
								known2 = knownUnion;
							}
						}
					}

					known = known.IntersectWith(known2);
					// If all bits have been ruled out, there's no need to check
					// more operands.
					if (known.IsUnknown)
						break;
				}
			}
		case .Call, .Invoke:
			// If range metadata is attached to this call, set known bits from that,
			// and then intersect with known bits based on other properties of the
			// function.
			if (let md = q.mFlagQuery.GetMetadata((Instruction)inst, (int)MDKind.Range))
				ComputeKnownBitsFromRangeMetadata(md, ref known);

			let cb = (CallBase)inst;

			if (let range = cb.Range)
				known = known.UnionWith(range.ToKnownBits());

			if (let rv = cb.ReturnedArgOperand)
			{
				if (rv.mType == inst.mType)
				{
					ComputeKnownBits(rv, ref known2, q, depth + 1);
					known = known.UnionWith(known2);
					// If the function doesn't return properly for all input values
					// (e.g. unreachable exits) then there might be conflicts between the
					// argument value and the range metadata. Simply discard the known bits
					// in case of conflicts.
					if (known.HasConflict)
						known.ResetAll();
				}
			}
			if (let ii = AsIntrinsicInst(inst))
			{
				switch (ii.IntrinsicID)
				{
				case .Abs:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known2, q, depth + 1);
					bool intMinIsPoison = Match(ii.GetOperand(1), m_One());
					known = known.UnionWith(known2.Abs(intMinIsPoison));
				case .Bitreverse:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known2, q, depth + 1);
					known = known.UnionWith(known2.ReverseBits());
				case .Bswap:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known2, q, depth + 1);
					known = known.UnionWith(known2.ByteSwap());
				case .Ctlz:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known2, q, depth + 1);
					// If we have a known 1, its position is our upper bound.
					int possibleLZ = known2.CountMaxLeadingZeros;
					// If this call is poison for 0 input, the result will be less than 2^n.
					if (ii.GetOperand(1) == ConstantInt.True(ii.Context))
						possibleLZ = Math.Min(possibleLZ, bitWidth - 1);
					int lowBits = MathExtras.BitWidth(possibleLZ);
					known.mZero.SetBitsFrom(lowBits);
				case .Cttz:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known2, q, depth + 1);
					// If we have a known 1, its position is our upper bound.
					int possibleTZ = known2.CountMaxTrailingZeros;
					// If this call is poison for 0 input, the result will be less than 2^n.
					if (ii.GetOperand(1) == ConstantInt.True(ii.Context))
						possibleTZ = Math.Min(possibleTZ, bitWidth - 1);
					int lowBits = MathExtras.BitWidth(possibleTZ);
					known.mZero.SetBitsFrom(lowBits);
				case .Ctpop:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known2, q, depth + 1);
					// We can bound the space the count needs.  Also, bits known to be zero
					// can't contribute to the population.
					int bitsPossiblySet = known2.CountMaxPopulation;
					int lowBits = MathExtras.BitWidth(bitsPossiblySet);
					known.mZero.SetBitsFrom(lowBits);
				// TODO: we could bound KnownOne using the lower bound on the number
				// of bits which might be set provided by popcnt KnownOne2.
				case .Fshr, .Fshl:
					APInt sa = default;
					if (!Match(inst.GetOperand(2), m_APInt(ref sa)))
						break;

					// Normalize to funnel shift left.
					uint64 shiftAmt = sa.URem((uint64)bitWidth);
					if (ii.IntrinsicID == .Fshr)
						shiftAmt = ((uint64)bitWidth) - shiftAmt;

					var known3 = KnownBits(bitWidth);
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known2, q, depth + 1);
					ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known3, q, depth + 1);

					known2 <<= ((int)shiftAmt);
					known3 >>= ((int)(((uint64)bitWidth) - shiftAmt));
					known = known2.UnionWith(known3);
				case .UaddSat:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);
					ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known2, q, depth + 1);
					known = KnownBits.UaddSat(known, known2);
				case .UsubSat:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);
					ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known2, q, depth + 1);
					known = KnownBits.UsubSat(known, known2);
				case .SaddSat:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);
					ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known2, q, depth + 1);
					known = KnownBits.SaddSat(known, known2);
				case .SsubSat:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);
					ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known2, q, depth + 1);
					known = KnownBits.SsubSat(known, known2);
				// Vec reverse preserves bits from input vec.
				case .VectorReverse:
					ComputeKnownBits(inst.GetOperand(0), demandedElts.ReverseBits(), ref known, q, depth + 1);
				// for min/max/and/or reduce, any bit common to each element in the
				// input vec is set in the output.
				case .VectorReduceAnd, .VectorReduceOr, .VectorReduceUmax, .VectorReduceUmin, .VectorReduceSmax, .VectorReduceSmin:
					ComputeKnownBits(inst.GetOperand(0), ref known, q, depth + 1);
				case .VectorReduceXor:
					ComputeKnownBits(inst.GetOperand(0), ref known, q, depth + 1);
					// The zeros common to all vecs are zero in the output.
					// If the number of elements is odd, then the common ones remain. If the
					// number of elements is even, then the common ones becomes zeros.
					let vecTy = inst.GetOperand(0).mType;
					// Even, so the ones become zeros.
					bool evenCnt = vecTy.ElementCount.IsKnownEven;
					if (evenCnt)
						known.mZero |= known.mOne;
					// Maybe even element count so need to clear ones.
					if (vecTy.IsScalable || evenCnt)
						known.mOne.ClearAllBits();
				case .VectorReduceAdd:
					let vecTy = inst.GetOperand(0).mType.AsFixedVector;
					if (vecTy == null)
						break;
					ComputeKnownBits(inst.GetOperand(0), ref known, q, depth + 1);
					known = known.ReduceAdd((int)vecTy.NumElements);
				case .Umin:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);
					ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known2, q, depth + 1);
					known = KnownBits.UMin(known, known2);
				case .Umax:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);
					ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known2, q, depth + 1);
					known = KnownBits.UMax(known, known2);
				case .Smin:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);
					ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known2, q, depth + 1);
					known = KnownBits.SMin(known, known2);
					UnionWithMinMaxIntrinsicClamp(ii, ref known);
				case .Smax:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);
					ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known2, q, depth + 1);
					known = KnownBits.SMax(known, known2);
					UnionWithMinMaxIntrinsicClamp(ii, ref known);
				case .Ptrmask:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);

					let mask = inst.GetOperand(1);
					known2 = KnownBits(mask.mType.ScalarSizeInBits);
					ComputeKnownBits(mask, demandedElts, ref known2, q, depth + 1);
					// TODO: 1-extend would be more precise.
					known &= known2.AnyExtOrTrunc(bitWidth);
				case .X86Sse2PmulhW, .X86Avx2PmulhW, .X86Avx512PmulhW512:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);
					ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known2, q, depth + 1);
					known = KnownBits.Mulhs(known, known2);
				case .X86Sse2PmulhuW, .X86Avx2PmulhuW, .X86Avx512PmulhuW512:
					ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth + 1);
					ComputeKnownBits(inst.GetOperand(1), demandedElts, ref known2, q, depth + 1);
					known = KnownBits.Mulhu(known, known2);
				case .X86Sse42Crc326464:
					known.mZero.SetBitsFrom(32);
				case .X86Ssse3PhaddD128, .X86Ssse3PhaddW128, .X86Avx2PhaddD, .X86Avx2PhaddW:
					known = ComputeKnownBitsForHorizontalOperation(inst, demandedElts, q, depth,
						scope (knownLHS, knownRHS) => KnownBits.Add(knownLHS, knownRHS));
				case .X86Ssse3PhaddSw128, .X86Avx2PhaddSw:
					known = ComputeKnownBitsForHorizontalOperation(inst, demandedElts, q, depth, scope => KnownBits.SaddSat);
				case .X86Ssse3PhsubD128, .X86Ssse3PhsubW128, .X86Avx2PhsubD, .X86Avx2PhsubW:
					known = ComputeKnownBitsForHorizontalOperation(inst, demandedElts, q, depth,
						scope (knownLHS, knownRHS) => KnownBits.Sub(knownLHS, knownRHS));
				case .X86Ssse3PhsubSw128, .X86Avx2PhsubSw:
					known = ComputeKnownBitsForHorizontalOperation(inst, demandedElts, q, depth, scope => KnownBits.SsubSat);
				case .Vscale:
					if ((ii.mParent == null) || (ii.Func == null))
						break;

					known = GetVScaleRange(ii.Func, bitWidth).ToKnownBits();
				default:
					break;
				}
			}
		case .ShuffleVector:
			if (let splat = GetSplatValue(inst))
			{
				ComputeKnownBits(splat, ref known, q, depth + 1);
				break;
			}

			let shuf = inst as ShuffleVectorInst;
			// FIXME: Do we need to handle ConstantExpr involving shufflevectors?
			if (shuf == null)
			{
				known.ResetAll();
				return;
			}
			// For undef elements, we don't know anything about the common state of
			// the shuffle result.
			APInt demandedLHS = default;
			APInt demandedRHS = default;
			if (!GetShuffleDemandedElts(shuf, demandedElts, ref demandedLHS, ref demandedRHS))
			{
				known.ResetAll();
				return;
			}
			known.SetAllConflict();
			if (!demandedLHS.IsZero)
			{
				let lhs = shuf.GetOperand(0);
				ComputeKnownBits(lhs, demandedLHS, ref known, q, depth + 1);
				// If we don't know any bits, early out.
				if (known.IsUnknown)
					break;
			}
			if (!demandedRHS.IsZero)
			{
				let rhs = shuf.GetOperand(1);
				ComputeKnownBits(rhs, demandedRHS, ref known2, q, depth + 1);
				known = known.IntersectWith(known2);
			}
		case .InsertElement:
			if (inst.mType.IsScalableVector)
			{
				known.ResetAll();
				return;
			}
			let vec = inst.GetOperand(0);
			let elt = inst.GetOperand(1);
			let cIdx = inst.GetOperand(2) as ConstantInt;
			int numElts = demandedElts.Width;
			var demandedVecElts = demandedElts;
			bool needsElt = true;
			// If we know the index we are inserting too, clear it from Vec check.
			if ((cIdx != null) && cIdx.mValue.ULt((uint64)numElts))
			{
				demandedVecElts.ClearBit((int)cIdx.ZExtValue);
				needsElt = demandedElts[(int)cIdx.ZExtValue];
			}

			known.SetAllConflict();
			if (needsElt)
			{
				ComputeKnownBits(elt, ref known, q, depth + 1);
				// If we don't know any bits, early out.
				if (known.IsUnknown)
					break;
			}

			if (!demandedVecElts.IsZero)
			{
				ComputeKnownBits(vec, demandedVecElts, ref known2, q, depth + 1);
				known = known.IntersectWith(known2);
			}
		case .ExtractElement:
			// Look through extract element. If the index is non-constant or
			// out-of-range demand all elements, otherwise just the extracted element.
			let vec = inst.GetOperand(0);
			let idx = inst.GetOperand(1);
			let cIdx = idx as ConstantInt;
			if (vec.mType.IsScalableVector)
			{
				// FIXME: there's probably *something* we can do with scalable vectors
				known.ResetAll();
				break;
			}
			int numElts = (int)vec.mType.NumElements;
			var demandedVecElts = APInt.AllOnes(numElts);
			if ((cIdx != null) && cIdx.mValue.ULt((uint64)numElts))
				demandedVecElts = APInt.OneBit(numElts, (int)cIdx.ZExtValue);
			ComputeKnownBits(vec, demandedVecElts, ref known, q, depth + 1);
		case .ExtractValue:
			if (let ii = AsIntrinsicInst(inst.GetOperand(0)))
			{
				let evi = (ValueIndexInst)inst;
				if (evi.mIndices.Count != 1)
					break;
				if (evi.mIndices[0] == 0)
				{
					switch (ii.IntrinsicID)
					{
					case .UaddWithOverflow, .SaddWithOverflow:
						ComputeKnownBitsAddSub(true, ii.GetOperand(0), ii.GetOperand(1), false, false, demandedElts, ref known, ref known2, q, depth);
					case .UsubWithOverflow, .SsubWithOverflow:
						ComputeKnownBitsAddSub(false, ii.GetOperand(0), ii.GetOperand(1), false, false, demandedElts, ref known, ref known2, q,
							depth);
					case .UmulWithOverflow, .SmulWithOverflow:
						ComputeKnownBitsMul(ii.GetOperand(0), ii.GetOperand(1), false, false, demandedElts, ref known, ref known2, q, depth);
					default:
						break;
					}
				}
			}
		case .Freeze:
			if (IsGuaranteedNotToBePoison(inst.GetOperand(0), q.mAssumptions, q.mContext, q.mTree, depth + 1))
				ComputeKnownBits(inst.GetOperand(0), ref known, q, depth + 1);
		default:
			break;
		}
	}

	/// Determine which bits of V are known to be either zero or one and return
	/// them.
	public static KnownBits ComputeKnownBits(Value v, APInt demandedElts, SimplifyQuery q, int depth = 0)
	{
		var known = KnownBits(GetBitWidth(v.mType, q.mLayout));
		ComputeKnownBits(v, demandedElts, ref known, q, depth);
		return known;
	}

	/// Determine which bits of V are known to be either zero or one and return
	/// them.
	public static KnownBits ComputeKnownBits(Value v, SimplifyQuery q, int depth = 0)
	{
		var known = KnownBits(GetBitWidth(v.mType, q.mLayout));
		ComputeKnownBits(v, ref known, q, depth);
		return known;
	}

	/// Determine which bits of V are known to be either zero or one and return
	/// them in the Known bit set.
	///
	/// NOTE: we cannot consider 'undef' to be "IsZero" here.  The problem is that
	/// we cannot optimize based on the assumption that it is zero without changing
	/// it to be an explicit zero.  If we don't change it to zero, other code could
	/// optimized based on the contradictory assumption that it is non-zero.
	/// Because instcombine aggressively folds operations with undef args anyway,
	/// this won't lose us code quality.
	///
	/// This function is defined on values with integer type, values with pointer
	/// type, and vectors of integers.  In the case
	/// where V is a vector, known zero, and known one values are the
	/// same width as the vector element, and the bit is set only if it is true
	/// for all of the demanded elements in the vector specified by DemandedElts.
	public static void ComputeKnownBits(Value v, APInt demandedElts, ref KnownBits known, SimplifyQuery q, int depth)
	{
		if (demandedElts.IsZero)
		{
			// No demanded elts, better to assume we don't know anything.
			known.ResetAll();
			return;
		}

		APInt c = default;
		if (Match(v, m_APInt(ref c)))
		{
			// We know all of the bits for a scalar constant or a splat vector constant!
			known = KnownBits.MakeConstant(c);
			return;
		}
		// Null and aggregate-zero are all-zeros.
		if ((v is ConstantPointerNull) || (v is ConstantAggregateZero))
		{
			known.SetAllZero();
			return;
		}
		// Handle a constant vector by taking the intersection of the known bits of
		// each element.
		if (let cdv = AsConstantDataVector(v))
		{
			// We know that CDV must be a vector of integers. Take the intersection of
			// each element.
			known.SetAllConflict();
			for (int i = 0, int e = (int)cdv.mType.NumElements; i != e; i++)
			{
				if (!demandedElts[i])
					continue;
				let elt = cdv.GetElementAsAPInt(i);
				known.mZero &= ~elt;
				known.mOne &= elt;
			}
			if (known.HasConflict)
				known.ResetAll();
			return;
		}

		if (let cv = AsConstantVector(v))
		{
			// We know that CV must be a vector of integers. Take the intersection of
			// each element.
			known.SetAllConflict();
			for (int i = 0, int e = cv.NumOperands; i != e; i++)
			{
				if (!demandedElts[i])
					continue;
				let element = cv.GetAggregateElement(i);
				if (element is PoisonValue)
					continue;
				let elementCI = element as ConstantInt;
				if (elementCI == null)
				{
					known.ResetAll();
					return;
				}
				let elt = elementCI.mValue;
				known.mZero &= ~elt;
				known.mOne &= elt;
			}
			if (known.HasConflict)
				known.ResetAll();
			return;
		}

		// Start out not knowing anything.
		known.ResetAll();

		// We can't imply anything about undefs.
		if (v is UndefValue)
			return;

		// There's no point in looking through other users of ConstantData for
		// assumptions.  Confirm that we've handled them all.

		if (let a = v as Argument)
		{
			if (let range = a.Range)
				known = range.ToKnownBits();
		}

		// All recursive calls that increase depth must come after this.
		if (depth == cMaxAnalysisRecursionDepth)
			return;

		// A weak GlobalAlias is totally unknown. A non-weak GlobalAlias has
		// the bits of its aliasee.
		if (let ga = AsGlobalAlias(v))
		{
			if (!ga.IsInterposable)
				ComputeKnownBits(ga.Target, ref known, q, depth + 1);
			return;
		}

		if (let inst = AsOperator(v))
			ComputeKnownBitsFromOperator(inst, demandedElts, ref known, q, depth);
		else if (let gv = v as GlobalValue)
		{
			if (let cr = gv.AbsoluteSymbolRange)
				known = cr.ToKnownBits();
		}

		// Aligned pointers have trailing zeros - refine Known.Zero set
		if (v.mType.IsPointer)
		{
			let alignment = v.GetPointerAlignment(q.mLayout);
			known.mZero.SetLowBits(MathExtras.Log2(alignment));
		}

		// computeKnownBitsFromContext strictly refines Known.
		// Therefore, we run them after computeKnownBitsFromOperator.
		// Check whether we can determine known bits from context such as assumes.
		ComputeKnownBitsFromContext(v, ref known, q, depth);
	}

	/// Try to detect a recurrence that the value of the induction variable is
	/// always a power of two (or zero).
	static bool IsPowerOfTwoRecurrence(PHINode pn, bool orZero, ref SimplifyQuery q, int depth)
	{
		Instruction bo = null;
		Value start = null;
		Value step = null;
		if (!MatchSimpleRecurrence(pn, ref bo, ref start, ref step))
			return false;

		// Initial value must be a power of two.
		for (let u in pn.OperandUses)
		{
			if (u.mValue == start)
			{
				// Initial value comes from a different BB, need to adjust context
				// instruction for analysis.
				q.mContext = pn.GetIncomingBlock(u).Terminator;
				if (!IsKnownToBeAPowerOfTwo(start, orZero, q, depth))
					return false;
			}
		}

		// Except for Mul, the induction variable must be on the left side of the
		// increment expression, otherwise its value can be arbitrary.
		if ((bo.mOpcode != .Mul) && (bo.GetOperand(1) != step))
			return false;

		q.mContext = bo.mParent.Terminator;
		switch (bo.mOpcode)
		{
		case .Mul:
			// Power of two is closed under multiplication.
			return (orZero || q.mFlagQuery.HasNoUnsignedWrap(bo) || q.mFlagQuery.HasNoSignedWrap(bo)) &&
				IsKnownToBeAPowerOfTwo(step, orZero, q, depth);
		case .SDiv:
			// Start value must not be signmask for signed division, so simply being a
			// power of two is not sufficient, and it has to be a constant.
			if ((!Match(start, m_Power2())) || Match(start, m_SignMask()))
				return false;
			fallthrough;
		case .UDiv:
			// Divisor must be a power of two.
			// If OrZero is false, cannot guarantee induction variable is non-zero after
			// division, same for Shr, unless it is exact division.
			return (orZero || q.mFlagQuery.IsExact(bo)) && IsKnownToBeAPowerOfTwo(step, false, q, depth);
		case .Shl:
			return orZero || q.mFlagQuery.HasNoUnsignedWrap(bo) || q.mFlagQuery.HasNoSignedWrap(bo);
		case .AShr:
			if ((!Match(start, m_Power2())) || Match(start, m_SignMask()))
				return false;
			fallthrough;
		case .LShr:
			return orZero || q.mFlagQuery.IsExact(bo);
		default:
			return false;
		}
	}

	/// Return true if we can infer that V is known to be a power of 2 from
	/// dominating condition Cond (e.g., ctpop(V) == 1).
	static bool IsImpliedToBeAPowerOfTwoFromCond(Value v, bool orZero, Value cond, bool condIsTrue)
	{
		var v;
		SameSignPredicate pred = .();
		APInt rhsc = default;
		if (!Match(cond, m_ICmp(ref pred, m_Intrinsic(.Ctpop, m_Specific(v)), m_APInt(ref rhsc))))
			return false;
		if (!condIsTrue)
			pred = SameSignPredicate(pred.Inverse);
		// ctpop(V) u< 2
		if (orZero && (pred == CmpPredicate.IULT) && rhsc.IsValue(2))
			return true;
		// ctpop(V) == 1
		return (pred == CmpPredicate.IEQ) && rhsc.IsValue(1);
	}

	/// Return true if the given value is known to have exactly one
	/// bit set when defined. For vectors return true if every element is known to
	/// be a power of two when defined. Supports values with integer or pointer
	/// types and vectors of integers.
	public static bool IsKnownToBeAPowerOfTwo(Value v, bool orZero, SimplifyQuery q, int depth = 0)
	{
		var q;
		var depth;

		if (v is Constant)
			return orZero ? Match(v, m_Power2OrZero()) : Match(v, m_Power2());

		// i1 is by definition a power of 2 or zero.
		if (orZero && (v.mType.ScalarSizeInBits == 1))
			return true;

		// Try to infer from assumptions.
		if ((q.mAssumptions != null) && (q.mContext != null))
		{
			for (var assumeVH in q.mAssumptions.AssumptionsFor(v))
			{
				if (assumeVH.mAssume == null)
					continue;
				let inst = assumeVH.mAssume;
				if (IsImpliedToBeAPowerOfTwoFromCond(v, orZero, inst.GetOperand(0), true) && IsValidAssumeForContext(inst, q.mContext, q.mTree))
					return true;
			}
		}

		// Handle dominating conditions.
		if ((q.mDomConditions != null) && (q.mContext != null) && (q.mTree != null))
		{
			for (var bi in q.mDomConditions.ConditionsFor(v))
			{
				let cond = bi.GetOperand(0);

				let edge0 = BasicBlockEdge(bi.mParent, bi.GetSuccessor(0));
				if (IsImpliedToBeAPowerOfTwoFromCond(v, orZero, cond, true) && q.mTree.Dominates(edge0, q.mContext.mParent))
					return true;

				let edge1 = BasicBlockEdge(bi.mParent, bi.GetSuccessor(1));
				if (IsImpliedToBeAPowerOfTwoFromCond(v, orZero, cond, false) && q.mTree.Dominates(edge1, q.mContext.mParent))
					return true;
			}
		}

		let inst = v as Instruction;
		if (inst == null)
			return false;

		if ((q.mContext != null) && Match(v, m_VScale()))
		{
			let f = q.mContext.Func;
			// The vscale_range indicates vscale is a power-of-two.
			return f.HasFnAttribute(.VScaleRange);
		}

		// 1 << X is clearly a power of two if the one is not shifted off the end.  If
		// it is shifted off the end then the result is undefined.
		if (Match(inst, m_Shl(m_One(), m_Value())))
			return true;

		// (signmask) >>l X is clearly a power of two if the one is not shifted off
		// the bottom.  If it is shifted off the bottom then the result is undefined.
		if (Match(inst, m_LShr(m_SignMask(), m_Value())))
			return true;

		// The remaining tests are all recursive, so bail out if we hit the limit.
		if (depth++ == cMaxAnalysisRecursionDepth)
			return false;

		switch (inst.mOpcode)
		{
		case .ZExt:
			return IsKnownToBeAPowerOfTwo(inst.GetOperand(0), orZero, q, depth);
		case .Trunc:
			return orZero && IsKnownToBeAPowerOfTwo(inst.GetOperand(0), orZero, q, depth);
		case .Shl:
			if (orZero || q.mFlagQuery.HasNoUnsignedWrap(inst) || q.mFlagQuery.HasNoSignedWrap(inst))
				return IsKnownToBeAPowerOfTwo(inst.GetOperand(0), orZero, q, depth);
			return false;
		case .LShr:
			if (orZero || q.mFlagQuery.IsExact(inst))
				return IsKnownToBeAPowerOfTwo(inst.GetOperand(0), orZero, q, depth);
			return false;
		case .UDiv:
			if (q.mFlagQuery.IsExact(inst))
				return IsKnownToBeAPowerOfTwo(inst.GetOperand(0), orZero, q, depth);
			return false;
		case .Mul:
			return IsKnownToBeAPowerOfTwo(inst.GetOperand(1), orZero, q, depth) && IsKnownToBeAPowerOfTwo(inst.GetOperand(0), orZero, q, depth) &&
				(orZero || IsKnownNonZero(inst, q, depth));
		case .And:
			// A power of two and'd with anything is a power of two or zero.
			if (orZero && (IsKnownToBeAPowerOfTwo(inst.GetOperand(1), true, q, depth) || IsKnownToBeAPowerOfTwo(inst.GetOperand(0), true, q, depth)))
				return true;
			// X & (-X) is always a power of two or zero.
			if (Match(inst.GetOperand(0), m_Neg(m_Specific(inst.GetOperand(1)))) || Match(inst.GetOperand(1), m_Neg(m_Specific(inst.GetOperand(0)))))
				return orZero || IsKnownNonZero(inst.GetOperand(0), q, depth);
			return false;
		case .Add:
			// Adding a power-of-two or zero to the same power-of-two or zero yields
			// either the original power-of-two, a larger power-of-two or zero.
			let vobo = (User)v;
			if (orZero || q.mFlagQuery.HasNoUnsignedWrap(vobo) || q.mFlagQuery.HasNoSignedWrap(vobo))
			{
				if (Match(inst.GetOperand(0), m_c_And(m_Specific(inst.GetOperand(1)), m_Value())) &&
					IsKnownToBeAPowerOfTwo(inst.GetOperand(1), orZero, q, depth))
					return true;
				if (Match(inst.GetOperand(1), m_c_And(m_Specific(inst.GetOperand(0)), m_Value())) &&
					IsKnownToBeAPowerOfTwo(inst.GetOperand(0), orZero, q, depth))
					return true;

				int bitWidth = v.mType.ScalarSizeInBits;
				var lhsBits = KnownBits(bitWidth);
				ComputeKnownBits(inst.GetOperand(0), ref lhsBits, q, depth);

				var rhsBits = KnownBits(bitWidth);
				ComputeKnownBits(inst.GetOperand(1), ref rhsBits, q, depth);
				// If i8 V is a power of two or zero:
				//  ZeroBits: 1 1 1 0 1 1 1 1
				// ~ZeroBits: 0 0 0 1 0 0 0 0
				if ((~(lhsBits.mZero & rhsBits.mZero)).IsPowerOf2)
				{
					// If OrZero isn't set, we cannot give back a zero result.
					// Make sure either the LHS or RHS has a bit set.
					if (orZero || (!rhsBits.mOne.IsZero) || (!lhsBits.mOne.IsZero))
						return true;
				}
			}

			// LShr(UINT_MAX, Y) + 1 is a power of two (if add is nuw) or zero.
			if (orZero || q.mFlagQuery.HasNoUnsignedWrap(vobo))
			{
				if (Match(inst, m_Add(m_LShr(m_AllOnes(), m_Value()), m_One())))
					return true;
			}
			return false;
		case .Select:
			return IsKnownToBeAPowerOfTwo(inst.GetOperand(1), orZero, q, depth) && IsKnownToBeAPowerOfTwo(inst.GetOperand(2), orZero, q, depth);
		case .PHI:
			// A PHI node is power of two if all incoming values are power of two, or if
			// it is an induction variable where in each step its value is a power of
			// two.
			let pn = (PHINode)inst;
			var recQ = q.WithoutCondContext;

			// Check if it is an induction variable and always power of two.
			if (IsPowerOfTwoRecurrence(pn, orZero, ref recQ, depth))
				return true;

			// Recursively check all incoming values. Limit recursion to 2 levels, so
			// that search complexity is limited to number of operands^2.
			int newDepth = Math.Max(depth, cMaxAnalysisRecursionDepth - 1);
			return AllOf(pn.OperandUses, scope [&] (u) =>
				{
					// Value is power of 2 if it is coming from PHI node itself by induction.
					if (u.mValue == pn)
						return true;
				
					// Change the context instruction to the incoming block where it is
					// evaluated.
					recQ.mContext = pn.GetIncomingBlock(u).Terminator;
					return IsKnownToBeAPowerOfTwo(u.mValue, orZero, recQ, newDepth);
				});
		case .Invoke, .Call:
			if (let ii = AsIntrinsicInst(inst))
			{
				switch (ii.IntrinsicID)
				{
				case .Umax, .Smax, .Umin, .Smin:
					return IsKnownToBeAPowerOfTwo(ii.GetOperand(1), orZero, q, depth) && IsKnownToBeAPowerOfTwo(ii.GetOperand(0), orZero, q, depth);
				// bswap/bitreverse just move around bits, but don't change any 1s/0s
				// thus dont change pow2/non-pow2 status.
				case .Bitreverse, .Bswap:
					return IsKnownToBeAPowerOfTwo(ii.GetOperand(0), orZero, q, depth);
				case .Fshr, .Fshl:
					// If Op0 == Op1, this is a rotate. is_pow2(rotate(x, y)) == is_pow2(x)
					if (ii.GetOperand(0) == ii.GetOperand(1))
						return IsKnownToBeAPowerOfTwo(ii.GetOperand(0), orZero, q, depth);
				default:
					break;
				}
			}
			return false;
		default:
			return false;
		}
	}

	/// Test whether a GEP's result is known to be non-null.
	///
	/// Uses properties inherent in a GEP to try to determine whether it is known
	/// to be non-null.
	///
	/// Currently this routine does not support vector GEPs.
	static bool IsGEPKnownNonNull(User gep, SimplifyQuery q, int depth)
	{
		var depth;
		IRFunction f = null;
		if (let inst = gep as Instruction)
			f = inst.Func;

		// If the gep is nuw or inbounds with invalid null pointer, then the GEP
		// may be null iff the base pointer is null and the offset is zero.
		if ((!gep.HasNoUnsignedWrap) && (!(gep.IsInBounds && (!IRFunction.IsNullPointerDefined(f, gep.mType.AddressSpace)))))
			return false;

		// FIXME: Support vector-GEPs.

		// If the base pointer is non-null, we cannot walk to a null address with an
		// inbounds GEP in address space zero.
		if (IsKnownNonZero(gep.GetOperand(0), q, depth))
			return true;

		// Walk the GEP operands and see if any operand introduces a non-zero offset.
		// If so, then the GEP cannot produce a null pointer, as doing so would
		// inherently violate the inbounds contract within address space zero.
		for (var gti = GepTypeBegin(gep), var gte = GepTypeEnd(gep); gti != gte; gti++)
		{
			// Struct types are easy -- they must always be indexed by a constant.
			if (let sTy = gti.StructTypeOrNull)
			{
				let opC = (ConstantInt)gti.Operand;
				int elementIdx = (int)opC.ZExtValue;
				let sl = q.mLayout.GetStructLayout(sTy);
				uint64 elementOffset = sl.mOffsets[elementIdx];
				if (elementOffset > 0)
					return true;
				continue;
			}

			// If we have a zero-sized type, the index doesn't matter. Keep looping.
			if (gti.GetSequentialElementStride(q.mLayout).IsZero)
				continue;

			// Fast path the constant operand case both for efficiency and so we don't
			// increment Depth when just zipping down an all-constant GEP.
			if (let opC = gti.Operand as ConstantInt)
			{
				if (!opC.mValue.IsZero)
					return true;
				continue;
			}

			// We post-increment Depth here because while isKnownNonZero increments it
			// as well, when we pop back up that increment won't persist. We don't want
			// to recurse 10k times just because we have 10k GEP operands. We don't
			// bail completely out because we want to handle constant GEPs regardless
			// of depth.
			if (depth++ >= cMaxAnalysisRecursionDepth)
				continue;

			if (IsKnownNonZero(gti.Operand, q, depth))
				return true;
		}

		return false;
	}

	static bool IsKnownNonNullFromDominatingCondition(Value v, Instruction ctxI, DominatorTree dt)
	{
		var v;

		if ((ctxI == null) || (dt == null))
			return false;

		int numUsesExplored = 0;
		for (var u in v.Uses)
		{
			// Avoid massive lists
			if (numUsesExplored >= cDomConditionsMaxUses)
				break;
			numUsesExplored++;

			let ui = (Instruction)u.mUser;
			// If the value is used as an argument to a call or invoke, then argument
			// attributes may provide an answer about null-ness.
			if (v.mType.IsPointer)
			{
				if (let cb = ui as CallBase)
				{
					if ((u.OperandIndex < cb.mNumArgs) && cb.ParamHasNonNullAttr(u.OperandIndex, false) && dt.Dominates(cb, ctxI))
						return true;
				}
			}

			// If the value is used as a load/store, then the pointer must be non null.
			if (v == GetLoadStorePointerOperand(ui))
			{
				if ((!IRFunction.IsNullPointerDefined(ui.Func, v.mType.AddressSpace)) && dt.Dominates(ui, ctxI))
					return true;
			}

			if ((Match(ui, m_IDiv(m_Value(), m_Specific(v))) || Match(ui, m_IRem(m_Value(), m_Specific(v)))) && IsValidAssumeForContext(ui, ctxI, dt))
				return true;

			// Consider only compare instructions uniquely controlling a branch
			Value rhs = null;
			SameSignPredicate pred = .();
			if (!Match(ui, m_c_ICmp(ref pred, m_Specific(v), m_Value(ref rhs))))
				continue;

			bool nonNullIfTrue = false;
			if (CmpExcludesZero(pred, rhs))
				nonNullIfTrue = true;
			else if (CmpExcludesZero(pred.Inverse, rhs))
				nonNullIfTrue = false;
			else
				continue;

			let workList = scope List<User>();
			let visited = scope HashSet<User>();
			for (let cmpU in ui.Users)
			{
				if (visited.Add(cmpU))
					workList.Add(cmpU);

				while (!workList.IsEmpty)
				{
					let curr = workList.PopBack();

					// If a user is an AND, add all its users to the work list. We only
					// propagate "pred != null" condition through AND because it is only
					// correct to assume that all conditions of AND are met in true branch.
					// TODO: Support similar logic of OR and EQ predicate?
					if (nonNullIfTrue)
					{
						if (Match(curr, m_LogicalAnd(m_Value(), m_Value())))
						{
							for (let currU in curr.Users)
							{
								if (visited.Add(currU))
									workList.Add(currU);
							}
							continue;
						}
					}

					if (let bi = AsBranchInst(curr))
					{
						let nonNullSuccessor = bi.GetSuccessor(nonNullIfTrue ? 0 : 1);
						let edge = BasicBlockEdge(bi.mParent, nonNullSuccessor);
						if (edge.IsSingleEdge && dt.Dominates(edge, ctxI.mParent))
							return true;
					}
					else if (nonNullIfTrue && IsGuard(curr) && dt.Dominates((Instruction)curr, ctxI))
						return true;
				}
			}
		}

		return false;
	}

	/// Does the 'Range' metadata (which must be a valid MD_range operand list)
	/// ensure that the value it's attached to is never Value?  'RangeType' is
	/// is the type of the value described by the range.
	static bool RangeMetadataExcludesValue(MDNode ranges, APInt value_)
	{
		int numRanges = ranges.mOperands.Count / 2;
		for (int i = 0; i < numRanges; i++)
		{
			let lower = MDConst.Extract(ranges.mOperands[(2 * i) + 0]);
			let upper = MDConst.Extract(ranges.mOperands[(2 * i) + 1]);
			let range = ConstantRange(lower.mValue, upper.mValue);
			if (range.Contains(value_))
				return false;
		}
		return true;
	}

	/// Try to detect a recurrence that monotonically increases/decreases from a
	/// non-zero starting value. These are common as induction variables.
	static bool IsNonZeroRecurrence(PHINode pn)
	{
		Instruction bo = null;
		Value start = null;
		Value step = null;
		APInt startC = default;
		APInt stepC = default;
		if ((!MatchSimpleRecurrence(pn, ref bo, ref start, ref step)) || (!Match(start, m_APInt(ref startC))) || startC.IsZero)
			return false;

		switch (bo.mOpcode)
		{
		case .Add:
			// Starting from non-zero and stepping away from zero can never wrap back
			// to zero.
			return bo.HasNoUnsignedWrap || (bo.HasNoSignedWrap && Match(step, m_APInt(ref stepC)) && (startC.IsNegative == stepC.IsNegative));
		case .Mul:
			return (bo.HasNoUnsignedWrap || bo.HasNoSignedWrap) && Match(step, m_APInt(ref stepC)) && (!stepC.IsZero);
		case .Shl:
			return bo.HasNoUnsignedWrap || bo.HasNoSignedWrap;
		case .AShr, .LShr:
			return bo.IsExact;
		default:
			return false;
		}
	}

	static bool MatchOpWithOpEqZero(Value op0, Value op1)
	{
		var op0;
		var op1;
		return Match(op0, m_ZExtOrSExt(m_SpecificICmp(SameSignPredicate(.IEQ), m_Specific(op1), m_Zero()))) ||
			Match(op1, m_ZExtOrSExt(m_SpecificICmp(SameSignPredicate(.IEQ), m_Specific(op0), m_Zero())));
	}

	static bool IsNonZeroAdd(APInt demandedElts, SimplifyQuery q, int bitWidth, Value x, Value y, bool nsw, bool nuw, int depth)
	{
		// (X + (X != 0)) is non zero
		if (MatchOpWithOpEqZero(x, y))
			return true;

		if (nuw)
			return IsKnownNonZero(y, demandedElts, q, depth) || IsKnownNonZero(x, demandedElts, q, depth);

		let xKnown = ComputeKnownBits(x, demandedElts, q, depth);
		let yKnown = ComputeKnownBits(y, demandedElts, q, depth);

		// If X and Y are both non-negative (as signed values) then their sum is not
		// zero unless both X and Y are zero.
		if (xKnown.IsNonNegative && yKnown.IsNonNegative)
		{
			if (IsKnownNonZero(y, demandedElts, q, depth) || IsKnownNonZero(x, demandedElts, q, depth))
				return true;
		}

		// If X and Y are both negative (as signed values) then their sum is not
		// zero unless both X and Y equal INT_MIN.
		if (xKnown.IsNegative && yKnown.IsNegative)
		{
			let mask = APInt.SignedMax(bitWidth);
			// The sign bit of X is set.  If some other bit is set then X is not equal
			// to INT_MIN.
			if (xKnown.mOne.Intersects(mask))
				return true;
			// The sign bit of Y is set.  If some other bit is set then Y is not equal
			// to INT_MIN.
			if (yKnown.mOne.Intersects(mask))
				return true;
		}

		// The sum of a non-negative number and a power of two is not zero.
		if (xKnown.IsNonNegative && IsKnownToBeAPowerOfTwo(y, false, q, depth))
			return true;
		if (yKnown.IsNonNegative && IsKnownToBeAPowerOfTwo(x, false, q, depth))
			return true;

		return KnownBits.Add(xKnown, yKnown, nsw, nuw).IsNonZero;
	}

	static bool IsNonZeroSub(APInt demandedElts, SimplifyQuery q, int bitWidth, Value x, Value y, int depth)
	{
		// (X - (X != 0)) is non zero
		// ((X != 0) - X) is non zero
		if (MatchOpWithOpEqZero(x, y))
			return true;

		// TODO: Move this case into isKnownNonEqual().
		if (let c = x as Constant)
		{
			if (c.IsNullValue && IsKnownNonZero(y, demandedElts, q, depth))
				return true;
		}

		return IsKnownNonEqual(x, y, demandedElts, q, depth);
	}

	static bool IsNonZeroMul(APInt demandedElts, SimplifyQuery q, int bitWidth, Value x, Value y, bool nsw, bool nuw, int depth)
	{
		// If X and Y are non-zero then so is X * Y as long as the multiplication
		// does not overflow.
		if (nsw || nuw)
			return IsKnownNonZero(x, demandedElts, q, depth) && IsKnownNonZero(y, demandedElts, q, depth);

		// If either X or Y is odd, then if the other is non-zero the result can't
		// be zero.
		let xKnown = ComputeKnownBits(x, demandedElts, q, depth);
		if (xKnown.mOne[0])
			return IsKnownNonZero(y, demandedElts, q, depth);

		let yKnown = ComputeKnownBits(y, demandedElts, q, depth);
		if (yKnown.mOne[0])
			return xKnown.IsNonZero || IsKnownNonZero(x, demandedElts, q, depth);

		// If there exists any subset of X (sX) and subset of Y (sY) s.t sX * sY is
		// non-zero, then X * Y is non-zero. We can find sX and sY by just taking
		// the lowest known One of X and Y. If they are non-zero, the result
		// must be non-zero. We can check if LSB(X) * LSB(Y) != 0 by doing
		// X.CountLeadingZeros + Y.CountLeadingZeros < BitWidth.
		return (xKnown.CountMaxTrailingZeros + yKnown.CountMaxTrailingZeros) < bitWidth;
	}

	static bool IsNonZeroShift(User inst, APInt demandedElts, SimplifyQuery q, KnownBits knownVal, int depth)
	{
		APInt ShiftOp(APInt lhs, APInt rhs)
		{
			switch (inst.AnyOpcode)
			{
			case .Shl:
				return lhs.Shl(rhs);
			case .LShr:
				return lhs.LShr(rhs);
			case .AShr:
				return lhs.AShr(rhs);
			default:
				Runtime.FatalError("Unknown Shift Opcode");
			}
		}

		APInt InvShiftOp(APInt lhs, APInt rhs)
		{
			switch (inst.AnyOpcode)
			{
			case .Shl:
				return lhs.LShr(rhs);
			case .LShr, .AShr:
				return lhs.Shl(rhs);
			default:
				Runtime.FatalError("Unknown Shift Opcode");
			}
		}

		if (knownVal.IsUnknown)
			return false;

		let knownCnt = ComputeKnownBits(inst.GetOperand(1), demandedElts, q, depth);
		let maxShift = knownCnt.MaxValue;
		int numBits = knownVal.BitWidth;
		if (maxShift.UGe((uint64)numBits))
			return false;

		if (!ShiftOp(knownVal.mOne, maxShift).IsZero)
			return true;

		// If all of the bits shifted out are known to be zero, and Val is known
		// non-zero then at least one non-zero bit must remain.
		if ((InvShiftOp(knownVal.mZero, numBits - maxShift) == InvShiftOp(APInt.AllOnes(numBits), numBits - maxShift)) &&
			IsKnownNonZero(inst.GetOperand(0), demandedElts, q, depth))
			return true;

		return false;
	}

	static bool IsKnownNonZeroFromOperator(User inst, APInt demandedElts, SimplifyQuery q, int depth)
	{
		int bitWidth = GetBitWidth(inst.mType.ScalarType, q.mLayout);
		switch (inst.AnyOpcode)
		{
		case .Alloca:
			// Alloca never returns null, malloc might.
			return inst.mType.AddressSpace == 0;
		case .GetElementPtr:
			if (inst.mType.IsPointer)
				return IsGEPKnownNonNull((User)inst, q, depth);
		case .BitCast:
			// We need to be a bit careful here. We can only peek through the bitcast
			// if the scalar size of elements in the operand are smaller than and a
			// multiple of the size they are casting too. Take three cases:
			//
			// 1) Unsafe:
			//        bitcast <2 x i16> %NonZero to <4 x i8>
			//
			//    %NonZero can have 2 non-zero i16 elements, but isKnownNonZero on a
			//    <4 x i8> requires that all 4 i8 elements be non-zero which isn't
			//    guranteed (imagine just sign bit set in the 2 i16 elements).
			//
			// 2) Unsafe:
			//        bitcast <4 x i3> %NonZero to <3 x i4>
			//
			//    Even though the scalar size of the src (`i3`) is smaller than the
			//    scalar size of the dst `i4`, because `i3` is not a multiple of `i4`
			//    its possible for the `3 x i4` elements to be zero because there are
			//    some elements in the destination that don't contain any full src
			//    element.
			//
			// 3) Safe:
			//        bitcast <4 x i8> %NonZero to <2 x i16>
			//
			//    This is always safe as non-zero in the 4 i8 elements implies
			//    non-zero in the combination of any two adjacent ones. Since i8 is a
			//    multiple of i16, each i16 is guranteed to have 2 full i8 elements.
			//    This all implies the 2 i16 elements are non-zero.
			let fromTy = inst.GetOperand(0).mType;
			if ((fromTy.IsIntOrIntVector || fromTy.IsPtrOrPtrVector) && ((bitWidth % GetBitWidth(fromTy.ScalarType, q.mLayout)) == 0))
				return IsKnownNonZero(inst.GetOperand(0), q, depth);
		case .IntToPtr:
			// Note that we have to take special care to avoid looking through
			// truncating casts, e.g., int2ptr/ptr2int with appropriate sizes, as well
			// as casts that can alter the value, e.g., AddrSpaceCasts.
			if ((!inst.mType.IsScalableVector) && (q.mLayout.TypeSizeInBits(inst.GetOperand(0).mType) <= q.mLayout.TypeSizeInBits(inst.mType)))
				return IsKnownNonZero(inst.GetOperand(0), demandedElts, q, depth);
		case .PtrToAddr:
			// isKnownNonZero() for pointers refers to the address bits being non-zero,
			// so we can directly forward.
			return IsKnownNonZero(inst.GetOperand(0), demandedElts, q, depth);
		case .PtrToInt:
			// For inttoptr, make sure the result size is >= the address size. If the
			// address is non-zero, any larger value is also non-zero.
			if (q.mLayout.IndexBits(inst.GetOperand(0).mType.AddressSpace) <= inst.mType.ScalarSizeInBits)
				return IsKnownNonZero(inst.GetOperand(0), demandedElts, q, depth);
		case .Trunc:
			// nuw/nsw trunc preserves zero/non-zero status of input.
			if (let ti = AsTruncInst(inst))
			{
				if (ti.HasNoSignedWrap || ti.HasNoUnsignedWrap)
					return IsKnownNonZero(ti.GetOperand(0), demandedElts, q, depth);
			}
		// Iff x - y != 0, then x ^ y != 0
		// Therefore we can do the same exact checks
		case .Xor, .Sub:
			return IsNonZeroSub(demandedElts, q, bitWidth, inst.GetOperand(0), inst.GetOperand(1), depth);
		case .Or:
			// (X | (X != 0)) is non zero
			if (MatchOpWithOpEqZero(inst.GetOperand(0), inst.GetOperand(1)))
				return true;
			// X | Y != 0 if X != Y.
			if (IsKnownNonEqual(inst.GetOperand(0), inst.GetOperand(1), demandedElts, q, depth))
				return true;
			// X | Y != 0 if X != 0 or Y != 0.
			return IsKnownNonZero(inst.GetOperand(1), demandedElts, q, depth) || IsKnownNonZero(inst.GetOperand(0), demandedElts, q, depth);
		case .SExt, .ZExt:
			// ext X != 0 if X != 0.
			return IsKnownNonZero(inst.GetOperand(0), demandedElts, q, depth);
		case .Shl:
			// shl nsw/nuw can't remove any non-zero bits.
			let bo = (User)inst;
			if (q.mFlagQuery.HasNoUnsignedWrap(bo) || q.mFlagQuery.HasNoSignedWrap(bo))
				return IsKnownNonZero(inst.GetOperand(0), demandedElts, q, depth);

			// shl X, Y != 0 if X is odd.  Note that the value of the shift is undefined
			// if the lowest bit is shifted off the end.
			var known = KnownBits(bitWidth);
			ComputeKnownBits(inst.GetOperand(0), demandedElts, ref known, q, depth);
			if (known.mOne[0])
				return true;

			return IsNonZeroShift(inst, demandedElts, q, known, depth);
		case .LShr, .AShr:
			// shr exact can only shift out zero bits.
			let bo = (User)inst;
			if (bo.IsExact)
				return IsKnownNonZero(inst.GetOperand(0), demandedElts, q, depth);

			// shr X, Y != 0 if X is negative.  Note that the value of the shift is not
			// defined if the sign bit is shifted off the end.
			let known = ComputeKnownBits(inst.GetOperand(0), demandedElts, q, depth);
			if (known.IsNegative)
				return true;

			return IsNonZeroShift(inst, demandedElts, q, known, depth);
		case .UDiv, .SDiv:
			// X / Y
			// div exact can only produce a zero if the dividend is zero.
			if (((User)inst).IsExact)
				return IsKnownNonZero(inst.GetOperand(0), demandedElts, q, depth);

			var xKnown = ComputeKnownBits(inst.GetOperand(0), demandedElts, q, depth);
			// If X is fully unknown we won't be able to figure anything out so don't
			// both computing knownbits for Y.
			if (xKnown.IsUnknown)
				return false;

			var yKnown = ComputeKnownBits(inst.GetOperand(1), demandedElts, q, depth);
			if (inst.AnyOpcode == .SDiv)
			{
				// For signed division need to compare abs value of the operands.
				xKnown = xKnown.Abs(false);
				yKnown = yKnown.Abs(false);
			}
			// If X u>= Y then div is non zero (0/0 is UB).
			bool? xUgeY = KnownBits.Uge(xKnown, yKnown);
			// If X is total unknown or X u< Y we won't be able to prove non-zero
			// with compute known bits so just return early.
			return xUgeY.HasValue && xUgeY.Value;
		case .Add:

			// X + Y.
			// If Add has nuw wrap flag, then if either X or Y is non-zero the result is
			// non-zero.
			let bo = (User)inst;
			return IsNonZeroAdd(demandedElts, q, bitWidth, inst.GetOperand(0), inst.GetOperand(1), q.mFlagQuery.HasNoSignedWrap(bo),
				q.mFlagQuery.HasNoUnsignedWrap(bo), depth);
		case .Mul:
			let bo = (User)inst;
			return IsNonZeroMul(demandedElts, q, bitWidth, inst.GetOperand(0), inst.GetOperand(1), q.mFlagQuery.HasNoSignedWrap(bo),
				q.mFlagQuery.HasNoUnsignedWrap(bo), depth);
		case .Select:

			// (C ? X : Y) != 0 if X != 0 and Y != 0.
			// First check if the arm is non-zero using `isKnownNonZero`. If that fails,
			// then see if the select condition implies the arm is non-zero. For example
			// (X != 0 ? X : Y), we know the true arm is non-zero as the `X` "return" is
			// dominated by `X != 0`.
			bool SelectArmIsNonZero(bool isTrueArm)
			{
				Value op = null;
				op = isTrueArm ? inst.GetOperand(1) : inst.GetOperand(2);
				// Op is trivially non-zero.
				if (IsKnownNonZero(op, demandedElts, q, depth))
					return true;

				// The condition of the select dominates the true/false arm. Check if the
				// condition implies that a given arm is non-zero.
				Value x = null;
				SameSignPredicate pred = .();
				if (!Match(inst.GetOperand(0), m_c_ICmp(ref pred, m_Specific(op), m_Value(ref x))))
					return false;

				if (!isTrueArm)
					pred = SameSignPredicate(pred.Inverse);

				return CmpExcludesZero(pred, x);
			}

			if (SelectArmIsNonZero(true) && SelectArmIsNonZero(false))
				return true;
		case .PHI:
			let pn = (PHINode)inst;
			if (q.mFlagQuery.mUseInstrInfo && IsNonZeroRecurrence(pn))
				return true;

			// Check if all incoming values are non-zero using recursion.
			var recQ = q.WithoutCondContext;
			int newDepth = Math.Max(depth, cMaxAnalysisRecursionDepth - 1);
			return AllOf(pn.OperandUses, scope [&] (u) =>
				{
					if (u.mValue == pn)
						return true;
					recQ.mContext = pn.GetIncomingBlock(u).Terminator;
					// Check if the branch on the phi excludes zero.
					SameSignPredicate pred = .();
					Value x = null;
					BasicBlock trueSucc = null;
					BasicBlock falseSucc = null;
					if (Match(recQ.mContext,
						m_Br(m_c_ICmp(ref pred, m_Specific(u.mValue), m_Value(ref x)), m_BasicBlock(ref trueSucc), m_BasicBlock(ref falseSucc))))
					{
						// Check for cases of duplicate successors.
						if ((trueSucc == pn.mParent) != (falseSucc == pn.mParent))
						{
							// If we're using the false successor, invert the predicate.
							if (falseSucc == pn.mParent)
								pred = SameSignPredicate(pred.Inverse);
							if (CmpExcludesZero(pred, x))
								return true;
						}
					}
					// Finally recurse on the edge and check it directly.
					return IsKnownNonZero(u.mValue, demandedElts, recQ, newDepth);
				});
		case .InsertElement:
			if (inst.mType.IsScalableVector)
				break;

			let vec = inst.GetOperand(0);
			let elt = inst.GetOperand(1);
			let cIdx = inst.GetOperand(2) as ConstantInt;

			int numElts = demandedElts.Width;
			var demandedVecElts = demandedElts;
			bool skipElt = false;
			// If we know the index we are inserting too, clear it from Vec check.
			if ((cIdx != null) && cIdx.mValue.ULt((uint64)numElts))
			{
				demandedVecElts.ClearBit((int)cIdx.ZExtValue);
				skipElt = !demandedElts[(int)cIdx.ZExtValue];
			}

			// Result is zero if Elt is non-zero and rest of the demanded elts in Vec
			// are non-zero.
			return (skipElt || IsKnownNonZero(elt, q, depth)) && (demandedVecElts.IsZero || IsKnownNonZero(vec, demandedVecElts, q, depth));
		case .ExtractElement:
			if (let eei = AsExtractElementInst(inst))
			{
				let vec = eei.GetOperand(0);
				let idx = eei.GetOperand(1);
				let cIdx = idx as ConstantInt;
				if (let vecTy = vec.mType.AsFixedVector)
				{
					int numElts = (int)vecTy.NumElements;
					var demandedVecElts = APInt.AllOnes(numElts);
					if ((cIdx != null) && cIdx.mValue.ULt((uint64)numElts))
						demandedVecElts = APInt.OneBit(numElts, (int)cIdx.ZExtValue);
					return IsKnownNonZero(vec, demandedVecElts, q, depth);
				}
			}
		case .ShuffleVector:
			let shuf = inst as ShuffleVectorInst;
			if (shuf == null)
				break;
			APInt demandedLHS = default;
			APInt demandedRHS = default;
			// For undef elements, we don't know anything about the common state of
			// the shuffle result.
			if (!GetShuffleDemandedElts(shuf, demandedElts, ref demandedLHS, ref demandedRHS))
				break;
			// If demanded elements for both vecs are non-zero, the shuffle is non-zero.
			return (demandedRHS.IsZero || IsKnownNonZero(shuf.GetOperand(1), demandedRHS, q, depth)) &&
				(demandedLHS.IsZero || IsKnownNonZero(shuf.GetOperand(0), demandedLHS, q, depth));
		case .Freeze:
			return IsKnownNonZero(inst.GetOperand(0), q, depth) &&
				IsGuaranteedNotToBePoison(inst.GetOperand(0), q.mAssumptions, q.mContext, q.mTree, depth);
		case .Load:
			let li = (MemoryInst)inst;
			// A Load tagged with nonnull or dereferenceable with null pointer undefined
			// is never null.
			if (let ptrT = inst.mType.AsPointer)
			{
				if ((q.mFlagQuery.GetMetadata(li, (int)MDKind.NonNull) != null) ||
					((q.mFlagQuery.GetMetadata(li, (int)MDKind.Dereferenceable) != null) &&
					(!IRFunction.IsNullPointerDefined(li.Func, ptrT.AddressSpace))))
					return true;
			}
			else if (let ranges = q.mFlagQuery.GetMetadata(li, (int)MDKind.Range))
				return RangeMetadataExcludesValue(ranges, APInt.Zero(bitWidth));

			// No need to fall through to computeKnownBits as range metadata is already
			// handled in isKnownNonZero.
			return false;
		case .ExtractValue:
			CallBase wo = null;
			if (Match(inst, m_ExtractValue(m_WithOverflowInst(ref wo))))
			{
				switch (wo.IntrinsicBinaryOp)
				{
				case .Add:
					return IsNonZeroAdd(demandedElts, q, bitWidth, wo.GetOperand(0), wo.GetOperand(1), false, false, depth);
				case .Sub:
					return IsNonZeroSub(demandedElts, q, bitWidth, wo.GetOperand(0), wo.GetOperand(1), depth);
				case .Mul:
					return IsNonZeroMul(demandedElts, q, bitWidth, wo.GetOperand(0), wo.GetOperand(1), false, false, depth);
				default:
					break;
				}
			}
		case .Call, .Invoke:
			let call = (CallBase)inst;
			if (inst.mType.IsPointer)
			{
				if (call.IsReturnNonNull)
					return true;
				if (let rp = GetArgumentAliasingToReturnedPointer(call, true))
					return IsKnownNonZero(rp, q, depth);
			}
			else
			{
				if (let ranges = q.mFlagQuery.GetMetadata(call, (int)MDKind.Range))
					return RangeMetadataExcludesValue(ranges, APInt.Zero(bitWidth));
				if (let range = call.Range)
				{
					let zeroValue = APInt(range.BitWidth, 0);
					if (!range.Contains(zeroValue))
						return true;
				}
				if (let rv = call.ReturnedArgOperand)
				{
					if ((rv.mType == inst.mType) && IsKnownNonZero(rv, q, depth))
						return true;
				}
			}

			if (let ii = AsIntrinsicInst(inst))
			{
				switch (ii.IntrinsicID)
				{
				case .SshlSat, .UshlSat, .Abs, .Bitreverse, .Bswap, .Ctpop:
					return IsKnownNonZero(ii.GetOperand(0), demandedElts, q, depth);
				// NB: We don't do usub_sat here as in any case we can prove its
				// non-zero, we will fold it to `sub nuw` in InstCombine.
				case .SsubSat:
					// For most types, if x != y then ssub.sat x, y != 0.  But
					// ssub.sat.i1 0, -1 = 0, because 1 saturates to 0.  This means
					// isNonZeroSub will do the wrong thing for ssub.sat.i1.
					if (bitWidth == 1)
						return false;
					return IsNonZeroSub(demandedElts, q, bitWidth, ii.GetOperand(0), ii.GetOperand(1), depth);
				case .SaddSat:
					return IsNonZeroAdd(demandedElts, q, bitWidth, ii.GetOperand(0), ii.GetOperand(1), true, false, depth);
				// Vec reverse preserves zero/non-zero status from input vec.
				case .VectorReverse:
					return IsKnownNonZero(ii.GetOperand(0), demandedElts.ReverseBits(), q, depth);
				// umin/smin/smax/smin/or of all non-zero elements is always non-zero.
				case .VectorReduceOr, .VectorReduceUmax, .VectorReduceUmin, .VectorReduceSmax, .VectorReduceSmin:
					return IsKnownNonZero(ii.GetOperand(0), q, depth);
				case .Umax, .UaddSat:
					// umax(X, (X != 0)) is non zero
					// X +usat (X != 0) is non zero
					if (MatchOpWithOpEqZero(ii.GetOperand(0), ii.GetOperand(1)))
						return true;

					return IsKnownNonZero(ii.GetOperand(1), demandedElts, q, depth) || IsKnownNonZero(ii.GetOperand(0), demandedElts, q, depth);
				case .Smax:
					// If either arg is strictly positive the result is non-zero. Otherwise
					// the result is non-zero if both ops are non-zero.
					bool IsNonZero(Value op, ref bool? opNonZero, KnownBits opKnown)
					{
						if (!opNonZero.HasValue)
							opNonZero = opKnown.IsNonZero || IsKnownNonZero(op, demandedElts, q, depth);
						return opNonZero.Value;
					}
					// Avoid re-computing isKnownNonZero.
					bool? op0NonZero = null;
					bool? op1NonZero = null;
					let op1Known = ComputeKnownBits(ii.GetOperand(1), demandedElts, q, depth);
					if (op1Known.IsNonNegative && IsNonZero(ii.GetOperand(1), ref op1NonZero, op1Known))
						return true;
					let op0Known = ComputeKnownBits(ii.GetOperand(0), demandedElts, q, depth);
					if (op0Known.IsNonNegative && IsNonZero(ii.GetOperand(0), ref op0NonZero, op0Known))
						return true;
					return IsNonZero(ii.GetOperand(1), ref op1NonZero, op1Known) && IsNonZero(ii.GetOperand(0), ref op0NonZero, op0Known);
				case .Smin:
					{
						// If either arg is negative the result is non-zero. Otherwise
						// the result is non-zero if both ops are non-zero.
						let op1Known = ComputeKnownBits(ii.GetOperand(1), demandedElts, q, depth);
						if (op1Known.IsNegative)
							return true;
						let op0Known = ComputeKnownBits(ii.GetOperand(0), demandedElts, q, depth);
						if (op0Known.IsNegative)
							return true;

						if (op1Known.IsNonZero && op0Known.IsNonZero)
							return true;
					}
					fallthrough;
				case .Umin:
					return IsKnownNonZero(ii.GetOperand(0), demandedElts, q, depth) && IsKnownNonZero(ii.GetOperand(1), demandedElts, q, depth);
				case .Cttz:
					return ComputeKnownBits(ii.GetOperand(0), demandedElts, q, depth).mZero[0];
				case .Ctlz:
					return ComputeKnownBits(ii.GetOperand(0), demandedElts, q, depth).IsNonNegative;
				case .Fshr, .Fshl:
					// If Op0 == Op1, this is a rotate. rotate(x, y) != 0 iff x != 0.
					if (ii.GetOperand(0) == ii.GetOperand(1))
						return IsKnownNonZero(ii.GetOperand(0), demandedElts, q, depth);
				case .Vscale:
					return true;
				case .ExperimentalGetVectorLength:
					return IsKnownNonZero(inst.GetOperand(0), q, depth);
				default:
					break;
				}
				break;
			}

			return false;
		default:
		}

		var known = KnownBits(bitWidth);
		ComputeKnownBits(inst, demandedElts, ref known, q, depth);
		return !known.mOne.IsValue(0);
	}

	/// Return true if the given value is known to be non-zero when defined. For
	/// vectors, return true if every demanded element is known to be non-zero when
	/// defined. For pointers, if the context instruction and dominator tree are
	/// specified, perform context-sensitive analysis and return true if the
	/// pointer couldn't possibly be null at the specified instruction.
	/// Supports values with integer or pointer type and vectors of integers.
	public static bool IsKnownNonZero(Value v, APInt demandedElts, SimplifyQuery q, int depth)
	{
		var depth;
		let ty = v.mType;

		if (let c = v as Constant)
		{
			if (c.IsNullValue)
				return false;
			if (c is ConstantInt)
			{
				// Must be non-zero due to null test above.
				return true;
			}

			// For constant vectors, check that all elements are poison or known
			// non-zero to determine that the whole vector is known non-zero.
			if (let vecTy = ty.AsFixedVector)
			{
				for (int i = 0, int e = (int)vecTy.NumElements; i != e; i++)
				{
					if (!demandedElts[i])
						continue;
					let elt = c.GetAggregateElement(i);
					if ((elt == null) || elt.IsNullValue)
						return false;
					if ((!(elt is PoisonValue)) && (!(elt is ConstantInt)))
						return false;
				}
				return true;
			}

			// Constant ptrauth can be null, iff the base pointer can be.
			if (let cpa = v as ConstantPtrAuth)
				return IsKnownNonZero(cpa.Pointer, demandedElts, q, depth);

			// A global variable in address space 0 is non null unless extern weak
			// or an absolute symbol reference. Other address spaces may have null as a
			// valid address for a global, so we can't assume anything.
			if (let gv = v as GlobalValue)
			{
				if ((!gv.IsAbsoluteSymbolRef) && (!(gv.mLinkage == .ExternalWeak)) && (gv.mType.AddressSpace == 0))
					return true;
			}

			// For constant expressions, fall through to the Operator code below.
			if (!(v is ConstantExpr))
				return false;
		}

		if (let a = v as Argument)
		{
			if (let range = a.Range)
			{
				let zeroValue = APInt(range.BitWidth, 0);
				if (!range.Contains(zeroValue))
					return true;
			}
		}

		if ((!(v is Constant)) && IsKnownNonZeroFromAssume(v, q))
			return true;

		// Some of the tests below are recursive, so bail out if we hit the limit.
		if (depth++ >= cMaxAnalysisRecursionDepth)
			return false;

		// Check for pointer simplifications.
		if (let ptrTy = ty.AsPointer)
		{
			// A byval, inalloca may not be null in a non-default addres space. A
			// nonnull argument is assumed never 0.
			if (let a = v as Argument)
			{
				if ((a.HasPassPointeeByValueCopyAttr && (!IRFunction.IsNullPointerDefined(a.mFunc, ptrTy.AddressSpace))) || a.HasNonNullAttr())
					return true;
			}
		}

		if (let inst = AsOperator(v))
		{
			if (IsKnownNonZeroFromOperator(inst, demandedElts, q, depth))
				return true;
		}

		if ((!(v is Constant)) && IsKnownNonNullFromDominatingCondition(v, q.mContext, q.mTree))
			return true;

		if (let stripped = StripNullTest(v))
			return IsKnownNonZero(stripped, demandedElts, q, depth);

		return false;
	}

	/// Return true if the given value is known to be non-zero when defined. For
	/// vectors, return true if every element is known to be non-zero when
	/// defined. For pointers, if the context instruction and dominator tree are
	/// specified, perform context-sensitive analysis and return true if the
	/// pointer couldn't possibly be null at the specified instruction.
	/// Supports values with integer or pointer type and vectors of integers.
	public static bool IsKnownNonZero(Value v, SimplifyQuery q, int depth = 0)
	{
		let fvTy = v.mType.AsFixedVector;
		let demandedElts = (fvTy != null) ? APInt.AllOnes((int)fvTy.NumElements) : APInt(1, 1);
		return IsKnownNonZero(v, demandedElts, q, depth);
	}

	/// If the pair of operators are the same invertible function, return the
	/// the operands of the function corresponding to each input. Otherwise,
	/// return std::nullopt.  An invertible function is one that is 1-to-1 and maps
	/// every input value to exactly one output value.  This is equivalent to
	/// saying that Op1 and Op2 are equal exactly when the specified pair of
	/// operands are equal, (except that Op1 and Op2 may be poison more often.)
	static (Value, Value)? GetInvertibleOperands(User op1, User op2)
	{
		if (op1.AnyOpcode != op2.AnyOpcode)
			return null;

		ValuePair? GetOperands(int opNum)
		{
			return (op1.GetOperand(opNum), op2.GetOperand(opNum));
		}

		switch (op1.AnyOpcode)
		{
		case .Or:
			if ((!((Instruction)op1).IsDisjoint) || (!((Instruction)op2).IsDisjoint))
				break;
			fallthrough;
		case .Xor, .Add:
			Value other = null;
			if (Match(op2, m_c_BinOp(m_Specific(op1.GetOperand(0)), m_Value(ref other))))
				return (op1.GetOperand(1), other);
			if (Match(op2, m_c_BinOp(m_Specific(op1.GetOperand(1)), m_Value(ref other))))
				return (op1.GetOperand(0), other);
		case .Sub:
			if (op1.GetOperand(0) == op2.GetOperand(0))
				return GetOperands(1);
			if (op1.GetOperand(1) == op2.GetOperand(1))
				return GetOperands(0);
		case .Mul:
			// invertible if A * B == (A * B) mod 2^N where A, and B are integers
			// and N is the bitwdith.  The nsw case is non-obvious, but proven by
			// alive2: https://alive2.llvm.org/ce/z/Z6D5qK
			let obo1 = (User)op1;
			let obo2 = (User)op2;
			if (((!obo1.HasNoUnsignedWrap) || (!obo2.HasNoUnsignedWrap)) && ((!obo1.HasNoSignedWrap) || (!obo2.HasNoSignedWrap)))
				break;

			// Assume operand order has been canonicalized
			if ((op1.GetOperand(1) == op2.GetOperand(1)) && (op1.GetOperand(1) is ConstantInt) && (!((ConstantInt)op1.GetOperand(1)).mValue.IsZero))
				return GetOperands(0);
		case .Shl:
			// Same as multiplies, with the difference that we don't need to check
			// for a non-zero multiply. Shifts always multiply by non-zero.
			let obo1 = (User)op1;
			let obo2 = (User)op2;
			if (((!obo1.HasNoUnsignedWrap) || (!obo2.HasNoUnsignedWrap)) && ((!obo1.HasNoSignedWrap) || (!obo2.HasNoSignedWrap)))
				break;

			if (op1.GetOperand(1) == op2.GetOperand(1))
				return GetOperands(0);
		case .AShr, .LShr:
			let peo1 = (User)op1;
			let peo2 = (User)op2;
			if ((!peo1.IsExact) || (!peo2.IsExact))
				break;

			if (op1.GetOperand(1) == op2.GetOperand(1))
				return GetOperands(0);
		case .SExt, .ZExt:
			if (op1.GetOperand(0).mType == op2.GetOperand(0).mType)
				return GetOperands(0);
		case .PHI:
			let pn1 = (PHINode)op1;
			let pn2 = (PHINode)op2;

			// If PN1 and PN2 are both recurrences, can we prove the entire recurrences
			// are a single invertible function of the start values? Note that repeated
			// application of an invertible function is also invertible
			Instruction bo1 = null;
			Value start1 = null;
			Value step1 = null;
			Instruction bo2 = null;
			Value start2 = null;
			Value step2 = null;
			if ((pn1.mParent != pn2.mParent) || (!MatchSimpleRecurrence(pn1, ref bo1, ref start1, ref step1)) ||
				(!MatchSimpleRecurrence(pn2, ref bo2, ref start2, ref step2)))
				break;

			let values = GetInvertibleOperands((User)bo1, (User)bo2);
			if (!values.HasValue)
				break;

			// We have to be careful of mutually defined recurrences here.  Ex:
			// * X_i = X_(i-1) OP Y_(i-1), and Y_i = X_(i-1) OP V
			// * X_i = Y_i = X_(i-1) OP Y_(i-1)
			// The invertibility of these is complicated, and not worth reasoning
			// about (yet?).
			if ((values.Value.0 != pn1) || (values.Value.1 != pn2))
				break;

			return (start1, start2);
		default:
			break;
		}
		return null;
	}

	/// Return true if V1 == (binop V2, X), where X is known non-zero.
	/// Only handle a small subset of binops where (binop V2, X) with non-zero X
	/// implies V2 != V1.
	static bool IsModifyingBinopOfNonZero(Value v1, Value v2, APInt demandedElts, SimplifyQuery q, int depth)
	{
		let bo = AsBinaryOperator(v1);
		if (bo == null)
			return false;
		switch (bo.mOpcode)
		{
		case .Or:
			if (!((Instruction)v1).IsDisjoint)
				break;
			fallthrough;
		case .Xor, .Add:
			Value op = null;
			if (v2 == bo.GetOperand(0))
				op = bo.GetOperand(1);
			else if (v2 == bo.GetOperand(1))
				op = bo.GetOperand(0);
			else
				return false;
			return IsKnownNonZero(op, demandedElts, q, depth + 1);
		default:
			break;
		}
		return false;
	}

	/// Return true if V2 == V1 * C, where V1 is known non-zero, C is not 0/1 and
	/// the multiplication is nuw or nsw.
	static bool IsNonEqualMul(Value v1, Value v2, APInt demandedElts, SimplifyQuery q, int depth)
	{
		var v1;
		if (let obo = AsOverflowingBinaryOperator(v2))
		{
			APInt c = default;
			return Match(obo, m_Mul(m_Specific(v1), m_APInt(ref c))) && (obo.HasNoUnsignedWrap || obo.HasNoSignedWrap) && (!c.IsZero) &&
				(!c.IsOne) && IsKnownNonZero(v1, demandedElts, q, depth + 1);
		}
		return false;
	}

	/// Return true if V2 == V1 << C, where V1 is known non-zero, C is not 0 and
	/// the shift is nuw or nsw.
	static bool IsNonEqualShl(Value v1, Value v2, APInt demandedElts, SimplifyQuery q, int depth)
	{
		var v1;
		if (let obo = AsOverflowingBinaryOperator(v2))
		{
			APInt c = default;
			return Match(obo, m_Shl(m_Specific(v1), m_APInt(ref c))) && (obo.HasNoUnsignedWrap || obo.HasNoSignedWrap) && (!c.IsZero) &&
				IsKnownNonZero(v1, demandedElts, q, depth + 1);
		}
		return false;
	}

	static bool IsNonEqualPHIs(PHINode pn1, PHINode pn2, APInt demandedElts, SimplifyQuery q, int depth)
	{
		// Check two PHIs are in same block.
		if (pn1.mParent != pn2.mParent)
			return false;

		let visitedBBs = scope HashSet<BasicBlock>();
		bool usedFullRecursion = false;
		for (let incomBB in pn1.IncomingBlocks)
		{
			if (!visitedBBs.Add(incomBB))
				continue;
			// Don't reprocess blocks that we have dealt with already.
			let iv1 = pn1.GetValueFor(incomBB);
			let iv2 = pn2.GetValueFor(incomBB);
			APInt c1 = default;
			APInt c2 = default;
			if (Match(iv1, m_APInt(ref c1)) && Match(iv2, m_APInt(ref c2)) && (c1 != c2))
				continue;

			// Only one pair of phi operands is allowed for full recursion.
			if (usedFullRecursion)
				return false;

			var recQ = q.WithoutCondContext;
			recQ.mContext = incomBB.Terminator;
			if (!IsKnownNonEqual(iv1, iv2, demandedElts, recQ, depth + 1))
				return false;
			usedFullRecursion = true;
		}
		return true;
	}

	static bool IsNonEqualSelect(Value v1, Value v2, APInt demandedElts, SimplifyQuery q, int depth)
	{
		let si1 = AsSelectInst(v1);
		if (si1 == null)
			return false;

		if (let si2 = AsSelectInst(v2))
		{
			let cond1 = si1.GetOperand(0);
			let cond2 = si2.GetOperand(0);
			if (cond1 == cond2)
				return IsKnownNonEqual(si1.GetOperand(1), si2.GetOperand(1), demandedElts, q, depth + 1) &&
					IsKnownNonEqual(si1.GetOperand(2), si2.GetOperand(2), demandedElts, q, depth + 1);
		}
		return IsKnownNonEqual(si1.GetOperand(1), v2, demandedElts, q, depth + 1) &&
			IsKnownNonEqual(si1.GetOperand(2), v2, demandedElts, q, depth + 1);
	}

	// Check to see if A is both a GEP and is the incoming value for a PHI in the
	// loop, and B is either a ptr or another GEP. If the PHI has 2 incoming values,
	// one of them being the recursive GEP A and the other a ptr at same base and at
	// the same/higher offset than B we are only incrementing the pointer further in
	// loop if offset of recursive GEP is greater than 0.
	static bool IsNonEqualPointersWithRecursiveGEP(Value a, Value b, SimplifyQuery q)
	{
		var b;
		if ((!a.mType.IsPointer) || (!b.mType.IsPointer))
			return false;

		let gepa = AsGEPOperator(a);
		if ((gepa == null) || ((gepa.NumOperands - 1) != 1) || (!(gepa.GetOperand(1) is Constant)))
			return false;

		// Handle 2 incoming PHI values with one being a recursive GEP.
		let pn = gepa.GetOperand(0) as PHINode;
		if ((pn == null) || (pn.NumIncoming != 2))
			return false;

		// Search for the recursive GEP as an incoming operand, and record that as
		// Step.
		Value start = null;
		var step = (Value)a;
		if (pn.GetIncomingValue(0) == step)
			start = pn.GetIncomingValue(1);
		else if (pn.GetIncomingValue(1) == step)
			start = pn.GetIncomingValue(0);
		else
			return false;

		// Other incoming node base should match the B base.
		// StartOffset >= OffsetB && StepOffset > 0?
		// StartOffset <= OffsetB && StepOffset < 0?
		// Is non-equal if above are true.
		// We use stripAndAccumulateInBoundsConstantOffsets to restrict the
		// optimisation to inbounds GEPs only.
		int indexWidth = q.mLayout.IndexBits(start.mType.AddressSpace);
		var startOffset = APInt(indexWidth, 0);
		start = start.StripAndAccumulateConstantOffsets(q.mLayout, ref startOffset, false);
		var stepOffset = APInt(indexWidth, 0);
		step = step.StripAndAccumulateConstantOffsets(q.mLayout, ref stepOffset, false);

		// Check if Base Pointer of Step matches the PHI.
		if (step != pn)
			return false;
		var offsetB = APInt(indexWidth, 0);
		b = b.StripAndAccumulateConstantOffsets(q.mLayout, ref offsetB, false);
		return (start == b) && ((startOffset.SGe(offsetB) && stepOffset.IsStrictlyPositive) || (startOffset.SLe(offsetB) && stepOffset.IsNegative));
	}

	static bool IsKnownNonEqualFromContext(Value v1, Value v2, SimplifyQuery q, int depth)
	{
		var q;
		if (q.mContext == null)
			return false;

		// Try to infer NonEqual based on information from dominating conditions.
		if ((q.mDomConditions != null) && (q.mTree != null))
		{
			bool IsKnownNonEqualFromDominatingCondition(Value v)
			{
				for (var bi in q.mDomConditions.ConditionsFor(v))
				{
					let cond = bi.GetOperand(0);
					let edge0 = BasicBlockEdge(bi.mParent, bi.GetSuccessor(0));
					if (q.mTree.Dominates(edge0, q.mContext.mParent) &&
						IsImpliedCondition(cond, SameSignPredicate(.INE), v1, v2, q.mLayout, true, depth).GetValueOrDefault(false))
						return true;

					let edge1 = BasicBlockEdge(bi.mParent, bi.GetSuccessor(1));
					if (q.mTree.Dominates(edge1, q.mContext.mParent) &&
						IsImpliedCondition(cond, SameSignPredicate(.INE), v1, v2, q.mLayout, false, depth).GetValueOrDefault(false))
						return true;
				}

				return false;
			}

			if (IsKnownNonEqualFromDominatingCondition(v1) || IsKnownNonEqualFromDominatingCondition(v2))
				return true;
		}

		if (q.mAssumptions == null)
			return false;

		// Try to infer NonEqual based on information from assumptions.
		for (var assumeVH in q.mAssumptions.AssumptionsFor(v1))
		{
			if (assumeVH.mAssume == null)
				continue;
			let inst = assumeVH.mAssume;

			if (IsImpliedCondition(inst.GetOperand(0), SameSignPredicate(.INE), v1, v2, q.mLayout, true, depth).GetValueOrDefault(false) &&
				IsValidAssumeForContext(inst, q.mContext, q.mTree))
				return true;
		}

		return false;
	}

	/// Return true if it is known that V1 != V2.
	static bool IsKnownNonEqual(Value v1, Value v2, APInt demandedElts, SimplifyQuery q, int depth)
	{
		var q;
		if (v1 == v2)
			return false;
		if (v1.mType != v2.mType)
		{
			// We can't look through casts yet.
			return false;
		}

		if (depth >= cMaxAnalysisRecursionDepth)
			return false;

		// See if we can recurse through (exactly one of) our operands.  This
		// requires our operation be 1-to-1 and map every input value to exactly
		// one output value.  Such an operation is invertible.
		let o1 = AsOperator(v1);
		let o2 = AsOperator(v2);
		if ((o1 != null) && (o2 != null) && (o1.AnyOpcode == o2.AnyOpcode))
		{
			if (let values = GetInvertibleOperands(o1, o2))
				return IsKnownNonEqual(values.0, values.1, demandedElts, q, depth + 1);

			if (let pn1 = v1 as PHINode)
			{
				let pn2 = (PHINode)v2;
				// FIXME: This is missing a generalization to handle the case where one is
				// a PHI and another one isn't.
				if (IsNonEqualPHIs(pn1, pn2, demandedElts, q, depth))
					return true;
			}
		}

		if (IsModifyingBinopOfNonZero(v1, v2, demandedElts, q, depth) || IsModifyingBinopOfNonZero(v2, v1, demandedElts, q, depth))
			return true;

		if (IsNonEqualMul(v1, v2, demandedElts, q, depth) || IsNonEqualMul(v2, v1, demandedElts, q, depth))
			return true;

		if (IsNonEqualShl(v1, v2, demandedElts, q, depth) || IsNonEqualShl(v2, v1, demandedElts, q, depth))
			return true;

		if (v1.mType.IsIntOrIntVector)
		{
			// Are any known bits in V1 contradictory to known bits in V2? If V1
			// has a known zero where V2 has a known one, they must not be equal.
			let known1 = ComputeKnownBits(v1, demandedElts, q, depth);
			if (!known1.IsUnknown)
			{
				let known2 = ComputeKnownBits(v2, demandedElts, q, depth);
				if (known1.mZero.Intersects(known2.mOne) || known2.mZero.Intersects(known1.mOne))
					return true;
			}
		}

		if (IsNonEqualSelect(v1, v2, demandedElts, q, depth) || IsNonEqualSelect(v2, v1, demandedElts, q, depth))
			return true;

		if (IsNonEqualPointersWithRecursiveGEP(v1, v2, q) || IsNonEqualPointersWithRecursiveGEP(v2, v1, q))
			return true;

		Value a = null;
		Value b = null;
		// PtrToInts are NonEqual if their Ptrs are NonEqual.
		// Check PtrToInt type matches the pointer size.
		if (Match(v1, m_PtrToIntSameSize(q.mLayout, m_Value(ref a))) && Match(v2, m_PtrToIntSameSize(q.mLayout, m_Value(ref b))))
			return IsKnownNonEqual(a, b, demandedElts, q, depth + 1);

		if (IsKnownNonEqualFromContext(v1, v2, q, depth))
			return true;

		return false;
	}

	/// For vector constants, loop over the elements and find the constant with the
	/// minimum number of sign bits. Return 0 if the value is not a vector constant
	/// or if any element was not analyzed; otherwise, return the count for the
	/// element with the minimum number of sign bits.
	static int ComputeNumSignBitsVectorConstant(Value v, APInt demandedElts, int tyBits)
	{
		let cv = v as Constant;
		if ((cv == null) || (!cv.mType.IsFixedVector))
			return 0;

		int minSignBits = tyBits;
		int numElts = (int)cv.mType.NumElements;
		for (int i = 0; i != numElts; i++)
		{
			if (!demandedElts[i])
				continue;
			// If we find a non-ConstantInt, bail out.
			let elt = cv.GetAggregateElement(i) as ConstantInt;
			if (elt == null)
				return 0;

			minSignBits = Math.Min(minSignBits, elt.mValue.NumSignBits);
		}

		return minSignBits;
	}

	static int ComputeNumSignBits(Value v, APInt demandedElts, SimplifyQuery q, int depth)
	{
		int result = ComputeNumSignBitsImpl(v, demandedElts, q, depth);
		return result;
	}

	/// Return the number of times the sign bit of the register is replicated into
	/// the other bits. We know that at least 1 bit is always equal to the sign bit
	/// (itself), but other cases can give us information. For example, immediately
	/// after an "ashr X, 2", we know that the top 3 bits are all equal to each
	/// other, so we return 3. For vectors, return the number of sign bits for the
	/// vector element with the minimum number of known sign bits of the demanded
	/// elements in the vector specified by DemandedElts.
	static int ComputeNumSignBitsImpl(Value v, APInt demandedElts, SimplifyQuery q, int depth)
	{
		let ty = v.mType;

		// We return the minimum number of sign bits that are guaranteed to be present
		// in V, so for undef we have to conservatively return 1.  We don't have the
		// same behavior for poison though -- that's a FIXME today.
		let scalarTy = ty.ScalarType;
		int tyBits = scalarTy.IsPointer ? q.mLayout.PointerBits(scalarTy.AddressSpace) : (int)q.mLayout.TypeSizeInBits(scalarTy);

		int tmp = 0;
		int tmp2 = 0;
		int firstAnswer = 1;

		// Note that ConstantInt is handled by the general computeKnownBits case
		// below.
		if (depth == cMaxAnalysisRecursionDepth)
			return 1;

		if (let u = AsOperator(v))
		{
			switch (v.AnyOpcode)
			{
			case .BitCast:
				let src = u.GetOperand(0);
				let srcTy = src.mType;

				// Skip if the source type is not an integer or integer vector type
				// This ensures we only process integer-like types
				if (!srcTy.IsIntOrIntVector)
					break;

				int srcBits = srcTy.ScalarSizeInBits;

				// Bitcast 'large element' scalar/vector to 'small element' vector.
				if ((srcBits % tyBits) != 0)
					break;

				// Only proceed if the destination type is a fixed-size vector
				if (ty.IsFixedVector)
				{
					// Fast case - sign splat can be simply split across the small elements.
					// This works for both vector and scalar sources
					tmp = ComputeNumSignBits(src, q, depth + 1);
					if (tmp == srcBits)
						return tyBits;
				}
			case .SExt:
				tmp = tyBits - u.GetOperand(0).mType.ScalarSizeInBits;
				return ComputeNumSignBits(u.GetOperand(0), demandedElts, q, depth + 1) + tmp;
			case .SDiv:
				APInt denominator = default;
				// sdiv X, C -> adds log(C) sign bits.
				if (Match(u.GetOperand(1), m_APInt(ref denominator)))
				{
					// Ignore non-positive denominator.
					if (!denominator.IsStrictlyPositive)
						break;

					// Calculate the incoming numerator bits.
					int numBits = ComputeNumSignBits(u.GetOperand(0), demandedElts, q, depth + 1);

					// Add floor(log(C)) bits to the numerator bits.
					return Math.Min(tyBits, numBits + denominator.LogBase2);
				}
			case .SRem:
				tmp = ComputeNumSignBits(u.GetOperand(0), demandedElts, q, depth + 1);

				APInt denominator = default;
				// srem X, C -> we know that the result is within [-C+1,C) when C is a
				// positive constant.  This let us put a lower bound on the number of sign
				// bits.
				if (Match(u.GetOperand(1), m_APInt(ref denominator)))
				{
					// Ignore non-positive denominator.
					if (denominator.IsStrictlyPositive)
					{
						// Calculate the leading sign bit constraints by examining the
						// denominator.  Given that the denominator is positive, there are two
						// cases:
						//
						//  1. The numerator is positive. The result range is [0,C) and
						//     [0,C) u< (1 << ceilLogBase2(C)).
						//
						//  2. The numerator is negative. Then the result range is (-C,0] and
						//     integers in (-C,0] are either 0 or >u (-1 << ceilLogBase2(C)).
						//
						// Thus a lower bound on the number of sign bits is `TyBits -
						// ceilLogBase2(C)`.
						int resBits = tyBits - denominator.CeilLogBase2();
						tmp = Math.Max(tmp, resBits);
					}
				}
				return tmp;
			case .AShr:
				tmp = ComputeNumSignBits(u.GetOperand(0), demandedElts, q, depth + 1);
				// ashr X, C   -> adds C sign bits.  Vectors too.
				APInt shAmt = default;
				if (Match(u.GetOperand(1), m_APInt(ref shAmt)))
				{
					if (shAmt.UGe((uint64)tyBits))
						break;
					// Bad shift.
					int shAmtLimited = (int)shAmt.ZExtValue;
					tmp += shAmtLimited;
					if (tmp > tyBits)
						tmp = tyBits;
				}
				return tmp;
			case .Shl:
				APInt shAmt = default;
				Value x = null;
				if (Match(u.GetOperand(1), m_APInt(ref shAmt)))
				{
					// shl destroys sign bits.
					if (shAmt.UGe((uint64)tyBits))
						break;
					// Bad shift.
					// We can look through a zext (more or less treating it as a sext) if
					// all extended bits are shifted out.
					if (Match(u.GetOperand(0), m_ZExt(m_Value(ref x))) && shAmt.UGe((uint64)(tyBits - x.mType.ScalarSizeInBits)))
					{
						tmp = ComputeNumSignBits(x, demandedElts, q, depth + 1);
						tmp += tyBits - x.mType.ScalarSizeInBits;
					}
					else
						tmp = ComputeNumSignBits(u.GetOperand(0), demandedElts, q, depth + 1);
					if (shAmt.UGe((uint64)tmp))
						break;
					// Shifted all sign bits out.
					tmp2 = (int)shAmt.ZExtValue;
					return tmp - tmp2;
				}
			case .And, .Or, .Xor:
				// NOT is handled here.
				// Logical binary ops preserve the number of sign bits at the worst.
				tmp = ComputeNumSignBits(u.GetOperand(0), demandedElts, q, depth + 1);
				if (tmp != 1)
				{
					tmp2 = ComputeNumSignBits(u.GetOperand(1), demandedElts, q, depth + 1);
					firstAnswer = Math.Min(tmp, tmp2);
					// We computed what we know about the sign bits as our first
					// answer. Now proceed to the generic code that uses
					// computeKnownBits, and pick whichever answer is better.
				}
			case .Select:
				// If we have a clamp pattern, we know that the number of sign bits will
				// be the minimum of the clamp min/max range.
				Value x = null;
				APInt cLow = default;
				APInt cHigh = default;
				if (IsSignedMinMaxClamp(u, ref x, ref cLow, ref cHigh))
					return Math.Min(cLow.NumSignBits, cHigh.NumSignBits);

				tmp = ComputeNumSignBits(u.GetOperand(1), demandedElts, q, depth + 1);
				if (tmp == 1)
					break;
				tmp2 = ComputeNumSignBits(u.GetOperand(2), demandedElts, q, depth + 1);
				return Math.Min(tmp, tmp2);
			case .Add:
				// Add can have at most one carry bit.  Thus we know that the output
				// is, at worst, one more bit than the inputs.
				tmp = ComputeNumSignBits(u.GetOperand(0), q, depth + 1);
				if (tmp == 1)
					break;

				// Special case decrementing a value (ADD X, -1):
				if (let crhs = u.GetOperand(1) as Constant)
				{
					if (crhs.IsAllOnesValue)
					{
						var known = KnownBits(tyBits);
						ComputeKnownBits(u.GetOperand(0), demandedElts, ref known, q, depth + 1);

						// If the input is known to be 0 or 1, the output is 0/-1, which is
						// all sign bits set.
						if ((known.mZero | 1).IsAllOnes)
							return tyBits;

						// If we are subtracting one from a positive number, there is no carry
						// out of the result.
						if (known.IsNonNegative)
							return tmp;
					}
				}

				tmp2 = ComputeNumSignBits(u.GetOperand(1), demandedElts, q, depth + 1);
				if (tmp2 == 1)
					break;
				return Math.Min(tmp, tmp2) - 1;
			case .Sub:
				tmp2 = ComputeNumSignBits(u.GetOperand(1), demandedElts, q, depth + 1);
				if (tmp2 == 1)
					break;

				// Handle NEG.
				if (let clhs = u.GetOperand(0) as Constant)
				{
					if (clhs.IsNullValue)
					{
						var known = KnownBits(tyBits);
						ComputeKnownBits(u.GetOperand(1), demandedElts, ref known, q, depth + 1);
						// If the input is known to be 0 or 1, the output is 0/-1, which is
						// all sign bits set.
						if ((known.mZero | 1).IsAllOnes)
							return tyBits;

						// If the input is known to be positive (the sign bit is known clear),
						// the output of the NEG has the same number of sign bits as the
						// input.
						if (known.IsNonNegative)
							return tmp2;
						// Otherwise, we treat this like a SUB.
					}
				}

				// Sub can have at most one carry bit.  Thus we know that the output
				// is, at worst, one more bit than the inputs.
				tmp = ComputeNumSignBits(u.GetOperand(0), demandedElts, q, depth + 1);
				if (tmp == 1)
					break;
				return Math.Min(tmp, tmp2) - 1;
			case .Mul:
				// The output of the Mul can be at most twice the valid bits in the
				// inputs.
				int signBitsOp0 = ComputeNumSignBits(u.GetOperand(0), demandedElts, q, depth + 1);
				if (signBitsOp0 == 1)
					break;
				int signBitsOp1 = ComputeNumSignBits(u.GetOperand(1), demandedElts, q, depth + 1);
				if (signBitsOp1 == 1)
					break;
				int outValidBits = ((tyBits - signBitsOp0) + 1) + ((tyBits - signBitsOp1) + 1);
				return (outValidBits > tyBits) ? 1 : (tyBits - outValidBits) + 1;
			case .PHI:
				let pn = (PHINode)u;
				int numIncomingValues = pn.NumIncoming;
				// Don't analyze large in-degree PHIs.
				if (numIncomingValues > 4)
					break;
				// Unreachable blocks may have zero-operand PHI nodes.
				if (numIncomingValues == 0)
					break;

				// Take the minimum of all incoming values.  This can't infinitely loop
				// because of our depth threshold.
				var recQ = q.WithoutCondContext;
				tmp = tyBits;
				for (int i = 0, int e = numIncomingValues; i != e; i++)
				{
					if (tmp == 1)
						return tmp;
					recQ.mContext = pn.GetIncomingBlock(i).Terminator;
					tmp = Math.Min(tmp, ComputeNumSignBits(pn.GetIncomingValue(i), demandedElts, recQ, depth + 1));
				}
				return tmp;
			case .Trunc:
				// If the input contained enough sign bits that some remain after the
				// truncation, then we can make use of that. Otherwise we don't know
				// anything.
				tmp = ComputeNumSignBits(u.GetOperand(0), q, depth + 1);
				int operandTyBits = u.GetOperand(0).mType.ScalarSizeInBits;
				if (tmp > (operandTyBits - tyBits))
					return tmp - (operandTyBits - tyBits);

				return 1;
			case .ExtractElement:
				// Look through extract element. At the moment we keep this simple and
				// skip tracking the specific element. But at least we might find
				// information valid for all elements of the vector (for example if vector
				// is sign extended, shifted, etc).
				return ComputeNumSignBits(u.GetOperand(0), q, depth + 1);
			case .ShuffleVector:
				// Collect the minimum number of sign bits that are shared by every vector
				// element referenced by the shuffle.
				let shuf = u as ShuffleVectorInst;
				if (shuf == null)
				{
					// FIXME: Add support for shufflevector constant expressions.
					return 1;
				}
				APInt demandedLHS = default;
				APInt demandedRHS = default;
				// For undef elements, we don't know anything about the common state of
				// the shuffle result.
				if (!GetShuffleDemandedElts(shuf, demandedElts, ref demandedLHS, ref demandedRHS))
					return 1;
				tmp = int.MaxValue;
				if (!demandedLHS.IsZero)
				{
					let lhs = shuf.GetOperand(0);
					tmp = ComputeNumSignBits(lhs, demandedLHS, q, depth + 1);
				}
				// If we don't know anything, early out and try computeKnownBits
				// fall-back.
				if (tmp == 1)
					break;
				if (!demandedRHS.IsZero)
				{
					let rhs = shuf.GetOperand(1);
					tmp2 = ComputeNumSignBits(rhs, demandedRHS, q, depth + 1);
					tmp = Math.Min(tmp, tmp2);
				}
				// If we don't know anything, early out and try computeKnownBits
				// fall-back.
				if (tmp == 1)
					break;
				return tmp;
			case .Call:
				if (let ii = AsIntrinsicInst(u))
				{
					switch (ii.IntrinsicID)
					{
					case .Abs:
						tmp = ComputeNumSignBits(u.GetOperand(0), demandedElts, q, depth + 1);
						if (tmp == 1)
							break;

						// Absolute value reduces number of sign bits by at most 1.
						return tmp - 1;
					case .Smin, .Smax:
						APInt cLow = default;
						APInt cHigh = default;
						if (IsSignedMinMaxIntrinsicClamp(ii, ref cLow, ref cHigh))
							return Math.Min(cLow.NumSignBits, cHigh.NumSignBits);
						fallthrough;
					default:
						break;
					}
				}
				fallthrough;
			default:
				break;
			}
		}

		// Finally, if we can prove that the top bits of the result are 0's or 1's,
		// use this information.
		// If we can examine all elements of a vector constant successfully, we're
		// done (we can't do any better than that). If not, keep trying.
		{
			int vecSignBits = ComputeNumSignBitsVectorConstant(v, demandedElts, tyBits);
			if (vecSignBits != 0)
				return vecSignBits;
		}

		var known = KnownBits(tyBits);
		ComputeKnownBits(v, demandedElts, ref known, q, depth);

		// If we know that the sign bit is either zero or one, determine the number of
		// identical bits in the top of the input value.
		return Math.Max(firstAnswer, known.CountMinSignBits);
	}

	/// Map a call instruction to an intrinsic ID.  Libcalls which have equivalent
	/// intrinsics are treated as-if they were intrinsics.
	public static IntrinsicID GetIntrinsicForCallSite(CallBase cb, TargetLibraryInfo tli)
	{
		let f = cb.CalledFunction;
		if (f == null)
			return IntrinsicID.None;

		if (f.IsIntrinsic)
			return f.IntrinsicID;

		// We are going to infer semantics of a library function based on mapping it
		// to an LLVM intrinsic. Check that the library function is available from
		// this callbase and in this environment.
		LibFunc func = default;
		if (f.mLinkage.IsLocal || (tli == null) || (!tli.GetLibFunc(cb, out func)) || (!cb.OnlyReadsMemory()))
			return IntrinsicID.None;

		switch (func)
		{
		case .Sin, .Sinf, .Sinl:
			return IntrinsicID.Sin;
		case .Cos, .Cosf, .Cosl:
			return IntrinsicID.Cos;
		case .Tan, .Tanf, .Tanl:
			return IntrinsicID.Tan;
		case .Asin, .Asinf, .Asinl:
			return IntrinsicID.Asin;
		case .Acos, .Acosf, .Acosl:
			return IntrinsicID.Acos;
		case .Atan, .Atanf, .Atanl:
			return IntrinsicID.Atan;
		case .Atan2, .Atan2f, .Atan2l:
			return IntrinsicID.Atan2;
		case .Sinh, .Sinhf, .Sinhl:
			return IntrinsicID.Sinh;
		case .Cosh, .Coshf, .Coshl:
			return IntrinsicID.Cosh;
		case .Tanh, .Tanhf, .Tanhl:
			return IntrinsicID.Tanh;
		case .Exp, .Expf, .Expl:
			return IntrinsicID.Exp;
		case .Exp2, .Exp2f, .Exp2l:
			return IntrinsicID.Exp2;
		case .Exp10, .Exp10f, .Exp10l:
			return IntrinsicID.Exp10;
		case .Log, .Logf, .Logl:
			return IntrinsicID.Log;
		case .Log10, .Log10f, .Log10l:
			return IntrinsicID.Log10;
		case .Log2, .Log2f, .Log2l:
			return IntrinsicID.Log2;
		case .Fabs, .Fabsf, .Fabsl:
			return IntrinsicID.Fabs;
		case .Fmin, .Fminf, .Fminl:
			return IntrinsicID.Minnum;
		case .Fmax, .Fmaxf, .Fmaxl:
			return IntrinsicID.Maxnum;
		case .Copysign, .Copysignf, .Copysignl:
			return IntrinsicID.Copysign;
		case .Floor, .Floorf, .Floorl:
			return IntrinsicID.Floor;
		case .Ceil, .Ceilf, .Ceill:
			return IntrinsicID.Ceil;
		case .Trunc, .Truncf, .Truncl:
			return IntrinsicID.Trunc;
		case .Rint, .Rintf, .Rintl:
			return IntrinsicID.Rint;
		case .Nearbyint, .Nearbyintf, .Nearbyintl:
			return IntrinsicID.Nearbyint;
		case .Round, .Roundf, .Roundl:
			return IntrinsicID.Round;
		case .Roundeven, .Roundevenf, .Roundevenl:
			return IntrinsicID.Roundeven;
		case .Pow, .Powf, .Powl:
			return IntrinsicID.Pow;
		case .Sqrt, .Sqrtf, .Sqrtl:
			return IntrinsicID.Sqrt;
		default:
			break;
		}

		return IntrinsicID.None;
	}

	/// Given an exploded icmp instruction, return true if the comparison only
	/// checks the sign bit. If it only checks the sign bit, set TrueIfSigned if
	/// the result of the comparison is true when the input value is signed.
	public static bool IsSignBitCheck(CmpPredicate pred, APInt rhs, ref bool trueIfSigned)
	{
		switch (pred)
		{
		case .ISLT:
			// True if LHS s< 0
			trueIfSigned = true;
			return rhs.IsZero;
		case .ISLE:
			// True if LHS s<= -1
			trueIfSigned = true;
			return rhs.IsAllOnes;
		case .ISGT:
			// True if LHS s> -1
			trueIfSigned = false;
			return rhs.IsAllOnes;
		case .ISGE:
			// True if LHS s>= 0
			trueIfSigned = false;
			return rhs.IsZero;
		case .IUGT:
			// True if LHS u> RHS and RHS == sign-bit-mask - 1
			trueIfSigned = true;
			return rhs.IsSignedMax;
		case .IUGE:
			// True if LHS u>= RHS and RHS == sign-bit-mask (2^7, 2^15, 2^31, etc)
			trueIfSigned = true;
			return rhs.IsSignedMin;
		case .IULT:
			// True if LHS u< RHS and RHS == sign-bit-mask (2^7, 2^15, 2^31, etc)
			trueIfSigned = false;
			return rhs.IsSignedMin;
		case .IULE:
			// True if LHS u<= RHS and RHS == sign-bit-mask - 1
			trueIfSigned = false;
			return rhs.IsSignedMax;
		default:
			return false;
		}
	}

	static void ComputeKnownFPClassFromCond(Value v, Value cond, bool condIsTrue, Instruction cxtI, ref KnownFPClass knownFromContext, int depth = 0)
	{
		var v;
		Value a = null;
		Value b = null;
		if ((depth < cMaxAnalysisRecursionDepth) &&
			(condIsTrue ? Match(cond, m_LogicalAnd(m_Value(ref a), m_Value(ref b))) : Match(cond, m_LogicalOr(m_Value(ref a), m_Value(ref b)))))
		{
			ComputeKnownFPClassFromCond(v, a, condIsTrue, cxtI, ref knownFromContext, depth + 1);
			ComputeKnownFPClassFromCond(v, b, condIsTrue, cxtI, ref knownFromContext, depth + 1);
			return;
		}
		if ((depth < cMaxAnalysisRecursionDepth) && Match(cond, m_Not(m_Value(ref a))))
		{
			ComputeKnownFPClassFromCond(v, a, !condIsTrue, cxtI, ref knownFromContext, depth + 1);
			return;
		}
		SameSignPredicate pred = .();
		Value lhs = null;
		uint64 classVal = 0;
		APFloat crhs = default;
		APInt rhs = default;
		if (Match(cond, m_FCmp(ref pred, m_Value(ref lhs), m_APFloat(ref crhs))))
		{
			let (cmpVal, maskIfTrue, maskIfFalse) = ValueTracking.FcmpImpliesClass(pred, ((Instruction)cond).mParent.mFunc, lhs, crhs, lhs != v);
			if (cmpVal == v)
				knownFromContext.KnownNot(~(condIsTrue ? maskIfTrue : maskIfFalse));
		}
		else if (Match(cond, m_Intrinsic(.IsFpclass, m_Specific(v), m_ConstantInt(ref classVal))))
		{
			FPClassTest mask = (FPClassTest)classVal;
			knownFromContext.KnownNot(condIsTrue ? ~mask : mask);
		}
		else if (Match(cond, m_ICmp(ref pred, m_ElementWiseBitCast(m_Specific(v)), m_APInt(ref rhs))))
		{
			bool trueIfSigned = false;
			if (!IsSignBitCheck(pred, rhs, ref trueIfSigned))
				return;
			if (trueIfSigned == condIsTrue)
				knownFromContext.SignBitMustBeOne();
			else
				knownFromContext.SignBitMustBeZero();
		}
	}

	static KnownFPClass ComputeKnownFPClassFromContext(Value v, SimplifyQuery q)
	{
		var q;
		var knownFromContext = KnownFPClass();

		if ((q.mConditions != null) && q.mConditions.mAffectedValues.Contains(v))
			ComputeKnownFPClassFromCond(v, q.mConditions.mCond, !q.mConditions.mInvert, q.mContext, ref knownFromContext);

		if (q.mContext == null)
			return knownFromContext;

		if ((q.mDomConditions != null) && (q.mTree != null))
		{
			// Handle dominating conditions.
			for (var bi in q.mDomConditions.ConditionsFor(v))
			{
				let cond = bi.GetOperand(0);

				let edge0 = BasicBlockEdge(bi.mParent, bi.GetSuccessor(0));
				if (q.mTree.Dominates(edge0, q.mContext.mParent))
					ComputeKnownFPClassFromCond(v, cond, true, q.mContext, ref knownFromContext);

				let edge1 = BasicBlockEdge(bi.mParent, bi.GetSuccessor(1));
				if (q.mTree.Dominates(edge1, q.mContext.mParent))
					ComputeKnownFPClassFromCond(v, cond, false, q.mContext, ref knownFromContext);
			}
		}

		if (q.mAssumptions == null)
			return knownFromContext;

		// Try to restrict the floating-point classes based on information from
		// assumptions.
		for (var assumeVH in q.mAssumptions.AssumptionsFor(v))
		{
			if (assumeVH.mAssume == null)
				continue;
			let inst = assumeVH.mAssume;

			if (!IsValidAssumeForContext(inst, q.mContext, q.mTree))
				continue;

			ComputeKnownFPClassFromCond(v, inst.GetOperand(0), true, q.mContext, ref knownFromContext);
		}

		return knownFromContext;
	}

	/// Adjust \p Known for the given select \p Arm to include information from the
	/// select \p Cond.
	public static void AdjustKnownFPClassForSelectArm(ref KnownFPClass known, Value cond, Value arm, bool invert, SimplifyQuery sq, int depth = 0)
	{
		ComputeKnownFPClassFromCond(arm, cond, !invert, sq.mContext, ref known, depth + 1);
		// TODO: Do we need to check isGuaranteedNotToBeUndef, like the KnownBits
		// case?
	}

	static void ComputeKnownFPClass(Value v, ref KnownFPClass known, FPClassTest interestedClasses, SimplifyQuery q, int depth)
	{
		let fvTy = v.mType.AsFixedVector;
		let demandedElts = (fvTy != null) ? APInt.AllOnes((int)fvTy.NumElements) : APInt(1, 1);
		ComputeKnownFPClass(v, demandedElts, interestedClasses, ref known, q, depth);
	}

	static void ComputeKnownFPClassForFPTrunc(User op, APInt demandedElts, FPClassTest interestedClasses, ref KnownFPClass known, SimplifyQuery q,
		int depth)
	{
		if ((interestedClasses & (KnownFPClass.cOrderedLessThanZeroMask | FPClassTest.NaN)) == .None)
			return;

		var knownSrc = KnownFPClass();
		ComputeKnownFPClass(op.GetOperand(0), demandedElts, interestedClasses, ref knownSrc, q, depth + 1);

		// Sign should be preserved
		// TODO: Handle cannot be ordered greater than zero
		if (knownSrc.CannotBeOrderedLessThanZero)
			known.KnownNot(KnownFPClass.cOrderedLessThanZeroMask);

		known.PropagateNaN(knownSrc, true);
		// Infinity needs a range check.
	}

	static KnownFPClass.MinMaxKind GetMinMaxKind(IntrinsicID iid)
	{
		switch (iid)
		{
		case .Minimum:
			return .Minimum;
		case .Maximum:
			return .Maximum;
		case .Minimumnum:
			return .Minimumnum;
		case .Maximumnum:
			return .Maximumnum;
		case .Minnum:
			return .Minnum;
		case .Maxnum:
			return .Maxnum;
		default:
			Runtime.FatalError("not a floating-point min-max intrinsic");
		}
	}

	public static void ComputeKnownFPClass(Value v, APInt demandedElts, FPClassTest interestedClasses, ref KnownFPClass known, SimplifyQuery q,
		int depth)
	{
		var interestedClasses;

		if (demandedElts.IsZero)
		{
			// No demanded elts, better to assume we don't know anything.
			known.ResetAll();
			return;
		}

		if (let cfp = v as ConstantFP)
		{
			known = KnownFPClass(cfp.mValue);
			return;
		}

		if (v is ConstantAggregateZero)
		{
			known.mKnownFPClasses = .PosZero;
			known.mSignBit = false;
			return;
		}

		if (v is PoisonValue)
		{
			known.mKnownFPClasses = .None;
			known.mSignBit = false;
			return;
		}

		// Try to handle fixed width vector constants
		let vfvTy = v.mType.AsFixedVector;
		let cv = v as Constant;
		if ((vfvTy != null) && (cv != null))
		{
			known.mKnownFPClasses = .None;
			bool signBitAllZero = true;
			bool signBitAllOne = true;

			// For vectors, verify that each element is not NaN.
			int numElts = (int)vfvTy.NumElements;
			for (int i = 0; i != numElts; i++)
			{
				if (!demandedElts[i])
					continue;

				let elt = cv.GetAggregateElement(i);
				if (elt == null)
				{
					known = KnownFPClass();
					return;
				}
				if (elt is PoisonValue)
					continue;
				let cElt = elt as ConstantFP;
				if (cElt == null)
				{
					known = KnownFPClass();
					return;
				}

				let c = cElt.mValue;
				known.mKnownFPClasses |= FPClasses.Classify(c);
				if (c.IsNegative)
					signBitAllZero = false;
				else
					signBitAllOne = false;
			}
			if (signBitAllOne != signBitAllZero)
				known.mSignBit = signBitAllOne;
			return;
		}

		FPClassTest knownNotFromFlags = .None;
		if (let cb = v as CallBase)
			knownNotFromFlags |= cb.RetNoFPClass;
		else if (let arg = v as Argument)
			knownNotFromFlags |= arg.NoFPClass;

		let op = AsOperator(v);
		if (let fpOp = AsFPMathOperator(op))
		{
			if (fpOp.HasNoNaNs)
				knownNotFromFlags |= FPClassTest.NaN;
			if (fpOp.HasNoInfs)
				knownNotFromFlags |= FPClassTest.Inf;
		}

		let assumedClasses = ComputeKnownFPClassFromContext(v, q);
		knownNotFromFlags |= ~assumedClasses.mKnownFPClasses;

		// We no longer need to find out about these bits from inputs if we can
		// assume this from flags/attributes.
		interestedClasses &= ~knownNotFromFlags;

		defer
		{
			known.KnownNot(knownNotFromFlags);
			if ((!known.mSignBit.HasValue) && assumedClasses.mSignBit.HasValue)
			{
				if (assumedClasses.mSignBit.Value)
					known.SignBitMustBeOne();
				else
					known.SignBitMustBeZero();
			}
		}

		if (op == null)
			return;

		// All recursive calls that increase depth must come after this.
		if (depth == cMaxAnalysisRecursionDepth)
			return;

		Opcode opc = op.AnyOpcode;
		switch (opc)
		{
		case .FNeg:
			ComputeKnownFPClass(op.GetOperand(0), demandedElts, interestedClasses, ref known, q, depth + 1);
			known.Fneg();
		case .Select:
			KnownFPClass ComputeForArm(Value arm, bool invert)
			{
				var res = KnownFPClass();
				ComputeKnownFPClass(arm, demandedElts, interestedClasses, ref res, q, depth + 1);
				AdjustKnownFPClassForSelectArm(ref res, op.GetOperand(0), arm, invert, q, depth);
				return res;
			}
			// Only known if known in both the LHS and RHS.
			known = ComputeForArm(op.GetOperand(1), false).IntersectWith(ComputeForArm(op.GetOperand(2), true));
		case .Call:
			let ii = (CallBase)op;
			IntrinsicID iid = ii.IntrinsicID;
			switch (iid)
			{
			case .Fabs:
				if ((interestedClasses & (FPClassTest.NaN | FPClassTest.Positive)) != .None)
				{
					// If we only care about the sign bit we don't need to inspect the
					// operand.
					ComputeKnownFPClass(ii.GetOperand(0), demandedElts, interestedClasses, ref known, q, depth + 1);
				}

				known.Fabs();
			case .Copysign:
				var knownSign = KnownFPClass();

				ComputeKnownFPClass(ii.GetOperand(0), demandedElts, interestedClasses, ref known, q, depth + 1);
				ComputeKnownFPClass(ii.GetOperand(1), demandedElts, interestedClasses, ref knownSign, q, depth + 1);
				known.Copysign(knownSign);
			case .Fma, .Fmuladd:
				if ((interestedClasses & FPClassTest.Negative) == .None)
					break;

				// FIXME: This should check isGuaranteedNotToBeUndef
				if (ii.GetOperand(0) != ii.GetOperand(1))
					break;

				// The multiply cannot be -0 and therefore the add can't be -0
				known.KnownNot(.NegZero);

				// x * x + y is non-negative if y is non-negative.
				var knownAddend = KnownFPClass();
				ComputeKnownFPClass(ii.GetOperand(2), demandedElts, interestedClasses, ref knownAddend, q, depth + 1);

				if (knownAddend.CannotBeOrderedLessThanZero)
					known.KnownNot(.Negative);
			case .Sqrt, .ExperimentalConstrainedSqrt:
				var knownSrc = KnownFPClass();
				FPClassTest interestedSrcs = interestedClasses;
				if ((interestedClasses & FPClassTest.NaN) != 0)
					interestedSrcs |= KnownFPClass.cOrderedLessThanZeroMask;

				ComputeKnownFPClass(ii.GetOperand(0), demandedElts, interestedSrcs, ref knownSrc, q, depth + 1);

				var mode = DenormalMode.Dynamic();

				bool hasNSZ = q.mFlagQuery.HasNoSignedZeros(ii);
				if (!hasNSZ)
				{
					let f = ii.Func;
					let fltSem = ii.mType.ScalarType.FloatKind;
					mode = (f != null) ? f.GetDenormalMode(fltSem) : DenormalMode.Dynamic();
				}

				known = KnownFPClass.Sqrt(knownSrc, mode);
				if (hasNSZ)
					known.KnownNot(.NegZero);
			case .Sin, .Cos:
				// Return NaN on infinite inputs.
				var knownSrc = KnownFPClass();
				ComputeKnownFPClass(ii.GetOperand(0), demandedElts, interestedClasses, ref knownSrc, q, depth + 1);
				known.KnownNot(.Inf);
				if (knownSrc.IsKnownNeverNaN && knownSrc.IsKnownNeverInfinity)
					known.KnownNot(.NaN);
			case .Maxnum, .Minnum, .Minimum, .Maximum, .Minimumnum, .Maximumnum:
				var knownLHS = KnownFPClass();
				var knownRHS = KnownFPClass();
				ComputeKnownFPClass(ii.GetOperand(0), demandedElts, interestedClasses, ref knownLHS, q, depth + 1);
				ComputeKnownFPClass(ii.GetOperand(1), demandedElts, interestedClasses, ref knownRHS, q, depth + 1);

				let f = ii.Func;

				let mode = (f != null) ? f.GetDenormalMode(ii.mType.ScalarType.FloatKind) : DenormalMode.Dynamic();

				known = KnownFPClass.MinMaxLike(knownLHS, knownRHS, GetMinMaxKind(iid), mode);
			case .Canonicalize:
				var knownSrc = KnownFPClass();
				ComputeKnownFPClass(ii.GetOperand(0), demandedElts, interestedClasses, ref knownSrc, q, depth + 1);

				let f = ii.Func;
				let denormMode = (f != null) ? f.GetDenormalMode(ii.mType.ScalarType.FloatKind) : DenormalMode.Dynamic();
				known = KnownFPClass.Canonicalize(knownSrc, denormMode);
			case .VectorReduceFmax, .VectorReduceFmin, .VectorReduceFmaximum, .VectorReduceFminimum:
				// reduce min/max will choose an element from one of the vector elements,
				// so we can infer and class information that is common to all elements.
				known = ComputeKnownFPClass(ii.GetOperand(0), ii.FastMathFlags, interestedClasses, q, depth + 1);
				// Can only propagate sign if output is never NaN.
				if (!known.IsKnownNeverNaN)
					known.mSignBit = null;
			// reverse preserves all characteristics of the input vec's element.
			case .VectorReverse:
				known = ComputeKnownFPClass(ii.GetOperand(0), demandedElts.ReverseBits(), ii.FastMathFlags, interestedClasses, q, depth + 1);
			case .Trunc, .Floor, .Ceil, .Rint, .Nearbyint, .Round, .Roundeven:
				var knownSrc = KnownFPClass();
				FPClassTest interestedSrcs = interestedClasses;
				if ((interestedSrcs & FPClassTest.PosFinite) != 0)
					interestedSrcs |= FPClassTest.PosFinite;
				if ((interestedSrcs & FPClassTest.NegFinite) != 0)
					interestedSrcs |= FPClassTest.NegFinite;
				ComputeKnownFPClass(ii.GetOperand(0), demandedElts, interestedSrcs, ref knownSrc, q, depth + 1);

				known = KnownFPClass.RoundToIntegral(knownSrc, iid == .Trunc, v.mType.ScalarType.IsMultiUnitFP);
			case .Exp, .Exp2, .Exp10, .AmdgcnExp2:
				var knownSrc = KnownFPClass();
				ComputeKnownFPClass(ii.GetOperand(0), demandedElts, interestedClasses, ref knownSrc, q, depth + 1);

				known = KnownFPClass.Exp(knownSrc);

				let eltTy = ii.mType.ScalarType;
				if ((iid == .AmdgcnExp2) && (eltTy.mKind == .Float))
					known.KnownNot(.Subnormal);
			case .FptruncRound:
				ComputeKnownFPClassForFPTrunc(op, demandedElts, interestedClasses, ref known, q, depth);
			case .Log, .Log10, .Log2, .ExperimentalConstrainedLog, .ExperimentalConstrainedLog10, .ExperimentalConstrainedLog2, .AmdgcnLog:
				let eltTy = ii.mType.ScalarType;

				// log(+inf) -> +inf
				// log([+-]0.0) -> -inf
				// log(-inf) -> nan
				// log(-x) -> nan
				if ((interestedClasses & (FPClassTest.NaN | FPClassTest.Inf)) != .None)
				{
					FPClassTest interestedSrcs = interestedClasses;
					if ((interestedClasses & FPClassTest.NegInf) != .None)
						interestedSrcs |= FPClassTest.Zero | FPClassTest.Subnormal;
					if ((interestedClasses & FPClassTest.NaN) != .None)
						interestedSrcs |= FPClassTest.NaN | FPClassTest.Negative;

					var knownSrc = KnownFPClass();
					ComputeKnownFPClass(ii.GetOperand(0), demandedElts, interestedSrcs, ref knownSrc, q, depth + 1);

					let f = ii.Func;
					let mode = (f != null) ? f.GetDenormalMode(eltTy.FloatKind) : DenormalMode.Dynamic();
					known = KnownFPClass.Log(knownSrc, mode);
				}

				if ((iid == .AmdgcnLog) && (eltTy.mKind == .Float))
					known.KnownNot(.Subnormal);
			case .Powi:
				if ((interestedClasses & FPClassTest.Negative) == .None)
					break;

				let exp = ii.GetOperand(1);
				let expTy = exp.mType;
				int bitWidth = expTy.ScalarType.BitWidth;
				var exponentKnownBits = KnownBits(bitWidth);
				ComputeKnownBits(exp, expTy.IsVector ? demandedElts : APInt(1, 1), ref exponentKnownBits, q, depth + 1);

				if (exponentKnownBits.mZero[0])
				{
					// Is even
					known.KnownNot(.Negative);
					break;
				}

				// Given that exp is an integer, here are the
				// ways that pow can return a negative value:
				//
				//   pow(-x, exp)   --> negative if exp is odd and x is negative.
				//   pow(-0, exp)   --> -inf if exp is negative odd.
				//   pow(-0, exp)   --> -0 if exp is positive odd.
				//   pow(-inf, exp) --> -0 if exp is negative odd.
				//   pow(-inf, exp) --> -inf if exp is positive odd.
				var knownSrc = KnownFPClass();
				ComputeKnownFPClass(ii.GetOperand(0), demandedElts, .Negative, ref knownSrc, q, depth + 1);
				if (knownSrc.IsKnownNever(.Negative))
					known.KnownNot(.Negative);
			case .Ldexp:
				var knownSrc = KnownFPClass();
				ComputeKnownFPClass(ii.GetOperand(0), demandedElts, interestedClasses, ref knownSrc, q, depth + 1);
				known.PropagateNaN(knownSrc, true);

				// Sign is preserved, but underflows may produce zeroes.
				if (knownSrc.IsKnownNever(.Negative))
					known.KnownNot(.Negative);
				else if (knownSrc.CannotBeOrderedLessThanZero)
					known.KnownNot(KnownFPClass.cOrderedLessThanZeroMask);

				if (knownSrc.IsKnownNever(.Positive))
					known.KnownNot(.Positive);
				else if (knownSrc.CannotBeOrderedGreaterThanZero)
					known.KnownNot(KnownFPClass.cOrderedGreaterThanZeroMask);

				// Can refine inf/zero handling based on the exponent operand.
				FPClassTest expInfoMask = (FPClassTest.Zero | FPClassTest.Subnormal) | FPClassTest.Inf;
				if ((interestedClasses & expInfoMask) == .None)
					break;
				if ((knownSrc.mKnownFPClasses & expInfoMask) == .None)
					break;

				let flt = ii.mType.ScalarType.FloatKind;
				int precision = flt.Precision;
				let expArg = ii.GetOperand(1);
				let expRange = ComputeConstantRange(expArg, true, q.mFlagQuery.mUseInstrInfo, q.mAssumptions, q.mContext, q.mTree, depth + 1);

				int mantissaBits = precision - 1;
				if (expRange.SignedMin.SGe((int64)mantissaBits))
					known.KnownNot(.Subnormal);

				let f = ii.Func;
				let constVal = expRange.SingleElement;
				let fltSem = ii.mType.ScalarType.FloatKind;
				if (constVal.HasValue && constVal.Value.IsZero)
				{
					// ldexp(x, 0) -> x, so propagate everything.
					known.PropagateCanonicalizingSrc(knownSrc, f.GetDenormalMode(fltSem));
				}
				else if (expRange.IsAllNegative)
				{
					// If we know the power is <= 0, can't introduce inf
					if (knownSrc.IsKnownNeverPosInfinity)
						known.KnownNot(.PosInf);
					if (knownSrc.IsKnownNeverNegInfinity)
						known.KnownNot(.NegInf);
				}
				else if (expRange.IsAllNonNegative)
				{
					// If we know the power is >= 0, can't introduce subnormal or zero
					if (knownSrc.IsKnownNeverPosSubnormal)
						known.KnownNot(.PosSubnormal);
					if (knownSrc.IsKnownNeverNegSubnormal)
						known.KnownNot(.NegSubnormal);
					if ((f != null) && knownSrc.IsKnownNeverLogicalPosZero(f.GetDenormalMode(fltSem)))
						known.KnownNot(.PosZero);
					if ((f != null) && knownSrc.IsKnownNeverLogicalNegZero(f.GetDenormalMode(fltSem)))
						known.KnownNot(.NegZero);
				}
			case .ArithmeticFence:
				ComputeKnownFPClass(ii.GetOperand(0), demandedElts, interestedClasses, ref known, q, depth + 1);
			case .ExperimentalConstrainedSitofp, .ExperimentalConstrainedUitofp:
				// Cannot produce nan
				known.KnownNot(.NaN);

				// sitofp and uitofp turn into +0.0 for zero.
				known.KnownNot(.NegZero);

				// Integers cannot be subnormal
				known.KnownNot(.Subnormal);

				if (iid == .ExperimentalConstrainedUitofp)
					known.SignBitMustBeZero();
			// TODO: Copy inf handling from instructions
			case .AmdgcnRcp:
				var knownSrc = KnownFPClass();
				ComputeKnownFPClass(ii.GetOperand(0), demandedElts, interestedClasses, ref knownSrc, q, depth + 1);

				known.PropagateNaN(knownSrc);

				let eltTy = ii.mType.ScalarType;

				// f32 denormal always flushed.
				if ((eltTy.mKind == .Float))
				{
					known.KnownNot(.Subnormal);
					knownSrc.KnownNot(.Subnormal);
				}

				if (knownSrc.IsKnownNever(.Negative))
					known.KnownNot(.Negative);
				if (knownSrc.IsKnownNever(.Positive))
					known.KnownNot(.Positive);

				if (let f = ii.Func)
				{
					let mode = f.GetDenormalMode(eltTy.FloatKind);
					if (knownSrc.IsKnownNeverLogicalPosZero(mode))
						known.KnownNot(.PosInf);
					if (knownSrc.IsKnownNeverLogicalNegZero(mode))
						known.KnownNot(.NegInf);
				}
			case .AmdgcnRsq:
				var knownSrc = KnownFPClass();
				// The only negative value that can be returned is -inf for -0 inputs.
				known.KnownNot((FPClassTest.NegZero | FPClassTest.NegSubnormal) | FPClassTest.NegNormal);

				ComputeKnownFPClass(ii.GetOperand(0), demandedElts, interestedClasses, ref knownSrc, q, depth + 1);

				// Negative -> nan
				if (knownSrc.IsKnownNeverNaN && knownSrc.CannotBeOrderedLessThanZero)
					known.KnownNot(.NaN);
				else if (knownSrc.IsKnownNever(.SNaN))
					known.KnownNot(.SNaN);

				// +inf -> +0
				if (knownSrc.IsKnownNeverPosInfinity)
					known.KnownNot(.PosZero);

				let eltTy = ii.mType.ScalarType;

				// f32 denormal always flushed.
				if ((eltTy.mKind == .Float))
					known.KnownNot(.PosSubnormal);

				if (let f = ii.Func)
				{
					let mode = f.GetDenormalMode(eltTy.FloatKind);

					// -0 -> -inf
					if (knownSrc.IsKnownNeverLogicalNegZero(mode))
						known.KnownNot(.NegInf);

					// +0 -> +inf
					if (knownSrc.IsKnownNeverLogicalPosZero(mode))
						known.KnownNot(.PosInf);
				}
			default:
				break;
			}
		case .FAdd, .FSub:
			var knownLHS = KnownFPClass();
			var knownRHS = KnownFPClass();
			bool wantNegative = (op.AnyOpcode == .FAdd) && ((interestedClasses & KnownFPClass.cOrderedLessThanZeroMask) != .None);
			bool wantNaN = (interestedClasses & FPClassTest.NaN) != .None;
			bool wantNegZero = (interestedClasses & FPClassTest.NegZero) != .None;

			if ((!wantNaN) && (!wantNegative) && (!wantNegZero))
				break;

			FPClassTest interestedSrcs = interestedClasses;
			if (wantNegative)
				interestedSrcs |= KnownFPClass.cOrderedLessThanZeroMask;
			if ((interestedClasses & FPClassTest.NaN) != 0)
				interestedSrcs |= FPClassTest.Inf;
			ComputeKnownFPClass(op.GetOperand(1), demandedElts, interestedSrcs, ref knownRHS, q, depth + 1);

			// Special case fadd x, x, which is the canonical form of fmul x, 2.
			bool selfAdd = (op.GetOperand(0) == op.GetOperand(1)) &&
				IsGuaranteedNotToBeUndef(op.GetOperand(0), q.mAssumptions, q.mContext, q.mTree, depth + 1);
			if (selfAdd)
				knownLHS = knownRHS;

			if ((wantNaN && knownRHS.IsKnownNeverNaN) || (wantNegative && knownRHS.CannotBeOrderedLessThanZero) || wantNegZero || (opc == .FSub))
			{
				if (!selfAdd)
				{
					// RHS is canonically cheaper to compute. Skip inspecting the LHS if
					// there's no point.
					ComputeKnownFPClass(op.GetOperand(0), demandedElts, interestedSrcs, ref knownLHS, q, depth + 1);
				}

				// Adding positive and negative infinity produces NaN.
				// TODO: Check sign of infinities.
				if (knownLHS.IsKnownNeverNaN && knownRHS.IsKnownNeverNaN && (knownLHS.IsKnownNeverInfinity || knownRHS.IsKnownNeverInfinity))
					known.KnownNot(.NaN);

				// FIXME: Context function should always be passed in separately
				let f = ((Instruction)op).Func;

				if (op.AnyOpcode == .FAdd)
				{
					if (knownLHS.CannotBeOrderedLessThanZero && knownRHS.CannotBeOrderedLessThanZero)
						known.KnownNot(KnownFPClass.cOrderedLessThanZeroMask);
					if (knownLHS.CannotBeOrderedGreaterThanZero && knownRHS.CannotBeOrderedGreaterThanZero)
						known.KnownNot(KnownFPClass.cOrderedGreaterThanZeroMask);

					if (f == null)
						break;

					let fltSem = op.mType.ScalarType.FloatKind;
					let mode = f.GetDenormalMode(fltSem);

					// Doubling 0 will give the same 0.
					if (selfAdd && knownRHS.IsKnownNeverLogicalPosZero(mode) &&
						((mode.mOutput == .IEEE) || ((mode.mOutput == .PreserveSign) && knownRHS.IsKnownNeverPosSubnormal) ||
						((mode.mOutput == .PositiveZero) && knownRHS.IsKnownNeverSubnormal)))
						known.KnownNot(.PosZero);

					// (fadd x, 0.0) is guaranteed to return +0.0, not -0.0.
					if ((knownLHS.IsKnownNeverLogicalNegZero(mode) || knownRHS.IsKnownNeverLogicalNegZero(mode)) &&
						((mode.mOutput == .IEEE) || (mode.mOutput == .PositiveZero)))
					{
						// Make sure output negative denormal can't flush to -0
						known.KnownNot(.NegZero);
					}
				}
				else
				{
					if (f == null)
						break;

					let fltSem = op.mType.ScalarType.FloatKind;
					let mode = f.GetDenormalMode(fltSem);

					// Only fsub -0, +0 can return -0
					if ((knownLHS.IsKnownNeverLogicalNegZero(mode) || knownRHS.IsKnownNeverLogicalPosZero(mode)) &&
						((mode.mOutput == .IEEE) || (mode.mOutput == .PositiveZero)))
					{
						// Make sure output negative denormal can't flush to -0
						known.KnownNot(.NegZero);
					}
				}
			}
		case .FMul:
			let f = ((Instruction)op).Func;
			let mode = (f != null) ? f.GetDenormalMode(op.mType.ScalarType.FloatKind) : DenormalMode.Dynamic();

			// X * X is always non-negative or a NaN.
			// FIXME: Should check isGuaranteedNotToBeUndef
			if (op.GetOperand(0) == op.GetOperand(1))
			{
				var knownSrc = KnownFPClass();
				ComputeKnownFPClass(op.GetOperand(0), demandedElts, .All, ref knownSrc, q, depth + 1);
				known = KnownFPClass.Square(knownSrc, mode);
				break;
			}

			var knownLHS = KnownFPClass();
			var knownRHS = KnownFPClass();

			bool cannotBeSubnormal = false;
			APFloat crhs = default;
			if (Match(op.GetOperand(1), m_APFloat(ref crhs)))
			{
				// Match denormal scaling pattern, similar to the case in ldexp. If the
				// constant's exponent is sufficiently large, the result cannot be
				// subnormal.
				// TODO: Should do general ConstantFPRange analysis.
				let flt = op.mType.ScalarType.FloatKind;
				int precision = flt.Precision;
				int mantissaBits = precision - 1;

				int minKnownExponent = crhs.Ilogb();
				if (minKnownExponent >= mantissaBits)
					cannotBeSubnormal = true;

				knownRHS = KnownFPClass(crhs);
			}
			else
				ComputeKnownFPClass(op.GetOperand(1), demandedElts, .All, ref knownRHS, q, depth + 1);

			ComputeKnownFPClass(op.GetOperand(0), demandedElts, .All, ref knownLHS, q, depth + 1);

			known = KnownFPClass.Fmul(knownLHS, knownRHS, mode);
			if (cannotBeSubnormal)
				known.KnownNot(.Subnormal);
		case .FDiv, .FRem:
			bool wantNan = (interestedClasses & FPClassTest.NaN) != .None;

			if ((op.GetOperand(0) == op.GetOperand(1)) && IsGuaranteedNotToBeUndef(op.GetOperand(0), q.mAssumptions, q.mContext, q.mTree))
			{
				if (op.AnyOpcode == .FDiv)
				{
					// X / X is always exactly 1.0 or a NaN.
					known.mKnownFPClasses = FPClassTest.NaN | FPClassTest.PosNormal;
				}
				else
				{
					// X % X is always exactly [+-]0.0 or a NaN.
					known.mKnownFPClasses = FPClassTest.NaN | FPClassTest.Zero;
				}

				if (!wantNan)
					break;

				var knownSrc = KnownFPClass();
				ComputeKnownFPClass(op.GetOperand(0), demandedElts, ((FPClassTest.NaN | FPClassTest.Inf) | FPClassTest.Zero) | FPClassTest.Subnormal,
					ref knownSrc, q, depth + 1);
				let f = ((Instruction)op).Func;
				let fltSem = op.mType.ScalarType.FloatKind;

				if (knownSrc.IsKnownNeverInfOrNaN &&
					knownSrc.IsKnownNeverLogicalZero((f != null) ? f.GetDenormalMode(fltSem) : DenormalMode.Dynamic()))
					known.KnownNot(.NaN);
				else if (knownSrc.IsKnownNever(.SNaN))
					known.KnownNot(.SNaN);

				break;
			}

			bool wantNegative = (interestedClasses & FPClassTest.Negative) != .None;
			bool wantPositive = (opc == .FRem) && ((interestedClasses & FPClassTest.Positive) != .None);
			if ((!wantNan) && (!wantNegative) && (!wantPositive))
				break;

			var knownLHS = KnownFPClass();
			var knownRHS = KnownFPClass();

			ComputeKnownFPClass(op.GetOperand(1), demandedElts, ((FPClassTest.NaN | FPClassTest.Inf) | FPClassTest.Zero) | FPClassTest.Negative,
				ref knownRHS, q, depth + 1);

			bool knowSomethingUseful = knownRHS.IsKnownNeverNaN || knownRHS.IsKnownNever(.Negative) || knownRHS.IsKnownNever(.Positive);

			if (knowSomethingUseful || wantPositive)
				ComputeKnownFPClass(op.GetOperand(0), demandedElts, .All, ref knownLHS, q, depth + 1);

			let f = ((Instruction)op).Func;
			let fltSem = op.mType.ScalarType.FloatKind;

			if (op.AnyOpcode == .FDiv)
			{
				// Only 0/0, Inf/Inf produce NaN.
				if (knownLHS.IsKnownNeverNaN && knownRHS.IsKnownNeverNaN && (knownLHS.IsKnownNeverInfinity || knownRHS.IsKnownNeverInfinity) &&
					(((f != null) && knownLHS.IsKnownNeverLogicalZero(f.GetDenormalMode(fltSem))) ||
					((f != null) && knownRHS.IsKnownNeverLogicalZero(f.GetDenormalMode(fltSem)))))
					known.KnownNot(.NaN);

				// xor sign bit.
				// X / -0.0 is -Inf (or NaN).
				// +X / +X is +X
				if ((knownLHS.IsKnownNever(.Negative) && knownRHS.IsKnownNever(.Negative)) ||
					(knownLHS.IsKnownNever(.Positive) && knownRHS.IsKnownNever(.Positive)))
					known.KnownNot(.Negative);

				if ((knownLHS.IsKnownNever(.Positive) && knownRHS.IsKnownNever(.Negative)) ||
					(knownLHS.IsKnownNever(.Negative) && knownRHS.IsKnownNever(.Positive)))
					known.KnownNot(.Positive);

				// 0 / x => 0 or nan
				if (knownLHS.IsKnownAlways(.Zero))
					known.KnownNot((FPClassTest.Subnormal | FPClassTest.Normal) | FPClassTest.Inf);

				// x / 0 => nan or inf
				if (knownRHS.IsKnownAlways(.Zero))
					known.KnownNot(.Finite);
			}
			else
			{
				// Inf REM x and x REM 0 produce NaN.
				if (knownLHS.IsKnownNeverNaN && knownRHS.IsKnownNeverNaN && knownLHS.IsKnownNeverInfinity && (f != null) &&
					knownRHS.IsKnownNeverLogicalZero(f.GetDenormalMode(fltSem)))
					known.KnownNot(.NaN);

				// The sign for frem is the same as the first operand.
				if (knownLHS.CannotBeOrderedLessThanZero)
					known.KnownNot(KnownFPClass.cOrderedLessThanZeroMask);
				if (knownLHS.CannotBeOrderedGreaterThanZero)
					known.KnownNot(KnownFPClass.cOrderedGreaterThanZeroMask);

				// See if we can be more aggressive about the sign of 0.
				if (knownLHS.IsKnownNever(.Negative))
					known.KnownNot(.Negative);
				if (knownLHS.IsKnownNever(.Positive))
					known.KnownNot(.Positive);
			}
		case .FPExt:
			var knownSrc = KnownFPClass();
			ComputeKnownFPClass(op.GetOperand(0), demandedElts, interestedClasses, ref knownSrc, q, depth + 1);

			let dstTy = op.mType.ScalarType.FloatKind;
			let srcTy = op.GetOperand(0).mType.ScalarType.FloatKind;

			known = KnownFPClass.Fpext(knownSrc, dstTy, srcTy);
		case .FPTrunc:
			ComputeKnownFPClassForFPTrunc(op, demandedElts, interestedClasses, ref known, q, depth);
		case .SIToFP, .UIToFP:
			// Cannot produce nan
			known.KnownNot(.NaN);

			// Integers cannot be subnormal
			known.KnownNot(.Subnormal);

			// sitofp and uitofp turn into +0.0 for zero.
			known.KnownNot(.NegZero);
			if (op.AnyOpcode == .UIToFP)
				known.SignBitMustBeZero();

			if ((interestedClasses & FPClassTest.Inf) != 0)
			{
				// Get width of largest magnitude integer (remove a bit if signed).
				// This still works for a signed minimum value because the largest FP
				// value is scaled by some fraction close to 2.0 (1.0 + 0.xxxx).
				int intSize = op.GetOperand(0).mType.ScalarSizeInBits;
				if (op.AnyOpcode == .SIToFP)
					--intSize;

				// If the exponent of the largest finite FP value can hold the largest
				// integer, the result of the cast must be finite.
				let fpTy = op.mType.ScalarType;
				if (APFloat.Largest(fpTy.FloatKind).Ilogb() >= intSize)
					known.KnownNot(.Inf);
			}
		case .ExtractElement:
			// Look through extract element. If the index is non-constant or
			// out-of-range demand all elements, otherwise just the extracted element.
			let vec = op.GetOperand(0);

			APInt demandedVecElts = default;
			if (let vecTy = vec.mType.AsFixedVector)
			{
				int numElts = (int)vecTy.NumElements;
				demandedVecElts = APInt.AllOnes(numElts);
				let cIdx = op.GetOperand(1) as ConstantInt;
				if ((cIdx != null) && cIdx.mValue.ULt((uint64)numElts))
					demandedVecElts = APInt.OneBit(numElts, (int)cIdx.ZExtValue);
			}
			else
				demandedVecElts = APInt(1, 1);

			return ComputeKnownFPClass(vec, demandedVecElts, interestedClasses, ref known, q, depth + 1);
		case .InsertElement:
			if (op.mType.IsScalableVector)
				return;

			let vec = op.GetOperand(0);
			let elt = op.GetOperand(1);
			let cIdx = op.GetOperand(2) as ConstantInt;
			int numElts = demandedElts.Width;
			var demandedVecElts = demandedElts;
			bool needsElt = true;
			// If we know the index we are inserting to, clear it from Vec check.
			if ((cIdx != null) && cIdx.mValue.ULt((uint64)numElts))
			{
				demandedVecElts.ClearBit((int)cIdx.ZExtValue);
				needsElt = demandedElts[(int)cIdx.ZExtValue];
			}

			// Do we demand the inserted element?
			if (needsElt)
			{
				ComputeKnownFPClass(elt, ref known, interestedClasses, q, depth + 1);
				// If we don't know any bits, early out.
				if (known.IsUnknown)
					break;
			}
			else
				known.mKnownFPClasses = .None;

			// Do we need anymore elements from Vec?
			if (!demandedVecElts.IsZero)
			{
				var known2 = KnownFPClass();
				ComputeKnownFPClass(vec, demandedVecElts, interestedClasses, ref known2, q, depth + 1);
				known |= known2;
			}
		case .ShuffleVector:
			// Handle vector splat idiom
			if (let splat = GetSplatValue(v))
			{
				ComputeKnownFPClass(splat, ref known, interestedClasses, q, depth + 1);
				break;
			}

			// For undef elements, we don't know anything about the common state of
			// the shuffle result.
			APInt demandedLHS = default;
			APInt demandedRHS = default;
			let shuf = op as ShuffleVectorInst;
			if ((shuf == null) || (!GetShuffleDemandedElts(shuf, demandedElts, ref demandedLHS, ref demandedRHS)))
				return;

			if (!demandedLHS.IsZero)
			{
				let lhs = shuf.GetOperand(0);
				ComputeKnownFPClass(lhs, demandedLHS, interestedClasses, ref known, q, depth + 1);

				// If we don't know any bits, early out.
				if (known.IsUnknown)
					break;
			}
			else
				known.mKnownFPClasses = .None;

			if (!demandedRHS.IsZero)
			{
				var known2 = KnownFPClass();
				let rhs = shuf.GetOperand(1);
				ComputeKnownFPClass(rhs, demandedRHS, interestedClasses, ref known2, q, depth + 1);
				known |= known2;
			}
		case .ExtractValue:
			let extract = (ValueIndexInst)op;
			let indices = extract.mIndices;
			let src = extract.GetOperand(0);
			if (src.mType.IsStruct && (indices.Length == 1) && (indices[0] == 0))
			{
				if (let ii = AsIntrinsicInst(src))
				{
					switch (ii.IntrinsicID)
					{
					case .Frexp:
						known.KnownNot(.Subnormal);

						var knownSrc = KnownFPClass();
						ComputeKnownFPClass(ii.GetOperand(0), demandedElts, interestedClasses, ref knownSrc, q, depth + 1);

						let f = ((Instruction)op).Func;
						let fltSem = op.mType.ScalarType.FloatKind;

						if (knownSrc.IsKnownNever(.Negative))
							known.KnownNot(.Negative);
						else
						{
							if ((f != null) && knownSrc.IsKnownNeverLogicalNegZero(f.GetDenormalMode(fltSem)))
								known.KnownNot(.NegZero);
							if (knownSrc.IsKnownNever(.NegInf))
								known.KnownNot(.NegInf);
						}

						if (knownSrc.IsKnownNever(.Positive))
							known.KnownNot(.Positive);
						else
						{
							if ((f != null) && knownSrc.IsKnownNeverLogicalPosZero(f.GetDenormalMode(fltSem)))
								known.KnownNot(.PosZero);
							if (knownSrc.IsKnownNever(.PosInf))
								known.KnownNot(.PosInf);
						}

						known.PropagateNaN(knownSrc);
						return;
					default:
						break;
					}
				}
			}

			ComputeKnownFPClass(src, demandedElts, interestedClasses, ref known, q, depth + 1);
		case .PHI:
			let p = (PHINode)op;
			// Unreachable blocks may have zero-operand PHI nodes.
			if (p.NumIncoming == 0)
				break;

			// Otherwise take the unions of the known bit sets of the operands,
			// taking conservative care to avoid excessive recursion.
			int phiRecursionLimit = cMaxAnalysisRecursionDepth - 2;

			if (depth < phiRecursionLimit)
			{
				// Skip if every incoming value references to ourself.
				if (p.ConstantValue is UndefValue)
					break;

				bool first = true;

				for (var u in p.OperandUses)
				{
					Value incValue = null;
					Instruction cxtI = null;
					BreakSelfRecursivePHI(u, p, ref incValue, ref cxtI);
					// Skip direct self references.
					if (incValue == p)
						continue;

					var knownSrc = KnownFPClass();
					// Recurse, but cap the recursion to two levels, because we don't want
					// to waste time spinning around in loops. We need at least depth 2 to
					// detect known sign bits.
					ComputeKnownFPClass(incValue, demandedElts, interestedClasses, ref knownSrc, q.WithoutCondContext.GetWithInstruction(cxtI),
						phiRecursionLimit);

					if (first)
					{
						known = knownSrc;
						first = false;
					}
					else
						known |= knownSrc;

					if (known.mKnownFPClasses == .All)
						break;
				}
			}
		case .BitCast:
			Value src = null;
			if ((!Match(op, m_ElementWiseBitCast(m_Value(ref src)))) || (!src.mType.IsIntOrIntVector))
				break;

			let ty = op.mType.ScalarType;
			var bits = KnownBits(ty.ScalarSizeInBits);
			ComputeKnownBits(src, demandedElts, ref bits, q, depth + 1);

			// Transfer information from the sign bit.
			if (bits.IsNonNegative)
				known.SignBitMustBeZero();
			else if (bits.IsNegative)
				known.SignBitMustBeOne();

			if (ty.IsIEEELikeFPTy)
			{
				// IEEE floats are NaN when all bits of the exponent plus at least one of
				// the fraction bits are 1. This means:
				//   - If we assume unknown bits are 0 and the value is NaN, it will
				//     always be NaN
				//   - If we assume unknown bits are 1 and the value is not NaN, it can
				//     never be NaN
				// Note: They do not hold for x86_fp80 format.
				if (APFloat(ty.FloatKind, bits.mOne).IsNaN)
					known.mKnownFPClasses = .NaN;
				else if (!APFloat(ty.FloatKind, ~bits.mZero).IsNaN)
					known.KnownNot(.NaN);

				// Build KnownBits representing Inf and check if it must be equal or
				// unequal to this value.
				var infKB = KnownBits.MakeConstant(APFloat.Infinity(ty.FloatKind).mBits);
				infKB.mZero.ClearSignBit();
				if (let infResult = KnownBits.Eq(bits, infKB))
					known.KnownNot(.Inf);
				else if (bits == infKB)
					known.mKnownFPClasses = .Inf;

				// Build KnownBits representing Zero and check if it must be equal or
				// unequal to this value.
				var zeroKB = KnownBits.MakeConstant(APFloat.Zero(ty.FloatKind).mBits);
				zeroKB.mZero.ClearSignBit();
				if (let zeroResult = KnownBits.Eq(bits, zeroKB))
					known.KnownNot(.Zero);
				else if (bits == zeroKB)
					known.mKnownFPClasses = .Zero;
			}
		default:
			break;
		}
	}

	/// \p InterestedClasses is a compile time optimization hint for which floating
	/// point classes should be queried. Queries not specified in \p
	/// InterestedClasses should be reliable if they are determined during the
	/// query.
	public static KnownFPClass ComputeKnownFPClass(Value v, APInt demandedElts, FPClassTest interestedClasses, SimplifyQuery sq, int depth = 0)
	{
		var knownClasses = KnownFPClass();
		ComputeKnownFPClass(v, demandedElts, interestedClasses, ref knownClasses, sq, depth);
		return knownClasses;
	}

	public static KnownFPClass ComputeKnownFPClass(Value v, FPClassTest interestedClasses, SimplifyQuery sq, int depth = 0)
	{
		var known = KnownFPClass();
		ComputeKnownFPClass(v, ref known, interestedClasses, sq, depth);
		return known;
	}

	public static KnownFPClass ComputeKnownFPClass(Value v, DataLayout dl, FPClassTest interestedClasses = .All, TargetLibraryInfo tli = null,
		AssumptionCache ac = null, Instruction cxtI = null, DominatorTree dt = null, bool useInstrInfo = true, int depth = 0)
	{
		return ComputeKnownFPClass(v, interestedClasses, SimplifyQuery(dl, tli, dt, ac, cxtI, useInstrInfo), depth);
	}

	/// Wrapper to account for known fast math flags at the use instruction.
	public static KnownFPClass ComputeKnownFPClass(Value v, APInt demandedElts, FastMathFlags fmf, FPClassTest interestedClasses, SimplifyQuery sq,
		int depth = 0)
	{
		var interestedClasses;
		if (fmf.NoNaNs)
			interestedClasses &= ~FPClassTest.NaN;
		if (fmf.NoInfs)
			interestedClasses &= ~FPClassTest.Inf;

		var result = ComputeKnownFPClass(v, demandedElts, interestedClasses, sq, depth);

		if (fmf.NoNaNs)
			result.mKnownFPClasses &= ~FPClassTest.NaN;
		if (fmf.NoInfs)
			result.mKnownFPClasses &= ~FPClassTest.Inf;
		return result;
	}

	public static KnownFPClass ComputeKnownFPClass(Value v, FastMathFlags fmf, FPClassTest interestedClasses, SimplifyQuery sq, int depth = 0)
	{
		let fvTy = v.mType.AsFixedVector;
		let demandedElts = (fvTy != null) ? APInt.AllOnes((int)fvTy.NumElements) : APInt(1, 1);
		return ComputeKnownFPClass(v, demandedElts, fmf, interestedClasses, sq, depth);
	}

	/// Return true if we can prove that the specified FP value is never equal to
	/// -0.0. Users should use caution when considering PreserveSign
	/// denormal-fp-math.
	public static bool CannotBeNegativeZero(Value v, SimplifyQuery sq, int depth = 0)
	{
		let known = ComputeKnownFPClass(v, .NegZero, sq, depth);
		return known.IsKnownNeverNegZero;
	}

	/// Return true if we can prove that the specified FP value is either NaN or
	/// never less than -0.0.
	///
	///      NaN --> true
	///       +0 --> true
	///       -0 --> true
	///   x > +0 --> true
	///   x < -0 --> false
	public static bool CannotBeOrderedLessThanZero(Value v, SimplifyQuery sq, int depth = 0)
	{
		let known = ComputeKnownFPClass(v, KnownFPClass.cOrderedLessThanZeroMask, sq, depth);
		return known.CannotBeOrderedLessThanZero;
	}

	/// Return true if the floating-point scalar value is not an infinity or if
	/// the floating-point vector value has no infinities. Return false if a value
	/// could ever be infinity.
	public static bool IsKnownNeverInfinity(Value v, SimplifyQuery sq, int depth = 0)
	{
		let known = ComputeKnownFPClass(v, .Inf, sq, depth);
		return known.IsKnownNeverInfinity;
	}

	/// Return true if the floating-point value can never contain a NaN or infinity.
	public static bool IsKnownNeverInfOrNaN(Value v, SimplifyQuery sq, int depth = 0)
	{
		let known = ComputeKnownFPClass(v, FPClassTest.Inf | FPClassTest.NaN, sq, depth);
		return known.IsKnownNeverNaN && known.IsKnownNeverInfinity;
	}

	/// Return true if the floating-point scalar value is not a NaN or if the
	/// floating-point vector value has no NaN elements. Return false if a value
	/// could ever be NaN.
	public static bool IsKnownNeverNaN(Value v, SimplifyQuery sq, int depth = 0)
	{
		let known = ComputeKnownFPClass(v, .NaN, sq, depth);
		return known.IsKnownNeverNaN;
	}

	/// Return false if we can prove that the specified FP value's sign bit is 0.
	/// Return true if we can prove that the specified FP value's sign bit is 1.
	/// Otherwise return std::nullopt.
	public static bool? ComputeKnownFPSignBit(Value v, SimplifyQuery sq, int depth = 0)
	{
		let known = ComputeKnownFPClass(v, .All, sq, depth);
		return known.mSignBit;
	}

	/// Return true if the sign bit of the FP value can be ignored by the user when
	/// the value is zero.
	public static bool CanIgnoreSignBitOfZero(Use* u)
	{
		let user = (Instruction)u.mUser;
		if (let fpOp = AsFPMathOperator(user))
		{
			if (fpOp.HasNoSignedZeros)
				return true;
		}

		switch (user.mOpcode)
		{
		case .FPToSI, .FPToUI:
			return true;
		case .FCmp:
			// fcmp treats both positive and negative zero as equal.
			return true;
		case .Call:
			if (let ii = AsIntrinsicInst(user))
			{
				switch (ii.IntrinsicID)
				{
				case .Fabs:
					return true;
				case .Copysign:
					return u.OperandIndex == 0;
				case .IsFpclass, .VpIsFpclass:
					FPClassTest test = ((FPClassTest)((ConstantInt)ii.GetOperand(1)).ZExtValue) & FPClassTest.Zero;
					return (test == .Zero) || (test == .None);
				default:
					return false;
				}
			}
			return false;
		default:
			return false;
		}
	}

	/// Return true if the sign bit of the FP value can be ignored by the user when
	/// the value is NaN.
	public static bool CanIgnoreSignBitOfNaN(Use* u)
	{
		var user = (Instruction)u.mUser;
		if (let fpOp = AsFPMathOperator(user))
		{
			if (fpOp.HasNoNaNs)
				return true;
		}

		switch (user.mOpcode)
		{
		case .FPToSI, .FPToUI:
			return true;
		// Proper FP math operations ignore the sign bit of NaN.
		case .FAdd, .FSub, .FMul, .FDiv, .FRem, .FPTrunc, .FPExt, .FCmp:
			return true;
		// Bitwise FP operations should preserve the sign bit of NaN.
		case .FNeg, .Select, .PHI:
			return false;
		case .Ret:
			return (user.Func.RetNoFPClass & FPClassTest.NaN) != 0;
		case .Call, .Invoke:
			if (let ii = AsIntrinsicInst(user))
			{
				switch (ii.IntrinsicID)
				{
				case .Fabs:
					return true;
				case .Copysign:
					return u.OperandIndex == 0;
				// Other proper FP math intrinsics ignore the sign bit of NaN.
				case .Maxnum, .Minnum, .Maximum, .Minimum, .Maximumnum, .Minimumnum, .Canonicalize, .Fma, .Fmuladd, .Sqrt, .Pow, .Powi, .FptouiSat,
					.FptosiSat, .IsFpclass, .VpIsFpclass:
					return true;
				default:
					return false;
				}
			}

			FPClassTest noFPClass = ((CallBase)user).GetParamNoFPClass(u.OperandIndex);
			return (noFPClass & FPClassTest.NaN) != 0;
		default:
			return false;
		}
	}

	/// If the specified value can be set by repeating the same byte in memory,
	/// return the i8 value that it is represented with. This is true for all i8
	/// values obviously, but is also true for i32 0, i32 -1, i16 0xF0F0, double
	/// 0.0 etc. If the value can't be handled with a repeated byte store (e.g.
	/// i16 0x1234), return null. If the value is entirely undef and padding,
	/// return undef.
	public static Value IsBytewiseValue(Value v, DataLayout dl)
	{
		// All byte-wide stores are splatable, even of arbitrary variables.
		if (v.mType.IsIntegerOf(8))
			return v;

		var ctx = v.Context;

		// Undef don't care.
		Value undefInt8 = UndefValue.Get(ctx.Int8Type);
		if (v is UndefValue)
			return undefInt8;

		// Return poison for zero-sized type.
		if (dl.TypeStoreSize(v.mType).IsZero)
			return PoisonValue.Get(ctx.Int8Type);

		var c = v as Constant;
		if (c == null)
		{
			// Conceptually, we could handle things like:
			//   %a = zext i8 %X to i16
			//   %b = shl i16 %a, 8
			//   %c = or i16 %a, %b
			// but until there is an example that actually needs this, it doesn't seem
			// worth worrying about.
			return null;
		}

		// Handle 'null' ConstantArrayZero etc.
		if (c.IsNullValue)
			return Constant.NullValue(ctx.Int8Type);

		// Constant floating-point values can be handled as integer values if the
		// corresponding integer value is "byteable".  An important case is 0.0.
		if (let cfp = c as ConstantFP)
		{
			IRType ty = null;
			if ((cfp.mType.mKind == .Half))
				ty = ctx.GetInt(16);
			else if ((cfp.mType.mKind == .Float))
				ty = ctx.Int32Type;
			else if ((cfp.mType.mKind == .Double))
				ty = ctx.Int64Type;
			// Don't handle long double formats, which have strange constraints.
			return (ty != null) ? IsBytewiseValue(ConstantExpr.BitCast(cfp, ty), dl) : null;
		}

		// We can handle constant integers that are multiple of 8 bits.
		if (let ci = c as ConstantInt)
		{
			if ((ci.mValue.Width % 8) == 0)
			{
				if (!ci.mValue.IsSplat(8))
					return null;
				return ConstantInt.Get(ctx, ci.mValue.Trunc(8));
			}
		}

		if (let ce = c as ConstantExpr)
		{
			if (ce.mOpcode == .IntToPtr)
			{
				if (let ptrTy = ce.mType.AsPointer)
				{
					int bitWidth = dl.PointerBits(ptrTy.AddressSpace);
					if (let op = ConstantFolding.ConstantFoldIntegerCast(ce.GetOperand(0), ctx.GetInt(bitWidth), false, dl))
						return IsBytewiseValue(op, dl);
				}
			}
		}

		Value Merge(Value lhs, Value rhs)
		{
			if (lhs == rhs)
				return lhs;
			if ((lhs == null) || (rhs == null))
				return null;
			if (lhs == undefInt8)
				return rhs;
			if (rhs == undefInt8)
				return lhs;
			return null;
		}

		if (let ca = AsConstantDataSequential(c))
		{
			Value val = undefInt8;
			for (uint64 i = 0, uint64 e = (uint64)((int)ca.mType.NumElements); i != e; i++)
			{
				if ((val = Merge(val, IsBytewiseValue(ca.GetElement((int)i), dl))) == null)
					return null;
			}
			return val;
		}

		if (c is ConstantAggregate)
		{
			Value val = undefInt8;
			for (let op in c.Operands)
			{
				if ((val = Merge(val, IsBytewiseValue(op, dl))) == null)
					return null;
			}
			return val;
		}

		// Don't try to handle the handful of other constants.
		return null;
	}

	// This helper takes a nested struct and extracts a part of it (which is again a
	// struct) into a new value. For example, given the struct:
	// { a, { b, { c, d }, e } }
	// and the indices "1, 1" this returns
	// { c, d }.
	//
	// It does this by inserting an insertvalue for each element in the resulting
	// struct, as opposed to just inserting a single struct. This will only work if
	// each of the elements of the substruct are known (ie, inserted into From by an
	// insertvalue instruction somewhere).
	//
	// All inserted insertvalue instructions are inserted before InsertBefore
	static Value BuildSubAggregate(Value from, Span<uint32> indices, Instruction insertBefore)
	{
		let type = ValueIndexInst.GetIndexedType(from.mType, indices);
		let path = scope List<uint32>()..AddRange(indices);
		return BuildSubAggregate(from, type.mContext.GetPoison(type), type, path, indices.Length, insertBefore);
	}

	/// Inserts the parts of `from` below path into `to`, the part at the first `skip` indices. Null, with nothing left behind, when a part is
	/// not known.
	static Value BuildSubAggregate(Value from, Value to, IRType indexedType, List<uint32> path, int skip, Instruction insertBefore)
	{
		if (indexedType.IsStruct)
		{
			var result = to;
			for (int i < indexedType.mContained.Count)
			{
				path.Add((uint32)i);
				let previous = result;
				result = BuildSubAggregate(from, previous, indexedType.mContained[i], path, skip, insertBefore);
				path.PopBack();
				if (result == null)
				{
					var insert = previous;
					while (insert != to)
					{
						let inst = (Instruction)insert;
						insert = inst.GetOperand(0);
						inst.EraseFromParent();
					}
					break;
				}
			}
			if (result != null)
				return result;
		}
		// Not a struct, or not all of its elements were inserted one by one; the whole may still be found.
		let value = FindInsertedValue(from, path);
		if (value == null)
			return null;
		let insert = new ValueIndexInst(.InsertValue, to.mType, ((Span<uint32>)path).Slice(skip), to, value);
		insert.InsertBefore(insertBefore);
		insert.mName = "tmp";
		return insert;
	}

	/// Given an aggregate and a sequence of indices, see if the scalar value
	/// indexed is already around as a register, for example if it was inserted
	/// directly into the aggregate.
	///
	/// If InsertBefore is not null, this function will duplicate (modified)
	/// insertvalues when a part of a nested struct is extracted.
	public static Value FindInsertedValue(Value v, Span<uint32> indices, Instruction insertBefore = null)
	{
		if (indices.IsEmpty)
			return v;
		if (let constant = v as Constant)
		{
			let element = constant.GetAggregateElement((int)indices[0]);
			return (element != null) ? FindInsertedValue(element, indices.Slice(1), insertBefore) : null;
		}
		if (let insert = AsInsertValueInst(v))
		{
			let inserted = insert.mIndices;
			for (int i < inserted.Count)
			{
				if (i == indices.Length)
				{
					// A part of the wanted aggregate is inserted here:
					//   %A = insertvalue { i32, { i32, i32 } } undef, i32 10, 1, 0
					//   %B = insertvalue { i32, { i32, i32 } } %A, i32 11, 1, 1
					//   %C = extractvalue { i32, { i32, i32 } } %B, 1
					// needs new insertions into the inner struct.
					return (insertBefore != null) ? BuildSubAggregate(v, indices, insertBefore) : null;
				}
				// Something else is inserted, so the value is what was there before.
				if (indices[i] != inserted[i])
					return FindInsertedValue(insert.GetOperand(0), indices, insertBefore);
			}
			return FindInsertedValue(insert.GetOperand(1), indices.Slice(inserted.Count), insertBefore);
		}
		if (let extract = AsExtractValueInst(v))
		{
			let path = scope List<uint32>()..AddRange(extract.mIndices)..AddRange(indices);
			return FindInsertedValue(extract.GetOperand(0), path, insertBefore);
		}
		return null;
	}

	// If V refers to an initialized global constant, set Slice either to
	// its initializer if the size of its elements equals ElementSize, or,
	// for ElementSize == 8, to its representation as an array of unsiged
	// char. Return true on success.
	// Offset is in the unit "nr of ElementSize sized elements".
	public static bool GetConstantDataArrayInfo(Value v, ref ConstantDataArraySlice slice, int elementSize, uint64 offset = 0)
	{
		var offset;
		int elementSizeInBytes = elementSize / 8;

		// Drill down into the pointer expression V, ignoring any intervening
		// casts, and determine the identity of the object it references along
		// with the cumulative byte offset into it.
		let gv = GetUnderlyingObject(v) as GlobalVariable;
		if ((gv == null) || (!gv.mIsConstant) || (!gv.HasDefinitiveInitializer))
		{
			// Fail if V is not based on constant global object.
			return false;
		}

		let dl = gv.DataLayout;
		var off = APInt(dl.IndexBits(v.mType.AddressSpace), 0);

		if (gv != v.StripAndAccumulateConstantOffsets(dl, ref off, true))
		{
			// Fail if a constant offset could not be determined.
			return false;
		}

		uint64 startIdx = off.LimitedValue();
		if (startIdx == uint64.MaxValue)
		{
			// Fail if the constant offset is excessive.
			return false;
		}

		// Off/StartIdx is in the unit of bytes. So we need to convert to number of
		// elements. Simply bail out if that isn't possible.
		if ((startIdx % ((uint64)elementSizeInBytes)) != 0)
			return false;

		offset += startIdx / ((uint64)elementSizeInBytes);
		Constant array = null;
		IRType arrayTy = null;

		if (gv.Initializer.IsNullValue)
		{
			let gvTy = gv.mValueType;
			uint64 sizeInBytes = dl.TypeStoreSize(gvTy);
			uint64 length = sizeInBytes / ((uint64)elementSizeInBytes);

			slice.mArray = null;
			slice.mOffset = 0;
			// Return an empty Slice for undersized constants to let callers
			// transform even undefined library calls into simpler, well-defined
			// expressions.  This is preferable to making the calls although it
			// prevents sanitizers from detecting such calls.
			slice.mLength = (length < offset) ? 0 : length - offset;
			return true;
		}

		var init = (Constant)gv.Initializer;
		if (let arrayInit = AsConstantDataArray(init))
		{
			let initElTy = arrayInit.mType.ElementType;
			if (initElTy.IsIntegerOf(elementSize))
			{
				// If Init is an initializer for an array of the expected type
				// and size, use it as is.
				array = arrayInit;
				arrayTy = arrayInit.mType;
			}
		}

		if (array == null)
		{
			if (elementSize != 8)
			{
				// TODO: Handle conversions to larger integral types.
				return false;
			}

			// Otherwise extract the portion of the initializer starting
			// at Offset as an array of bytes, and reset Offset.
			init = ConstantFolding.ReadByteArrayFromGlobal(gv, offset);
			if (init == null)
				return false;

			offset = 0;
			array = AsConstantDataArray(init);
			arrayTy = init.mType.AsArray;
		}

		uint64 numElts = arrayTy.NumElements;
		if (offset > numElts)
			return false;

		slice.mArray = array;
		slice.mOffset = offset;
		slice.mLength = numElts - offset;
		return true;
	}

	/// Extract bytes from the initializer of the constant array V, which need
	/// not be a nul-terminated string.  On success, store the bytes in Str and
	/// return true.  When TrimAtNul is set, Str will contain only the bytes up
	/// to but not including the first nul.  Return false on failure.
	public static bool GetConstantStringInfo(Value v, ref StringView str, bool trimAtNul = true)
	{
		ConstantDataArraySlice slice = .();
		if (!GetConstantDataArrayInfo(v, ref slice, 8))
			return false;
		if (slice.mArray == null)
		{
			// An empty string stands for undersized constants too, as calls that read further are undefined anyway.
			str = trimAtNul ? "" : StringView("\0", 1);
			return trimAtNul || (slice.mLength == 1);
		}
		let text = slice.mArray as ConstantString;
		if (text == null)
			return false;
		str = StringView(text.mBytes).Substring((int)slice.mOffset);
		if (trimAtNul)
		{
			let end = str.IndexOf('\0');
			if (end >= 0)
				str.Length = end;
		}
		return true;
	}

	// These next two are very similar to the above, but also look through PHI
	// nodes.
	// TODO: See if we can integrate these two together.
	/// If we can compute the length of the string pointed to by
	/// the specified pointer, return 'len+1'.  If we can't, return 0.
	static uint64 GetStringLengthH(Value v, HashSet<PHINode> phIs, int charSize)
	{
		var v;
		// Look through noop bitcast instructions.
		v = v.StripPointerCasts();

		// If this is a PHI node, there are two cases: either we have already seen it
		// or we haven't.
		if (let pn = v as PHINode)
		{
			if (!phIs.Add(pn))
				return uint64.MaxValue;

			// already in the set.
			// If it was new, see if all the input strings are the same length.
			uint64 lenSoFar = uint64.MaxValue;
			for (let incValue in pn.IncomingValues)
			{
				uint64 len = GetStringLengthH(incValue, phIs, charSize);
				if (len == 0)
					return 0;

				// Unknown length -> unknown.
				if (len == uint64.MaxValue)
					continue;

				if ((len != lenSoFar) && (lenSoFar != uint64.MaxValue))
					return 0;
				// Disagree -> unknown.
				lenSoFar = len;
			}

			// Success, all agree.
			return lenSoFar;
		}

		// strlen(select(c,x,y)) -> strlen(x) ^ strlen(y)
		if (let si = AsSelectInst(v))
		{
			uint64 len1 = GetStringLengthH(si.GetOperand(1), phIs, charSize);
			if (len1 == 0)
				return 0;
			uint64 len2 = GetStringLengthH(si.GetOperand(2), phIs, charSize);
			if (len2 == 0)
				return 0;
			if (len1 == uint64.MaxValue)
				return len2;
			if (len2 == uint64.MaxValue)
				return len1;
			if (len1 != len2)
				return 0;
			return len1;
		}

		// Otherwise, see if we can read the string.
		ConstantDataArraySlice slice = .();
		if (!GetConstantDataArrayInfo(v, ref slice, charSize))
			return 0;

		if (slice.mArray == null)
		{
			// Zeroinitializer (including an empty one).
			return 1;
		}

		// Search for the first nul character.  Return a conservative result even
		// when there is no nul.  This is safe since otherwise the string function
		// being folded such as strlen is undefined, and can be preferable to
		// making the undefined library call.
		int nullIndex = 0;
		for (int end = (int)slice.mLength; nullIndex < end; nullIndex++)
		{
			if (slice.mArray.GetElementAsInteger((int)slice.mOffset + nullIndex) == 0)
				break;
		}

		return (uint64)(nullIndex + 1);
	}

	/// If we can compute the length of the string pointed to by
	/// the specified pointer, return 'len+1'.  If we can't, return 0.
	public static uint64 GetStringLength(Value v, int charSize = 8)
	{
		if (!v.mType.IsPointer)
			return 0;

		let phIs = scope HashSet<PHINode>();
		uint64 len = GetStringLengthH(v, phIs, charSize);
		// If Len is ~0ULL, we had an infinite phi cycle: this is dead code, so return
		// an empty string as a length.
		return (len == uint64.MaxValue) ? 1 : len;
	}

	/// This function returns call pointer argument that is considered the same by
	/// aliasing rules. You CAN'T use it to replace one value with another. If
	/// \p MustPreserveNullness is true, the call must preserve the nullness of
	/// the pointer.
	public static Value GetArgumentAliasingToReturnedPointer(CallBase call, bool mustPreserveNullness)
	{
		if (let rv = call.ReturnedArgOperand)
			return rv;
		// This can be used only as a aliasing property.
		if (IsIntrinsicReturningPointerAliasingArgumentWithoutCapturing(call, mustPreserveNullness))
			return call.GetOperand(0);
		return null;
	}

	/// {launder,strip}.invariant.group returns pointer that aliases its argument,
	/// and it only captures pointer by returning it.
	/// These intrinsics are not marked as nocapture, because returning is
	/// considered as capture. The arguments are not marked as returned neither,
	/// because it would make it useless. If \p MustPreserveNullness is true,
	/// the intrinsic must preserve the nullness of the pointer.
	public static bool IsIntrinsicReturningPointerAliasingArgumentWithoutCapturing(CallBase call, bool mustPreserveNullness)
	{
		switch (call.IntrinsicID)
		{
		case .LaunderInvariantGroup, .StripInvariantGroup, .Aarch64Irg, .Aarch64Tagp, .AmdgcnMakeBufferRsrc:
			// The amdgcn_make_buffer_rsrc function does not alter the address of the
			// input pointer (and thus preserve null-ness for the purposes of escape
			// analysis, which is where the MustPreserveNullness flag comes in to play).
			// However, it will not necessarily map ptr addrspace(N) null to ptr
			// addrspace(8) null, aka the "null descriptor", which has "all loads return
			// 0, all stores are dropped" semantics. Given the context of this intrinsic
			// list, no one should be relying on such a strict interpretation of
			// MustPreserveNullness (and, at time of writing, they are not), but we
			// document this fact out of an abundance of caution.
			return true;
		case .Ptrmask:
			return !mustPreserveNullness;
		case .ThreadlocalAddress:
			// The underlying variable changes with thread ID. The Thread ID may change
			// at coroutine suspend points.
			return !call.mParent.mFunc.IsPresplitCoroutine;
		default:
			return false;
		}
	}

	/// PN defines a loop-variant pointer to an object.  Check if the
	/// previous iteration of the loop was referring to the same object as PN.
	static bool IsSameUnderlyingObjectInLoop(PHINode pn, LoopInfo li)
	{
		// Find the loop-defined value.
		let l = li.GetLoop(pn.mParent);
		if (pn.NumIncoming != 2)
			return true;

		// Find the value from previous iteration.
		var prevValue = pn.GetIncomingValue(0) as Instruction;
		if ((prevValue == null) || (li.GetLoop(prevValue.mParent) != l))
			prevValue = pn.GetIncomingValue(1) as Instruction;
		if ((prevValue == null) || (li.GetLoop(prevValue.mParent) != l))
			return true;

		// If a new pointer is loaded in the loop, the pointer references a different
		// object in every iteration.  E.g.:
		//    for (i)
		//       int *p = a[i];
		//       ...
		if (var load = AsLoadInst(prevValue))
		{
			if (!l.IsInvariant(load.Pointer))
				return false;
		}
		return true;
	}

	/// This method strips off any GEP address adjustments, pointer casts
	/// or `llvm.threadlocal.address` from the specified value \p V, returning the
	/// original object being addressed. Note that the returned value has pointer
	/// type if the specified value does. If the \p MaxLookup value is non-zero, it
	/// limits the number of instructions to be stripped off.
	public static Value GetUnderlyingObject(Value v, int maxLookup = cMaxLookupSearchDepth)
	{
		var v;
		for (int count = 0; (maxLookup == 0) || (count < maxLookup); count++)
		{
			if (let gep = AsGEPOperator(v))
			{
				let ptrOp = gep.GetOperand(0);
				if (!ptrOp.mType.IsPointer)
				{
					// Only handle scalar pointer base.
					return v;
				}
				v = ptrOp;
			}
			else if ((v.AnyOpcode == .BitCast) || (v.AnyOpcode == .AddrSpaceCast))
			{
				let newV = ((User)v).GetOperand(0);
				if (!newV.mType.IsPointer)
					return v;
				v = newV;
			}
			else if (let ga = AsGlobalAlias(v))
			{
				if (ga.IsInterposable)
					return v;
				v = ga.Target;
			}
			else
			{
				if (let phi = v as PHINode)
				{
					// Look through single-arg phi nodes created by LCSSA.
					if (phi.NumIncoming == 1)
					{
						v = phi.GetIncomingValue(0);
						continue;
					}
				}
				else if (let call = v as CallBase)
				{
					// CaptureTracking can know about special capturing properties of some
					// intrinsics like launder.invariant.group, that can't be expressed with
					// the attributes, but have properties like returning aliasing pointer.
					// Because some analysis may assume that nocaptured pointer is not
					// returned from some special intrinsic (because function would have to
					// be marked with returns attribute), it is crucial to use this function
					// because it should be in sync with CaptureTracking. Not using it may
					// cause weird miscompilations where 2 aliasing pointers are assumed to
					// noalias.
					if (let rp = GetArgumentAliasingToReturnedPointer(call, false))
					{
						v = rp;
						continue;
					}
				}

				return v;
			}
		}
		return v;
	}

	/// This method is similar to getUnderlyingObject except that it can
	/// look through phi and select instructions and return multiple objects.
	///
	/// If LoopInfo is passed, loop phis are further analyzed.  If a pointer
	/// accesses different objects in each iteration, we don't look through the
	/// phi node. E.g. consider this loop nest:
	///
	///   int **A;
	///   for (i)
	///     for (j) {
	///        A[i][j] = A[i-1][j] * B[j]
	///     }
	///
	/// This is transformed by Load-PRE to stash away A[i] for the next iteration
	/// of the outer loop:
	///
	///   Curr = A[0];          // Prev_0
	///   for (i: 1..N) {
	///     Prev = Curr;        // Prev = PHI (Prev_0, Curr)
	///     Curr = A[i];
	///     for (j: 0..N) {
	///        Curr[j] = Prev[j] * B[j]
	///     }
	///   }
	///
	/// Since A[i] and A[i-1] are independent pointers, getUnderlyingObjects
	/// should not assume that Curr and Prev share the same underlying object thus
	/// it shouldn't look through the phi above.
	public static void GetUnderlyingObjects(Value v, List<Value> objects, LoopInfo li = null, int maxLookup = cMaxLookupSearchDepth)
	{
		let visited = scope HashSet<Value>();
		let worklist = scope List<Value>();
		worklist.Add(v);
		repeat
		{
			var p = worklist.PopBack();
			p = GetUnderlyingObject(p, maxLookup);

			if (!visited.Add(p))
				continue;

			if (let si = AsSelectInst(p))
			{
				worklist.Add(si.GetOperand(1));
				worklist.Add(si.GetOperand(2));
				continue;
			}

			if (let pn = p as PHINode)
			{
				// If this PHI changes the underlying object in every iteration of the
				// loop, don't look through it.  Consider:
				//   int **A;
				//   for (i) {
				//     Prev = Curr;     // Prev = PHI (Prev_0, Curr)
				//     Curr = A[i];
				//     *Prev, *Curr;
				//
				// Prev is tracking Curr one iteration behind so they refer to different
				// underlying objects.
				if ((li == null) || (!li.IsLoopHeader(pn.mParent)) || IsSameUnderlyingObjectInLoop(pn, li))
					worklist.AppendRange(pn.IncomingValues);
				else
					objects.Add(p);
				continue;
			}

			objects.Add(p);
		}
		while (!worklist.IsEmpty);
	}

	/// Like getUnderlyingObject(), but will try harder to find a single underlying
	/// object. In particular, this function also looks through selects and phis.
	public static Value GetUnderlyingObjectAggressive(Value v)
	{
		int maxVisited = 8;

		let visited = scope HashSet<Value>();
		let worklist = scope List<Value>();
		worklist.Add(v);
		Value object_ = null;
		// Used as fallback if we can't find a common underlying object through
		// recursion.
		bool first = true;
		let firstObject = GetUnderlyingObject(v);
		repeat
		{
			var p = worklist.PopBack();
			p = first ? firstObject : GetUnderlyingObject(p);
			first = false;

			if (!visited.Add(p))
				continue;

			if (visited.Count == maxVisited)
				return firstObject;

			if (let si = AsSelectInst(p))
			{
				worklist.Add(si.GetOperand(1));
				worklist.Add(si.GetOperand(2));
				continue;
			}

			if (let pn = p as PHINode)
			{
				worklist.AppendRange(pn.IncomingValues);
				continue;
			}

			if (object_ == null)
				object_ = p;
			else if (object_ != p)
				return firstObject;
		}
		while (!worklist.IsEmpty);

		return (object_ != null) ? object_ : firstObject;
	}

	/// This is the function that does the work of looking through basic
	/// ptrtoint+arithmetic+inttoptr sequences.
	static Value GetUnderlyingObjectFromInt(Value v)
	{
		var v;
		repeat
		{
			if (let u = AsOperator(v))
			{
				// If we find a ptrtoint, we can transfer control back to the
				// regular getUnderlyingObjectFromInt.
				if (u.AnyOpcode == .PtrToInt)
					return u.GetOperand(0);
				// If we find an add of a constant, a multiplied value, or a phi, it's
				// likely that the other operand will lead us to the base
				// object. We don't have to worry about the case where the
				// object address is somehow being computed by the multiply,
				// because our callers only care when the result is an
				// identifiable object.
				if ((u.AnyOpcode != .Add) ||
					((!(u.GetOperand(1) is ConstantInt)) && (u.GetOperand(1).AnyOpcode != .Mul) && (!(u.GetOperand(1) is PHINode))))
					return v;
				v = u.GetOperand(0);
			}
			else
				return v;
		}
		while (true);
	}

	/// This is a wrapper around getUnderlyingObjects and adds support for basic
	/// ptrtoint+arithmetic+inttoptr sequences.
	/// It returns false if unidentified object is found in getUnderlyingObjects.
	public static bool GetUnderlyingObjectsForCodeGen(Value v, List<Value> objects)
	{
		var v;
		let visited = scope HashSet<Value>();
		let working = scope List<Value>()..AddRepeated(1, v);
		repeat
		{
			v = working.PopBack();

			let objs = scope List<Value>();
			GetUnderlyingObjects(v, objs);

			for (let v in objs)
			{
				if (!visited.Add(v))
					continue;
				if (v.AnyOpcode == .IntToPtr)
				{
					let o = GetUnderlyingObjectFromInt(((User)v).GetOperand(0));
					if (o.mType.IsPointer)
					{
						working.Add(o);
						continue;
					}
				}
				// If getUnderlyingObjects fails to find an identifiable object,
				// getUnderlyingObjectsForCodeGen also fails for safety.
				if (!AAResults.IsIdentifiedObject(v))
				{
					objects.Clear();
					return false;
				}
				objects.Add((Value)v);
			}
		}
		while (!working.IsEmpty);
		return true;
	}

	/// Returns unique alloca where the value comes from, or nullptr.
	/// If OffsetZero is true check that V points to the begining of the alloca.
	public static AllocaInst FindAllocaForValue(Value v, bool offsetZero = false)
	{
		var v;
		AllocaInst result = null;
		let visited = scope HashSet<Value>();
		let worklist = scope List<Value>();

		void AddWork(Value v)
		{
			if (visited.Add(v))
				worklist.Add(v);
		}

		AddWork(v);
		repeat
		{
			v = worklist.PopBack();

			if (let ai = v as AllocaInst)
			{
				if ((result != null) && (result != ai))
					return null;
				result = ai;
			}
			else if (let ci = AsCastInst(v))
				AddWork(ci.GetOperand(0));
			else if (var pn = v as PHINode)
			{
				for (let incValue in pn.IncomingValues)
					AddWork(incValue);
			}
			else if (var si = AsSelectInst(v))
			{
				AddWork(si.GetOperand(1));
				AddWork(si.GetOperand(2));
			}
			else if (var gep = v as GetElementPtrInst)
			{
				if (offsetZero && (!gep.HasAllZeroIndices))
					return null;
				AddWork(gep.GetOperand(0));
			}
			else if (let cb = v as CallBase)
			{
				let returned = cb.ReturnedArgOperand;
				if (returned != null)
					AddWork(returned);
				else
					return null;
			}
			else
				return null;
		}
		while (!worklist.IsEmpty);

		return result;
	}

	static bool OnlyUsedByLifetimeMarkersOrDroppableInstsHelper(Value v, bool allowLifetime, bool allowDroppable)
	{
		for (let u in v.Users)
		{
			let ii = AsIntrinsicInst(u);
			if (ii == null)
				return false;

			if (allowLifetime && ii.IsLifetimeStartOrEnd)
				continue;

			if (allowDroppable && ii.IsDroppable)
				continue;

			return false;
		}
		return true;
	}

	/// Return true if the only users of this pointer are lifetime markers.
	public static bool OnlyUsedByLifetimeMarkers(Value v)
	{
		return OnlyUsedByLifetimeMarkersOrDroppableInstsHelper(v, true, false);
	}

	/// Return true if the only users of this pointer are lifetime markers or
	/// droppable instructions.
	public static bool OnlyUsedByLifetimeMarkersOrDroppableInsts(Value v)
	{
		return OnlyUsedByLifetimeMarkersOrDroppableInstsHelper(v, true, true);
	}

	/// Return true if the instruction doesn't potentially cross vector lanes. This
	/// condition is weaker than checking that the instruction is lanewise: lanewise
	/// means that the same operation is splatted across all lanes, but we also
	/// include the case where there is a different operation on each lane, as long
	/// as the operation only uses data from that lane. An example of an operation
	/// that is not lanewise, but doesn't cross vector lanes is insertelement.
	public static bool IsNotCrossLaneOperation(Instruction inst)
	{
		if (let ii = AsIntrinsicInst(inst))
			return IsTriviallyVectorizable(ii.IntrinsicID);
		let shuffle = inst as ShuffleVectorInst;
		return ((shuffle == null) || shuffle.IsSelect) && (!((inst is CallBase) || IsBitCastInst(inst) || IsExtractElementInst(inst)));
	}

	/// Return true if the instruction does not have any effects besides
	/// calculating the result and does not have undefined behavior.
	///
	/// This method never returns true for an instruction that returns true for
	/// mayHaveSideEffects; however, this method also does some other checks in
	/// addition. It checks for undefined behavior, like dividing by zero or
	/// loading from an invalid pointer (but not for undefined results, like a
	/// shift with a shift amount larger than the width of the result). It checks
	/// for malloc and alloca because speculatively executing them might cause a
	/// memory leak. It also returns false for instructions related to control
	/// flow, specifically terminators and PHI nodes.
	///
	/// If the CtxI is specified this method performs context-sensitive analysis
	/// and returns true if it is safe to execute the instruction immediately
	/// before the CtxI. If the instruction has (transitive) operands that don't
	/// dominate CtxI, the analysis is performed under the assumption that these
	/// operands will also be speculated to a point before CxtI.
	///
	/// If the CtxI is NOT specified this method only looks at the instruction
	/// itself and its operands, so if this method returns true, it is safe to
	/// move the instruction as long as the correct dominance relationships for
	/// the operands and users hold.
	///
	/// If \p UseVariableInfo is true, the information from non-constant operands
	/// will be taken into account.
	///
	/// If \p IgnoreUBImplyingAttrs is true, UB-implying attributes will be ignored.
	/// The caller is responsible for correctly propagating them after hoisting.
	///
	/// This method can return true for instructions that read memory;
	/// for such instructions, moving them may change the resulting value.
	public static bool IsSafeToSpeculativelyExecute(Instruction inst, Instruction ctxI = null, AssumptionCache ac = null, DominatorTree dt = null,
		TargetLibraryInfo tli = null, bool useVariableInfo = true, bool ignoreUBImplyingAttrs = true)
	{
		return IsSafeToSpeculativelyExecuteWithOpcode(inst.mOpcode, inst, ctxI, ac, dt, tli, useVariableInfo, ignoreUBImplyingAttrs);
	}

	/// This returns the same result as isSafeToSpeculativelyExecute if Opcode is
	/// the actual opcode of Inst. If the provided and actual opcode differ, the
	/// function (virtually) overrides the opcode of Inst with the provided
	/// Opcode. There are come constraints in this case:
	/// * If Opcode has a fixed number of operands (eg, as binary operators do),
	///   then Inst has to have at least as many leading operands. The function
	///   will ignore all trailing operands beyond that number.
	/// * If Opcode allows for an arbitrary number of operands (eg, as CallInsts
	///   do), then all operands are considered.
	/// * The virtual instruction has to satisfy all typing rules of the provided
	///   Opcode.
	/// * This function is pessimistic in the following sense: If one actually
	///   materialized the virtual instruction, then isSafeToSpeculativelyExecute
	///   may say that the materialized instruction is speculatable whereas this
	///   function may have said that the instruction wouldn't be speculatable.
	///   This behavior is a shortcoming in the current implementation and not
	///   intentional.
	public static bool IsSafeToSpeculativelyExecuteWithOpcode(Opcode opcode, Instruction inst, Instruction ctxI = null, AssumptionCache ac = null,
		DominatorTree dt = null, TargetLibraryInfo tli = null, bool useVariableInfo = true, bool ignoreUBImplyingAttrs = true)
	{
		// Check that the operands are actually compatible with the Opcode override.
		switch (opcode)
		{
		case .UDiv, .URem:
			// x / y is undefined if y == 0.
			APInt v = default;
			if (Match(inst.GetOperand(1), m_APInt(ref v)))
				return !v.IsValue(0);
			return false;
		case .SDiv, .SRem:
			// x / y is undefined if y == 0 or x == INT_MIN and y == -1
			APInt numerator = default;
			APInt denominator = default;
			if (!Match(inst.GetOperand(1), m_APInt(ref denominator)))
				return false;
			// We cannot hoist this division if the denominator is 0.
			if (denominator.IsValue(0))
				return false;
			// It's safe to hoist if the denominator is not 0 or -1.
			if (!denominator.IsAllOnes)
				return true;
			// At this point we know that the denominator is -1.  It is safe to hoist as
			// long we know that the numerator is not INT_MIN.
			if (Match(inst.GetOperand(0), m_APInt(ref numerator)))
				return !numerator.IsSignedMin;
			// The numerator *might* be MinSignedValue.
			return false;
		case .Load:
			if (!useVariableInfo)
				return false;

			let li = AsLoadInst(inst);
			if (li == null)
				return false;
			if (Loads.MustSuppressSpeculation(li))
				return false;
			let dl = li.DataLayout;
			return Loads.IsDereferenceableAndAligned(li.Pointer, li.mType, li.mAlign, dl, ctxI, ac, dt);
		case .Call:
			let ci = AsCallInst(inst);
			if (ci == null)
				return false;
			let callee = ci.CalledFunction;

			// The called function could have undefined behavior or side-effects, even
			// if marked readnone nounwind.
			if ((callee == null) || (!callee.IsSpeculatable))
				return false;
			// Since the operands may be changed after hoisting, undefined behavior may
			// be triggered by some UB-implying attributes.
			return ignoreUBImplyingAttrs || (!ci.HasUBImplyingAttrs);
		case .VAArg, .Alloca, .Invoke, .CallBr, .PHI, .Store, .Ret, .Br, .IndirectBr, .Switch, .Unreachable, .Fence, .AtomicRMW, .AtomicCmpXchg,
			.LandingPad, .Resume, .CatchSwitch, .CatchPad, .CatchRet, .CleanupPad, .CleanupRet:
			return false;
		default:
			return true;
		// Misc instructions which have effects
		}
	}

	/// Returns true if the result or effects of the given instructions \p I
	/// depend values not reachable through the def use graph.
	/// * Memory dependence arises for example if the instruction reads from
	///   memory or may produce effects or undefined behaviour. Memory dependent
	///   instructions generally cannot be reorderd with respect to other memory
	///   dependent instructions.
	/// * Control dependence arises for example if the instruction may fault
	///   if lifted above a throwing call or infinite loop.
	public static bool MayHaveNonDefUseDependency(Instruction inst)
	{
		var inst;
		if (inst.MayReadOrWriteMemory)
		{
			// Memory dependency possible
			return true;
		}
		if (!IsSafeToSpeculativelyExecute(inst))
		{
			// Can't move above a maythrow call or infinite loop.  Or if an
			// inalloca alloca, above a stacksave call.
			return true;
		}
		if (!IsGuaranteedToTransferExecutionToSuccessor(inst))
		{
			// 1) Can't reorder two inf-loop calls, even if readonly
			// 2) Also can't reorder an inf-loop call below a instruction which isn't
			//    safe to speculative execute.  (Inverse of above)
			return true;
		}
		return false;
	}

	/// Convert ConstantRange OverflowResult into ValueTracking OverflowResult.
	static OverflowResult MapOverflowResult(OverflowResult or)
	{
		switch (or)
		{
		case .MayOverflow:
			return .MayOverflow;
		case .AlwaysOverflowsLow:
			return .AlwaysOverflowsLow;
		case .AlwaysOverflowsHigh:
			return .AlwaysOverflowsHigh;
		case .NeverOverflows:
			return .NeverOverflows;
		default:
		}
		Runtime.FatalError("Unknown OverflowResult");
	}

	/// Combine constant ranges from computeConstantRange() and computeKnownBits().
	public static ConstantRange ComputeConstantRangeIncludingKnownBits(Value v, bool forSigned, SimplifyQuery sq)
	{
		let cr1 = ConstantRange.FromKnownBits(ValueTracking.ComputeKnownBits(v, sq), forSigned);
		let cr2 = ComputeConstantRange(v, forSigned, sq.mFlagQuery.mUseInstrInfo);
		ConstantRange.PreferredRangeType rangeType = forSigned ? ConstantRange.PreferredRangeType.Signed : ConstantRange.PreferredRangeType.Unsigned;
		return cr1.IntersectWith(cr2, rangeType);
	}

	public static OverflowResult ComputeOverflowForUnsignedMul(Value lhs, Value rhs, SimplifyQuery sq, bool isNSW = false)
	{
		let lhsRange = ComputeConstantRangeIncludingKnownBits(lhs, false, sq);
		let rhsRange = ComputeConstantRangeIncludingKnownBits(rhs, false, sq);

		// mul nsw of two non-negative numbers is also nuw.
		if (isNSW && lhsRange.IsAllNonNegative && rhsRange.IsAllNonNegative)
			return .NeverOverflows;

		return MapOverflowResult(lhsRange.UnsignedMulMayOverflow(rhsRange));
	}

	public static OverflowResult ComputeOverflowForSignedMul(Value lhs, Value rhs, SimplifyQuery sq)
	{
		// Multiplying n * m significant bits yields a result of n + m significant
		// bits. If the total number of significant bits does not exceed the
		// result bit width (minus 1), there is no overflow.
		// This means if we have enough leading sign bits in the operands
		// we can guarantee that the result does not overflow.
		// Ref: "Hacker's Delight" by Henry Warren
		int bitWidth = lhs.mType.ScalarSizeInBits;

		// Note that underestimating the number of sign bits gives a more
		// conservative answer.
		int signBits = ComputeNumSignBits(lhs, sq) + ComputeNumSignBits(rhs, sq);

		// First handle the easy case: if we have enough sign bits there's
		// definitely no overflow.
		if (signBits > (bitWidth + 1))
			return .NeverOverflows;

		// There are two ambiguous cases where there can be no overflow:
		//   SignBits == BitWidth + 1    and
		//   SignBits == BitWidth
		// The second case is difficult to check, therefore we only handle the
		// first case.
		if (signBits == (bitWidth + 1))
		{
			// It overflows only when both arguments are negative and the true
			// product is exactly the minimum negative number.
			// E.g. mul i16 with 17 sign bits: 0xff00 * 0xff80 = 0x8000
			// For simplicity we just check if at least one side is not negative.
			let lhsKnown = ComputeKnownBits(lhs, sq);
			let rhsKnown = ComputeKnownBits(rhs, sq);
			if (lhsKnown.IsNonNegative || rhsKnown.IsNonNegative)
				return .NeverOverflows;
		}
		return .MayOverflow;
	}

	public static OverflowResult ComputeOverflowForUnsignedAdd(Value lhs, Value rhs, SimplifyQuery sq)
	{
		let lhsRange = ComputeConstantRangeIncludingKnownBits(lhs, false, sq);
		let rhsRange = ComputeConstantRangeIncludingKnownBits(rhs, false, sq);
		return MapOverflowResult(lhsRange.UnsignedAddMayOverflow(rhsRange));
	}

	static OverflowResult ComputeOverflowForSignedAdd(Value lhs, Value rhs, User add, SimplifyQuery sq)
	{
		if ((add != null) && add.HasNoSignedWrap)
			return .NeverOverflows;

		// If LHS and RHS each have at least two sign bits, the addition will look
		// like
		//
		// XX..... +
		// YY.....
		//
		// If the carry into the most significant position is 0, X and Y can't both
		// be 1 and therefore the carry out of the addition is also 0.
		//
		// If the carry into the most significant position is 1, X and Y can't both
		// be 0 and therefore the carry out of the addition is also 1.
		//
		// Since the carry into the most significant position is always equal to
		// the carry out of the addition, there is no signed overflow.
		if ((ComputeNumSignBits(lhs, sq) > 1) && (ComputeNumSignBits(rhs, sq) > 1))
			return .NeverOverflows;

		let lhsRange = ComputeConstantRangeIncludingKnownBits(lhs, true, sq);
		let rhsRange = ComputeConstantRangeIncludingKnownBits(rhs, true, sq);
		OverflowResult or = MapOverflowResult(lhsRange.SignedAddMayOverflow(rhsRange));
		if (or != .MayOverflow)
			return or;

		// The remaining code needs Add to be available. Early returns if not so.
		if (add == null)
			return .MayOverflow;

		// If the sign of Add is the same as at least one of the operands, this add
		// CANNOT overflow. If this can be determined from the known bits of the
		// operands the above signedAddMayOverflow() check will have already done so.
		// The only other way to improve on the known bits is from an assumption, so
		// call computeKnownBitsFromContext() directly.
		bool lhsOrRHSKnownNonNegative = lhsRange.IsAllNonNegative || rhsRange.IsAllNonNegative;
		bool lhsOrRHSKnownNegative = lhsRange.IsAllNegative || rhsRange.IsAllNegative;
		if (lhsOrRHSKnownNonNegative || lhsOrRHSKnownNegative)
		{
			var addKnown = KnownBits(lhsRange.BitWidth);
			ComputeKnownBitsFromContext(add, ref addKnown, sq);
			if ((addKnown.IsNonNegative && lhsOrRHSKnownNonNegative) || (addKnown.IsNegative && lhsOrRHSKnownNegative))
				return .NeverOverflows;
		}

		return .MayOverflow;
	}

	public static OverflowResult ComputeOverflowForUnsignedSub(Value lhs, Value rhs, SimplifyQuery sq)
	{
		var lhs;

		// X - (X % ?)
		// The remainder of a value can't have greater magnitude than itself,
		// so the subtraction can't overflow.
		// X - (X -nuw ?)
		// In the minimal case, this would simplify to "?", so there's no subtract
		// at all. But if this analysis is used to peek through casts, for example,
		// then determining no-overflow may allow other transforms.
		// TODO: There are other patterns like this.
		//       See simplifyICmpWithBinOpOnLHS() for candidates.
		if (Match(rhs, m_URem(m_Specific(lhs), m_Value())) || Match(rhs, m_NUWSub(m_Specific(lhs), m_Value())))
		{
			if (IsGuaranteedNotToBeUndef(lhs, sq.mAssumptions, sq.mContext, sq.mTree))
				return .NeverOverflows;
		}

		if (let c = IsImpliedByDomCondition(SameSignPredicate(.IUGE), lhs, rhs, sq.mContext, sq.mLayout))
		{
			if (c)
				return .NeverOverflows;
			return .AlwaysOverflowsLow;
		}

		let lhsRange = ComputeConstantRangeIncludingKnownBits(lhs, false, sq);
		let rhsRange = ComputeConstantRangeIncludingKnownBits(rhs, false, sq);
		return MapOverflowResult(lhsRange.UnsignedSubMayOverflow(rhsRange));
	}

	public static OverflowResult ComputeOverflowForSignedSub(Value lhs, Value rhs, SimplifyQuery sq)
	{
		var lhs;

		// X - (X % ?)
		// The remainder of a value can't have greater magnitude than itself,
		// so the subtraction can't overflow.
		// X - (X -nsw ?)
		// In the minimal case, this would simplify to "?", so there's no subtract
		// at all. But if this analysis is used to peek through casts, for example,
		// then determining no-overflow may allow other transforms.
		if (Match(rhs, m_SRem(m_Specific(lhs), m_Value())) || Match(rhs, m_NSWSub(m_Specific(lhs), m_Value())))
		{
			if (IsGuaranteedNotToBeUndef(lhs, sq.mAssumptions, sq.mContext, sq.mTree))
				return .NeverOverflows;
		}

		// If LHS and RHS each have at least two sign bits, the subtraction
		// cannot overflow.
		if ((ComputeNumSignBits(lhs, sq) > 1) && (ComputeNumSignBits(rhs, sq) > 1))
			return .NeverOverflows;

		let lhsRange = ComputeConstantRangeIncludingKnownBits(lhs, true, sq);
		let rhsRange = ComputeConstantRangeIncludingKnownBits(rhs, true, sq);
		return MapOverflowResult(lhsRange.SignedSubMayOverflow(rhsRange));
	}

	/// Returns true if the arithmetic part of the \p WO 's result is
	/// used only along the paths control dependent on the computation
	/// not overflowing, \p WO being an <op>.with.overflow intrinsic.
	public static bool IsOverflowIntrinsicNoWrap(CallBase wo, DominatorTree dt)
	{
		let guardingBranches = scope List<Instruction>();
		let results = scope List<ValueIndexInst>();

		for (let u in wo.Users)
		{
			if (let evi = AsExtractValueInst(u))
			{
				if (evi.mIndices[0] == 0)
					results.Add(evi);
				else
				{
					for (let u in evi.Users)
					{
						if (let b = AsBranchInst(u))
							guardingBranches.Add(b);
					}
				}
			}
			else
			{
				// We are using the aggregate directly in a way we don't want to analyze
				// here (storing it to a global, say).
				return false;
			}
		}

		bool AllUsesGuardedByBranch(Instruction bi)
		{
			let noWrapEdge = BasicBlockEdge(bi.mParent, bi.GetSuccessor(1));
			if (!noWrapEdge.IsSingleEdge)
				return false;

			// Check if all users of the add are provably no-wrap.
			for (let result in results)
			{
				// If the extractvalue itself is not executed on overflow, the we don't
				// need to check each use separately, since domination is transitive.
				if (dt.Dominates(noWrapEdge, result.mParent))
					continue;

				for (let ru in result.Uses)
				{
					if (!dt.Dominates(noWrapEdge, ru))
						return false;
				}
			}

			return true;
		}

		return AnyOf(guardingBranches, scope => AllUsesGuardedByBranch);
	}

	/// Shifts return poison if shiftwidth is larger than the bitwidth.
	static bool ShiftAmountKnownInRange(Value shiftAmount)
	{
		let c = shiftAmount as Constant;
		if (c == null)
			return false;

		// Shifts return poison if shiftwidth is larger than the bitwidth.
		let shiftAmounts = scope List<Constant>();
		if (let fvTy = c.mType.AsFixedVector)
		{
			int numElts = (int)fvTy.NumElements;
			for (int i = 0; i < numElts; i++)
				shiftAmounts.Add(c.GetAggregateElement(i));
		}
		else if (c.mType.IsScalableVector)
			return false;
		else
		{
			// Can't tell, just return false to be safe
			shiftAmounts.Add(c);
		}

		bool safe = AllOf(shiftAmounts, scope [&] (c) =>
			{
				let ci = c as ConstantInt;
				return (ci != null) && ci.mValue.ULt((uint64)c.mType.ScalarSizeInBits);
			});

		return safe;
	}

	enum UndefPoisonKind
	{
		PoisonOnly = 1 << 0,
		UndefOnly = 1 << 1,
		UndefOrPoison = UndefPoisonKind.PoisonOnly | UndefPoisonKind.UndefOnly
	}

	static bool IncludesPoison(UndefPoisonKind kind)
	{
		return (((int)kind) & ((int)UndefPoisonKind.PoisonOnly)) != 0;
	}

	static bool IncludesUndef(UndefPoisonKind kind)
	{
		return (((int)kind) & ((int)UndefPoisonKind.UndefOnly)) != 0;
	}

	static bool CanCreateUndefOrPoison(User op, UndefPoisonKind kind, bool considerFlagsAndMetadata)
	{
		if (considerFlagsAndMetadata && IncludesPoison(kind) && op.HasPoisonGeneratingAnnotations)
			return true;

		Opcode opcode = op.AnyOpcode;

		// Check whether opcode is a poison/undef-generating operation
		switch (opcode)
		{
		case .Shl, .AShr, .LShr:
			return IncludesPoison(kind) && (!ShiftAmountKnownInRange(op.GetOperand(1)));
		case .FPToSI, .FPToUI:
			// fptosi/ui yields poison if the resulting value does not fit in the
			// destination type.
			return true;
		case .Call:
			if (let ii = AsIntrinsicInst(op))
			{
				switch (ii.IntrinsicID)
				{
				// TODO: Add more intrinsics.
				case .Ctlz, .Cttz, .Abs:
					if (((ConstantInt)ii.GetOperand(1)).IsNullValue)
						return false;
				case .SshlSat, .UshlSat:
					if ((!IncludesPoison(kind)) || ShiftAmountKnownInRange(ii.GetOperand(1)))
						return false;
				default:
				}
			}
			fallthrough;
		case .CallBr, .Invoke:
			let cb = (CallBase)op;
			return (!cb.HasRetAttr(.NoUndef)) && (!cb.HasFnAttr(.NoCreateUndefOrPoison));
		case .InsertElement, .ExtractElement:
			// If index exceeds the length of the vector, it returns poison
			let vTy = op.GetOperand(0).mType;
			int idxOp = (op.AnyOpcode == .InsertElement) ? 2 : 1;
			let idx = op.GetOperand(idxOp) as ConstantInt;
			if (IncludesPoison(kind))
				return (idx == null) || idx.mValue.UGe(vTy.NumElements);
			return false;
		case .ShuffleVector:
			var mask = (op is ConstantExpr) ? ((ConstantExpr)op).mMask : ((ShuffleVectorInst)op).mMask;
			return IncludesPoison(kind) && IsContained(mask, ShuffleVectorInst.cPoison);
		case .FNeg, .PHI, .Select, .ExtractValue, .InsertValue, .Freeze, .ICmp, .FCmp, .GetElementPtr:
			return false;
		case .AddrSpaceCast:
			return true;
		default:
			let ce = op as ConstantExpr;
			if (IsCastInst(op) || ((ce != null) && ce.mOpcode.IsCast))
				return false;
			else if (opcode.IsBinaryOp)
				return false;
			// Be conservative and return true.
			return true;
		}
	}

	/// canCreateUndefOrPoison returns true if Op can create undef or poison from
	/// non-undef & non-poison operands.
	/// For vectors, canCreateUndefOrPoison returns true if there is potential
	/// poison or undef in any element of the result when vectors without
	/// undef/poison poison are given as operands.
	/// For example, given `Op = shl <2 x i32> %x, <0, 32>`, this function returns
	/// true. If Op raises immediate UB but never creates poison or undef
	/// (e.g. sdiv I, 0), canCreatePoison returns false.
	///
	/// \p ConsiderFlagsAndMetadata controls whether poison producing flags and
	/// metadata on the instruction are considered.  This can be used to see if the
	/// instruction could still introduce undef or poison even without poison
	/// generating flags and metadata which might be on the instruction.
	/// (i.e. could the result of Op->dropPoisonGeneratingFlags() still create
	/// poison or undef)
	///
	/// canCreatePoison returns true if Op can create poison from non-poison
	/// operands.
	public static bool CanCreateUndefOrPoison(User op, bool considerFlagsAndMetadata = true)
	{
		return CanCreateUndefOrPoison(op, .UndefOrPoison, considerFlagsAndMetadata);
	}

	public static bool CanCreatePoison(User op, bool considerFlagsAndMetadata = true)
	{
		return CanCreateUndefOrPoison(op, .PoisonOnly, considerFlagsAndMetadata);
	}

	static bool DirectlyImpliesPoison(Value valAssumedPoison, Value v, int depth)
	{
		if (valAssumedPoison == v)
			return true;

		int maxDepth = 2;
		if (depth >= maxDepth)
			return false;

		if (let inst = v as Instruction)
		{
			if (AnyOf(inst.OperandUses, scope (op) => PropagatesPoison(op) && DirectlyImpliesPoison(valAssumedPoison, op.mValue, depth + 1)))
				return true;

			// V  = extractvalue V0, idx
			// V2 = extractvalue V0, idx2
			// V0's elements are all poison or not. (e.g., add_with_overflow)
			CallBase ii = null;
			if (Match(inst, m_ExtractValue(m_WithOverflowInst(ref ii))) &&
				(Match(valAssumedPoison, m_ExtractValue(m_Specific(ii))) || IsContained(ii.Args, valAssumedPoison)))
				return true;
		}
		return false;
	}

	static bool ImpliesPoison(Value valAssumedPoison, Value v, int depth)
	{
		if (IsGuaranteedNotToBePoison(valAssumedPoison))
			return true;

		if (DirectlyImpliesPoison(valAssumedPoison, v, 0))
			return true;

		int maxDepth = 2;
		if (depth >= maxDepth)
			return false;

		let inst = valAssumedPoison as Instruction;
		if ((inst != null) && (!CanCreatePoison((User)inst)))
			return AllOf(inst.OperandUses, scope (use) => ImpliesPoison(use.mValue, v, depth + 1));
		return false;
	}

	/// Return true if V is poison given that ValAssumedPoison is already poison.
	/// For example, if ValAssumedPoison is `icmp X, 10` and V is `icmp X, 5`,
	/// impliesPoison returns true.
	public static bool ImpliesPoison(Value valAssumedPoison, Value v)
	{
		return ImpliesPoison(valAssumedPoison, v, 0);
	}

	static bool IsGuaranteedNotToBeUndefOrPoison(Value v, AssumptionCache ac, Instruction ctxI, DominatorTree dt, int depth, UndefPoisonKind kind)
	{
		if (depth >= cMaxAnalysisRecursionDepth)
			return false;

		if (v is MetadataAsValue)
			return false;

		if (let a = v as Argument)
		{
			if (a.HasAttribute(.NoUndef) || a.HasAttribute(.Dereferenceable) || a.HasAttribute(.DereferenceableOrNull))
				return true;
		}

		if (let c = v as Constant)
		{
			if (c is PoisonValue)
				return !IncludesPoison(kind);

			if (c is UndefValue)
				return !IncludesUndef(kind);

			if ((c is ConstantInt) || (c is GlobalVariable) || (c is ConstantFP) || (c is ConstantPointerNull) || (c is IRFunction))
				return true;

			if (c.mType.IsVector)
			{
				if (c is ConstantExpr)
				{
					// Scalable vectors can use a ConstantExpr to build a splat.
					if (let splatC = c.GetSplatValue())
					{
						if ((splatC is ConstantInt) || (splatC is ConstantFP))
							return true;
					}
				}
				else
				{
					if (IncludesUndef(kind) && c.ContainsUndefElement)
						return false;
					if (IncludesPoison(kind) && c.ContainsPoisonElement)
						return false;
					return !c.ContainsConstantExpression;
				}
			}
		}

		// Strip cast operations from a pointer value.
		// Note that stripPointerCastsSameRepresentation can strip off getelementptr
		// inbounds with zero offset. To guarantee that the result isn't poison, the
		// stripped pointer is checked as it has to be pointing into an allocated
		// object or be null `null` to ensure `inbounds` getelement pointers with a
		// zero offset could not produce poison.
		// It can strip off addrspacecast that do not change bit representation as
		// well. We believe that such addrspacecast is equivalent to no-op.
		let strippedV = v.StripPointerCastsSameRepresentation();
		if ((strippedV is AllocaInst) || (strippedV is GlobalVariable) || (strippedV is IRFunction) || (strippedV is ConstantPointerNull))
			return true;

		bool OpCheck(Value v)
		{
			return IsGuaranteedNotToBeUndefOrPoison(v, ac, ctxI, dt, depth + 1, kind);
		}

		if (let opr = AsOperator(v))
		{
			// If the value is a freeze instruction, then it can never
			// be undef or poison.
			if (IsFreezeInst(v))
				return true;

			if (let cb = v as CallBase)
			{
				if (cb.HasRetAttr(.NoUndef) || cb.HasRetAttr(.Dereferenceable) || cb.HasRetAttr(.DereferenceableOrNull))
					return true;
			}

			if (!CanCreateUndefOrPoison(opr, kind, true))
			{
				if (let pn = v as PHINode)
				{
					int num = pn.NumIncoming;
					bool isWellDefined = true;
					for (int i = 0; i < num; i++)
					{
						if (pn == pn.GetIncomingValue(i))
							continue;
						let ti = pn.GetIncomingBlock(i).Terminator;
						if (!IsGuaranteedNotToBeUndefOrPoison(pn.GetIncomingValue(i), ac, ti, dt, depth + 1, kind))
						{
							isWellDefined = false;
							break;
						}
					}
					if (isWellDefined)
						return true;
				}
				else if (let splat = (opr is ShuffleVectorInst) ? GetSplatValue(opr) : null)
				{
					// For splats we only need to check the value being splatted.
					if (OpCheck(splat))
						return true;
				}
				else if (AllOf(opr.Operands, scope => OpCheck))
					return true;
			}
		}

		if (let inst = AsLoadInst(v))
		{
			if (inst.HasMetadataOf((int)MDKind.NoUndef) || inst.HasMetadataOf((int)MDKind.Dereferenceable) ||
				inst.HasMetadataOf((int)MDKind.DereferenceableOrNull))
				return true;
		}

		if (ProgramUndefinedIfUndefOrPoison(v, !IncludesUndef(kind)))
			return true;

		// CxtI may be null or a cloned instruction.
		if ((ctxI == null) || (ctxI.mParent == null) || (dt == null))
			return false;

		let dNode = dt.GetNode(ctxI.mParent);
		if (dNode == null)
		{
			// Unreachable block
			return false;
		}

		// If V is used as a branch condition before reaching CtxI, V cannot be
		// undef or poison.
		//   br V, BB1, BB2
		// BB1:
		//   CtxI ; V cannot be undef or poison here
		var dominator = dNode.mIDom;
		// This check is purely for compile time reasons: we can skip the IDom walk
		// if what we are checking for includes undef and the value is not an integer.
		if ((!IncludesUndef(kind)) || v.mType.IsInteger)
		{
			while (dominator != null)
			{
				let ti = dominator.mBlock.Terminator;

				Value cond = null;
				if (let bi = AsBranchInst(ti))
				{
					if (bi.IsConditional)
						cond = bi.GetOperand(0);
				}
				else if (let si = AsSwitchInst(ti))
					cond = si.GetOperand(0);

				if (cond != null)
				{
					if (cond == v)
						return true;
					else if ((!IncludesUndef(kind)) && IsOperator(cond))
					{
						// For poison, we can analyze further
						var opr = (User)cond;
						if (AnyOf(opr.OperandUses, scope (u) => (v == u.mValue) && PropagatesPoison(u)))
							return true;
					}
				}

				dominator = dominator.mIDom;
			}
		}

		if ((ac != null) && AssumeBundles.GetKnowledgeValidInContext(v, scope AttrKind[](AttrKind.NoUndef), ac, ctxI, dt).IsValid)
			return true;

		return false;
	}

	/// Return true if this function can prove that V does not have undef bits
	/// and is never poison. If V is an aggregate value or vector, check whether
	/// all elements (except padding) are not undef or poison.
	/// Note that this is different from canCreateUndefOrPoison because the
	/// function assumes Op's operands are not poison/undef.
	///
	/// If CtxI and DT are specified this method performs flow-sensitive analysis
	/// and returns true if it is guaranteed to be never undef or poison
	/// immediately before the CtxI.
	public static bool IsGuaranteedNotToBeUndefOrPoison(Value v, AssumptionCache ac = null, Instruction ctxI = null, DominatorTree dt = null,
		int depth = 0)
	{
		return IsGuaranteedNotToBeUndefOrPoison(v, ac, ctxI, dt, depth, .UndefOrPoison);
	}

	/// Returns true if V cannot be poison, but may be undef.
	public static bool IsGuaranteedNotToBePoison(Value v, AssumptionCache ac = null, Instruction ctxI = null, DominatorTree dt = null, int depth = 0)
	{
		return IsGuaranteedNotToBeUndefOrPoison(v, ac, ctxI, dt, depth, .PoisonOnly);
	}

	/// Returns true if V cannot be undef, but may be poison.
	public static bool IsGuaranteedNotToBeUndef(Value v, AssumptionCache ac = null, Instruction ctxI = null, DominatorTree dt = null, int depth = 0)
	{
		return IsGuaranteedNotToBeUndefOrPoison(v, ac, ctxI, dt, depth, .UndefOnly);
	}

	/// Return true if undefined behavior would provably be executed on the path to
	/// OnPathTo if Root produced a posion result.  Note that this doesn't say
	/// anything about whether OnPathTo is actually executed or whether Root is
	/// actually poison.  This can be used to assess whether a new use of Root can
	/// be added at a location which is control equivalent with OnPathTo (such as
	/// immediately before it) without introducing UB which didn't previously
	/// exist.  Note that a false result conveys no information.
	public static bool MustExecuteUBIfPoisonOnPathTo(Instruction root, Instruction onPathTo, DominatorTree dt)
	{
		// Basic approach is to assume Root is poison, propagate poison forward
		// through all users we can easily track, and then check whether any of those
		// users are provable UB and must execute before out exiting block might
		// exit.
		// The set of all recursive users we've visited (which are assumed to all be
		// poison because of said visit)
		let knownPoison = scope HashSet<Value>();
		let worklist = scope List<Instruction>();
		worklist.Add(root);
		while (!worklist.IsEmpty)
		{
			let inst = worklist.PopBack();

			// If we know this must trigger UB on a path leading our target.
			if (MustTriggerUB(inst, knownPoison) && dt.Dominates(inst, onPathTo))
				return true;

			// If we can't analyze propagation through this instruction, just skip it
			// and transitive users.  Safe as false is a conservative result.
			if ((inst != root) && (!AnyOf(inst.OperandUses, scope (u) => knownPoison.Contains(u.mValue) && PropagatesPoison(u))))
				continue;

			if (knownPoison.Add(inst))
			{
				for (let user in inst.Users)
					worklist.Add((Instruction)user);
			}
		}

		// Might be non-UB, or might have a path we couldn't prove must execute on
		// way to exiting bb.
		return false;
	}

	public static OverflowResult ComputeOverflowForSignedAdd(Value lhs, Value rhs, SimplifyQuery sq)
	{
		return ComputeOverflowForSignedAdd(lhs, rhs, null, sq);
	}

	/// Return true if this function can prove that the instruction I will
	/// always transfer execution to one of its successors (including the next
	/// instruction that follows within a basic block). E.g. this is not
	/// guaranteed for function calls that could loop infinitely.
	///
	/// In other words, this function returns false for instructions that may
	/// transfer execution or fail to transfer execution in a way that is not
	/// captured in the CFG nor in the sequence of instructions within a basic
	/// block.
	///
	/// Undefined behavior is assumed not to happen, so e.g. division is
	/// guaranteed to transfer execution to the following instruction even
	/// though division by zero might cause undefined behavior.
	public static bool IsGuaranteedToTransferExecutionToSuccessor(Instruction inst)
	{
		// Note: An atomic operation isn't guaranteed to return in a reasonable amount
		// of time because it's possible for another thread to interfere with it for an
		// arbitrary length of time, but programs aren't allowed to rely on that.
		// If there is no successor, then execution can't transfer to it.
		if (IsReturnInst(inst))
			return false;
		if (IsUnreachableInst(inst))
			return false;

		// Note: Do not add new checks here; instead, change Instruction::mayThrow or
		// Instruction::willReturn.
		//
		// FIXME: Move this check into Instruction::willReturn.
		if (IsCatchPadInst(inst))
		{
			switch (EHPersonality.Classify(inst.Func.Personality))
			{
			// A catchpad may invoke exception object constructors and such, which
			// in some languages can be arbitrary code, so be conservative by default.
			case .CoreCLR:
				// For CoreCLR, it just involves a type test.
				return true;
			default:
				return false;
			}
		}

		// An instruction that returns without throwing must transfer control flow
		// to a successor.
		return (!inst.MayThrow) && inst.WillReturn;
	}

	/// Returns true if this block does not contain a potential implicit exit.
	/// This is equivelent to saying that all instructions within the basic block
	/// are guaranteed to transfer execution to their successor within the basic
	/// block. This has the same assumptions w.r.t. undefined behavior as the
	/// instruction variant of this function.
	public static bool IsGuaranteedToTransferExecutionToSuccessor(BasicBlock bb)
	{
		// TODO: This is slightly conservative for invoke instruction since exiting
		// via an exception *is* normal control for them.
		for (let inst in bb.Instructions)
		{
			if (!IsGuaranteedToTransferExecutionToSuccessor(inst))
				return false;
		}
		return true;
	}

	/// Same as previous, but with range expressed via iterator_range.
	public static bool IsGuaranteedToTransferExecutionToSuccessor(InstRange range, int scanLimit = 32)
	{
		var scanLimit;
		for (var inst in range)
		{
			if ((--scanLimit) == 0)
				return false;
			if (!IsGuaranteedToTransferExecutionToSuccessor(inst))
				return false;
		}
		return true;
	}

	/// Return true if this function can prove that the instruction I
	/// is executed for every iteration of the loop L.
	///
	/// Note that this currently only considers the loop header.
	public static bool IsGuaranteedToExecuteForEveryIteration(Instruction inst, Loop l)
	{
		// The loop header is guaranteed to be executed for every iteration.
		//
		// FIXME: Relax this constraint to cover all basic blocks that are
		// guaranteed to be executed at every iteration.
		if (inst.mParent != l.Header)
			return false;

		for (let li in l.Header.Instructions)
		{
			if (li == inst)
				return true;
			if (!IsGuaranteedToTransferExecutionToSuccessor(li))
				return false;
		}
		Runtime.FatalError("Instruction not contained in its own parent basic block.");
	}

	/// Return whether this intrinsic propagates poison for all operands.
	public static bool IntrinsicPropagatesPoison(IntrinsicID iid)
	{
		switch (iid)
		{
		// TODO: Add more intrinsics.
		case .SaddWithOverflow, .SsubWithOverflow, .SmulWithOverflow, .UaddWithOverflow, .UsubWithOverflow, .UmulWithOverflow:
			// If an input is a vector containing a poison element, the
			// two output vectors (calculated results, overflow bits)'
			// corresponding lanes are poison.
			return true;
		case .Ctpop, .Ctlz, .Cttz, .Abs, .Smax, .Smin, .Umax, .Umin, .Scmp, .IsFpclass, .Ptrmask, .Ucmp, .Bitreverse, .Bswap, .SaddSat, .SsubSat,
			.SshlSat, .UaddSat, .UsubSat, .UshlSat, .SmulFix, .SmulFixSat, .UmulFix, .UmulFixSat, .Pow, .Powi, .Sin, .Sinh, .Cos, .Cosh, .Sincos,
			.Sincospi, .Tan, .Tanh, .Asin, .Acos, .Atan, .Atan2, .Canonicalize, .Sqrt, .Exp, .Exp2, .Exp10, .Log, .Log2, .Log10, .Modf, .Floor,
			.Ceil, .Trunc, .Rint, .Nearbyint, .Round, .Roundeven, .Lrint, .Llrint, .Fshl, .Fshr:
			return true;
		default:
			return false;
		}
	}

	/// Return true if \p PoisonOp's user yields poison or raises UB if its
	/// operand \p PoisonOp is poison.
	///
	/// If \p PoisonOp is a vector or an aggregate and the operation's result is a
	/// single value, any poison element in /p PoisonOp should make the result
	/// poison or raise UB.
	///
	/// To filter out operands that raise UB on poison, you can use
	/// getGuaranteedNonPoisonOp.
	public static bool PropagatesPoison(Use* poisonOp)
	{
		let inst = (User)poisonOp.mUser;
		switch (inst.AnyOpcode)
		{
		case .Freeze, .PHI, .Invoke:
			return false;
		case .Select:
			return poisonOp.OperandIndex == 0;
		case .Call:
			if (let ii = AsIntrinsicInst(inst))
				return IntrinsicPropagatesPoison(ii.IntrinsicID);
			return false;
		case .ICmp, .FCmp, .GetElementPtr:
			return true;
		default:
			if (IsBinaryOperator(inst) || IsUnaryOperator(inst) || IsCastInst(inst))
				return true;

			// Be conservative and return false.
			return false;
		}
	}

	/// Enumerates all operands of I that are guaranteed to not be undef or
	/// poison. If the callback Handle returns true, stop processing and return
	/// true. Otherwise, return false.
	static bool HandleGuaranteedWellDefinedOps(Instruction inst, delegate bool(Value a0) handle)
	{
		switch (inst.mOpcode)
		{
		case .Store:
			if (handle(((MemoryInst)inst).Pointer))
				return true;
		case .Load:
			if (handle(((MemoryInst)inst).Pointer))
				return true;
		// Since dereferenceable attribute imply noundef, atomic operations
		// also implicitly have noundef pointers too
		case .AtomicCmpXchg:
			if (handle(((MemoryInst)inst).Pointer))
				return true;
		case .AtomicRMW:
			if (handle(((MemoryInst)inst).Pointer))
				return true;
		case .Call, .Invoke:
			let cb = (CallBase)inst;
			if (cb.IsIndirectCall && handle(cb.Callee))
				return true;
			for (int i = 0; i < cb.mNumArgs; i++)
			{
				if ((cb.ParamHasAttr(i, .NoUndef) || cb.ParamHasAttr(i, .Dereferenceable) || cb.ParamHasAttr(i, .DereferenceableOrNull)) &&
					handle(cb.GetOperand(i)))
					return true;
			}
		case .Ret:
			if (inst.Func.HasRetAttribute(.NoUndef) && handle(inst.GetOperand(0)))
				return true;
		case .Switch:
			if (handle(inst.GetOperand(0)))
				return true;
		case .Br:
			let br = inst;
			if (br.IsConditional && handle(br.GetOperand(0)))
				return true;
		default:
			break;
		}

		return false;
	}

	/// Enumerates all operands of I that are guaranteed to not be poison.
	static bool HandleGuaranteedNonPoisonOps(Instruction inst, delegate bool(Value a0) handle)
	{
		if (HandleGuaranteedWellDefinedOps(inst, handle))
			return true;
		switch (inst.mOpcode)
		{
		// Divisors of these operations are allowed to be partially undef.
		case .UDiv, .SDiv, .URem, .SRem:
			return handle(inst.GetOperand(1));
		default:
			return false;
		}
	}

	/// Return true if the given instruction must trigger undefined behavior
	/// when I is executed with any operands which appear in KnownPoison holding
	/// a poison value at the point of execution.
	public static bool MustTriggerUB(Instruction inst, HashSet<Value> knownPoison)
	{
		return HandleGuaranteedNonPoisonOps(inst, scope (v) => knownPoison.Contains(v));
	}

	static bool ProgramUndefinedIfUndefOrPoison(Value v, bool poisonOnly)
	{
		// We currently only look for uses of values within the same basic
		// block, as that makes it easier to guarantee that the uses will be
		// executed given that Inst is executed.
		//
		// FIXME: Expand this to consider uses beyond the same basic block. To do
		// this, look out for the distinction between post-dominance and strong
		// post-dominance.
		BasicBlock bb = null;
		Instruction begin = null;
		if (let inst = v as Instruction)
		{
			bb = inst.mParent;
			begin = inst.mNext;
		}
		else if (let arg = v as Argument)
		{
			if (arg.mFunc.IsDeclaration)
				return false;
			bb = arg.mFunc.mFirst;
			begin = bb.mFirst;
		}
		else
			return false;

		// Limit number of instructions we look at, to avoid scanning through large
		// blocks. The current limit is chosen arbitrarily.
		int scanLimit = 32;

		if (!poisonOnly)
		{
			// Since undef does not propagate eagerly, be conservative & just check
			// whether a value is directly passed to an instruction that must take
			// well-defined operands.
			for (var inst2 in InstRange(begin, null))
			{
				if ((--scanLimit) == 0)
					break;

				if (HandleGuaranteedWellDefinedOps(inst2, scope (wellDefinedOp) => wellDefinedOp == v))
					return true;

				if (!IsGuaranteedToTransferExecutionToSuccessor(inst2))
					break;
			}
			return false;
		}

		// Set of instructions that we have proved will yield poison if Inst
		// does.
		let yieldsPoison = scope HashSet<Value>();
		let visited = scope HashSet<BasicBlock>();

		yieldsPoison.Add(v);
		visited.Add(bb);

		while (true)
		{
			for (var inst2 in InstRange(begin, null))
			{
				if ((--scanLimit) == 0)
					return false;
				if (MustTriggerUB(inst2, yieldsPoison))
					return true;
				if (!IsGuaranteedToTransferExecutionToSuccessor(inst2))
					return false;

				// If an operand is poison and propagates it, mark I as yielding poison.
				for (let op in inst2.OperandUses)
				{
					if (yieldsPoison.Contains(op.mValue) && PropagatesPoison(op))
					{
						yieldsPoison.Add(inst2);
						break;
					}
				}

				// Special handling for select, which returns poison if its operand 0 is
				// poison (handled in the loop above) *or* if both its true/false operands
				// are poison (handled here).
				if ((inst2.mOpcode == .Select) && yieldsPoison.Contains(inst2.GetOperand(1)) && yieldsPoison.Contains(inst2.GetOperand(2)))
					yieldsPoison.Add(inst2);
			}

			bb = bb.SingleSuccessor;
			if ((bb == null) || (!visited.Add(bb)))
				break;

			begin = bb.FirstNonPHI;
		}
		return false;
	}

	/// Return true if this function can prove that if Inst is executed
	/// and yields a poison value or undef bits, then that will trigger
	/// undefined behavior.
	///
	/// Note that this currently only considers the basic block that is
	/// the parent of Inst.
	public static bool ProgramUndefinedIfUndefOrPoison(Instruction inst)
	{
		return ProgramUndefinedIfUndefOrPoison(inst, false);
	}

	public static bool ProgramUndefinedIfPoison(Instruction inst)
	{
		return ProgramUndefinedIfUndefOrPoison(inst, true);
	}

	static bool IsKnownNonNaN(Value v, FastMathFlags fmf)
	{
		if (fmf.NoNaNs)
			return true;

		if (let c = v as ConstantFP)
			return !c.mValue.IsNaN;

		if (let c = AsConstantDataVector(v))
		{
			if (!c.mType.ElementType.IsFloatingPoint)
				return false;
			for (int i = 0, int end = (int)c.mType.NumElements; i < end; i++)
			{
				if (c.GetElementAsAPFloat(i).IsNaN)
					return false;
			}
			return true;
		}

		if (v is ConstantAggregateZero)
			return true;

		return false;
	}

	static bool IsKnownNonZero(Value v)
	{
		if (let c = v as ConstantFP)
			return !c.mValue.IsZero;

		if (let c = AsConstantDataVector(v))
		{
			if (!c.mType.ElementType.IsFloatingPoint)
				return false;
			for (int i = 0, int end = (int)c.mType.NumElements; i < end; i++)
			{
				if (c.GetElementAsAPFloat(i).IsZero)
					return false;
			}
			return true;
		}

		return false;
	}

	/// Match clamp pattern for float types without care about NaNs or signed zeros.
	/// Given non-min/max outer cmp/select from the clamp pattern this
	/// function recognizes if it can be substitued by a "canonical" min/max
	/// pattern.
	static SelectPatternResult MatchFastFloatClamp(CmpPredicate pred, Value cmpLHS, Value cmpRHS, Value trueVal, Value falseVal, ref Value lhs,
		ref Value rhs)
	{
		var pred;
		var cmpLHS;
		var trueVal;
		var falseVal;

		// Try to match
		//   X < C1 ? C1 : Min(X, C2) --> Max(C1, Min(X, C2))
		//   X > C1 ? C1 : Max(X, C2) --> Min(C1, Max(X, C2))
		// and return description of the outer Max/Min.
		// First, check if select has inverse order:
		if (cmpRHS == falseVal)
		{
			Swap!(trueVal, falseVal);
			pred = pred.Inverse;
		}

		// Assume success now. If there's no match, callers should not use these anyway.
		lhs = trueVal;
		rhs = falseVal;

		APFloat fc1 = default;
		if ((cmpRHS != trueVal) || (!Match(cmpRHS, m_APFloat(ref fc1))) || (!fc1.IsFinite))
			return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);

		APFloat fc2 = default;
		switch (pred)
		{
		case .OLT, .OLE, .ULT, .ULE:
			if (Match(falseVal, m_OrdOrUnordFMin(m_Specific(cmpLHS), m_APFloat(ref fc2))) && (fc1 < fc2))
				return .(SelectPatternFlavor.FMaxNum, SelectPatternNaNBehavior.ReturnsAny, false);
		case .OGT, .OGE, .UGT, .UGE:
			if (Match(falseVal, m_OrdOrUnordFMax(m_Specific(cmpLHS), m_APFloat(ref fc2))) && (fc1 > fc2))
				return .(SelectPatternFlavor.FMinNum, SelectPatternNaNBehavior.ReturnsAny, false);
		default:
			break;
		}

		return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);
	}

	/// Recognize variations of:
	///   CLAMP(v,l,h) ==> ((v) < (l) ? (l) : ((v) > (h) ? (h) : (v)))
	static SelectPatternResult MatchClamp(CmpPredicate pred, Value cmpLHS, Value cmpRHS, Value trueVal, Value falseVal)
	{
		var pred;
		var cmpLHS;
		var trueVal;
		var falseVal;
		// Swap the select operands and predicate to match the patterns below.
		if (cmpRHS != trueVal)
		{
			pred = pred.Swapped;
			Swap!(trueVal, falseVal);
		}
		APInt c1 = default;
		if ((cmpRHS == trueVal) && Match(cmpRHS, m_APInt(ref c1)))
		{
			APInt c2 = default;
			// (X <s C1) ? C1 : SMIN(X, C2) ==> SMAX(SMIN(X, C2), C1)
			if (Match(falseVal, m_SMin(m_Specific(cmpLHS), m_APInt(ref c2))) && c1.SLt(c2) && (pred == .ISLT))
				return .(SelectPatternFlavor.SMax, SelectPatternNaNBehavior.NA, false);

			// (X >s C1) ? C1 : SMAX(X, C2) ==> SMIN(SMAX(X, C2), C1)
			if (Match(falseVal, m_SMax(m_Specific(cmpLHS), m_APInt(ref c2))) && c1.SGt(c2) && (pred == .ISGT))
				return .(SelectPatternFlavor.SMin, SelectPatternNaNBehavior.NA, false);

			// (X <u C1) ? C1 : UMIN(X, C2) ==> UMAX(UMIN(X, C2), C1)
			if (Match(falseVal, m_UMin(m_Specific(cmpLHS), m_APInt(ref c2))) && c1.ULt(c2) && (pred == .IULT))
				return .(SelectPatternFlavor.UMax, SelectPatternNaNBehavior.NA, false);

			// (X >u C1) ? C1 : UMAX(X, C2) ==> UMIN(UMAX(X, C2), C1)
			if (Match(falseVal, m_UMax(m_Specific(cmpLHS), m_APInt(ref c2))) && c1.UGt(c2) && (pred == .IUGT))
				return .(SelectPatternFlavor.UMin, SelectPatternNaNBehavior.NA, false);
		}
		return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);
	}

	/// Recognize variations of:
	///   a < c ? min(a,b) : min(b,c) ==> min(min(a,b),min(b,c))
	static SelectPatternResult MatchMinMaxOfMinMax(CmpPredicate pred, Value cmpLHS, Value cmpRHS, Value tVal, Value fVal, int depth)
	{
		var pred;
		var cmpLHS;
		var cmpRHS;
		// TODO: Allow FP min/max with nnan/nsz.

		Value a = null;
		Value b = null;
		let l = MatchSelectPattern(tVal, ref a, ref b, null, depth + 1);
		if (!SelectPatternResult.IsMinOrMax(l.mFlavor))
			return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);

		Value c = null;
		Value d = null;
		let r = MatchSelectPattern(fVal, ref c, ref d, null, depth + 1);
		if (l.mFlavor != r.mFlavor)
			return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);

		// We have something like: x Pred y ? min(a, b) : min(c, d).
		// Try to match the compare to the min/max operations of the select operands.
		// First, make sure we have the right compare predicate.
		switch (l.mFlavor)
		{
		case .SMin:
			if ((pred == .ISGT) || (pred == .ISGE))
			{
				pred = pred.Swapped;
				Swap!(cmpLHS, cmpRHS);
			}
			if ((pred == .ISLT) || (pred == .ISLE))
				break;
			return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);
		case .SMax:
			if ((pred == .ISLT) || (pred == .ISLE))
			{
				pred = pred.Swapped;
				Swap!(cmpLHS, cmpRHS);
			}
			if ((pred == .ISGT) || (pred == .ISGE))
				break;
			return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);
		case .UMin:
			if ((pred == .IUGT) || (pred == .IUGE))
			{
				pred = pred.Swapped;
				Swap!(cmpLHS, cmpRHS);
			}
			if ((pred == .IULT) || (pred == .IULE))
				break;
			return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);
		case .UMax:
			if ((pred == .IULT) || (pred == .IULE))
			{
				pred = pred.Swapped;
				Swap!(cmpLHS, cmpRHS);
			}
			if ((pred == .IUGT) || (pred == .IUGE))
				break;
			return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);
		default:
			return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);
		}

		// If there is a common operand in the already matched min/max and the other
		// min/max operands match the compare operands (either directly or inverted),
		// then this is min/max of the same flavor.
		// a pred c ? m(a, b) : m(c, b) --> m(m(a, b), m(c, b))
		// ~c pred ~a ? m(a, b) : m(c, b) --> m(m(a, b), m(c, b))
		if (d == b)
		{
			if (((cmpLHS == a) && (cmpRHS == c)) || (Match(c, m_Not(m_Specific(cmpLHS))) && Match(a, m_Not(m_Specific(cmpRHS)))))
				return .(l.mFlavor, SelectPatternNaNBehavior.NA, false);
		}
		// a pred d ? m(a, b) : m(b, d) --> m(m(a, b), m(b, d))
		// ~d pred ~a ? m(a, b) : m(b, d) --> m(m(a, b), m(b, d))
		if (c == b)
		{
			if (((cmpLHS == a) && (cmpRHS == d)) || (Match(d, m_Not(m_Specific(cmpLHS))) && Match(a, m_Not(m_Specific(cmpRHS)))))
				return .(l.mFlavor, SelectPatternNaNBehavior.NA, false);
		}
		// b pred c ? m(a, b) : m(c, a) --> m(m(a, b), m(c, a))
		// ~c pred ~b ? m(a, b) : m(c, a) --> m(m(a, b), m(c, a))
		if (d == a)
		{
			if (((cmpLHS == b) && (cmpRHS == c)) || (Match(c, m_Not(m_Specific(cmpLHS))) && Match(b, m_Not(m_Specific(cmpRHS)))))
				return .(l.mFlavor, SelectPatternNaNBehavior.NA, false);
		}
		// b pred d ? m(a, b) : m(a, d) --> m(m(a, b), m(a, d))
		// ~d pred ~b ? m(a, b) : m(a, d) --> m(m(a, b), m(a, d))
		if (c == a)
		{
			if (((cmpLHS == b) && (cmpRHS == d)) || (Match(d, m_Not(m_Specific(cmpLHS))) && Match(b, m_Not(m_Specific(cmpRHS)))))
				return .(l.mFlavor, SelectPatternNaNBehavior.NA, false);
		}

		return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);
	}

	/// If the input value is the result of a 'not' op, constant integer, or vector
	/// splat of a constant integer, return the bitwise-not source value.
	/// TODO: This could be extended to handle non-splat vector integer constants.
	static Value GetNotValue(Value v)
	{
		Value notV = null;
		if (Match(v, m_Not(m_Value(ref notV))))
			return notV;

		APInt c = default;
		if (Match(v, m_APInt(ref c)))
			return ConstantInt.Get(v.mType, ~c);

		return null;
	}

	/// Match non-obvious integer minimum and maximum sequences.
	static SelectPatternResult MatchMinMax(CmpPredicate pred, Value cmpLHS, Value cmpRHS, Value trueVal, Value falseVal, ref Value lhs,
		ref Value rhs, int depth)
	{
		// Assume success. If there's no match, callers should not use these anyway.
		lhs = trueVal;
		rhs = falseVal;

		var spr = MatchClamp(pred, cmpLHS, cmpRHS, trueVal, falseVal);
		if (spr.mFlavor != .Unknown)
			return spr;

		spr = MatchMinMaxOfMinMax(pred, cmpLHS, cmpRHS, trueVal, falseVal, depth);
		if (spr.mFlavor != .Unknown)
			return spr;

		// Look through 'not' ops to find disguised min/max.
		// (X > Y) ? ~X : ~Y ==> (~X < ~Y) ? ~X : ~Y ==> MIN(~X, ~Y)
		// (X < Y) ? ~X : ~Y ==> (~X > ~Y) ? ~X : ~Y ==> MAX(~X, ~Y)
		if ((cmpLHS == GetNotValue(trueVal)) && (cmpRHS == GetNotValue(falseVal)))
		{
			switch (pred)
			{
			case .ISGT:
				return .(SelectPatternFlavor.SMin, SelectPatternNaNBehavior.NA, false);
			case .ISLT:
				return .(SelectPatternFlavor.SMax, SelectPatternNaNBehavior.NA, false);
			case .IUGT:
				return .(SelectPatternFlavor.UMin, SelectPatternNaNBehavior.NA, false);
			case .IULT:
				return .(SelectPatternFlavor.UMax, SelectPatternNaNBehavior.NA, false);
			default:
				break;
			}
		}

		// (X > Y) ? ~Y : ~X ==> (~X < ~Y) ? ~Y : ~X ==> MAX(~Y, ~X)
		// (X < Y) ? ~Y : ~X ==> (~X > ~Y) ? ~Y : ~X ==> MIN(~Y, ~X)
		if ((cmpLHS == GetNotValue(falseVal)) && (cmpRHS == GetNotValue(trueVal)))
		{
			switch (pred)
			{
			case .ISGT:
				return .(SelectPatternFlavor.SMax, SelectPatternNaNBehavior.NA, false);
			case .ISLT:
				return .(SelectPatternFlavor.SMin, SelectPatternNaNBehavior.NA, false);
			case .IUGT:
				return .(SelectPatternFlavor.UMax, SelectPatternNaNBehavior.NA, false);
			case .IULT:
				return .(SelectPatternFlavor.UMin, SelectPatternNaNBehavior.NA, false);
			default:
				break;
			}
		}

		if ((pred != .ISGT) && (pred != .ISLT))
			return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);

		APInt c1 = default;
		if (!Match(cmpRHS, m_APInt(ref c1)))
			return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);

		// An unsigned min/max can be written with a signed compare.
		APInt c2 = default;
		if (((cmpLHS == trueVal) && Match(falseVal, m_APInt(ref c2))) || ((cmpLHS == falseVal) && Match(trueVal, m_APInt(ref c2))))
		{
			// Is the sign bit set?
			// (X <s 0) ? X : MAXVAL ==> (X >u MAXVAL) ? X : MAXVAL ==> UMAX
			// (X <s 0) ? MAXVAL : X ==> (X >u MAXVAL) ? MAXVAL : X ==> UMIN
			if ((pred == .ISLT) && c1.IsZero && c2.IsSignedMax)
				return .((cmpLHS == trueVal) ? SelectPatternFlavor.UMax : SelectPatternFlavor.UMin, SelectPatternNaNBehavior.NA, false);

			// Is the sign bit clear?
			// (X >s -1) ? MINVAL : X ==> (X <u MINVAL) ? MINVAL : X ==> UMAX
			// (X >s -1) ? X : MINVAL ==> (X <u MINVAL) ? X : MINVAL ==> UMIN
			if ((pred == .ISGT) && c1.IsAllOnes && c2.IsSignedMin)
				return .((cmpLHS == falseVal) ? SelectPatternFlavor.UMax : SelectPatternFlavor.UMin, SelectPatternNaNBehavior.NA, false);
		}

		return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);
	}

	/// Return true if the two given values are negation.
	/// Currently can recoginze Value pair:
	/// 1: <X, Y> if X = sub (0, Y) or Y = sub (0, X)
	/// 2: <X, Y> if X = sub (A, B) and Y = sub (B, A)
	public static bool IsKnownNegation(Value x, Value y, bool needNSW = false, bool allowPoison = true)
	{
		bool IsNegationOf(Value x, Value y)
		{
			if (!Match(x, m_Neg(m_Specific(y))))
				return false;

			let bo = (Instruction)x;
			if (needNSW && (!bo.HasNoSignedWrap))
				return false;

			let zero = (Constant)bo.GetOperand(0);
			if ((!allowPoison) && (!zero.IsNullValue))
				return false;

			return true;
		}

		// X = -Y or Y = -X
		if (IsNegationOf(x, y) || IsNegationOf(y, x))
			return true;

		// X = sub (A, B), Y = sub (B, A) || X = sub nsw (A, B), Y = sub nsw (B, A)
		Value a = null;
		Value b = null;
		return ((!needNSW) && (Match(x, m_Sub(m_Value(ref a), m_Value(ref b))) && Match(y, m_Sub(m_Specific(b), m_Specific(a))))) ||
			(needNSW && (Match(x, m_NSWSub(m_Value(ref a), m_Value(ref b))) && Match(y, m_NSWSub(m_Specific(b), m_Specific(a)))));
	}

	/// Return true iff:
	/// 1. X is poison implies Y is poison.
	/// 2. X is true implies Y is false.
	/// 3. X is false implies Y is true.
	/// Otherwise, return false.
	public static bool IsKnownInversion(Value x, Value y)
	{
		// Handle X = icmp pred A, B, Y = icmp pred A, C.
		Value a = null;
		Value b = null;
		Value c = null;
		SameSignPredicate pred1 = .();
		SameSignPredicate pred2 = .();
		if ((!Match(x, m_ICmp(ref pred1, m_Value(ref a), m_Value(ref b)))) || (!Match(y, m_c_ICmp(ref pred2, m_Specific(a), m_Value(ref c)))))
			return false;

		// They must both have samesign flag or not.
		if (pred1.HasSameSign != pred2.HasSameSign)
			return false;

		if (b == c)
			return pred1 == pred2.Inverse;

		// Try to infer the relationship from constant ranges.
		APInt rhsc1 = default;
		APInt rhsc2 = default;
		if ((!Match(b, m_APInt(ref rhsc1))) || (!Match(c, m_APInt(ref rhsc2))))
			return false;

		// Sign bits of two RHSCs should match.
		if (pred1.HasSameSign && ((!rhsc1.IsNegative) != (!rhsc2.IsNegative)))
			return false;

		let cr1 = ConstantRange.MakeExactICmpRegion(pred1, rhsc1);
		let cr2 = ConstantRange.MakeExactICmpRegion(pred2, rhsc2);

		return cr1.Inverse() == cr2;
	}

	/// Determine the pattern for predicate `X Pred Y ? X : Y`.
	public static SelectPatternResult GetSelectPattern(CmpPredicate pred, SelectPatternNaNBehavior naNBehavior = .NA, bool ordered = false)
	{
		switch (pred)
		{
		// Equality.
		case .IUGT, .IUGE:
			return .(SelectPatternFlavor.UMax, SelectPatternNaNBehavior.NA, false);
		case .ISGT, .ISGE:
			return .(SelectPatternFlavor.SMax, SelectPatternNaNBehavior.NA, false);
		case .IULT, .IULE:
			return .(SelectPatternFlavor.UMin, SelectPatternNaNBehavior.NA, false);
		case .ISLT, .ISLE:
			return .(SelectPatternFlavor.SMin, SelectPatternNaNBehavior.NA, false);
		case .UGT, .UGE, .OGT, .OGE:
			return .(SelectPatternFlavor.FMaxNum, naNBehavior, ordered);
		case .ULT, .ULE, .OLT, .OLE:
			return .(SelectPatternFlavor.FMinNum, naNBehavior, ordered);
		default:
			return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);
		}
	}

	/// Convert an integer comparison with a constant RHS into an equivalent
	/// form with the strictness flipped predicate. Return the new predicate and
	/// corresponding constant RHS if possible. Otherwise return std::nullopt.
	/// E.g., (icmp sgt X, 0) -> (icmp sle X, 1).
	public static (SameSignPredicate, Constant)? GetFlippedStrictnessPredicateAndConstant(SameSignPredicate pred, Constant c)
	{
		var c;
		if (c is UndefValue)
			return null;

		let type = c.mType;
		bool isSigned = pred.IsSigned;

		CmpPredicate unsignedPred = pred.Unsigned;
		bool willIncrement = (unsignedPred == .IULE) || (unsignedPred == .IUGT);

		// Check if the constant operand can be safely incremented/decremented
		// without overflowing/underflowing.
		bool ConstantIsOk(ConstantInt c)
		{
			return willIncrement ? !c.IsMaxValue(isSigned) : !c.IsMinValue(isSigned);
		}

		Constant safeReplacementConstant = null;
		if (let ci = c as ConstantInt)
		{
			// Bail out if the constant can't be safely incremented/decremented.
			if (!ConstantIsOk(ci))
				return null;
		}
		else if (let fvTy = type.AsFixedVector)
		{
			int numElts = (int)fvTy.NumElements;
			for (int i = 0; i != numElts; i++)
			{
				let elt = c.GetAggregateElement(i);
				if (elt == null)
					return null;

				if (elt is UndefValue)
					continue;

				// Bail out if we can't determine if this constant is min/max or if we
				// know that this constant is min/max.
				let ci = elt as ConstantInt;
				if ((ci == null) || (!ConstantIsOk(ci)))
					return null;

				if (safeReplacementConstant == null)
					safeReplacementConstant = ci;
			}
		}
		else if (c.mType.IsVector)
		{
			// Handle scalable splat
			let splatC = c.GetSplatValue();
			let ci = splatC as ConstantInt;
			// Bail out if the constant can't be safely incremented/decremented.
			if ((ci == null) || (!ConstantIsOk(ci)))
				return null;
		}
		else
		{
			// ConstantExpr?
			return null;
		}

		// It may not be safe to change a compare predicate in the presence of
		// undefined elements, so replace those elements with the first safe constant
		// that we found.
		// TODO: in case of poison, it is safe; let's replace undefs only.
		if (c.ContainsUndefOrPoisonElement)
			c = Constant.ReplaceUndefsWith(c, safeReplacementConstant);

		CmpPredicate newPred = pred.FlippedStrictness;

		// Increment or decrement the constant.
		let oneOrNegOne = ConstantInt.Get(type, (uint64)(willIncrement ? 1 : -1), true);
		var newC = ConstantExpr.Add(c, oneOrNegOne);

		return (newPred, newC);
	}

	static SelectPatternResult MatchSelectPattern(CmpPredicate pred, FastMathFlags fmf, Value cmpLHS, Value cmpRHS, Value trueVal, Value falseVal,
		ref Value lhs, ref Value rhs, int depth)
	{
		var pred;
		var cmpLHS;
		var cmpRHS;
		var trueVal;
		var falseVal;
		bool hasMismatchedZeros = false;
		if (!pred.IsInt)
		{
			// IEEE-754 ignores the sign of 0.0 in comparisons. So if the select has one
			// 0.0 operand, set the compare's 0.0 operands to that same value for the
			// purpose of identifying min/max. Disregard vector constants with undefined
			// elements because those can not be back-propagated for analysis.
			Value outputZeroVal = null;
			if (Match(trueVal, m_AnyZeroFP()) && (!Match(falseVal, m_AnyZeroFP())) && (!((Constant)trueVal).ContainsUndefOrPoisonElement))
				outputZeroVal = trueVal;
			else if (Match(falseVal, m_AnyZeroFP()) && (!Match(trueVal, m_AnyZeroFP())) && (!((Constant)falseVal).ContainsUndefOrPoisonElement))
				outputZeroVal = falseVal;

			if (outputZeroVal != null)
			{
				if (Match(cmpLHS, m_AnyZeroFP()) && (cmpLHS != outputZeroVal))
				{
					hasMismatchedZeros = true;
					cmpLHS = outputZeroVal;
				}
				if (Match(cmpRHS, m_AnyZeroFP()) && (cmpRHS != outputZeroVal))
				{
					hasMismatchedZeros = true;
					cmpRHS = outputZeroVal;
				}
			}
		}

		lhs = cmpLHS;
		rhs = cmpRHS;

		// Signed zero may return inconsistent results between implementations.
		//  (0.0 <= -0.0) ? 0.0 : -0.0 // Returns 0.0
		//  minNum(0.0, -0.0)          // May return -0.0 or 0.0 (IEEE 754-2008 5.3.1)
		// Therefore, we behave conservatively and only proceed if at least one of the
		// operands is known to not be zero or if we don't care about signed zero.
		switch (pred)
		{
		case .OGT, .OLT, .UGT, .ULT:
			if (!hasMismatchedZeros)
				break;
			fallthrough;
		case .OGE, .OLE, .UGE, .ULE:
			if ((!fmf.NoSignedZeros) && (!IsKnownNonZero(cmpLHS)) && (!IsKnownNonZero(cmpRHS)))
				return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);
			fallthrough;
		default:
			break;
		}

		SelectPatternNaNBehavior naNBehavior = .NA;
		bool ordered = false;

		// When given one NaN and one non-NaN input:
		//   - maxnum/minnum (C99 fmaxf()/fminf()) return the non-NaN input.
		//   - A simple C99 (a < b ? a : b) construction will return 'b' (as the
		//     ordered comparison fails), which could be NaN or non-NaN.
		// so here we discover exactly what NaN behavior is required/accepted.
		if (!pred.IsInt)
		{
			bool lhsSafe = IsKnownNonNaN(cmpLHS, fmf);
			bool rhsSafe = IsKnownNonNaN(cmpRHS, fmf);

			if (lhsSafe && rhsSafe)
			{
				// Both operands are known non-NaN.
				naNBehavior = .ReturnsAny;
				ordered = pred.IsOrdered;
			}
			else if (pred.IsOrdered)
			{
				// An ordered comparison will return false when given a NaN, so it
				// returns the RHS.
				ordered = true;
				if (lhsSafe)
				{
					// LHS is non-NaN, so if RHS is NaN then NaN will be returned.
					naNBehavior = .ReturnsNaN;
				}
				else if (rhsSafe)
					naNBehavior = .ReturnsOther;
				else
				{
					// Completely unsafe.
					return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);
				}
			}
			else
			{
				ordered = false;
				// An unordered comparison will return true when given a NaN, so it
				// returns the LHS.
				if (lhsSafe)
				{
					// LHS is non-NaN, so if RHS is NaN then non-NaN will be returned.
					naNBehavior = .ReturnsOther;
				}
				else if (rhsSafe)
					naNBehavior = .ReturnsNaN;
				else
				{
					// Completely unsafe.
					return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);
				}
			}
		}

		if ((trueVal == cmpRHS) && (falseVal == cmpLHS))
		{
			Swap!(cmpLHS, cmpRHS);
			pred = pred.Swapped;
			if (naNBehavior == .ReturnsNaN)
				naNBehavior = .ReturnsOther;
			else if (naNBehavior == .ReturnsOther)
				naNBehavior = .ReturnsNaN;
			ordered = !ordered;
		}

		// ([if]cmp X, Y) ? X : Y
		if ((trueVal == cmpLHS) && (falseVal == cmpRHS))
			return GetSelectPattern(pred, naNBehavior, ordered);

		if (IsKnownNegation(trueVal, falseVal))
		{
			// Sign-extending LHS does not change its sign, so TrueVal/FalseVal can
			// match against either LHS or sext(LHS).
			let maybeSExtCmpLHS = m_CombineOr(m_Specific(cmpLHS), m_SExt(m_Specific(cmpLHS)));
			let zeroOrAllOnes = m_CombineOr(m_ZeroInt(), m_AllOnes());
			let zeroOrOne = m_CombineOr(m_ZeroInt(), m_One());
			if (Match(trueVal, maybeSExtCmpLHS))
			{
				// Set the return values. If the compare uses the negated value (-X >s 0),
				// swap the return values because the negated value is always 'RHS'.
				lhs = trueVal;
				rhs = falseVal;
				if (Match(cmpLHS, m_Neg(m_Specific(falseVal))))
					Swap!(lhs, rhs);

				// (X >s 0) ? X : -X or (X >s -1) ? X : -X --> ABS(X)
				// (-X >s 0) ? -X : X or (-X >s -1) ? -X : X --> ABS(X)
				if ((pred == .ISGT) && Match(cmpRHS, zeroOrAllOnes))
					return .(SelectPatternFlavor.Abs, SelectPatternNaNBehavior.NA, false);

				// (X >=s 0) ? X : -X or (X >=s 1) ? X : -X --> ABS(X)
				if ((pred == .ISGE) && Match(cmpRHS, zeroOrOne))
					return .(SelectPatternFlavor.Abs, SelectPatternNaNBehavior.NA, false);

				// (X <s 0) ? X : -X or (X <s 1) ? X : -X --> NABS(X)
				// (-X <s 0) ? -X : X or (-X <s 1) ? -X : X --> NABS(X)
				if ((pred == .ISLT) && Match(cmpRHS, zeroOrOne))
					return .(SelectPatternFlavor.NAbs, SelectPatternNaNBehavior.NA, false);
			}
			else if (Match(falseVal, maybeSExtCmpLHS))
			{
				// Set the return values. If the compare uses the negated value (-X >s 0),
				// swap the return values because the negated value is always 'RHS'.
				lhs = falseVal;
				rhs = trueVal;
				if (Match(cmpLHS, m_Neg(m_Specific(trueVal))))
					Swap!(lhs, rhs);

				// (X >s 0) ? -X : X or (X >s -1) ? -X : X --> NABS(X)
				// (-X >s 0) ? X : -X or (-X >s -1) ? X : -X --> NABS(X)
				if ((pred == .ISGT) && Match(cmpRHS, zeroOrAllOnes))
					return .(SelectPatternFlavor.NAbs, SelectPatternNaNBehavior.NA, false);

				// (X <s 0) ? -X : X or (X <s 1) ? -X : X --> ABS(X)
				// (-X <s 0) ? X : -X or (-X <s 1) ? X : -X --> ABS(X)
				if ((pred == .ISLT) && Match(cmpRHS, zeroOrOne))
					return .(SelectPatternFlavor.Abs, SelectPatternNaNBehavior.NA, false);
			}
		}

		if (pred.IsInt)
			return MatchMinMax(pred, cmpLHS, cmpRHS, trueVal, falseVal, ref lhs, ref rhs, depth);

		// According to (IEEE 754-2008 5.3.1), minNum(0.0, -0.0) and similar
		// may return either -0.0 or 0.0, so fcmp/select pair has stricter
		// semantics than minNum. Be conservative in such case.
		if ((naNBehavior != .ReturnsAny) || ((!fmf.NoSignedZeros) && (!IsKnownNonZero(cmpLHS)) && (!IsKnownNonZero(cmpRHS))))
			return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);

		return MatchFastFloatClamp(pred, cmpLHS, cmpRHS, trueVal, falseVal, ref lhs, ref rhs);
	}

	static Value LookThroughCastConst(CmpInst cmpI, IRType srcTy, Constant c, Opcode* castOp)
	{
		let dl = cmpI.DataLayout;

		Constant castedTo = null;
		switch (*castOp)
		{
		case .ZExt:
			if (cmpI.mPredicate.IsUnsigned)
				castedTo = ConstantExpr.Trunc(c, srcTy);
		case .SExt:
			if (cmpI.mPredicate.IsSigned)
				castedTo = ConstantExpr.Trunc(c, srcTy);
		case .Trunc:
			Constant cmpConst = null;
			if (Match(cmpI.GetOperand(1), m_Constant(ref cmpConst)) && (cmpConst.mType == srcTy))
			{
				// Here we have the following case:
				//
				//   %cond = cmp iN %x, CmpConst
				//   %tr = trunc iN %x to iK
				//   %narrowsel = select i1 %cond, iK %t, iK C
				//
				// We can always move trunc after select operation:
				//
				//   %cond = cmp iN %x, CmpConst
				//   %widesel = select i1 %cond, iN %x, iN CmpConst
				//   %tr = trunc iN %widesel to iK
				//
				// Note that C could be extended in any way because we don't care about
				// upper bits after truncation. It can't be abs pattern, because it would
				// look like:
				//
				//   select i1 %cond, x, -x.
				//
				// So only min/max pattern could be matched. Such match requires widened C
				// == CmpConst. That is why set widened C = CmpConst, condition trunc
				// CmpConst == C is checked below.
				castedTo = cmpConst;
			}
			else
			{
				let extOp = cmpI.mPredicate.IsSigned ? Opcode.SExt : Opcode.ZExt;
				castedTo = ConstantFolding.ConstantFoldCastOperand(extOp, c, srcTy, dl);
			}
		case .FPTrunc:
			castedTo = ConstantFolding.ConstantFoldCastOperand(.FPExt, c, srcTy, dl);
		case .FPExt:
			castedTo = ConstantFolding.ConstantFoldCastOperand(.FPTrunc, c, srcTy, dl);
		case .FPToUI:
			castedTo = ConstantFolding.ConstantFoldCastOperand(.UIToFP, c, srcTy, dl);
		case .FPToSI:
			castedTo = ConstantFolding.ConstantFoldCastOperand(.SIToFP, c, srcTy, dl);
		case .UIToFP:
			castedTo = ConstantFolding.ConstantFoldCastOperand(.FPToUI, c, srcTy, dl);
		case .SIToFP:
			castedTo = ConstantFolding.ConstantFoldCastOperand(.FPToSI, c, srcTy, dl);
		default:
			break;
		}

		if (castedTo == null)
			return null;

		// Make sure the cast doesn't lose any information.
		let castedBack = ConstantFolding.ConstantFoldCastOperand(*castOp, castedTo, c.mType, dl);
		if ((castedBack != null) && (castedBack != c))
			return null;

		return castedTo;
	}

	/// Helps to match a select pattern in case of a type mismatch.
	///
	/// The function processes the case when type of true and false values of a
	/// select instruction differs from type of the cmp instruction operands because
	/// of a cast instruction. The function checks if it is legal to move the cast
	/// operation after "select". If yes, it returns the new second value of
	/// "select" (with the assumption that cast is moved):
	/// 1. As operand of cast instruction when both values of "select" are same cast
	/// instructions.
	/// 2. As restored constant (by applying reverse cast operation) when the first
	/// value of the "select" is a cast operation and the second value is a
	/// constant. It is implemented in lookThroughCastConst().
	/// 3. As one operand is cast instruction and the other is not. The operands in
	/// sel(cmp) are in different type integer.
	/// NOTE: We return only the new second value because the first value could be
	/// accessed as operand of cast instruction.
	static Value LookThroughCast(CmpInst cmpI, Value v1, Value v2, Opcode* castOp)
	{
		var v2;
		let cast1 = AsCastInst(v1);
		if (cast1 == null)
			return null;

		*castOp = cast1.mOpcode;
		let srcTy = cast1.GetOperand(0).mType;
		if (let cast2 = AsCastInst(v2))
		{
			// If V1 and V2 are both the same cast from the same type, look through V1.
			if (((*castOp) == cast2.mOpcode) && (srcTy == cast2.GetOperand(0).mType))
				return cast2.GetOperand(0);
			return null;
		}

		let c = v2 as Constant;
		if (c != null)
			return LookThroughCastConst(cmpI, srcTy, c, castOp);

		Value castedTo = null;
		if ((*castOp) == .Trunc)
		{
			if (Match(cmpI.GetOperand(1), m_ZExtOrSExt(m_Specific(v2))))
			{
				// Here we have the following case:
				//   %y_ext = sext iK %y to iN
				//   %cond = cmp iN %x, %y_ext
				//   %tr = trunc iN %x to iK
				//   %narrowsel = select i1 %cond, iK %tr, iK %y
				//
				// We can always move trunc after select operation:
				//   %y_ext = sext iK %y to iN
				//   %cond = cmp iN %x, %y_ext
				//   %widesel = select i1 %cond, iN %x, iN %y_ext
				//   %tr = trunc iN %widesel to iK
				castedTo = cmpI.GetOperand(1);
			}
		}

		return castedTo;
	}

	/// Pattern match integer [SU]MIN, [SU]MAX and ABS idioms, returning the kind
	/// and providing the out parameter results if we successfully match.
	///
	/// For ABS/NABS, LHS will be set to the input to the abs idiom. RHS will be
	/// the negation instruction from the idiom.
	///
	/// If CastOp is not nullptr, also match MIN/MAX idioms where the type does
	/// not match that of the original select. If this is the case, the cast
	/// operation (one of Trunc,SExt,Zext) that must be done to transform the
	/// type of LHS and RHS into the type of V is returned in CastOp.
	///
	/// For example:
	///   %1 = icmp slt i32 %a, i32 4
	///   %2 = sext i32 %a to i64
	///   %3 = select i1 %1, i64 %2, i64 4
	///
	/// -> LHS = %a, RHS = i32 4, *CastOp = Instruction::SExt
	///
	public static SelectPatternResult MatchSelectPattern(Value v, ref Value lhs, ref Value rhs, Opcode* castOp = null, int depth = 0)
	{
		if (depth >= cMaxAnalysisRecursionDepth)
			return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);

		var si = AsSelectInst(v);
		if (si == null)
			return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);

		let cmpI = si.GetOperand(0) as CmpInst;
		if (cmpI == null)
			return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);

		let trueVal = si.GetOperand(1);
		let falseVal = si.GetOperand(2);

		return MatchDecomposedSelectPattern(cmpI, trueVal, falseVal, ref lhs, ref rhs, IsFPMathOperator(si) ? si.FastMathFlags :
			FastMathFlags(), castOp, depth);
	}

	/// Determine the pattern that a select with the given compare as its
	/// predicate and given values as its true/false operands would match.
	public static SelectPatternResult MatchDecomposedSelectPattern(CmpInst cmpI, Value trueVal, Value falseVal, ref Value lhs, ref Value rhs,
		FastMathFlags fmf = FastMathFlags(), Opcode* castOp = null, int depth = 0)
	{
		var fmf;
		CmpPredicate pred = cmpI.mPredicate;
		let cmpLHS = cmpI.GetOperand(0);
		let cmpRHS = cmpI.GetOperand(1);
		if (IsFPMathOperator(cmpI) && cmpI.HasNoNaNs)
			fmf.NoNaNs = true;

		// Bail out early.
		if (cmpI.mPredicate.IsEquality)
			return .(SelectPatternFlavor.Unknown, SelectPatternNaNBehavior.NA, false);

		// Deal with type mismatches.
		if ((castOp != null) && (cmpLHS.mType != trueVal.mType))
		{
			if (let c = LookThroughCast(cmpI, trueVal, falseVal, castOp))
			{
				// If this is a potential fmin/fmax with a cast to integer, then ignore
				// -0.0 because there is no corresponding integer value.
				if (((*castOp) == .FPToSI) || ((*castOp) == .FPToUI))
					fmf.NoSignedZeros = true;
				return MatchSelectPattern(pred, fmf, cmpLHS, cmpRHS, ((Instruction)trueVal).GetOperand(0), c, ref lhs, ref rhs, depth);
			}
			if (let c = LookThroughCast(cmpI, falseVal, trueVal, castOp))
			{
				// If this is a potential fmin/fmax with a cast to integer, then ignore
				// -0.0 because there is no corresponding integer value.
				if (((*castOp) == .FPToSI) || ((*castOp) == .FPToUI))
					fmf.NoSignedZeros = true;
				return MatchSelectPattern(pred, fmf, cmpLHS, cmpRHS, c, ((Instruction)falseVal).GetOperand(0), ref lhs, ref rhs, depth);
			}
		}
		return MatchSelectPattern(pred, fmf, cmpLHS, cmpRHS, trueVal, falseVal, ref lhs, ref rhs, depth);
	}

	/// Return the canonical comparison predicate for the specified
	/// minimum/maximum flavor.
	public static CmpPredicate GetMinMaxPred(SelectPatternFlavor spf, bool ordered = false)
	{
		if (spf == .SMin)
			return .ISLT;
		if (spf == .UMin)
			return .IULT;
		if (spf == .SMax)
			return .ISGT;
		if (spf == .UMax)
			return .IUGT;
		if (spf == .FMinNum)
			return ordered ? CmpPredicate.OLT : CmpPredicate.ULT;
		if (spf == .FMaxNum)
			return ordered ? CmpPredicate.OGT : CmpPredicate.UGT;
		Runtime.FatalError("unhandled!");
	}

	/// Convert given `SPF` to equivalent min/max intrinsic.
	/// Caller must ensure `SPF` is an integer min or max pattern.
	public static IntrinsicID GetMinMaxIntrinsic(SelectPatternFlavor spf)
	{
		switch (spf)
		{
		case .UMin:
			return IntrinsicID.Umin;
		case .UMax:
			return IntrinsicID.Umax;
		case .SMin:
			return IntrinsicID.Smin;
		case .SMax:
			return IntrinsicID.Smax;
		default:
			Runtime.FatalError("Unexpected SPF");
		}
	}

	/// Return the inverse minimum/maximum flavor of the specified flavor.
	/// For example, signed minimum is the inverse of signed maximum.
	public static SelectPatternFlavor GetInverseMinMaxFlavor(SelectPatternFlavor spf)
	{
		if (spf == .SMin)
			return .SMax;
		if (spf == .UMin)
			return .UMax;
		if (spf == .SMax)
			return .SMin;
		if (spf == .UMax)
			return .UMin;
		Runtime.FatalError("unhandled!");
	}

	public static IntrinsicID GetInverseMinMaxIntrinsic(IntrinsicID minMaxID)
	{
		switch (minMaxID)
		{
		case .Smax:
			return IntrinsicID.Smin;
		case .Smin:
			return IntrinsicID.Smax;
		case .Umax:
			return IntrinsicID.Umin;
		case .Umin:
			return IntrinsicID.Umax;
		// Please note that next four intrinsics may produce the same result for
		// original and inverted case even if X != Y due to NaN is handled specially.
		case .Maximum:
			return IntrinsicID.Minimum;
		case .Minimum:
			return IntrinsicID.Maximum;
		case .Maxnum:
			return IntrinsicID.Minnum;
		case .Minnum:
			return IntrinsicID.Maxnum;
		case .Maximumnum:
			return IntrinsicID.Minimumnum;
		case .Minimumnum:
			return IntrinsicID.Maximumnum;
		default:
			Runtime.FatalError("Unexpected intrinsic");
		}
	}

	/// Return the minimum or maximum constant value for the specified integer
	/// min/max flavor and type.
	public static APInt GetMinMaxLimit(SelectPatternFlavor spf, int bitWidth)
	{
		switch (spf)
		{
		case .SMax:
			return APInt.SignedMax(bitWidth);
		case .SMin:
			return APInt.SignedMin(bitWidth);
		case .UMax:
			return APInt.AllOnes(bitWidth);
		case .UMin:
			return APInt.Zero(bitWidth);
		default:
			Runtime.FatalError("Unexpected flavor");
		}
	}

	/// Check if the values in \p VL are select instructions that can be converted
	/// to a min or max (vector) intrinsic. Returns the intrinsic ID, if such a
	/// conversion is possible, together with a bool indicating whether all select
	/// conditions are only used by the selects. Otherwise return
	/// Intrinsic::not_intrinsic.
	public static (IntrinsicID, bool) CanConvertToMinOrMaxIntrinsic(Span<Value> vl)
	{
		var vl;
		// Check if VL contains select instructions that can be folded into a min/max
		// vector intrinsic and return the intrinsic if it is possible.
		// TODO: Support floating point min/max.
		bool allCmpSingleUse = true;
		SelectPatternResult selectPattern = default;
		selectPattern.mFlavor = .Unknown;
		if (AllOf(vl, scope [&] (inst) =>
			{
				Value lhs = null;
				Value rhs = null;
				let currentPattern = MatchSelectPattern(inst, ref lhs, ref rhs);
				if (!SelectPatternResult.IsMinOrMax(currentPattern.mFlavor))
					return false;
				if ((selectPattern.mFlavor != .Unknown) && (selectPattern.mFlavor != currentPattern.mFlavor))
					return false;
				selectPattern = currentPattern;
				allCmpSingleUse &= Match(inst, m_Select(m_OneUse(m_Value()), m_Value(), m_Value()));
				return true;
			}))
		{
			switch (selectPattern.mFlavor)
			{
			case .SMin:
				return (.Smin, allCmpSingleUse);
			case .UMin:
				return (.Umin, allCmpSingleUse);
			case .SMax:
				return (.Smax, allCmpSingleUse);
			case .UMax:
				return (.Umax, allCmpSingleUse);
			case .FMaxNum:
				return (.Maxnum, allCmpSingleUse);
			case .FMinNum:
				return (.Minnum, allCmpSingleUse);
			default:
				Runtime.FatalError("unexpected select pattern flavor");
			}
		}
		return (.None, false);
	}

	static bool MatchTwoInputRecurrence(PHINode pn, ref Instruction inst, ref Value init, ref Value otherOp)
	{
		// Handle the case of a simple two-predecessor recurrence PHI.
		// There's a lot more that could theoretically be done here, but
		// this is sufficient to catch some interesting cases.
		// TODO: Expand list -- gep, uadd.sat etc.
		if (pn.NumIncoming != 2)
			return false;

		for (int i = 0; i != 2; i++)
		{
			{
				let operation = pn.GetIncomingValue(i) as Instruction;
				if ((operation != null) && (operation.NumOperands >= 2))
				{
					let lhs = operation.GetOperand(0);
					let rhs = operation.GetOperand(1);
					if ((lhs != pn) && (rhs != pn))
						continue;

					inst = operation;
					init = pn.GetIncomingValue((i == 0) ? 1 : 0);
					otherOp = (lhs == pn) ? rhs : lhs;
					return true;
				}
			}
		}
		return false;
	}

	/// Attempt to match a simple first order recurrence cycle of the form:
	///   %iv = phi Ty [%Start, %Entry], [%Inc, %backedge]
	///   %inc = binop %iv, %step
	/// OR
	///   %iv = phi Ty [%Start, %Entry], [%Inc, %backedge]
	///   %inc = binop %step, %iv
	///
	/// A first order recurrence is a formula with the form: X_n = f(X_(n-1))
	///
	/// A couple of notes on subtleties in that definition:
	/// * The Step does not have to be loop invariant.  In math terms, it can
	///   be a free variable.  We allow recurrences with both constant and
	///   variable coefficients. Callers may wish to filter cases where Step
	///   does not dominate P.
	/// * For non-commutative operators, we will match both forms.  This
	///   results in some odd recurrence structures.  Callers may wish to filter
	///   out recurrences where the phi is not the LHS of the returned operator.
	/// * Because of the structure matched, the caller can assume as a post
	///   condition of the match the presence of a Loop with P's parent as it's
	///   header *except* in unreachable code.  (Dominance decays in unreachable
	///   code.)
	///
	/// NOTE: This is intentional simple.  If you want the ability to analyze
	/// non-trivial loop conditons, see ScalarEvolution instead.
	public static bool MatchSimpleRecurrence(PHINode p, ref Instruction bo, ref Value start, ref Value step)
	{
		// We try to match a recurrence of the form:
		//   %iv = [Start, %entry], [%iv.next, %backedge]
		//   %iv.next = binop %iv, Step
		// Or:
		//   %iv = [Start, %entry], [%iv.next, %backedge]
		//   %iv.next = binop Step, %iv
		Instruction inst = null;
		if (!MatchTwoInputRecurrence(p, ref inst, ref start, ref step))
			return false;
		bo = AsBinaryOperator(inst);
		return bo != null;
	}

	/// Analogous to the above, but starting from the binary operator
	public static bool MatchSimpleRecurrence(Instruction inst, ref PHINode p, ref Value start, ref Value step)
	{
		Instruction bo = null;
		p = inst.GetOperand(0) as PHINode;
		if (p == null)
			p = inst.GetOperand(1) as PHINode;
		return (p != null) && MatchSimpleRecurrence(p, ref bo, ref start, ref step) && (bo == inst);
	}

	/// Attempt to match a simple value-accumulating recurrence of the form:
	///   %llvm.intrinsic.acc = phi Ty [%Init, %Entry], [%llvm.intrinsic, %backedge]
	///   %llvm.intrinsic = call Ty @llvm.intrinsic(%OtherOp, %llvm.intrinsic.acc)
	/// OR
	///   %llvm.intrinsic.acc = phi Ty [%Init, %Entry], [%llvm.intrinsic, %backedge]
	///   %llvm.intrinsic = call Ty @llvm.intrinsic(%llvm.intrinsic.acc, %OtherOp)
	///
	/// The recurrence relation is of kind:
	///   X_0 = %a (initial value),
	///   X_i = call @llvm.binary.intrinsic(X_i-1, %b)
	/// Where %b is not required to be loop-invariant.
	public static bool MatchSimpleBinaryIntrinsicRecurrence(CallBase inst, ref PHINode p, ref Value init, ref Value otherOp)
	{
		// Binary intrinsics only supported for now.
		if ((inst.mNumArgs != 2) || (inst.mType != inst.GetOperand(0).mType) || (inst.mType != inst.GetOperand(1).mType))
			return false;

		CallBase ii = null;
		p = inst.GetOperand(0) as PHINode;
		if (p == null)
			p = inst.GetOperand(1) as PHINode;

		Instruction inst2 = null;

		return (p != null) && MatchTwoInputRecurrence(p, ref inst2, ref init, ref otherOp) && (inst2 == inst);
	}

	/// Return true if "icmp Pred LHS RHS" is always true.
	static bool IsTruePredicate(CmpPredicate pred, Value lhs, Value rhs)
	{
		var lhs;
		var rhs;
		if (pred.IsTrueWhenEqual && (lhs == rhs))
			return true;

		switch (pred)
		{
		case .ISLE:
			APInt c = default;

			// LHS s<= LHS +_{nsw} C   if C >= 0
			// LHS s<= LHS | C         if C >= 0
			if (Match(rhs, m_NSWAdd(m_Specific(lhs), m_APInt(ref c))) || Match(rhs, m_Or(m_Specific(lhs), m_APInt(ref c))))
				return !c.IsNegative;

			// LHS s<= smax(LHS, V) for any V
			if (Match(rhs, m_c_SMax(m_Specific(lhs), m_Value())))
				return true;

			// smin(RHS, V) s<= RHS for any V
			if (Match(lhs, m_c_SMin(m_Specific(rhs), m_Value())))
				return true;

			// Match A to (X +_{nsw} CA) and B to (X +_{nsw} CB)
			Value x = null;
			APInt clhs = default;
			APInt crhs = default;
			if (Match(lhs, m_NSWAddLike(m_Value(ref x), m_APInt(ref clhs))) && Match(rhs, m_NSWAddLike(m_Specific(x), m_APInt(ref crhs))))
				return clhs.SLe(crhs);

			return false;
		case .IULE:
			// LHS u<= LHS +_{nuw} V for any V
			if (Match(rhs, m_c_Add(m_Specific(lhs), m_Value())) && ((User)rhs).HasNoUnsignedWrap)
				return true;

			// LHS u<= LHS | V for any V
			if (Match(rhs, m_c_Or(m_Specific(lhs), m_Value())))
				return true;

			// LHS u<= umax(LHS, V) for any V
			if (Match(rhs, m_c_UMax(m_Specific(lhs), m_Value())))
				return true;

			// RHS >> V u<= RHS for any V
			if (Match(lhs, m_LShr(m_Specific(rhs), m_Value())))
				return true;

			// RHS u/ C_ugt_1 u<= RHS
			APInt c = default;
			if (Match(lhs, m_UDiv(m_Specific(rhs), m_APInt(ref c))) && c.UGt(1))
				return true;

			// RHS & V u<= RHS for any V
			if (Match(lhs, m_c_And(m_Specific(rhs), m_Value())))
				return true;

			// umin(RHS, V) u<= RHS for any V
			if (Match(lhs, m_c_UMin(m_Specific(rhs), m_Value())))
				return true;

			// Match A to (X +_{nuw} CA) and B to (X +_{nuw} CB)
			Value x = null;
			APInt clhs = default;
			APInt crhs = default;
			if (Match(lhs, m_NUWAddLike(m_Value(ref x), m_APInt(ref clhs))) && Match(rhs, m_NUWAddLike(m_Specific(x), m_APInt(ref crhs))))
				return clhs.ULe(crhs);

			return false;
		default:
			return false;
		}
	}

	/// Return true if "icmp Pred BLHS BRHS" is true whenever "icmp Pred
	/// ALHS ARHS" is true.  Otherwise, return std::nullopt.
	static bool? IsImpliedCondOperands(CmpPredicate pred, Value alhs, Value arhs, Value blhs, Value brhs)
	{
		switch (pred)
		{
		case .ISLT, .ISLE:
			if (IsTruePredicate(.ISLE, blhs, alhs) && IsTruePredicate(.ISLE, arhs, brhs))
				return true;
			return null;
		case .ISGT, .ISGE:
			if (IsTruePredicate(.ISLE, alhs, blhs) && IsTruePredicate(.ISLE, brhs, arhs))
				return true;
			return null;
		case .IULT, .IULE:
			if (IsTruePredicate(.IULE, blhs, alhs) && IsTruePredicate(.IULE, arhs, brhs))
				return true;
			return null;
		case .IUGT, .IUGE:
			if (IsTruePredicate(.IULE, alhs, blhs) && IsTruePredicate(.IULE, brhs, arhs))
				return true;
			return null;
		default:
			return null;
		}
	}

	/// Return true if "icmp LPred X, LCR" implies "icmp RPred X, RCR" is true.
	/// Return false if "icmp LPred X, LCR" implies "icmp RPred X, RCR" is false.
	/// Otherwise, return std::nullopt if we can't infer anything.
	static bool? IsImpliedCondCommonOperandWithCR(SameSignPredicate lPred, ConstantRange lcr, SameSignPredicate rPred, ConstantRange rcr)
	{
		var lPred;
		var rPred;
		bool? CrImpliesPred(ConstantRange cr, CmpPredicate pred)
		{
			// If all true values for lhs and true for rhs, lhs implies rhs
			if (cr.Icmp(pred, rcr))
				return true;

			// If there is no overlap, lhs implies not rhs
			if (cr.Icmp(pred.Inverse, rcr))
				return false;

			return null;
		}
		if (let res = CrImpliesPred(ConstantRange.MakeAllowedICmpRegion(lPred, lcr), rPred))
			return res;
		if (lPred.HasSameSign != rPred.HasSameSign)
		{
			lPred = SameSignPredicate(lPred.HasSameSign ? lPred.FlippedSignedness : lPred.DropSameSign());
			rPred = SameSignPredicate(rPred.HasSameSign ? rPred.FlippedSignedness : rPred.DropSameSign());
			return CrImpliesPred(ConstantRange.MakeAllowedICmpRegion(lPred, lcr), rPred);
		}
		return null;
	}

	/// Return true if LHS implies RHS (expanded to its components as "R0 RPred R1")
	/// is true.  Return false if LHS implies RHS is false. Otherwise, return
	/// std::nullopt if we can't infer anything.
	static bool? IsImpliedCondICmps(SameSignPredicate lPred, Value l0, Value l1, SameSignPredicate rPred, Value r0, Value r1, DataLayout dl,
		bool lhsIsTrue)
	{
		var lPred;
		var l0;
		var l1;
		var rPred;
		var r0;
		var r1;
		// The rest of the logic assumes the LHS condition is true.  If that's not the
		// case, invert the predicate to make it so.
		if (!lhsIsTrue)
			lPred = lPred.Inverse;

		// We can have non-canonical operands, so try to normalize any common operand
		// to L0/R0.
		if (l0 == r1)
		{
			Swap!(r0, r1);
			rPred = rPred.Swapped;
		}
		if (r0 == l1)
		{
			Swap!(l0, l1);
			lPred = lPred.Swapped;
		}
		if (l1 == r1)
		{
			// If we have L0 == R0 and L1 == R1, then make L1/R1 the constants.
			if ((l0 != r0) || Match(l0, m_ImmConstant()))
			{
				Swap!(l0, l1);
				lPred = lPred.Swapped;
				Swap!(r0, r1);
				rPred = rPred.Swapped;
			}
		}

		// See if we can infer anything if operand-0 matches and we have at least one
		// constant.
		APInt unused = default;
		if ((l0 == r0) && (Match(l1, m_APInt(ref unused)) || Match(r1, m_APInt(ref unused))))
		{
			// Potential TODO: We could also further use the constant range of L0/R0 to
			// further constraint the constant ranges. At the moment this leads to
			// several regressions related to not transforming `multi_use(A + C0) eq/ne
			// C1` (see discussion: D58633).
			let lcr = ComputeConstantRange(l1, lPred.IsSigned, true, null, null, null, cMaxAnalysisRecursionDepth - 1);
			let rcr = ComputeConstantRange(r1, rPred.IsSigned, true, null, null, null, cMaxAnalysisRecursionDepth - 1);
			// Even if L1/R1 are not both constant, we can still sometimes deduce
			// relationship from a single constant. For example X u> Y implies X != 0.
			if (let r = IsImpliedCondCommonOperandWithCR(lPred, lcr, rPred, rcr))
				return r;
			// If both L1/R1 were exact constant ranges and we didn't get anything
			// here, we won't be able to deduce this.
			if (Match(l1, m_APInt(ref unused)) && Match(r1, m_APInt(ref unused)))
				return null;
		}

		// Can we infer anything when the two compares have matching operands?
		if ((l0 == r0) && (l1 == r1))
			return CmpInst.IsImpliedByMatchingCmp(lPred, rPred);

		// It only really makes sense in the context of signed comparison for "X - Y
		// must be positive if X >= Y and no overflow".
		// Take SGT as an example:  L0:x > L1:y and C >= 0
		//                      ==> R0:(x -nsw y) < R1:(-C) is false
		CmpPredicate signedLPred = lPred.PreferredSignedPredicate;
		if (((signedLPred == .ISGT) || (signedLPred == .ISGE)) && Match(r0, m_NSWSub(m_Specific(l0), m_Specific(l1))))
		{
			if (Match(r1, m_NonPositive()) && (CmpInst.IsImpliedByMatchingCmp(SameSignPredicate(signedLPred), rPred) == false))
				return false;
		}

		// Take SLT as an example:  L0:x < L1:y and C <= 0
		//                      ==> R0:(x -nsw y) < R1:(-C) is true
		if (((signedLPred == .ISLT) || (signedLPred == .ISLE)) && Match(r0, m_NSWSub(m_Specific(l0), m_Specific(l1))))
		{
			if (Match(r1, m_NonNegative()) && (CmpInst.IsImpliedByMatchingCmp(SameSignPredicate(signedLPred), rPred) == true))
				return true;
		}

		// a - b == NonZero -> a != b
		// ptrtoint(a) - ptrtoint(b) == NonZero -> a != b
		APInt l1C = default;
		Value a = null;
		Value b = null;
		if ((lPred == CmpPredicate.IEQ) && rPred.IsEquality && Match(l1, m_APInt(ref l1C)) && (!l1C.IsZero) &&
			Match(l0, m_Sub(m_Value(ref a), m_Value(ref b))) &&
			(((a == r0) && (b == r1)) || ((a == r1) && (b == r0)) ||
			(Match(a, m_PtrToIntOrAddr(m_Specific(r0))) && Match(b, m_PtrToIntOrAddr(m_Specific(r1)))) ||
			(Match(a, m_PtrToIntOrAddr(m_Specific(r1))) && Match(b, m_PtrToIntOrAddr(m_Specific(r0))))))
			return rPred.DropSameSign() == .INE;

		// L0 = R0 = L1 + R1, L0 >=u L1 implies R0 >=u R1, L0 <u L1 implies R0 <u R1
		if ((l0 == r0) && ((lPred == CmpPredicate.IULT) || (lPred == CmpPredicate.IUGE)) &&
			((rPred == CmpPredicate.IULT) || (rPred == CmpPredicate.IUGE)) && Match(l0, m_c_Add(m_Specific(l1), m_Specific(r1))))
			return SameSignPredicate.Matching(lPred, rPred).HasValue;

		if (let p = SameSignPredicate.Matching(lPred, rPred))
			return IsImpliedCondOperands(p, l0, l1, r0, r1);

		return null;
	}

	/// Return true if LHS implies RHS (expanded to its components as "R0 RPred R1")
	/// is true.  Return false if LHS implies RHS is false. Otherwise, return
	/// std::nullopt if we can't infer anything.
	static bool? IsImpliedCondFCmps(CmpPredicate lPred, Value l0, Value l1, CmpPredicate rPred, Value r0, Value r1, DataLayout dl, bool lhsIsTrue)
	{
		var lPred;
		var l0;
		var l1;
		var rPred;
		var r0;
		var r1;
		// The rest of the logic assumes the LHS condition is true.  If that's not the
		// case, invert the predicate to make it so.
		if (!lhsIsTrue)
			lPred = lPred.Inverse;

		// We can have non-canonical operands, so try to normalize any common operand
		// to L0/R0.
		if (l0 == r1)
		{
			Swap!(r0, r1);
			rPred = rPred.Swapped;
		}
		if (r0 == l1)
		{
			Swap!(l0, l1);
			lPred = lPred.Swapped;
		}
		if (l1 == r1)
		{
			// If we have L0 == R0 and L1 == R1, then make L1/R1 the constants.
			if ((l0 != r0) || Match(l0, m_ImmConstant()))
			{
				Swap!(l0, l1);
				lPred = SameSignPredicate(lPred).Swapped;
				Swap!(r0, r1);
				rPred = SameSignPredicate(rPred).Swapped;
			}
		}

		// Can we infer anything when the two compares have matching operands?
		if ((l0 == r0) && (l1 == r1))
		{
			if ((lPred & rPred) == lPred)
				return true;
			if ((lPred & (~rPred)) == lPred)
				return false;
		}

		// See if we can infer anything if operand-0 matches and we have at least one
		// constant.
		APFloat l1C = default;
		APFloat r1C = default;
		if ((l0 == r0) && Match(l1, m_APFloat(ref l1C)) && Match(r1, m_APFloat(ref r1C)))
		{
			if (let domCR = ConstantFPRange.MakeExactFCmpRegion(lPred, l1C))
			{
				if (let impliedCR = ConstantFPRange.MakeExactFCmpRegion(rPred, r1C))
				{
					if (impliedCR.Contains(domCR))
						return true;
				}
				if (let impliedCR = ConstantFPRange.MakeExactFCmpRegion(rPred.Inverse, r1C))
				{
					if (impliedCR.Contains(domCR))
						return false;
				}
			}
		}

		return null;
	}

	/// Return true if LHS implies RHS is true.  Return false if LHS implies RHS is
	/// false.  Otherwise, return std::nullopt if we can't infer anything.  We
	/// expect the RHS to be an icmp and the LHS to be an 'and', 'or', or a 'select'
	/// instruction.
	static bool? IsImpliedCondAndOr(Instruction lhs, SameSignPredicate rhsPred, Value rhsOp0, Value rhsOp1, DataLayout dl, bool lhsIsTrue, int depth)
	{
		// The LHS must be an 'or', 'and', or a 'select' instruction.

		// If the result of an 'or' is false, then we know both legs of the 'or' are
		// false.  Similarly, if the result of an 'and' is true, then we know both
		// legs of the 'and' are true.
		Value alhs = null;
		Value arhs = null;
		if (((!lhsIsTrue) && Match(lhs, m_LogicalOr(m_Value(ref alhs), m_Value(ref arhs)))) ||
			(lhsIsTrue && Match(lhs, m_LogicalAnd(m_Value(ref alhs), m_Value(ref arhs)))))
		{
			// FIXME: Make this non-recursion.
			if (let implication = IsImpliedCondition(alhs, rhsPred, rhsOp0, rhsOp1, dl, lhsIsTrue, depth + 1))
				return implication;
			if (let implication = IsImpliedCondition(arhs, rhsPred, rhsOp0, rhsOp1, dl, lhsIsTrue, depth + 1))
				return implication;
			return null;
		}
		return null;
	}

	public static bool? IsImpliedCondition(Value lhs, SameSignPredicate rhsPred, Value rhsOp0, Value rhsOp1, DataLayout dl, bool lhsIsTrue = true,
		int depth = 0)
	{
		var lhs;
		var lhsIsTrue;
		// Bail out when we hit the limit.
		if (depth == cMaxAnalysisRecursionDepth)
			return null;

		// A mismatch occurs when we compare a scalar cmp to a vector cmp, for
		// example.
		if (rhsOp0.mType.IsVector != lhs.mType.IsVector)
			return null;

		// Match not
		if (Match(lhs, m_Not(m_Value(ref lhs))))
			lhsIsTrue = !lhsIsTrue;

		// Both LHS and RHS are icmps.
		if ((rhsOp0.mType.ScalarType.IsInteger || rhsOp0.mType.ScalarType.IsPointer))
		{
			if (let lhsCmp = AsICmpInst(lhs))
				return IsImpliedCondICmps(lhsCmp.CmpPredicate, lhsCmp.GetOperand(0), lhsCmp.GetOperand(1), rhsPred, rhsOp0, rhsOp1, dl, lhsIsTrue);
			Value v = null;
			if (Match(lhs, m_NUWTrunc(m_Value(ref v))))
				return IsImpliedCondICmps(SameSignPredicate(.INE), v, ConstantInt.Get(v.mType, 0), rhsPred, rhsOp0, rhsOp1, dl, lhsIsTrue);
		}
		else
		{
			if (let lhsCmp = AsFCmpInst(lhs))
				return IsImpliedCondFCmps(lhsCmp.mPredicate, lhsCmp.GetOperand(0), lhsCmp.GetOperand(1), rhsPred, rhsOp0, rhsOp1, dl, lhsIsTrue);
		}

		// The LHS should be an 'or', 'and', or a 'select' instruction.  We expect
		// the RHS to be an icmp.
		// FIXME: Add support for and/or/select on the RHS.
		if (let lhsi = lhs as Instruction)
		{
			if ((lhsi.mOpcode == .And) || (lhsi.mOpcode == .Or) || (lhsi.mOpcode == .Select))
				return IsImpliedCondAndOr(lhsi, rhsPred, rhsOp0, rhsOp1, dl, lhsIsTrue, depth);
		}
		return null;
	}

	/// Return true if RHS is known to be implied true by LHS.  Return false if
	/// RHS is known to be implied false by LHS.  Otherwise, return std::nullopt if
	/// no implication can be made. A & B must be i1 (boolean) values or a vector of
	/// such values. Note that the truth table for implication is the same as <=u on
	/// i1 values (but not
	/// <=s!).  The truth table for both is:
	///    | T | F (B)
	///  T | T | F
	///  F | T | T
	/// (A)
	public static bool? IsImpliedCondition(Value lhs, Value rhs, DataLayout dl, bool lhsIsTrue = true, int depth = 0)
	{
		var rhs;
		// LHS ==> RHS by definition
		if (lhs == rhs)
			return lhsIsTrue;

		// Match not
		bool invertRHS = false;
		if (Match(rhs, m_Not(m_Value(ref rhs))))
		{
			if (lhs == rhs)
				return !lhsIsTrue;
			invertRHS = true;
		}

		if (let rhsCmp = AsICmpInst(rhs))
		{
			if (let implied = IsImpliedCondition(lhs, rhsCmp.CmpPredicate, rhsCmp.GetOperand(0), rhsCmp.GetOperand(1), dl, lhsIsTrue, depth))
				return invertRHS ? !implied : implied;
			return null;
		}
		if (let rhsCmp = AsFCmpInst(rhs))
		{
			if (let implied = IsImpliedCondition(lhs, SameSignPredicate(rhsCmp.mPredicate), rhsCmp.GetOperand(0), rhsCmp.GetOperand(1), dl,
				lhsIsTrue, depth))
				return invertRHS ? !implied : implied;
			return null;
		}

		Value v = null;
		if (Match(rhs, m_NUWTrunc(m_Value(ref v))))
		{
			if (let implied = IsImpliedCondition(lhs, SameSignPredicate(.INE), v, ConstantInt.Get(v.mType, 0), dl, lhsIsTrue, depth))
				return invertRHS ? !implied : implied;
			return null;
		}

		if (depth == cMaxAnalysisRecursionDepth)
			return null;

		// LHS ==> (RHS1 || RHS2) if LHS ==> RHS1 or LHS ==> RHS2
		// LHS ==> !(RHS1 && RHS2) if LHS ==> !RHS1 or LHS ==> !RHS2
		Value rhs1 = null;
		Value rhs2 = null;
		if (Match(rhs, m_LogicalOr(m_Value(ref rhs1), m_Value(ref rhs2))))
		{
			if (let imp = IsImpliedCondition(lhs, rhs1, dl, lhsIsTrue, depth + 1))
			{
				if (imp == true)
					return !invertRHS;
			}
			if (let imp = IsImpliedCondition(lhs, rhs2, dl, lhsIsTrue, depth + 1))
			{
				if (imp == true)
					return !invertRHS;
			}
		}
		if (Match(rhs, m_LogicalAnd(m_Value(ref rhs1), m_Value(ref rhs2))))
		{
			if (let imp = IsImpliedCondition(lhs, rhs1, dl, lhsIsTrue, depth + 1))
			{
				if (imp == false)
					return invertRHS;
			}
			if (let imp = IsImpliedCondition(lhs, rhs2, dl, lhsIsTrue, depth + 1))
			{
				if (imp == false)
					return invertRHS;
			}
		}

		return null;
	}

	// Returns a pair (Condition, ConditionIsTrue), where Condition is a branch
	// condition dominating ContextI or nullptr, if no condition is found.
	static (Value, bool) GetDomPredecessorCondition(Instruction contextI)
	{
		if ((contextI == null) || (contextI.mParent == null))
			return (null, false);

		// TODO: This is a poor/cheap way to determine dominance. Should we use a
		// dominator tree (eg, from a SimplifyQuery) instead?
		let contextBB = contextI.mParent;
		let predBB = contextBB.SinglePredecessor;
		if (predBB == null)
			return (null, false);

		// We need a conditional branch in the predecessor.
		Value predCond = null;
		BasicBlock trueBB = null;
		BasicBlock falseBB = null;
		if (!Match(predBB.Terminator, m_Br(m_Value(ref predCond), ref trueBB, ref falseBB)))
			return (null, false);

		// The branch should get simplified. Don't bother simplifying this condition.
		if (trueBB == falseBB)
			return (null, false);

		// Is this condition implied by the predecessor condition?
		return (predCond, trueBB == contextBB);
	}

	/// Return the boolean condition value in the context of the given instruction
	/// if it is known based on dominating conditions.
	public static bool? IsImpliedByDomCondition(Value cond, Instruction contextI, DataLayout dl)
	{
		let predCond = GetDomPredecessorCondition(contextI);
		if (predCond.0 != null)
			return IsImpliedCondition(predCond.0, cond, dl, predCond.1);
		return null;
	}

	public static bool? IsImpliedByDomCondition(SameSignPredicate pred, Value lhs, Value rhs, Instruction contextI, DataLayout dl)
	{
		let predCond = GetDomPredecessorCondition(contextI);
		if (predCond.0 != null)
			return IsImpliedCondition(predCond.0, pred, lhs, rhs, dl, predCond.1);
		return null;
	}

	static void SetLimitsForBinOp(Instruction bo, ref APInt lower, ref APInt upper, InstrInfoQuery iiq, bool preferSignedRange)
	{
		var bo;
		int width = lower.Width;
		APInt c = default;
		switch (bo.mOpcode)
		{
		case .Sub:
			if (Match(bo.GetOperand(0), m_APInt(ref c)))
			{
				bool hasNSW = iiq.HasNoSignedWrap(bo);
				bool hasNUW = iiq.HasNoUnsignedWrap(bo);

				// If the caller expects a signed compare, then try to use a signed range.
				// Otherwise if both no-wraps are set, use the unsigned range because it
				// is never larger than the signed range. Example:
				// "sub nuw nsw i8 -2, x" is unsigned [0, 254] vs. signed [-128, 126].
				// "sub nuw nsw i8 2, x" is unsigned [0, 2] vs. signed [-125, 127].
				if (preferSignedRange && hasNSW && hasNUW)
					hasNUW = false;

				if (hasNUW)
				{
					// 'sub nuw c, x' produces [0, C].
					upper = c + APInt(c.Width, 1);
				}
				else if (hasNSW)
				{
					if (c.IsNegative)
					{
						// 'sub nsw -C, x' produces [SINT_MIN, -C - SINT_MIN].
						lower = APInt.SignedMin(width);
						upper = c - APInt.SignedMax(width);
					}
					else
					{
						// Note that sub 0, INT_MIN is not NSW. It techically is a signed wrap
						// 'sub nsw C, x' produces [C - SINT_MAX, SINT_MAX].
						lower = c - APInt.SignedMax(width);
						upper = APInt.SignedMin(width);
					}
				}
			}
		case .Add:
			if (Match(bo.GetOperand(1), m_APInt(ref c)) && (!c.IsZero))
			{
				bool hasNSW = iiq.HasNoSignedWrap(bo);
				bool hasNUW = iiq.HasNoUnsignedWrap(bo);

				// If the caller expects a signed compare, then try to use a signed
				// range. Otherwise if both no-wraps are set, use the unsigned range
				// because it is never larger than the signed range. Example: "add nuw
				// nsw i8 X, -2" is unsigned [254,255] vs. signed [-128, 125].
				if (preferSignedRange && hasNSW && hasNUW)
					hasNUW = false;

				if (hasNUW)
				{
					// 'add nuw x, C' produces [C, UINT_MAX].
					lower = c;
				}
				else if (hasNSW)
				{
					if (c.IsNegative)
					{
						// 'add nsw x, -C' produces [SINT_MIN, SINT_MAX - C].
						lower = APInt.SignedMin(width);
						upper = (APInt.SignedMax(width) + c) + APInt((APInt.SignedMax(width) + c).Width, 1);
					}
					else
					{
						// 'add nsw x, +C' produces [SINT_MIN + C, SINT_MAX].
						lower = APInt.SignedMin(width) + c;
						upper = APInt.SignedMax(width) + APInt(APInt.SignedMax(width).Width, 1);
					}
				}
			}
		case .And:
			if (Match(bo.GetOperand(1), m_APInt(ref c)))
			{
				// 'and x, C' produces [0, C].
				upper = c + APInt(c.Width, 1);
			}
			// X & -X is a power of two or zero. So we can cap the value at max power of
			// two.
			if (Match(bo.GetOperand(0), m_Neg(m_Specific(bo.GetOperand(1)))) || Match(bo.GetOperand(1), m_Neg(m_Specific(bo.GetOperand(0)))))
				upper = APInt.SignedMin(width) + APInt(APInt.SignedMin(width).Width, 1);
		case .Or:
			if (Match(bo.GetOperand(1), m_APInt(ref c)))
			{
				// 'or x, C' produces [C, UINT_MAX].
				lower = c;
			}
		case .AShr:
			if (Match(bo.GetOperand(1), m_APInt(ref c)) && c.ULt((uint64)width))
			{
				// 'ashr x, C' produces [INT_MIN >> C, INT_MAX >> C].
				lower = APInt.SignedMin(width).AShr(c);
				upper = APInt.SignedMax(width).AShr(c) + APInt(APInt.SignedMax(width).AShr(c).Width, 1);
			}
			else if (Match(bo.GetOperand(0), m_APInt(ref c)))
			{
				int shiftAmount = width - 1;
				if ((!c.IsZero) && iiq.IsExact(bo))
					shiftAmount = c.CountTrailingZeros();
				if (c.IsNegative)
				{
					// 'ashr C, x' produces [C, C >> (Width-1)]
					lower = c;
					upper = c.AShr(shiftAmount) + APInt(c.AShr(shiftAmount).Width, 1);
				}
				else
				{
					// 'ashr C, x' produces [C >> (Width-1), C]
					lower = c.AShr(shiftAmount);
					upper = c + APInt(c.Width, 1);
				}
			}
		case .LShr:
			if (Match(bo.GetOperand(1), m_APInt(ref c)) && c.ULt((uint64)width))
			{
				// 'lshr x, C' produces [0, UINT_MAX >> C].
				upper = APInt.AllOnes(width).LShr(c) + APInt(APInt.AllOnes(width).LShr(c).Width, 1);
			}
			else if (Match(bo.GetOperand(0), m_APInt(ref c)))
			{
				// 'lshr C, x' produces [C >> (Width-1), C].
				int shiftAmount = width - 1;
				if ((!c.IsZero) && iiq.IsExact(bo))
					shiftAmount = c.CountTrailingZeros();
				lower = c.LShr(shiftAmount);
				upper = c + APInt(c.Width, 1);
			}
		case .Shl:
			if (Match(bo.GetOperand(0), m_APInt(ref c)))
			{
				if (iiq.HasNoUnsignedWrap(bo))
				{
					// 'shl nuw C, x' produces [C, C << CLZ(C)]
					lower = c;
					upper = lower.Shl(lower.CountLeadingZeros()) + APInt(lower.Shl(lower.CountLeadingZeros()).Width, 1);
				}
				else if (bo.HasNoSignedWrap)
				{
					// TODO: What if both nuw+nsw?
					if (c.IsNegative)
					{
						// 'shl nsw C, x' produces [C << CLO(C)-1, C]
						int shiftAmount = c.CountLeadingOnes() - 1;
						lower = c.Shl(shiftAmount);
						upper = c + APInt(c.Width, 1);
					}
					else
					{
						// 'shl nsw C, x' produces [C, C << CLZ(C)-1]
						int shiftAmount = c.CountLeadingZeros() - 1;
						lower = c;
						upper = c.Shl(shiftAmount) + APInt(c.Shl(shiftAmount).Width, 1);
					}
				}
				else
				{
					// If lowbit is set, value can never be zero.
					if (c[0])
						lower = APInt.OneBit(width, 0);
					// If we are shifting a constant the largest it can be is if the longest
					// sequence of consecutive ones is shifted to the highbits (breaking
					// ties for which sequence is higher). At the moment we take a liberal
					// upper bound on this by just popcounting the constant.
					// TODO: There may be a bitwise trick for it longest/highest
					// consecutative sequence of ones (naive method is O(Width) loop).
					upper = APInt.HighBitsSet(width, c.PopCount()) + APInt(APInt.HighBitsSet(width, c.PopCount()).Width, 1);
				}
			}
			else if (Match(bo.GetOperand(1), m_APInt(ref c)) && c.ULt((uint64)width))
				upper = APInt.BitsSet(width, (int)c.ZExtValue, width) + APInt(APInt.BitsSet(width, (int)c.ZExtValue, width).Width, 1);
		case .SDiv:
			if (Match(bo.GetOperand(1), m_APInt(ref c)))
			{
				let intMin = APInt.SignedMin(width);
				let intMax = APInt.SignedMax(width);
				if (c.IsAllOnes)
				{
					// 'sdiv x, -1' produces [INT_MIN + 1, INT_MAX]
					//    where C != -1 and C != 0 and C != 1
					lower = intMin + APInt(intMin.Width, 1);
					upper = intMax + APInt(intMax.Width, 1);
				}
				else if (c.CountLeadingZeros() < (width - 1))
				{
					// 'sdiv x, C' produces [INT_MIN / C, INT_MAX / C]
					//    where C != -1 and C != 0 and C != 1
					lower = intMin.SDiv(c);
					upper = intMax.SDiv(c);
					if (lower.SGt(upper))
						Swap!(lower, upper);
					upper = upper + APInt(upper.Width, 1);
				}
			}
			else if (Match(bo.GetOperand(0), m_APInt(ref c)))
			{
				if (c.IsSignedMin)
				{
					// 'sdiv INT_MIN, x' produces [INT_MIN, INT_MIN / -2].
					lower = c;
					upper = lower.LShr(1) + APInt(lower.LShr(1).Width, 1);
				}
				else
				{
					// 'sdiv C, x' produces [-|C|, |C|].
					upper = c.Abs() + APInt(c.Abs().Width, 1);
					lower = (-upper) + APInt((-upper).Width, 1);
				}
			}
		case .UDiv:
			if (Match(bo.GetOperand(1), m_APInt(ref c)) && (!c.IsZero))
			{
				// 'udiv x, C' produces [0, UINT_MAX / C].
				upper = APInt.AllOnes(width).UDiv(c) + APInt(APInt.AllOnes(width).UDiv(c).Width, 1);
			}
			else if (Match(bo.GetOperand(0), m_APInt(ref c)))
			{
				// 'udiv C, x' produces [0, C].
				upper = c + APInt(c.Width, 1);
			}
		case .SRem:
			if (Match(bo.GetOperand(1), m_APInt(ref c)))
			{
				// 'srem x, C' produces (-|C|, |C|).
				upper = c.Abs();
				lower = (-upper) + APInt((-upper).Width, 1);
			}
			else if (Match(bo.GetOperand(0), m_APInt(ref c)))
			{
				if (c.IsNegative)
				{
					// 'srem -|C|, x' produces [-|C|, 0].
					upper = APInt.One(c.Width);
					lower = c;
				}
				else
				{
					// 'srem |C|, x' produces [0, |C|].
					upper = c + APInt(c.Width, 1);
				}
			}
		case .URem:
			if (Match(bo.GetOperand(1), m_APInt(ref c)))
			{
				// 'urem x, C' produces [0, C).
				upper = c;
			}
			else if (Match(bo.GetOperand(0), m_APInt(ref c)))
			{
				// 'urem C, x' produces [0, C].
				upper = c + APInt(c.Width, 1);
			}
		default:
			break;
		}
	}

	static ConstantRange GetRangeForIntrinsic(CallBase ii, bool useInstrInfo)
	{
		int width = ii.mType.ScalarSizeInBits;
		APInt c = default;
		switch (ii.IntrinsicID)
		{
		case .Ctlz, .Cttz:
			var upper = APInt(width, (uint64)width);
			if ((!useInstrInfo) || (!Match(ii.GetOperand(1), m_One())))
				upper += APInt(upper.Width, 1);
			// Maximum of set/clear bits is the bit width.
			return ConstantRange.GetNonEmpty(APInt.Zero(width), upper);
		case .Ctpop:
			// Maximum of set/clear bits is the bit width.
			return ConstantRange.GetNonEmpty(APInt.Zero(width), APInt(width, (uint64)width) + APInt(APInt(width, (uint64)width).Width, 1));
		case .UaddSat:
			// uadd.sat(x, C) produces [C, UINT_MAX].
			if (Match(ii.GetOperand(0), m_APInt(ref c)) || Match(ii.GetOperand(1), m_APInt(ref c)))
				return ConstantRange.GetNonEmpty(c, APInt.Zero(width));
		case .SaddSat:
			if (Match(ii.GetOperand(0), m_APInt(ref c)) || Match(ii.GetOperand(1), m_APInt(ref c)))
			{
				if (c.IsNegative)
				{
					// sadd.sat(x, -C) produces [SINT_MIN, SINT_MAX + (-C)].
					return ConstantRange.GetNonEmpty(APInt.SignedMin(width),
						(APInt.SignedMax(width) + c) + APInt((APInt.SignedMax(width) + c).Width, 1));
				}

				// sadd.sat(x, +C) produces [SINT_MIN + C, SINT_MAX].
				return ConstantRange.GetNonEmpty(APInt.SignedMin(width) + c, APInt.SignedMax(width) + APInt(APInt.SignedMax(width).Width, 1));
			}
		case .UsubSat:
			// usub.sat(C, x) produces [0, C].
			if (Match(ii.GetOperand(0), m_APInt(ref c)))
				return ConstantRange.GetNonEmpty(APInt.Zero(width), c + APInt(c.Width, 1));

			// usub.sat(x, C) produces [0, UINT_MAX - C].
			if (Match(ii.GetOperand(1), m_APInt(ref c)))
				return ConstantRange.GetNonEmpty(APInt.Zero(width), (APInt.AllOnes(width) - c) + APInt((APInt.AllOnes(width) - c).Width, 1));
		case .SsubSat:
			if (Match(ii.GetOperand(0), m_APInt(ref c)))
			{
				if (c.IsNegative)
				{
					// ssub.sat(-C, x) produces [SINT_MIN, -SINT_MIN + (-C)].
					return ConstantRange.GetNonEmpty(APInt.SignedMin(width),
						(c - APInt.SignedMin(width)) + APInt((c - APInt.SignedMin(width)).Width, 1));
				}

				// ssub.sat(+C, x) produces [-SINT_MAX + C, SINT_MAX].
				return ConstantRange.GetNonEmpty(c - APInt.SignedMax(width), APInt.SignedMax(width) + APInt(APInt.SignedMax(width).Width, 1));
			}
			else if (Match(ii.GetOperand(1), m_APInt(ref c)))
			{
				if (c.IsNegative)
				{
					// ssub.sat(x, -C) produces [SINT_MIN - (-C), SINT_MAX]:
					return ConstantRange.GetNonEmpty(APInt.SignedMin(width) - c, APInt.SignedMax(width) + APInt(APInt.SignedMax(width).Width, 1));
				}

				// ssub.sat(x, +C) produces [SINT_MIN, SINT_MAX - C].
				return ConstantRange.GetNonEmpty(APInt.SignedMin(width), (APInt.SignedMax(width) - c) + APInt((APInt.SignedMax(width) - c).Width, 1));
			}
		case .Umin, .Umax, .Smin, .Smax:
			if ((!Match(ii.GetOperand(0), m_APInt(ref c))) && (!Match(ii.GetOperand(1), m_APInt(ref c))))
				break;

			switch (ii.IntrinsicID)
			{
			case .Umin:
				return ConstantRange.GetNonEmpty(APInt.Zero(width), c + APInt(c.Width, 1));
			case .Umax:
				return ConstantRange.GetNonEmpty(c, APInt.Zero(width));
			case .Smin:
				return ConstantRange.GetNonEmpty(APInt.SignedMin(width), c + APInt(c.Width, 1));
			case .Smax:
				return ConstantRange.GetNonEmpty(c, APInt.SignedMax(width) + APInt(APInt.SignedMax(width).Width, 1));
			default:
				Runtime.FatalError("Must be min/max intrinsic");
			}
		case .Abs:
			// If abs of SIGNED_MIN is poison, then the result is [0..SIGNED_MAX],
			// otherwise it is [0..SIGNED_MIN], as -SIGNED_MIN == SIGNED_MIN.
			if (Match(ii.GetOperand(1), m_One()))
				return ConstantRange.GetNonEmpty(APInt.Zero(width), APInt.SignedMax(width) + APInt(APInt.SignedMax(width).Width, 1));

			return ConstantRange.GetNonEmpty(APInt.Zero(width), APInt.SignedMin(width) + APInt(APInt.SignedMin(width).Width, 1));
		case .Vscale:
			if ((ii.mParent == null) || (ii.Func == null))
				break;
			return GetVScaleRange(ii.Func, width);
		default:
			break;
		}

		return ConstantRange.GetFull(width);
	}

	static ConstantRange GetRangeForSelectPattern(Instruction si, InstrInfoQuery iiq)
	{
		var si;
		int bitWidth = si.mType.ScalarSizeInBits;
		Value lhs = null;
		Value rhs = null;
		let r = MatchSelectPattern(si, ref lhs, ref rhs);
		if (r.mFlavor == .Unknown)
			return ConstantRange.GetFull(bitWidth);

		if (r.mFlavor == .Abs)
		{
			// If the negation part of the abs (in RHS) has the NSW flag,
			// then the result of abs(X) is [0..SIGNED_MAX],
			// otherwise it is [0..SIGNED_MIN], as -SIGNED_MIN == SIGNED_MIN.
			if (Match(rhs, m_Neg(m_Specific(lhs))) && iiq.HasNoSignedWrap((Instruction)rhs))
				return ConstantRange.GetNonEmpty(APInt.Zero(bitWidth), APInt.SignedMax(bitWidth) + APInt(APInt.SignedMax(bitWidth).Width, 1));

			return ConstantRange.GetNonEmpty(APInt.Zero(bitWidth), APInt.SignedMin(bitWidth) + APInt(APInt.SignedMin(bitWidth).Width, 1));
		}

		if (r.mFlavor == .NAbs)
		{
			// The result of -abs(X) is <= 0.
			return ConstantRange.GetNonEmpty(APInt.SignedMin(bitWidth), APInt(bitWidth, 1));
		}

		APInt c = default;
		if ((!Match(lhs, m_APInt(ref c))) && (!Match(rhs, m_APInt(ref c))))
			return ConstantRange.GetFull(bitWidth);

		switch (r.mFlavor)
		{
		case .UMin:
			return ConstantRange.GetNonEmpty(APInt.Zero(bitWidth), c + APInt(c.Width, 1));
		case .UMax:
			return ConstantRange.GetNonEmpty(c, APInt.Zero(bitWidth));
		case .SMin:
			return ConstantRange.GetNonEmpty(APInt.SignedMin(bitWidth), c + APInt(c.Width, 1));
		case .SMax:
			return ConstantRange.GetNonEmpty(c, APInt.SignedMax(bitWidth) + APInt(APInt.SignedMax(bitWidth).Width, 1));
		default:
			return ConstantRange.GetFull(bitWidth);
		}
	}

	static void SetLimitForFPToI(Instruction inst, ref APInt lower, ref APInt upper)
	{
		// The maximum representable value of a half is 65504. For floats the maximum
		// value is 3.4e38 which requires roughly 129 bits.
		int bitWidth = inst.mType.ScalarSizeInBits;
		if (!(inst.GetOperand(0).mType.ScalarType.mKind == .Half))
			return;
		if (IsFPToSIInst(inst) && (bitWidth >= 17))
		{
			lower = APInt(bitWidth, (uint64)(-65504), true);
			upper = APInt(bitWidth, 65505);
		}

		if (IsFPToUIInst(inst) && (bitWidth >= 16))
		{
			// For a fptoui the lower limit is left as 0.
			upper = APInt(bitWidth, 65505);
		}
	}

	/// Determine the possible constant range of an integer or vector of integer
	/// value. This is intended as a cheap, non-recursive check.
	public static ConstantRange ComputeConstantRange(Value v, bool forSigned, bool useInstrInfo = true, AssumptionCache ac = null,
		Instruction ctxI = null, DominatorTree dt = null, int depth = 0)
	{
		var ac;

		if (depth == cMaxAnalysisRecursionDepth)
			return ConstantRange.GetFull(v.mType.ScalarSizeInBits);

		if (let c = v as Constant)
			return c.ToConstantRange();

		int bitWidth = v.mType.ScalarSizeInBits;
		let iiq = InstrInfoQuery(useInstrInfo);
		var cr = ConstantRange.GetFull(bitWidth);
		if (let bo = AsBinaryOperator(v))
		{
			var lower = APInt(bitWidth, 0);
			var upper = APInt(bitWidth, 0);
			// TODO: Return ConstantRange.
			SetLimitsForBinOp(bo, ref lower, ref upper, iiq, forSigned);
			cr = ConstantRange.GetNonEmpty(lower, upper);
		}
		else if (let ii = AsIntrinsicInst(v))
			cr = GetRangeForIntrinsic(ii, useInstrInfo);
		else if (let si = AsSelectInst(v))
		{
			let crTrue = ComputeConstantRange(si.GetOperand(1), forSigned, useInstrInfo, ac, ctxI, dt, depth + 1);
			let crFalse = ComputeConstantRange(si.GetOperand(2), forSigned, useInstrInfo, ac, ctxI, dt, depth + 1);
			cr = crTrue.UnionWith(crFalse);
			cr = cr.IntersectWith(GetRangeForSelectPattern(si, iiq));
		}
		else if (IsFPToUIInst(v) || IsFPToSIInst(v))
		{
			var lower = APInt(bitWidth, 0);
			var upper = APInt(bitWidth, 0);
			// TODO: Return ConstantRange.
			SetLimitForFPToI((Instruction)v, ref lower, ref upper);
			cr = ConstantRange.GetNonEmpty(lower, upper);
		}
		else if (let a = v as Argument)
		{
			if (let range = a.Range)
				cr = range;
		}

		if (let inst = v as Instruction)
		{
			if (let range = iiq.GetMetadata(inst, (int)MDKind.Range))
				cr = cr.IntersectWith(ConstantRange.GetConstantRangeFromMetadata(range));

			if (let cb = v as CallBase)
			{
				if (let range = cb.Range)
					cr = cr.IntersectWith(range);
			}
		}

		if ((ctxI != null) && (ac != null))
		{
			// Try to restrict the range based on information from assumptions.
			for (var assumeVH in ac.AssumptionsFor(v))
			{
				if (assumeVH.mAssume == null)
					continue;
				let inst = assumeVH.mAssume;

				if (!IsValidAssumeForContext(inst, ctxI, dt))
					continue;
				let arg = inst.GetOperand(0);
				let cmp = AsICmpInst(arg);
				// Currently we just use information from comparisons.
				if ((cmp == null) || (cmp.GetOperand(0) != v))
					continue;
				// TODO: Set "ForSigned" parameter via Cmp->isSigned()?
				let rhs = ComputeConstantRange(cmp.GetOperand(1), false, useInstrInfo, ac, inst, dt, depth + 1);
				cr = cr.IntersectWith(ConstantRange.MakeAllowedICmpRegion(cmp.mPredicate, rhs));
			}
		}

		return cr;
	}

	static void AddValueAffectedByCondition(Value v, delegate void(Value a0) insertAffected)
	{
		if ((v is Argument) || (v is GlobalValue))
			insertAffected(v);
		else if (let inst = v as Instruction)
		{
			insertAffected(v);

			// Peek through unary operators to find the source of the condition.
			Value op = null;
			if (Match(inst, m_CombineOr(m_PtrToIntOrAddr(m_Value(ref op)), m_Trunc(m_Value(ref op)))))
			{
				if ((op is Instruction) || (op is Argument))
					insertAffected(op);
			}
		}
	}

	/// Call \p InsertAffected on all Values whose known bits / value may be
	/// affected by the condition \p Cond. Used by AssumptionCache and
	/// DomConditionCache.
	public static void FindValuesAffectedByCondition(Value cond, bool isAssume, delegate void(Value a0) insertAffected)
	{
		void AddAffected(Value v)
		{
			AddValueAffectedByCondition(v, insertAffected);
		}

		void AddCmpOperands(Value lhs, Value rhs)
		{
			if (isAssume)
			{
				AddAffected(lhs);
				AddAffected(rhs);
			}
			else if (Match(rhs, m_Constant()))
				AddAffected(lhs);
		}

		let worklist = scope List<Value>();
		let visited = scope HashSet<Value>();
		worklist.Add(cond);
		while (!worklist.IsEmpty)
		{
			let v = worklist.PopBack();
			if (!visited.Add(v))
				continue;

			SameSignPredicate pred = .();
			Value a = null;
			Value b = null;
			Value x = null;

			if (isAssume)
			{
				AddAffected(v);
				if (Match(v, m_Not(m_Value(ref x))))
					AddAffected(x);
			}

			if (Match(v, m_LogicalOp(m_Value(ref a), m_Value(ref b))))
			{
				// assume(A && B) is split to -> assume(A); assume(B);
				// assume(!(A || B)) is split to -> assume(!A); assume(!B);
				// Finally, assume(A || B) / assume(!(A && B)) generally don't provide
				// enough information to be worth handling (intersection of information as
				// opposed to union).
				if (!isAssume)
				{
					worklist.Add(a);
					worklist.Add(b);
				}
			}
			else if (Match(v, m_ICmp(ref pred, m_Value(ref a), m_Value(ref b))))
			{
				bool hasRHSC = Match(b, m_ConstantInt());
				if (pred.IsEquality)
				{
					AddAffected(a);
					if (isAssume)
						AddAffected(b);
					if (hasRHSC)
					{
						Value y = null;
						// (X << C) or (X >>_s C) or (X >>_u C).
						if (Match(a, m_Shift(m_Value(ref x), m_ConstantInt())))
							AddAffected(x);
						else if (Match(a, m_And(m_Value(ref x), m_Value(ref y))) || Match(a, m_Or(m_Value(ref x), m_Value(ref y))))
						{
							// (X & C) or (X | C).
							AddAffected(x);
							AddAffected(y);
						}
						else if (Match(a, m_Sub(m_Value(ref x), m_Value(ref y))))
						{
							// X - Y
							AddAffected(x);
							AddAffected(y);
						}
					}
				}
				else
				{
					AddCmpOperands(a, b);
					if (hasRHSC)
					{
						// Handle (A + C1) u< C2, which is the canonical form of
						// A > C3 && A < C4.
						if (Match(a, m_AddLike(m_Value(ref x), m_ConstantInt())))
							AddAffected(x);

						if (pred.IsUnsigned)
						{
							Value y = null;
							// X & Y u> C    -> X >u C && Y >u C
							// X | Y u< C    -> X u< C && Y u< C
							// X nuw+ Y u< C -> X u< C && Y u< C
							if (Match(a, m_And(m_Value(ref x), m_Value(ref y))) || Match(a, m_Or(m_Value(ref x), m_Value(ref y))) ||
								Match(a, m_NUWAdd(m_Value(ref x), m_Value(ref y))))
							{
								AddAffected(x);
								AddAffected(y);
							}
							// X nuw- Y u> C -> X u> C
							if (Match(a, m_NUWSub(m_Value(ref x), m_Value())))
								AddAffected(x);
						}
					}

					// Handle icmp slt/sgt (bitcast X to int), 0/-1, which is supported
					// by computeKnownFPClass().
					if (Match(a, m_ElementWiseBitCast(m_Value(ref x))))
					{
						if ((pred == CmpPredicate.ISLT) && Match(b, m_Zero()))
							insertAffected(x);
						else if ((pred == CmpPredicate.ISGT) && Match(b, m_AllOnes()))
							insertAffected(x);
					}
				}

				if (hasRHSC && Match(a, m_Intrinsic(.Ctpop, m_Value(ref x))))
					AddAffected(x);
			}
			else if (Match(v, m_FCmp(ref pred, m_Value(ref a), m_Value(ref b))))
			{
				AddCmpOperands(a, b);

				// fcmp fneg(x), y
				// fcmp fabs(x), y
				// fcmp fneg(fabs(x)), y
				if (Match(a, m_FNeg(m_Value(ref a))))
					AddAffected(a);
				if (Match(a, m_FAbs(m_Value(ref a))))
					AddAffected(a);
			}
			else if (Match(v, m_Intrinsic(.IsFpclass, m_Value(ref a), m_Value())))
			{
				// Handle patterns that computeKnownFPClass() support.
				AddAffected(a);
			}
			else if ((!isAssume) && Match(v, m_Trunc(m_Value(ref x))))
			{
				// Assume is checked here as X is already added above for assumes in
				// addValueAffectedByCondition
				AddAffected(x);
			}
			else if ((!isAssume) && Match(v, m_Not(m_Value(ref x))))
			{
				// Assume is checked here to avoid issues with ephemeral values
				worklist.Add(x);
			}
		}
	}

	public static Value StripNullTest(Value v)
	{
		// (X >> C) or/add (X & mask(C) != 0)
		if (let bo = AsBinaryOperator(v))
		{
			if ((bo.mOpcode == .Add) || (bo.mOpcode == .Or))
			{
				Value x = null;
				APInt c1 = default;
				APInt c2 = default;
				if (Match(bo, m_c_BinOp(m_LShr(m_Value(ref x), m_APInt(ref c1)),
					m_ZExt(m_SpecificICmp(SameSignPredicate(.INE), m_And(m_Deferred(ref x), m_LowBitMask(ref c2)), m_Zero())))) &&
					(((uint64)c2.PopCount()) == c1.ZExtValue))
					return x;
			}
		}
		return null;
	}

	/// Enumerates all possible immediate values of V and inserts them into the set
	/// \p Constants. If \p AllowUndefOrPoison is false, it fails when V may contain
	/// undef/poison elements. Returns true if the result is complete. Otherwise,
	/// the result is incomplete (more than MaxCount values).
	/// NOTE: The constant values are not distinct.
	public static bool CollectPossibleValues(Value v, HashSet<Constant> constants, int maxCount, bool allowUndefOrPoison = true)
	{
		let visited = scope HashSet<Instruction>();
		let worklist = scope List<Instruction>();
		bool Push(Value v)
		{
			Constant c = null;
			if (Match((Value)v, m_ImmConstant(ref c)))
			{
				if ((!allowUndefOrPoison) && (!IsGuaranteedNotToBeUndefOrPoison(c)))
					return false;
				// Check existence first to avoid unnecessary allocations.
				if (constants.Contains(c))
					return true;
				if (constants.Count == maxCount)
					return false;
				constants.Add(c);
				return true;
			}

			if (let inst = v as Instruction)
			{
				if (visited.Add(inst))
					worklist.Add(inst);
				return true;
			}
			return false;
		}
		if (!Push(v))
			return false;
		while (!worklist.IsEmpty)
		{
			let curInst = worklist.PopBack();
			switch (curInst.mOpcode)
			{
			case .Select:
				if (!Push(curInst.GetOperand(1)))
					return false;
				if (!Push(curInst.GetOperand(2)))
					return false;
			case .PHI:
				for (let incomingValue in ((PHINode)curInst).IncomingValues)
				{
					// Fast path for recurrence PHI.
					if (incomingValue == curInst)
						continue;
					if (!Push(incomingValue))
						return false;
				}
			default:
				return false;
			}
		}
		return true;
	}
}
