// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/CmpInstAnalysis.cpp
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

/// A comparison written as (mX & mMask) compared by equality with mC.
struct DecomposedBitTest
{
	public Value mX;
	public CmpPredicate mPred;
	public APInt mMask;
	public APInt mC;

	public this(Value x, CmpPredicate pred, APInt mask, APInt c)
	{
		mX = x;
		mPred = pred;
		mMask = mask;
		mC = c;
	}
}

static class CmpInstAnalysis
{
	/// The predicates of floating-point comparisons are bit sets of the outcomes unordered, less, greater and equal.
	public static int GetFCmpCode(CmpPredicate predicate) => (int)predicate;

	/// Encode a icmp predicate into a three bit mask. These bits are carefully
	/// arranged to allow folding of expressions such as:
	///
	///      (A < B) | (A > B) --> (A != B)
	///
	/// Note that this is only valid if the first and second predicates have the
	/// same sign. It is illegal to do: (A u< B) | (A s> B)
	///
	/// Three bits are used to represent the condition, as follows:
	///   0  A > B
	///   1  A == B
	///   2  A < B
	///
	/// <=>  Value  Definition
	/// 000     0   Always false
	/// 001     1   A >  B
	/// 010     2   A == B
	/// 011     3   A >= B
	/// 100     4   A <  B
	/// 101     5   A != B
	/// 110     6   A <= B
	/// 111     7   Always true
	///
	public static int GetICmpCode(CmpPredicate pred)
	{
		switch (pred)
		{
		// False -> 0
		case .IUGT:
			return 1;
		// 001
		case .ISGT:
			return 1;
		// 001
		case .IEQ:
			return 2;
		// 010
		case .IUGE:
			return 3;
		// 011
		case .ISGE:
			return 3;
		// 011
		case .IULT:
			return 4;
		// 100
		case .ISLT:
			return 4;
		// 100
		case .INE:
			return 5;
		// 101
		case .IULE:
			return 6;
		// 110
		case .ISLE:
			return 6;
		// 110
		// True -> 7
		default:
			Runtime.FatalError("Invalid ICmp predicate!");
		}
	}

	/// This is the complement of getICmpCode. It turns a predicate code into
	/// either a constant true or false or the predicate for a new ICmp.
	/// The sign is passed in to determine which kind of predicate to use in the
	/// new ICmp instruction.
	/// Non-NULL return value will be a true or false constant.
	/// NULL return means a new ICmp is needed. The predicate is output in Pred.
	public static Constant GetPredForICmpCode(int code, bool sign, IRType opTy, ref CmpPredicate pred)
	{
		switch (code)
		{
		case 0:
			// False.
			return ConstantInt.Get(CmpInst.ResultType(opTy), 0);
		case 1:
			pred = sign ? CmpPredicate.ISGT : CmpPredicate.IUGT;
		case 2:
			pred = .IEQ;
		case 3:
			pred = sign ? CmpPredicate.ISGE : CmpPredicate.IUGE;
		case 4:
			pred = sign ? CmpPredicate.ISLT : CmpPredicate.IULT;
		case 5:
			pred = .INE;
		case 6:
			pred = sign ? CmpPredicate.ISLE : CmpPredicate.IULE;
		case 7:
			// True.
			return ConstantInt.Get(CmpInst.ResultType(opTy), 1);
		default:
			Runtime.FatalError("Illegal ICmp code!");
		}
		return null;
	}

	/// Return true if both predicates match sign or if at least one of them is an
	/// equality comparison (which is signless).
	public static bool PredicatesFoldable(CmpPredicate p1, CmpPredicate p2)
	{
		return (p1.IsSigned == p2.IsSigned) || (p1.IsSigned && p2.IsEquality) || (p2.IsSigned && p1.IsEquality);
	}

	/// This is the complement of getFCmpCode. It turns a predicate code into
	/// either a constant true or false or the predicate for a new FCmp.
	/// Non-NULL return value will be a true or false constant.
	/// NULL return means a new ICmp is needed. The predicate is output in Pred.
	public static Constant GetPredForFCmpCode(int code, IRType opTy, ref CmpPredicate pred)
	{
		pred = (CmpPredicate)code;
		if (pred == .FFalse)
			return ConstantInt.Get(CmpInst.ResultType(opTy), 0);
		if (pred == .FTrue)
			return ConstantInt.Get(CmpInst.ResultType(opTy), 1);
		return null;
	}

	/// Decompose an icmp into the form ((X & Mask) pred C) if possible.
	/// Unless \p AllowNonZeroC is true, C will always be 0. If \p
	/// DecomposeAnd is specified, then, for equality predicates, this will
	/// decompose bitmasking via `and`.
	public static DecomposedBitTest? DecomposeBitTestICmp(Value lhs, Value rhs, CmpPredicate pred, bool lookThroughTrunc = true,
		bool allowNonZeroC = false, bool decomposeAnd = false)
	{
		var lhs;
		var pred;

		APInt origC = default;
		if ((pred.IsEquality && (!decomposeAnd)) || (!Match(rhs, m_APIntAllowPoison(ref origC))))
			return null;

		bool inverted = false;
		if (pred.IsGT || pred.IsGE)
		{
			inverted = true;
			pred = pred.Inverse;
		}

		var c = origC;
		if (pred.IsLE)
		{
			if (pred.IsSigned ? c.IsSignedMax : c.IsAllOnes)
				return null;
			c++;
			pred = pred.Strict;
		}

		DecomposedBitTest result = default;
		switch (pred)
		{
		case .ISLT:
			// X < 0 is equivalent to (X & SignMask) != 0.
			if (c.IsZero)
			{
				result.mMask = APInt.SignedMin(c.Width);
				result.mC = APInt.Zero(c.Width);
				result.mPred = .INE;
				break;
			}

			let flippedSign = c ^ APInt.SignedMin(c.Width);
			if (flippedSign.IsPowerOf2)
			{
				// X s< 10000100 is equivalent to (X & 11111100 == 10000000)
				result.mMask = -flippedSign;
				result.mC = APInt.SignedMin(c.Width);
				result.mPred = .IEQ;
				break;
			}

			if (flippedSign.IsNegatedPowerOf2)
			{
				// X s< 01111100 is equivalent to (X & 11111100 != 01111100)
				result.mMask = flippedSign;
				result.mC = c;
				result.mPred = .INE;
				break;
			}

			return null;
		case .IULT:
			// X <u 2^n is equivalent to (X & ~(2^n-1)) == 0.
			if (c.IsPowerOf2)
			{
				result.mMask = -c;
				result.mC = APInt.Zero(c.Width);
				result.mPred = .IEQ;
				break;
			}

			// X u< 11111100 is equivalent to (X & 11111100 != 11111100)
			if (c.IsNegatedPowerOf2)
			{
				result.mMask = c;
				result.mC = c;
				result.mPred = .INE;
				break;
			}

			return null;
		case .IEQ, .INE:
			APInt andC = default;
			Value andVal = null;
			if (Match(lhs, m_And(m_Value(ref andVal), m_APIntAllowPoison(ref andC))))
			{
				lhs = andVal;
				result.mMask = andC;
				result.mC = c;
				result.mPred = pred;
				break;
			}

			return null;
		default:
			Runtime.FatalError("Unexpected predicate");
		}

		if ((!allowNonZeroC) && (!result.mC.IsZero))
			return null;

		if (inverted)
			result.mPred = result.mPred.Inverse;

		Value x = null;
		if (lookThroughTrunc && Match(lhs, m_Trunc(m_Value(ref x))))
		{
			result.mX = x;
			result.mMask = result.mMask.ZExt(x.mType.ScalarSizeInBits);
			result.mC = result.mC.ZExt(x.mType.ScalarSizeInBits);
		}
		else
			result.mX = lhs;

		return result;
	}

	/// Decompose an icmp into the form ((X & Mask) pred C) if
	/// possible. Unless \p AllowNonZeroC is true, C will always be 0.
	/// If \p DecomposeAnd is specified, then, for equality predicates, this
	/// will decompose bitmasking via `and`.
	public static DecomposedBitTest? DecomposeBitTest(Value cond, bool lookThroughTrunc = true, bool allowNonZeroC = false, bool decomposeAnd = false)
	{
		if (let iCmp = AsICmpInst(cond))
		{
			// Don't allow pointers. Splat vectors are fine.
			if (!iCmp.GetOperand(0).mType.IsIntOrIntVector)
				return null;
			return DecomposeBitTestICmp(iCmp.GetOperand(0), iCmp.GetOperand(1), iCmp.mPredicate, lookThroughTrunc, allowNonZeroC, decomposeAnd);
		}
		Value x = null;
		if (cond.mType.IsIntOrIntVectorOf(1) && (Match(cond, m_Trunc(m_Value(ref x))) || Match(cond, m_Not(m_Trunc(m_Value(ref x))))))
		{
			DecomposedBitTest result = default;
			result.mX = x;
			int bitWidth = x.mType.ScalarSizeInBits;
			result.mMask = APInt(bitWidth, 1);
			result.mC = APInt.Zero(bitWidth);
			result.mPred = IsTruncInst(cond) ? CmpPredicate.INE : CmpPredicate.IEQ;

			return result;
		}

		return null;
	}
}
