// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/ScalarEvolutionPatternMatch.h
using System;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// A matcher for the shape of an expression, as IPattern is for values.
interface ISCEVPattern
{
	bool Match(SCEV s);
}

interface ILoopPattern
{
	bool Match(Loop loop);
}

/// Matches any loop, a given one, or stores the loop.
struct LoopPattern : ILoopPattern
{
	Loop mLoop;
	Loop* mResult;

	public this(Loop loop, Loop* result)
	{
		mLoop = loop;
		mResult = result;
	}

	[Inline]
	public bool Match(Loop loop)
	{
		if (mResult != null)
			*mResult = loop;
		return mLoop == null || mLoop == loop;
	}
}

/// Matches a class of expressions and stores them.
struct SCEVClassPattern<C> : ISCEVPattern where C : SCEV
{
	C* mResult;

	public this(C* result) { mResult = result; }

	[Inline]
	public bool Match(SCEV s)
	{
		let found = s as C;
		if (found == null)
			return false;
		if (mResult != null)
			*mResult = found;
		return true;
	}
}

struct SpecificSCEV : ISCEVPattern
{
	SCEV mExpr;

	public this(SCEV expr) { mExpr = expr; }

	[Inline]
	public bool Match(SCEV s) => s == mExpr;
}

/// Matches an expression that an earlier part of the same pattern stored.
struct DeferredSCEV : ISCEVPattern
{
	SCEV* mExpr;

	public this(SCEV* expr) { mExpr = expr; }

	[Inline]
	public bool Match(SCEV s) => s == *mExpr;
}

struct SCEVConstantPattern : ISCEVPattern
{
	public enum Kind
	{
		Any,
		Zero,
		One,
		AllOnes,
		Unsigned,
		Signed
	}

	Kind mKind;
	uint64 mNumber;
	APInt* mResult;

	public this(Kind kind, uint64 number = 0, APInt* result = null)
	{
		mKind = kind;
		mNumber = number;
		mResult = result;
	}

	public bool Match(SCEV s)
	{
		let constant = s as SCEVConstant;
		if (constant == null)
			return false;
		let value = constant.mValue.mValue;
		switch (mKind)
		{
		case .Any:
			*mResult = value;
			return true;
		case .Zero: return value.IsZero;
		case .One: return value.IsOne;
		case .AllOnes: return value.IsAllOnes;
		case .Unsigned: return value.IsValue(mNumber);
		case .Signed: return value.SignificantBits <= 64 && value.SExtValue == (int64)mNumber;
		}
	}
}

struct SCEVUnaryPattern<C, T> : ISCEVPattern where C : SCEV where T : ISCEVPattern
{
	T mOperand;

	public this(T operand) { mOperand = operand; }

	[Inline]
	public bool Match(SCEV s)
	{
		let found = s as C;
		return found != null && mOperand.Match(found.mOperands[0]);
	}
}

struct SCEVBinaryPattern<C, L, R> : ISCEVPattern where C : SCEV where L : ISCEVPattern where R : ISCEVPattern
{
	L mLeft;
	R mRight;
	SCEVFlags mFlags;
	bool mCommutable;

	public this(L left, R right, SCEVFlags flags = .AnyWrap, bool commutable = false)
	{
		mLeft = left;
		mRight = right;
		mFlags = flags;
		mCommutable = commutable;
	}

	public bool Match(SCEV s)
	{
		let found = s as C;
		return found != null && found.mOperands.Length == 2 && found.GetFlags(mFlags) == mFlags &&
			((mLeft.Match(found.mOperands[0]) && mRight.Match(found.mOperands[1])) ||
			(mCommutable && mLeft.Match(found.mOperands[1]) && mRight.Match(found.mOperands[0])));
	}
}

/// Matches the forms that remainders of an unsigned division take.
struct SCEVURemPattern<L, R> : ISCEVPattern where L : ISCEVPattern where R : ISCEVPattern
{
	L mLeft;
	R mRight;
	ScalarEvolution mSE;

	public this(L left, R right, ScalarEvolution se)
	{
		mLeft = left;
		mRight = right;
		mSE = se;
	}

	bool MatchWithDivisor(SCEV expr, SCEV dividend, SCEV divisor) => expr == mSE.GetURemExpr(dividend, divisor) &&
		mLeft.Match(dividend) && mRight.Match(divisor);

	public bool Match(SCEV expr)
	{
		if (expr.mType.IsPointer)
			return false;

		// (zext (trunc A to iB) to iY) is A urem 2^B.
		if (expr.mKind == .ZeroExtend && expr.mOperands[0].mKind == .Truncate)
		{
			let truncType = expr.mOperands[0].mType;
			SCEV lhs = expr.mOperands[0].mOperands[0];
			let bits = (int)mSE.GetTypeSizeInBits(expr.mType);
			// Dividing a wider value would need an extension of the remainder.
			if ((int)mSE.GetTypeSizeInBits(lhs.mType) > bits)
				return false;
			if (lhs.mType != expr.mType)
				lhs = mSE.GetZeroExtendExpr(lhs, expr.mType);
			let rhs = mSE.GetConstant(APInt.OneBit(bits, (int)mSE.GetTypeSizeInBits(truncType)));
			return mLeft.Match(lhs) && mRight.Match(rhs);
		}

		// A - (A / B) * B
		if (expr.mKind != .Add || expr.mOperands.Length != 2 || expr.mOperands[0].mKind != .Mul)
			return false;
		let product = expr.mOperands[0].mOperands;
		let dividend = expr.mOperands[1];

		// (-1 * (A / B) * B)
		if (product.Length == 3 && product[0].mKind == .Constant)
			return MatchWithDivisor(expr, dividend, product[1]) || MatchWithDivisor(expr, dividend, product[2]);

		// ((A / B) * -B) or ((A / -B) * B)
		if (product.Length == 2)
			return MatchWithDivisor(expr, dividend, product[1]) || MatchWithDivisor(expr, dividend, product[0]) ||
				MatchWithDivisor(expr, dividend, mSE.GetNegativeSCEV(product[1])) ||
				MatchWithDivisor(expr, dividend, mSE.GetNegativeSCEV(product[0]));
		return false;
	}
}

struct SCEVAffineAddRecPattern<L, R, P> : ISCEVPattern where L : ISCEVPattern where R : ISCEVPattern where P : ILoopPattern
{
	L mStart;
	R mStep;
	P mLoop;

	public this(L start, R step, P loop)
	{
		mStart = start;
		mStep = step;
		mLoop = loop;
	}

	public bool Match(SCEV s)
	{
		let recurrence = s as SCEVAddRecExpr;
		return recurrence != null && recurrence.IsAffine && mStart.Match(recurrence.mOperands[0]) && mStep.Match(recurrence.mOperands[1]) &&
			mLoop.Match(recurrence.mLoop);
	}
}

struct SCEVUndefOrPoisonPattern : ISCEVPattern
{
	public bool Match(SCEV s)
	{
		let unknown = s as SCEVUnknown;
		return unknown != null && unknown.mValue is UndefValue;
	}
}

static class SCEVPatternMatch
{
	[Inline]
	public static bool Match<T>(SCEV s, T pattern) where T : ISCEVPattern => pattern.Match(s);

	public static SCEVConstantPattern m_scev_Zero() => .(.Zero);
	public static SCEVConstantPattern m_scev_One() => .(.One);
	public static SCEVConstantPattern m_scev_AllOnes() => .(.AllOnes);
	public static SCEVConstantPattern m_scev_SpecificInt(uint64 value) => .(.Unsigned, value);
	public static SCEVConstantPattern m_scev_SpecificSInt(int64 value) => .(.Signed, (uint64)value);
	[Inline]
	public static SCEVConstantPattern m_scev_APInt(ref APInt result) => .(.Any, 0, &result);

	public static SCEVClassPattern<SCEV> m_SCEV() => .(null);
	[Inline]
	public static SCEVClassPattern<SCEV> m_SCEV(ref SCEV result) => .(&result);
	public static SCEVClassPattern<SCEVConstant> m_SCEVConstant() => .(null);
	[Inline]
	public static SCEVClassPattern<SCEVConstant> m_SCEVConstant(ref SCEVConstant result) => .(&result);
	public static SCEVClassPattern<SCEVVScale> m_SCEVVScale() => .(null);
	[Inline]
	public static SCEVClassPattern<SCEVUnknown> m_SCEVUnknown(ref SCEVUnknown result) => .(&result);
	[Inline]
	public static SCEVClassPattern<SCEVAddExpr> m_scev_Add(ref SCEVAddExpr result) => .(&result);
	[Inline]
	public static SCEVClassPattern<SCEVMulExpr> m_scev_Mul(ref SCEVMulExpr result) => .(&result);
	public static SpecificSCEV m_scev_Specific(SCEV s) => .(s);
	[Inline]
	public static DeferredSCEV m_scev_Deferred(ref SCEV s) => .(&s);
	public static SCEVUndefOrPoisonPattern m_scev_UndefOrPoison() => .();

	public static SCEVUnaryPattern<SCEVSignExtendExpr, T> m_scev_SExt<T>(T operand) where T : ISCEVPattern => .(operand);
	public static SCEVUnaryPattern<SCEVZeroExtendExpr, T> m_scev_ZExt<T>(T operand) where T : ISCEVPattern => .(operand);
	public static SCEVUnaryPattern<SCEVPtrToIntExpr, T> m_scev_PtrToInt<T>(T operand) where T : ISCEVPattern => .(operand);
	public static SCEVUnaryPattern<SCEVTruncateExpr, T> m_scev_Trunc<T>(T operand) where T : ISCEVPattern => .(operand);

	public static SCEVBinaryPattern<SCEVAddExpr, L, R> m_scev_Add<L, R>(L left, R right) where L : ISCEVPattern where R : ISCEVPattern =>
		.(left, right);
	public static SCEVBinaryPattern<SCEVMulExpr, L, R> m_scev_Mul<L, R>(L left, R right) where L : ISCEVPattern where R : ISCEVPattern =>
		.(left, right);
	public static SCEVBinaryPattern<SCEVMulExpr, L, R> m_scev_c_Mul<L, R>(L left, R right) where L : ISCEVPattern where R : ISCEVPattern =>
		.(left, right, .AnyWrap, true);
	public static SCEVBinaryPattern<SCEVMulExpr, L, R> m_scev_c_NUWMul<L, R>(L left, R right) where L : ISCEVPattern where R : ISCEVPattern =>
		.(left, right, .NUW, true);
	public static SCEVBinaryPattern<SCEVUDivExpr, L, R> m_scev_UDiv<L, R>(L left, R right) where L : ISCEVPattern where R : ISCEVPattern =>
		.(left, right);
	public static SCEVBinaryPattern<SCEVSMaxExpr, L, R> m_scev_SMax<L, R>(L left, R right) where L : ISCEVPattern where R : ISCEVPattern =>
		.(left, right);
	public static SCEVBinaryPattern<SCEVMinMaxExpr, L, R> m_scev_MinMax<L, R>(L left, R right) where L : ISCEVPattern where R : ISCEVPattern =>
		.(left, right);
	public static SCEVURemPattern<L, R> m_scev_URem<L, R>(L left, R right, ScalarEvolution se) where L : ISCEVPattern where R : ISCEVPattern =>
		.(left, right, se);

	public static LoopPattern m_Loop() => .(null, null);
	[Inline]
	public static LoopPattern m_Loop(ref Loop result) => .(null, &result);
	public static LoopPattern m_SpecificLoop(Loop loop) => .(loop, null);
	public static SCEVAffineAddRecPattern<L, R, LoopPattern> m_scev_AffineAddRec<L, R>(L start, R step)
		where L : ISCEVPattern where R : ISCEVPattern => .(start, step, m_Loop());
	public static SCEVAffineAddRecPattern<L, R, P> m_scev_AffineAddRec<L, R, P>(L start, R step, P loop)
		where L : ISCEVPattern where R : ISCEVPattern where P : ILoopPattern => .(start, step, loop);
}
