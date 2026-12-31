// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/ScalarEvolutionNormalization.cpp
using System;
using System.Collections;

namespace BeefLLVM.Analysis;

/// Decrements or increments the recurrences that are chosen by one iteration of their loops.
class PostIncRewriter : SCEVRewriteVisitor
{
	bool mNormalize;
	delegate bool(SCEVAddRecExpr) mIsAffected;

	public this(ScalarEvolution se, bool normalize, delegate bool(SCEVAddRecExpr) isAffected) : base(se)
	{
		mNormalize = normalize;
		mIsAffected = isAffected;
	}

	protected override SCEV VisitAddRecExpr(SCEVAddRecExpr s)
	{
		let operands = scope List<SCEV>();
		VisitOperands(s, operands);
		if (mIsAffected(s))
		{
			if (mNormalize)
			{
				// The step to subtract is that of the result, so the last operands go first.
				for (int i = operands.Count - 2; i >= 0; i--)
					operands[i] = mSE.GetMinusSCEV(operands[i], operands[i + 1]);
			}
			else
			{
				for (int i < operands.Count - 1)
					operands[i] = mSE.GetAddExpr(operands[i], operands[i + 1]);
			}
		}
		return mSE.GetAddRecExpr(operands, s.mLoop, .AnyWrap);
	}
}

extension ScalarEvolution
{
	/// The expression that has the value of s once recurrences of the loops are incremented. Null if there is none, unless this
	/// is not checked.
	public SCEV NormalizeForPostIncUse(SCEV s, List<Loop> loops, bool checkInvertible = true)
	{
		if (loops.IsEmpty)
			return s;
		let normalized = NormalizeForPostIncUseIf(s, scope (recurrence) => loops.Contains(recurrence.mLoop));
		// Upstream computes this in any case, which can influence flags of expressions.
		let denormalized = DenormalizeForPostIncUse(normalized, loops);
		return (checkInvertible && (denormalized != s)) ? null : normalized;
	}

	public SCEV NormalizeForPostIncUseIf(SCEV s, delegate bool(SCEVAddRecExpr) isAffected) => scope PostIncRewriter(this, true, isAffected).Visit(s);

	/// The value of the expression after recurrences of the loops are incremented.
	public SCEV DenormalizeForPostIncUse(SCEV s, List<Loop> loops)
	{
		if (loops.IsEmpty)
			return s;
		return scope PostIncRewriter(this, false, scope (recurrence) => loops.Contains(recurrence.mLoop)).Visit(s);
	}
}
