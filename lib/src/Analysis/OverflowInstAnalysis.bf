// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/OverflowInstAnalysis.cpp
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

static class OverflowInstAnalysis
{
	// ==-- OverflowInstAnalysis.cpp - Utils to fold overflow insts ----*- C++ -*-=//
	//
	// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
	// See https://llvm.org/LICENSE.txt for license information.
	// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
	//
	//
	// This file holds routines to help analyse overflow instructions
	// and fold them into constants or other overflow instructions
	//
	public static bool IsCheckForZeroAndMulWithOverflow(Value op0, Value op1, bool isAnd, ref Use* y)
	{
		SameSignPredicate pred = .();
		Value x = null;
		Value notOp1 = null;
		int xIdx = 0;
		CallBase ii = null;

		if (!Match(op0, m_ICmp(ref pred, m_Value(ref x), m_Zero())))
			return false;

		//   %Agg = call { i4, i1 } @llvm.[us]mul.with.overflow.i4(i4 %X, i4 %???)
		//   %V = extractvalue { i4, i1 } %Agg, 1
		bool MatchMulOverflowCheck(Value v)
		{
			var extract = AsExtractValueInst(v);
			// We should only be extracting the overflow bit.
			if ((extract == null) || (extract.mIndices.Count != 1) || (extract.mIndices[0] != 1))
				return false;

			ii = AsIntrinsicInst(extract.GetOperand(0));
			if ((ii == null) || (!Match(ii, m_CombineOr(m_Intrinsic(.UmulWithOverflow), m_Intrinsic(.SmulWithOverflow)))))
				return false;

			if (ii.GetOperand(0) == x)
				xIdx = 0;
			else if (ii.GetOperand(1) == x)
				xIdx = 1;
			else
				return false;
			return true;
		}

		bool matched = (isAnd && (pred == CmpPredicate.INE) && MatchMulOverflowCheck(op1)) ||
			((!isAnd) && (pred == CmpPredicate.IEQ) && Match(op1, m_Not(m_Value(ref notOp1))) && MatchMulOverflowCheck(notOp1));

		if (!matched)
			return false;

		y = ii.GetOperandUse((xIdx == 0) ? 1 : 0);
		return true;
	}

	public static bool IsCheckForZeroAndMulWithOverflow(Value op0, Value op1, bool isAnd)
	{
		Use* y = null;
		return IsCheckForZeroAndMulWithOverflow(op0, op1, isAnd, ref y);
	}
}
