// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/InstCombine/InstCombineAtomicRMW.cpp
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
	//
	// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
	// See https://llvm.org/LICENSE.txt for license information.
	// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
	//
	//
	// This file implements the visit functions for atomic rmw instructions.
	//
	/// Return true if and only if the given instruction does not modify the memory
	/// location referenced.  Note that an idemptent atomicrmw may still have
	/// ordering effects on nearby instructions, or be volatile.
	/// TODO: Common w/ the version in AtomicExpandPass, and change the term used.
	/// Idemptotent is confusing in this context.
	static bool IsIdempotentRMW(MemoryInst rmwi)
	{
		if (let cf = rmwi.GetOperand(1) as ConstantFP)
		{
			switch (rmwi.mOperation)
			{
			case .FAdd:
				// -0.0
				return cf.mValue.IsZero && cf.mValue.IsNegative;
			case .FSub:
				// +0.0
				return cf.mValue.IsZero && !cf.mValue.IsNegative;
			default:
				return false;
			}
		}

		let c = rmwi.GetOperand(1) as ConstantInt;
		if (c == null)
			return false;

		switch (rmwi.mOperation)
		{
		case .Add, .Sub, .Or, .Xor:
			return c.mValue.IsZero;
		case .And:
			return c.mValue.IsAllOnes;
		case .Min:
			return c.IsMaxValue(true);
		case .Max:
			return c.IsMinValue(true);
		case .UMin:
			return c.IsMaxValue(false);
		case .UMax:
			return c.IsMinValue(false);
		default:
			return false;
		}
	}

	/// Return true if the given instruction always produces a value in memory
	/// equivalent to its value operand.
	static bool IsSaturating(MemoryInst rmwi)
	{
		if (let cf = rmwi.GetOperand(1) as ConstantFP)
		{
			switch (rmwi.mOperation)
			{
			case .FMax:
				// maxnum(x, +inf) -> +inf
				return !cf.mValue.IsNegative && cf.mValue.IsInfinity;
			case .FMin:
				// minnum(x, -inf) -> +inf
				return cf.mValue.IsNegative && cf.mValue.IsInfinity;
			case .FAdd, .FSub:
				return cf.mValue.IsNaN;
			default:
				return false;
			}
		}

		let c = rmwi.GetOperand(1) as ConstantInt;
		if (c == null)
			return false;

		switch (rmwi.mOperation)
		{
		case .Xchg:
			return true;
		case .Or:
			return c.IsAllOnesValue;
		case .And:
			return c.mValue.IsZero;
		case .Min:
			return c.IsMinValue(true);
		case .Max:
			return c.IsMaxValue(true);
		case .UMin:
			return c.IsMinValue(false);
		case .UMax:
			return c.IsMaxValue(false);
		default:
			return false;
		}
	}

	public Instruction VisitAtomicRMWInst(MemoryInst rmwi)
	{
		// Volatile RMWs perform a load and a store, we cannot replace this by just a
		// load or just a store. We chose not to canonicalize out of general paranoia
		// about user expectations around volatile.
		if (rmwi.IsVolatile)
			return null;

		// Any atomicrmw op which produces a known result in memory can be
		// replaced w/an atomicrmw xchg.
		if (IsSaturating(rmwi) && (rmwi.mOperation != .Xchg))
		{
			rmwi.mOperation = .Xchg;
			return rmwi;
		}

		if (!IsIdempotentRMW(rmwi))
			return null;

		// We chose to canonicalize all idempotent operations to an single
		// operation code and constant.  This makes it easier for the rest of the
		// optimizer to match easily.  The choices of or w/0 and fadd w/-0.0 are
		// arbitrary.
		if (rmwi.mType.IsInteger && (rmwi.mOperation != .Or))
		{
			rmwi.mOperation = .Or;
			return ReplaceOperand(rmwi, 1, ConstantInt.Get(rmwi.mType, 0));
		}
		else if (rmwi.mType.IsFloatingPoint && (rmwi.mOperation != .FAdd))
		{
			rmwi.mOperation = .FAdd;
			return ReplaceOperand(rmwi, 1, ConstantFP.NegativeZero(rmwi.mType));
		}

		return null;
	}
}
