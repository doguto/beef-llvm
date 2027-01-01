// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the reduction helpers in llvm/lib/Transforms/Utils/LoopUtils.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// Creates what combines the lanes and parts of a reduction.
static class ReductionUtils
{
	public static IntrinsicID GetReductionIntrinsicID(RecurKind kind)
	{
		switch (kind)
		{
		case .AddChainWithSubs, .Sub, .Add: return .VectorReduceAdd;
		case .Mul: return .VectorReduceMul;
		case .And: return .VectorReduceAnd;
		case .Or: return .VectorReduceOr;
		case .Xor: return .VectorReduceXor;
		case .FMulAdd, .FAdd: return .VectorReduceFadd;
		case .FMul: return .VectorReduceFmul;
		case .SMax: return .VectorReduceSmax;
		case .SMin: return .VectorReduceSmin;
		case .UMax: return .VectorReduceUmax;
		case .UMin: return .VectorReduceUmin;
		case .FMax, .FMaxNum, .FMaximumNum: return .VectorReduceFmax;
		case .FMin, .FMinNum, .FMinimumNum: return .VectorReduceFmin;
		case .FMaximum: return .VectorReduceFmaximum;
		case .FMinimum: return .VectorReduceFminimum;
		default: Runtime.FatalError("unexpected recurrence kind");
		}
	}

	/// The intrinsic for two operands
	public static IntrinsicID GetMinMaxIntrinsicID(RecurKind kind)
	{
		switch (kind)
		{
		case .UMin: return .Umin;
		case .UMax: return .Umax;
		case .SMin: return .Smin;
		case .SMax: return .Smax;
		case .FMin, .FMinNum: return .Minnum;
		case .FMax, .FMaxNum: return .Maxnum;
		case .FMinimum: return .Minimum;
		case .FMaximum: return .Maximum;
		case .FMinimumNum: return .Minimumnum;
		case .FMaximumNum: return .Maximumnum;
		default: Runtime.FatalError("not a minimum or maximum");
		}
	}

	public static CmpPredicate GetMinMaxPredicate(RecurKind kind)
	{
		switch (kind)
		{
		case .UMin: return .IULT;
		case .UMax: return .IUGT;
		case .SMin: return .ISLT;
		case .SMax: return .ISGT;
		case .FMin: return .OLT;
		case .FMax: return .OGT;
		default: Runtime.FatalError("no comparison does this");
		}
	}

	public static Value CreateMinMaxOp(FoldingBuilder builder, RecurKind kind, Value left, Value right)
	{
		if ((kind != .FMin) && (kind != .FMax))
			return builder.CreateIntrinsic(left.mType, GetMinMaxIntrinsicID(kind), scope Value[](left, right), .(), "rdx.minmax");
		let compare = builder.CreateCmp(GetMinMaxPredicate(kind), left, right, "rdx.minmax.cmp");
		return builder.CreateSelect(compare, left, right, "rdx.minmax.select");
	}

	/// The source tells for each lane whether the new value was chosen.
	public static Value CreateAnyOfReduction(FoldingBuilder builder, Value source, Value initial, PHINode original)
	{
		// The phi knows the value that is selected in the loop.
		Instruction select = null;
		for (var use = original.mUseList; use != null; use = use.mNext)
		{
			select = use.mUser as Instruction;
			if (select?.mOpcode == .Select)
				break;
		}
		let value = (select.GetOperand(1) == original) ? select.GetOperand(2) : select.GetOperand(1);
		var any = source.mType.IsVector ? (Value)builder.CreateOrReduce(source) : source;
		// Comparisons in the loop may give poison that would now reach the select.
		any = builder.CreateFreeze(any);
		return builder.CreateSelect(any, value, initial, "rdx.select");
	}

	public static Constant GetRecurrenceIdentity(RecurKind kind, IRType type, FastMathFlags flags)
	{
		switch (kind)
		{
		case .UMin, .UMax, .SMin, .SMax: return ConstantExpr.IntrinsicIdentity(GetMinMaxIntrinsicID(kind), type);
		case .FMax, .FMaxNum, .FMaximumNum, .FMaximum, .FMin, .FMinNum, .FMinimumNum, .FMinimum:
			let isNegative = (kind == .FMax) || (kind == .FMaxNum) || (kind == .FMaximumNum) || (kind == .FMaximum);
			let propagatesNaN = (kind == .FMaximum) || (kind == .FMinimum);
			if (!flags.NoNaNs && !propagatesNaN)
				return ConstantFP.Get(type, APFloat.QuietNaN(type.FloatKind, isNegative));
			if (!flags.NoInfs)
				return ConstantFP.Infinity(type, isNegative);
			return ConstantFP.Get(type, APFloat.Largest(type.FloatKind, isNegative));
		case .Sub, .AddChainWithSubs: return ConstantExpr.BinOpIdentity(.Add, type, false, flags.NoSignedZeros);
		default: return ConstantExpr.BinOpIdentity(kind.Opcode, type, false, flags.NoSignedZeros);
		}
	}

	/// Not strict for floating-point numbers, for which the flags of the builder should allow that.
	public static Value CreateSimpleReduction(FoldingBuilder builder, Value source, RecurKind kind)
	{
		let id = GetReductionIntrinsicID(kind);
		if ((id != .VectorReduceFadd) && (id != .VectorReduceFmul))
			return builder.CreateUnaryIntrinsic(id, source);
		let identity = GetRecurrenceIdentity(kind, source.mType.ElementType, .(builder.mFastMath));
		return builder.CreateIntrinsic(id, scope IRType[](source.mType), scope Value[](identity, source));
	}

	/// Adds the lanes one after the other to the start.
	public static Value CreateOrderedReduction(FoldingBuilder builder, RecurKind kind, Value source, Value start)
	{
		Runtime.Assert((kind == .FAdd) || (kind == .FMulAdd));
		return builder.CreateIntrinsic(.VectorReduceFadd, scope IRType[](source.mType), scope Value[](start, source));
	}
}
