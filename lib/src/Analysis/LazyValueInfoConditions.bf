// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/LazyValueInfo.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Analysis;

/// What branches, switches and assumptions say about values.
extension LazyValueInfo
{
	/// Whether operand is value + offset, or bounds it on the side that the predicate limits.
	static bool MatchOperand(ref APInt offset, Value operand, Value value, CmpPredicate predicate)
	{
		if (operand == value)
			return true;
		APInt number = default;
		if (Match(operand, m_AddLike(m_Specific(value), m_APInt(ref number))))
		{
			offset = number;
			return true;
		}
		if (Match(value, m_AddLike(m_Specific(operand), m_APInt(ref number))))
		{
			offset = -number;
			return true;
		}
		// (x | y) < C --> x < C
		if (((predicate == .IULT) || (predicate == .IULE)) && Match(operand, m_c_Or(m_Specific(value), m_Value())))
			return true;
		// (x & y) > C --> x > C
		return ((predicate == .IUGT) || (predicate == .IUGE)) && Match(operand, m_c_And(m_Specific(value), m_Value()));
	}

	Lattice? GetFromSimpleCompare(CmpPredicate predicate, Value other, APInt offset, Instruction compare, bool useBlockValue)
	{
		var range = ConstantRange.GetFull(other.mType.ScalarSizeInBits);
		if (let constant = other as ConstantInt)
			range = ConstantRange(constant.mValue);
		else if (useBlockValue)
		{
			let known = GetBlockValue(other, compare.mParent, compare);
			if (!known.HasValue)
				return null;
			range = known.Value.AsConstantRange(other.mType);
		}
		return Lattice.Range(ConstantRange.MakeAllowedICmpRegion(predicate, range).Subtract(offset));
	}

	/// ashr X, amount compared with a constant.
	static ConstantRange? GetShiftedRange(CmpPredicate edgePredicate, APInt constant, APInt amount)
	{
		var predicate = edgePredicate;
		var limit = constant;
		bool isInverted = false;
		if ((predicate == .ISGT) || (predicate == .ISGE))
		{
			predicate = predicate.Inverse;
			isInverted = true;
		}
		if (predicate == .ISLE)
		{
			if (limit.IsSignedMax)
				return null;
			limit = limit + 1;
		}
		let count = (int)amount.LimitedValue((.)limit.Width);
		let shifted = limit.Shl(count);
		if (shifted.AShr(count) != limit)
			return null;
		let range = ConstantRange.GetNonEmpty(APInt.SignedMin(shifted.Width), shifted);
		return isInverted ? range.Inverse() : range;
	}

	static Lattice GetFromPopCount(CmpPredicate predicate, Value other)
	{
		let constant = other as ConstantInt;
		if (constant == null)
			return .Overdefined;
		let width = other.mType.ScalarSizeInBits;
		let range = ConstantRange.MakeExactICmpRegion(predicate, constant.mValue);
		let min = (int)range.UnsignedMin.LimitedValue((.)width), max = (int)range.UnsignedMax.LimitedValue((.)width);
		return .Range(ConstantRange.GetNonEmpty(APInt.LowBitsSet(width, min), APInt.HighBitsSet(width, max) + 1));
	}

	Lattice? GetFromCompare(Value value, CmpInst compare, bool isTrue, bool useBlockValue)
	{
		let a = compare.GetOperand(0), b = compare.GetOperand(1);
		let predicate = isTrue ? compare.mPredicate : compare.mPredicate.Inverse;
		let isEquality = compare.mPredicate.IsEquality;
		if ((let constant = b as Constant) && isEquality && (a == value))
		{
			if (predicate == .IEQ)
				return Lattice.Get(constant);
			if (!(constant is UndefValue))
				return Lattice.Not(constant);
		}
		let type = value.mType;
		if (!type.IsInteger)
			return Lattice.Overdefined;
		let width = type.PrimitiveSizeInBits;
		var offset = APInt(width, 0);
		if (MatchOperand(ref offset, a, value, predicate))
			return GetFromSimpleCompare(predicate, b, offset, compare, useBlockValue);
		if (MatchOperand(ref offset, b, value, predicate.Swapped))
			return GetFromSimpleCompare(predicate.Swapped, a, offset, compare, useBlockValue);
		if ((let call = a as CallBase) && (call.IntrinsicID == .Ctpop) && (call.GetOperand(0) == value))
			return GetFromPopCount(predicate, b);
		APInt mask = default, number = default;
		let hasNumber = Match(b, m_APInt(ref number));
		if (hasNumber && Match(a, m_And(m_Specific(value), m_APInt(ref mask))))
		{
			// Some bits are known.
			if (predicate == .IEQ)
			{
				KnownBits known = default;
				known.mZero = ~number & mask;
				known.mOne = number & mask;
				return Lattice.Range(ConstantRange.FromKnownBits(known, false));
			}
			if (predicate == .INE)
				return Lattice.Range(ConstantRange.MakeMaskNotEqualRange(mask, number));
		}
		// (X urem Y) >= C --> X >= C, and the same for trunc
		if (hasNumber && Match(a, m_CombineOr(m_URem(m_Specific(value), m_Value()), m_Trunc(m_Specific(value)))))
		{
			let range = ConstantRange.MakeExactICmpRegion(predicate, number);
			if (!range.IsEmptySet)
				return Lattice.Range(ConstantRange.GetNonEmpty(range.UnsignedMin.ZExt(width), APInt(width, 0)));
		}
		APInt amount = default;
		if (hasNumber && predicate.IsSigned && Match(a, m_AShr(m_Specific(value), m_APInt(ref amount))))
		{
			let range = GetShiftedRange(predicate, number, amount);
			if (range.HasValue)
				return Lattice.Range(range.Value);
		}
		// If X - Y is 0 or not
		let sub = value as User;
		if (isEquality && (sub != null) && (sub.OperatorOpcode == .Sub))
		{
			Value x = sub.GetOperand(0), y = sub.GetOperand(1);
			Value source = null;
			if (Match(x, m_PtrToIntSameSize(mLayout, m_Value(ref source))))
				x = source;
			if (Match(y, m_PtrToIntSameSize(mLayout, m_Value(ref source))))
				y = source;
			if (((x == a) && (y == b)) || ((x == b) && (y == a)))
			{
				let zero = Constant.NullValue(type);
				return (predicate == .IEQ) ? Lattice.Get(zero) : Lattice.Not(zero);
			}
		}
		return Lattice.Overdefined;
	}

	static Lattice GetFromTrunc(Value value, Instruction trunc, bool isTrue)
	{
		if (trunc.GetOperand(0) != value)
			return .Overdefined;
		let type = value.mType;
		if (trunc.HasNoUnsignedWrap)
			return .Get(isTrue ? ConstantInt.Get(type, 1) : Constant.NullValue(type));
		return .Not(isTrue ? Constant.NullValue(type) : Constant.AllOnesValue(type));
	}

	/// Never null without useBlockValue.
	Lattice? GetFromCondition(Value value, Value condition, bool isTrue, bool useBlockValue, int depth = 0)
	{
		let inst = condition as Instruction;
		if (inst != null)
		{
			switch (inst.mOpcode)
			{
			case .ICmp: return GetFromCompare(value, (CmpInst)inst, isTrue, useBlockValue);
			case .Trunc: return GetFromTrunc(value, inst, isTrue);
			case .ExtractValue:
				let overflow = InstCast.AsWithOverflowInst(inst.GetOperand(0));
				let indices = ((ValueIndexInst)inst).mIndices;
				if ((overflow != null) && (indices.Count == 1) && (indices[0] == 1))
				{
					APInt number = default;
					if ((overflow.LHS != value) || !Match(overflow.RHS, m_APInt(ref number)))
						return Lattice.Overdefined;
					let range = ConstantRange.MakeExactNoWrapRegion(overflow.IntrinsicBinaryOp, number, overflow.IntrinsicNoWrapKind);
					return Lattice.Range(isTrue ? range.Inverse() : range);
				}
			default:
			}
		}
		if (depth + 1 == ValueTracking.cMaxAnalysisRecursionDepth)
			return Lattice.Overdefined;
		Value a = null, b = null;
		if (Match(condition, m_Not(m_Value(ref a))))
			return GetFromCondition(value, a, !isTrue, useBlockValue, depth + 1);
		bool isAnd;
		if (Match(condition, m_LogicalAnd(m_Value(ref a), m_Value(ref b))))
			isAnd = true;
		else if (Match(condition, m_LogicalOr(m_Value(ref a), m_Value(ref b))))
			isAnd = false;
		else
			return Lattice.Overdefined;
		let first = GetFromCondition(value, a, isTrue, useBlockValue, depth + 1);
		if (!first.HasValue)
			return null;
		let second = GetFromCondition(value, b, isTrue, useBlockValue, depth + 1);
		if (!second.HasValue)
			return null;
		// Only one of the two needs to hold.
		if (isTrue != isAnd)
		{
			var merged = first.Value;
			merged.MergeIn(second.Value);
			return merged;
		}
		return first.Value.Intersect(second.Value);
	}

	static bool UsesOperand(User user, Value value)
	{
		for (int i < user.NumOperands)
		{
			if (user.GetOperand(i) == value)
				return true;
		}
		return false;
	}

	static bool IsFoldable(User user)
	{
		let inst = user as Instruction;
		return (inst != null) && (inst.mOpcode.IsCast || inst.mOpcode.IsBinaryOp || (inst.mOpcode == .Freeze));
	}

	/// The value of user if one of its operands has a known value.
	Lattice FoldUser(User user, Value operand, APInt number)
	{
		let inst = (Instruction)user;
		let constant = ConstantInt.Get(operand.mType, number);
		Value folded = null;
		if (inst.mOpcode.IsCast)
			folded = InstructionSimplify.SimplifyCastInst(inst.mOpcode, constant, inst.mType, SimpleQuery());
		else if (inst.mOpcode.IsBinaryOp)
		{
			let a = inst.GetOperand(0), b = inst.GetOperand(1);
			folded = InstructionSimplify.SimplifyBinOp(inst.mOpcode, (a == operand) ? (Value)constant : a, (b == operand) ? (Value)constant : b, SimpleQuery());
		}
		else
			return .Range(ConstantRange(number));
		let result = folded as ConstantInt;
		return (result != null) ? .Range(ConstantRange(result.mValue)) : .Overdefined;
	}

	/// What the terminator says about the value on an edge. Never null without useBlockValue.
	Lattice? GetEdgeValueLocal(Value value, BasicBlock from, BasicBlock to, bool useBlockValue)
	{
		let end = from.Terminator;
		if (end.IsConditional && (end.GetSuccessor(0) != end.GetSuccessor(1)))
		{
			let isTrue = end.GetSuccessor(0) == to;
			let condition = end.GetOperand(0);
			if (condition == value)
				return Lattice.Get(ConstantInt.Get(value.mType, isTrue ? 1 : 0));
			let known = GetFromCondition(value, condition, isTrue, useBlockValue);
			if (!known.HasValue || !known.Value.IsOverdefined)
				return known;
			let user = value as User;
			if ((user == null) || !user.mType.IsInteger || !IsFoldable(user))
				return known;
			let inst = (Instruction)user;
			if (UsesOperand(user, condition))
				return FoldUser(user, condition, APInt(1, isTrue ? 1 : 0));
			if ((inst.mOpcode == .Trunc) || (inst.mOpcode == .ZExt) || (inst.mOpcode == .SExt))
			{
				let source = GetFromCondition(inst.GetOperand(0), condition, isTrue, false).Value;
				let width = inst.mType.ScalarSizeInBits;
				if (source.IsConstantRange())
				{
					return Lattice.Range((inst.mOpcode == .Trunc) ? source.RangeValue.Truncate(width, inst.NoWrapKind) :
						source.RangeValue.CastOp(inst.mOpcode, width));
				}
				if (source.IsConstant)
				{
					let cast = ConstantFolding.ConstantFoldCastOperand(inst.mOpcode, source.ConstantValue, inst.mType, mLayout);
					if (cast != null)
						return Lattice.Get(cast);
				}
				return Lattice.Overdefined;
			}
			for (int i < inst.NumOperands)
			{
				let operand = inst.GetOperand(i);
				let source = GetFromCondition(operand, condition, isTrue, false).Value;
				if (source.IsConstant && (let number = source.ConstantValue as ConstantInt))
					return FoldUser(user, operand, number.mValue);
				if (source.IsConstantRange() && source.RangeValue.IsSingleElement)
					return FoldUser(user, operand, source.RangeValue.SingleElement.Value);
			}
			return known;
		}
		if (end.mOpcode != .Switch)
			return Lattice.Overdefined;
		let condition = end.GetOperand(0);
		if (!value.mType.IsInteger)
			return Lattice.Overdefined;
		let user = value as User;
		let isDerived = condition != value;
		if (isDerived && ((user == null) || !IsFoldable(user) || !UsesOperand(user, condition)))
			return Lattice.Overdefined;
		let isDefault = end.SwitchDefault == to;
		var range = ConstantRange(value.mType.PrimitiveSizeInBits, isDefault);
		for (int i < end.NumCases)
		{
			let number = end.GetCaseValue(i).mValue;
			var onEdge = ConstantRange(number);
			if (isDerived)
			{
				let folded = FoldUser(user, condition, number);
				if (folded.IsOverdefined)
					return Lattice.Overdefined;
				onEdge = folded.RangeValue;
			}
			if (isDefault)
			{
				// Several values of the condition may give the same value.
				if ((end.GetCaseBlock(i) != to) && !isDerived)
					range = range.Difference(onEdge);
			}
			else if (end.GetCaseBlock(i) == to)
				range = range.UnionWith(onEdge);
		}
		return Lattice.Range(range);
	}
}
