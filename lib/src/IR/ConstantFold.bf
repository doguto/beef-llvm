// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/ConstantFold.cpp and the folding constructors of llvm/lib/IR/Constants.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

/// Folding that needs no data layout. Fold functions return null when there is nothing to simplify; Get functions fall back to an expression.
static class ConstantFold
{
	static Constant Extract(Constant vector, int index) => GetExtractElement(vector, vector.Context.GetInt(vector.Context.Int32Type, (uint64)index));

	public static bool IsUndef(Value value) => value is UndefValue;
	static bool IsPoison(Value value) => value is PoisonValue;

	public static bool IsAllOnes(Constant constant)
	{
		if (let integer = constant as ConstantInt)
			return integer.mValue.IsAllOnes;
		if (let fp = constant as ConstantFP)
			return fp.mValue.mBits.IsAllOnes;
		if (constant.mType.IsVector)
		{
			let splat = constant.SplatValue;
			return (splat != null) && IsAllOnes(splat);
		}
		return false;
	}

	static bool IsOne(Constant constant)
	{
		let scalar = constant.mType.IsVector ? constant.SplatValue : constant;
		let integer = scalar as ConstantInt;
		return (integer != null) && integer.mValue.IsOne;
	}

	/// Calls fold for each lane and collects the results, or returns null as soon as one lane does not fold.
	static Constant MapLanes(IRType vector, delegate Constant(int lane) fold)
	{
		if (vector.IsScalableVector)
			return null;
		let results = scope List<Constant>();
		for (int i < (int)vector.NumElements)
		{
			let result = fold(i);
			if (result == null)
				return null;
			results.Add(result);
		}
		let first = results[0].mType;
		return first.mContext.GetAggregate(first.mContext.GetVector(first, (uint64)results.Count), results);
	}

	// Casts

	public static bool CastIsValid(Opcode opcode, IRType from, IRType to)
	{
		if (!from.IsFirstClass || !to.IsFirstClass || from.IsAggregate || to.IsAggregate)
			return false;
		let sameCount = (from.IsVector == to.IsVector) &&
			(!from.IsVector || ((from.NumElements == to.NumElements) && (from.IsScalableVector == to.IsScalableVector)));
		let fromBits = from.ScalarType.PrimitiveSizeInBits;
		let toBits = to.ScalarType.PrimitiveSizeInBits;
		switch (opcode)
		{
		case .Trunc: return from.IsIntOrIntVector && to.IsIntOrIntVector && sameCount && (fromBits > toBits);
		case .ZExt, .SExt: return from.IsIntOrIntVector && to.IsIntOrIntVector && sameCount && (fromBits < toBits);
		case .FPTrunc: return from.IsFPOrFPVector && to.IsFPOrFPVector && sameCount && (fromBits > toBits);
		case .FPExt: return from.IsFPOrFPVector && to.IsFPOrFPVector && sameCount && (fromBits < toBits);
		case .UIToFP, .SIToFP: return from.IsIntOrIntVector && to.IsFPOrFPVector && sameCount;
		case .FPToUI, .FPToSI: return from.IsFPOrFPVector && to.IsIntOrIntVector && sameCount;
		case .PtrToInt, .PtrToAddr: return from.IsPtrOrPtrVector && to.IsIntOrIntVector && sameCount;
		case .IntToPtr: return from.IsIntOrIntVector && to.IsPtrOrPtrVector && sameCount;
		case .BitCast:
			if (from.IsPtrOrPtrVector != to.IsPtrOrPtrVector)
				return false;
			if (!from.IsPtrOrPtrVector)
				return (from.PrimitiveSizeInBits == to.PrimitiveSizeInBits) && (from.IsScalableVector == to.IsScalableVector);
			if (from.AddressSpace != to.AddressSpace)
				return false;
			if (from.IsVector && to.IsVector)
				return sameCount;
			let vector = from.IsVector ? from : to;
			return !vector.IsVector || ((vector.NumElements == 1) && !vector.IsScalableVector);
		case .AddrSpaceCast:
			return from.IsPtrOrPtrVector && to.IsPtrOrPtrVector && (from.AddressSpace != to.AddressSpace) && sameCount;
		default: return false;
		}
	}

	/// The single cast equal to first followed by second, if there is one.
	public static bool CombineCasts(Opcode first, Opcode second, IRType from, IRType middle, IRType to, out Opcode combined, DataLayout layout = null)
	{
		combined = .BitCast;
		if (((first == .BitCast) && (from.IsVector != middle.IsVector)) || ((second == .BitCast) && (middle.IsVector != to.IsVector)))
		{
			if ((first != .BitCast) || (second != .BitCast))
				return false;
		}
		// Rows are first, columns second, in the order Trunc, ZExt, SExt, FPToUI, FPToSI, UIToFP, SIToFP, FPTrunc, FPExt, PtrToInt, PtrToAddr,
		// IntToPtr, BitCast, AddrSpaceCast. Zero forbids combining; 1 and 2 keep the first and second opcode.
		const uint8[14 * 14] cRules = .(
			1, 0, 0, 99, 99, 0, 0, 99, 99, 99, 99, 0, 3, 0,
			8, 1, 9, 99, 99, 2, 17, 99, 99, 99, 99, 2, 3, 0,
			8, 0, 1, 99, 99, 0, 2, 99, 99, 99, 99, 0, 3, 0,
			0, 0, 0, 99, 99, 0, 0, 99, 99, 99, 99, 0, 3, 0,
			0, 0, 0, 99, 99, 0, 0, 99, 99, 99, 99, 0, 3, 0,
			99, 99, 99, 0, 0, 99, 99, 0, 0, 99, 99, 99, 4, 0,
			99, 99, 99, 0, 0, 99, 99, 0, 0, 99, 99, 99, 4, 0,
			99, 99, 99, 0, 0, 99, 99, 0, 0, 99, 99, 99, 4, 0,
			99, 99, 99, 2, 2, 99, 99, 8, 2, 99, 99, 99, 4, 0,
			1, 0, 0, 99, 99, 0, 0, 99, 99, 99, 99, 7, 3, 0,
			0, 0, 0, 99, 99, 0, 0, 99, 99, 99, 99, 0, 3, 0,
			99, 99, 99, 99, 99, 99, 99, 99, 99, 11, 11, 99, 15, 0,
			5, 5, 5, 0, 0, 5, 5, 0, 0, 16, 16, 5, 1, 14,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 12);
		int Index(Opcode opcode)
		{
			switch (opcode)
			{
			case .Trunc: return 0;
			case .ZExt: return 1;
			case .SExt: return 2;
			case .FPToUI: return 3;
			case .FPToSI: return 4;
			case .UIToFP: return 5;
			case .SIToFP: return 6;
			case .FPTrunc: return 7;
			case .FPExt: return 8;
			case .PtrToInt: return 9;
			case .PtrToAddr: return 10;
			case .IntToPtr: return 11;
			case .BitCast: return 12;
			default: return 13;
			}
		}
		let fromBits = from.ScalarType.PrimitiveSizeInBits;
		let toBits = to.ScalarType.PrimitiveSizeInBits;
		switch (cRules[Index(first) * 14 + Index(second)])
		{
		case 1, 13, 15: combined = first; return true;
		case 2, 16: combined = second; return true;
		case 3: combined = first; return !from.IsVector && to.IsInteger;
		case 4: combined = first; return to == middle;
		case 5: combined = second; return from.IsInteger;
		case 7:
			return (from == to) && (layout != null) && (middle.ScalarType.BitWidth >= layout.PointerBits(from.AddressSpace));
		case 8:
			combined = (from == to) ? .BitCast : (fromBits < toBits) ? first : second;
			return (from == to) || (fromBits != toBits);
		case 9: combined = .ZExt; return true;
		case 11:
			if (layout == null)
				return false;
			let middleBits = (second == .PtrToAddr) ? layout.IndexBits(middle.AddressSpace) : layout.PointerBits(middle.AddressSpace);
			if ((middleBits < fromBits) && (middleBits < toBits))
				return false;
			combined = (toBits < fromBits) ? .Trunc : (toBits > fromBits) ? .ZExt : .BitCast;
			return true;
		case 12: combined = (from.AddressSpace != to.AddressSpace) ? .AddrSpaceCast : .BitCast; return true;
		case 14: combined = .AddrSpaceCast; return true;
		case 17: combined = .UIToFP; return true;
		default: return false;
		}
	}

	/// Casts that may stay as constant expressions.
	static bool IsDesirableCast(Opcode opcode) => (opcode == .Trunc) || (opcode == .PtrToInt) || (opcode == .PtrToAddr) || (opcode == .IntToPtr) ||
		(opcode == .BitCast) || (opcode == .AddrSpaceCast);

	static Constant FoldOrGetCast(Opcode opcode, Constant value, IRType to) => IsDesirableCast(opcode) ? GetCast(opcode, value, to) : FoldCast(opcode, value, to);

	public static Constant GetCast(Opcode opcode, Constant value, IRType to)
	{
		if ((opcode == .BitCast) && (value.mType == to))
			return value;
		return FoldCast(opcode, value, to) ?? value.Context.GetExpr(opcode, to, scope Constant[](value));
	}

	public static Constant FoldCast(Opcode opcode, Constant value, IRType to)
	{
		let context = value.Context;
		if (IsPoison(value))
			return context.GetPoison(to);
		if (IsUndef(value))
		{
			if ((opcode == .ZExt) || (opcode == .SExt) || (opcode == .UIToFP) || (opcode == .SIToFP))
				return context.GetNull(to);
			return context.GetUndef(to);
		}
		if (value.IsNullValue && (to.mKind != .X86AMX) && (opcode != .AddrSpaceCast))
			return context.GetNull(to);
		if (let expr = value as ConstantExpr)
		{
			if (expr.mOpcode.IsCast)
			{
				let source = (Constant)expr.GetOperand(0);
				if (CombineCasts(expr.mOpcode, opcode, source.mType, expr.mType, to, let combined))
					return FoldOrGetCast(combined, source, to);
			}
		}
		if (to.IsVector && value.mType.IsVector && (to.NumElements == value.mType.NumElements) && (to.IsScalableVector == value.mType.IsScalableVector))
		{
			if (let splat = value.SplatValue)
			{
				let result = FoldOrGetCast(opcode, splat, to.ElementType);
				return (result != null) ? context.GetSplat(to, result) : null;
			}
			return MapLanes(to, scope (lane) => FoldOrGetCast(opcode, Extract(value, lane), to.ElementType));
		}
		let integer = value as ConstantInt;
		let fp = value as ConstantFP;
		switch (opcode)
		{
		case .FPTrunc, .FPExt: return (fp != null) ? context.GetFP(to, fp.mValue.Convert(to.FloatKind)) : null;
		case .FPToUI, .FPToSI:
			if (fp == null)
				return null;
			if (fp.mValue.ToInt(to.BitWidth, opcode == .FPToSI) case .Ok(let result))
				return context.GetInt(to, result);
			return context.GetPoison(to);
		case .UIToFP, .SIToFP: return (integer != null) ? context.GetFP(to, .FromInt(to.FloatKind, integer.mValue, opcode == .SIToFP)) : null;
		case .ZExt: return (integer != null) ? context.GetInt(to, integer.mValue.ZExt(to.BitWidth)) : null;
		case .SExt: return (integer != null) ? context.GetInt(to, integer.mValue.SExt(to.BitWidth)) : null;
		case .Trunc: return (integer != null) ? context.GetInt(to, integer.mValue.Trunc(to.BitWidth)) : null;
		case .BitCast:
			let from = value.mType;
			if (from == to)
				return value;
			if (IsAllOnes(value) && !to.IsPtrOrPtrVector)
				return context.GetAllOnes(to);
			if (((integer != null) || (fp != null)) && to.IsVector && !from.IsVector)
				return GetCast(.BitCast, context.GetAggregate(context.GetVector(from, 1), scope Constant[](value)), to);
			if (to.IsVector || (to.PrimitiveSizeInBits != from.PrimitiveSizeInBits) || (to.mKind == .PPCFP128) || (from.mKind == .PPCFP128))
				return null;
			if ((integer != null) && to.IsFloatingPoint)
				return context.GetFP(to, .(to.FloatKind, integer.mValue));
			if ((fp != null) && to.IsInteger)
				return context.GetInt(to, fp.mValue.mBits);
			return null;
		default: return null;
		}
	}

	// Vectors

	public static Constant GetExtractElement(Constant vector, Constant index)
	{
		return FoldExtractElement(vector, index) ?? vector.Context.GetExpr(.ExtractElement, vector.mType.ElementType, scope Constant[](vector, index));
	}

	public static Constant FoldExtractElement(Constant vector, Constant index)
	{
		let context = vector.Context;
		let element = vector.mType.ElementType;
		if (IsPoison(vector) || IsUndef(index))
			return context.GetPoison(element);
		if (IsUndef(vector))
			return context.GetUndef(element);
		let number = index as ConstantInt;
		if (number == null)
			return null;
		let lane = number.mValue.LimitedValue();
		if (!vector.mType.IsScalableVector && (lane >= vector.mType.NumElements))
			return context.GetPoison(element);
		if (let expr = vector as ConstantExpr)
		{
			if (expr.mOpcode == .GetElementPtr)
			{
				let operands = scope List<Constant>();
				for (int i < expr.NumOperands)
				{
					let operand = (Constant)expr.GetOperand(i);
					operands.Add(operand.mType.IsVector ? GetExtractElement(operand, index) : operand);
				}
				return GetGEP(expr.mSourceType, operands, expr.mFlags, expr.mHasInRange, expr.mInRangeLow, expr.mInRangeHigh);
			}
			if (expr.mOpcode == .InsertElement)
			{
				if (let inserted = expr.GetOperand(2) as ConstantInt)
					return (inserted.mValue.LimitedValue() == lane) ? (Constant)expr.GetOperand(1) : GetExtractElement((Constant)expr.GetOperand(0), index);
			}
		}
		if (let found = (lane < vector.mType.NumElements) ? vector.GetElement((int)lane) : null)
			return found;
		return (lane < vector.mType.NumElements) ? vector.SplatValue : null;
	}

	public static Constant GetInsertElement(Constant vector, Constant element, Constant index)
	{
		return FoldInsertElement(vector, element, index) ??
			vector.Context.GetExpr(.InsertElement, vector.mType, scope Constant[](vector, element, index));
	}

	public static Constant FoldInsertElement(Constant vector, Constant element, Constant index)
	{
		let context = vector.Context;
		if (IsUndef(index))
			return context.GetPoison(vector.mType);
		if ((vector is ConstantAggregateZero) && element.IsNullValue)
			return vector;
		let number = index as ConstantInt;
		if ((number == null) || vector.mType.IsScalableVector)
			return null;
		let lane = number.mValue.LimitedValue();
		if (lane >= vector.mType.NumElements)
			return context.GetPoison(vector.mType);
		return MapLanes(vector.mType, scope (i) => ((uint64)i == lane) ? element : Extract(vector, i));
	}

	public static Constant GetShuffleVector(Constant a, Constant b, Span<int32> mask)
	{
		let type = a.Context.GetVector(a.mType.ElementType, (uint64)mask.Length, a.mType.IsScalableVector);
		return FoldShuffleVector(a, b, mask) ?? a.Context.GetExpr(.ShuffleVector, type, scope Constant[](a, b), .None, mask);
	}

	public static Constant FoldShuffleVector(Constant a, Constant b, Span<int32> mask)
	{
		let context = a.Context;
		let element = a.mType.ElementType;
		let type = context.GetVector(element, (uint64)mask.Length, a.mType.IsScalableVector);
		bool allPoison = true, allZero = true;
		for (let lane in mask)
		{
			allPoison &= lane == ShuffleVectorInst.cPoison;
			allZero &= lane == 0;
		}
		if (allPoison)
			return context.GetPoison(type);
		if (allZero)
		{
			let first = Extract(a, 0);
			if (!type.IsScalableVector || first.IsNullValue || IsUndef(first))
				return context.GetSplat(type, first);
		}
		if (type.IsScalableVector)
			return null;
		let count = (int32)a.mType.NumElements;
		let results = scope List<Constant>();
		for (let lane in mask)
			results.Add(((lane < 0) || (lane >= count * 2)) ? context.GetUndef(element) : (lane >= count) ? Extract(b, lane - count) : Extract(a, lane));
		return context.GetAggregate(type, results);
	}

	public static Constant FoldSelect(Constant condition, Constant a, Constant b)
	{
		if (condition.IsNullValue)
			return b;
		if (IsAllOnes(condition))
			return a;
		let context = a.Context;
		if ((condition is ConstantAggregate) && !condition.mType.IsScalableVector)
		{
			let result = MapLanes(condition.mType, scope (lane) =>
				{
					let first = Extract(a, lane);
					let second = Extract(b, lane);
					let choice = condition.GetElement(lane);
					if (IsPoison(choice))
						return context.GetPoison(first.mType);
					if (first == second)
						return first;
					if (IsUndef(choice))
						return IsUndef(first) ? first : second;
					if (!(choice is ConstantInt))
						return null;
					return choice.IsNullValue ? second : first;
				});
			if (result != null)
				return result;
		}
		if (IsPoison(condition))
			return context.GetPoison(a.mType);
		if (IsUndef(condition))
			return IsUndef(a) ? a : b;
		if (a == b)
			return a;
		if (IsPoison(a))
			return b;
		if (IsPoison(b))
			return a;
		if (IsUndef(a) && IsNeverPoison(b))
			return b;
		if (IsUndef(b) && IsNeverPoison(a))
			return a;
		return null;
	}

	static bool IsNeverPoison(Constant constant)
	{
		if ((constant is ConstantInt) || (constant is GlobalVariable) || (constant is ConstantFP) || (constant is ConstantPointerNull) || (constant is IRFunction))
			return true;
		if (IsPoison(constant) || (constant is ConstantExpr) || !constant.mType.IsVector)
			return false;
		for (int i < constant.NumOperands)
		{
			if ((constant.GetOperand(i) is PoisonValue) || (constant.GetOperand(i) is ConstantExpr))
				return false;
		}
		return true;
	}

	public static Constant FoldExtractValue(Constant aggregate, Span<uint32> indices)
	{
		if (indices.IsEmpty)
			return aggregate;
		let element = aggregate.GetElement(indices[0]);
		return (element != null) ? FoldExtractValue(element, indices.Slice(1)) : null;
	}

	public static Constant FoldInsertValue(Constant aggregate, Constant value, Span<uint32> indices)
	{
		if (indices.IsEmpty)
			return value;
		let count = aggregate.mType.IsStruct ? aggregate.mType.mContained.Count : (int)aggregate.mType.NumElements;
		let results = scope List<Constant>();
		for (int i < count)
		{
			var element = aggregate.GetElement(i);
			if ((element != null) && (indices[0] == (uint32)i))
				element = FoldInsertValue(element, value, indices.Slice(1));
			if (element == null)
				return null;
			results.Add(element);
		}
		return aggregate.Context.GetAggregate(aggregate.mType, results);
	}

	// Arithmetic

	public static Constant FoldUnary(Opcode opcode, Constant value)
	{
		if (opcode != .FNeg)
			return null;
		if ((!value.mType.IsVector || value.mType.IsScalableVector) && IsUndef(value))
			return value;
		if (let fp = value as ConstantFP)
			return value.Context.GetFP(value.mType, -fp.mValue);
		if (value.mType.IsVector)
		{
			if (let splat = value.SplatValue)
			{
				let result = FoldUnary(opcode, splat);
				if (result != null)
					return value.Context.GetSplat(value.mType, result);
			}
			return MapLanes(value.mType, scope (lane) => FoldUnary(opcode, Extract(value, lane)));
		}
		return null;
	}

	public static Constant GetScalarOrSplat(IRType type, Constant scalar) => type.IsVector ? type.mContext.GetSplat(type, scalar) : scalar;

	public static Constant GetSplatInt(IRType type, uint64 value) => GetScalarOrSplat(type, type.mContext.GetInt(type.ScalarType, value));

	/// value op identity == value; also identity op value when the operation is commutative.
	static bool IsIdentity(Opcode opcode, Constant constant)
	{
		if (constant.mType.IsIntOrIntVector)
		{
			switch (opcode)
			{
			case .Add, .Or, .Xor, .Sub, .Shl, .LShr, .AShr: return constant.IsNullValue;
			case .Mul, .SDiv, .UDiv: return IsOne(constant);
			case .And: return IsAllOnes(constant);
			default: return false;
			}
		}
		let fp = (constant.mType.IsVector ? constant.SplatValue : constant) as ConstantFP;
		if (fp == null)
			return false;
		switch (opcode)
		{
		case .FAdd: return fp.mValue.IsZero && fp.mValue.IsNegative;
		case .FSub: return fp.mValue.IsZero && !fp.mValue.IsNegative;
		case .FMul, .FDiv: return fp.mValue == APFloat.FromInt(fp.mValue.mKind, .One(2), false);
		default: return false;
		}
	}

	static bool IsDesirableBinOp(Opcode opcode) => (opcode == .Add) || (opcode == .Sub) || (opcode == .Xor);

	static Constant FoldOrGetBinary(Opcode opcode, Constant a, Constant b) => IsDesirableBinOp(opcode) ? GetBinary(opcode, a, b) : FoldBinary(opcode, a, b);

	public static Constant GetBinary(Opcode opcode, Constant a, Constant b, InstFlags flags = .None)
	{
		return FoldBinary(opcode, a, b) ?? a.Context.GetExpr(opcode, a.mType, scope Constant[](a, b), flags);
	}

	static Constant FoldUndef(Opcode opcode, Constant a, Constant b)
	{
		let context = a.Context;
		let type = a.mType;
		let both = IsUndef(a) && IsUndef(b);
		switch (opcode)
		{
		case .Xor: return both ? context.GetNull(type) : context.GetUndef(type);
		case .Add, .Sub: return context.GetUndef(type);
		case .And: return both ? a : context.GetNull(type);
		case .Or: return both ? a : context.GetAllOnes(type);
		case .Mul:
			if (both)
				return a;
			for (let operand in scope Constant[](a, b))
			{
				let integer = (type.IsVector ? operand.SplatValue : operand) as ConstantInt;
				if ((integer != null) && integer.mValue[0])
					return context.GetUndef(type);
			}
			return context.GetNull(type);
		case .SDiv, .UDiv, .URem, .SRem: return (IsUndef(b) || b.IsNullValue) ? context.GetPoison(type) : context.GetNull(type);
		case .LShr, .AShr, .Shl: return IsUndef(b) ? context.GetPoison(type) : context.GetNull(type);
		case .FSub:
			let fp = (type.IsVector ? a.SplatValue : a) as ConstantFP;
			if ((fp != null) && fp.mValue.IsZero && fp.mValue.IsNegative && IsUndef(b))
				return b;
			fallthrough;
		default:
			return both ? a : GetScalarOrSplat(type, context.GetFP(type.ScalarType, .QuietNaN(type.ScalarType.FloatKind)));
		}
	}

	public static Constant FoldBinary(Opcode opcode, Constant a, Constant b)
	{
		let context = a.Context;
		let type = a.mType;
		if (opcode.IsCommutative && IsIdentity(opcode, a))
			return b;
		if (IsIdentity(opcode, b))
			return a;
		if (IsPoison(a) || IsPoison(b))
			return context.GetPoison(type);
		if ((!type.IsVector || type.IsScalableVector) && (IsUndef(a) || IsUndef(b)))
			return FoldUndef(opcode, a, b);

		let left = a as ConstantInt;
		let right = b as ConstantInt;
		if (right != null)
		{
			if (((opcode == .Or) && IsAllOnes(b)) || (((opcode == .And) || (opcode == .Mul)) && b.IsNullValue))
				return b;
			if (opcode.IsIntDivRem && b.IsNullValue)
				return context.GetPoison(type);
			if (((opcode == .URem) || (opcode == .SRem)) && right.mValue.IsOne)
				return context.GetNull(type);
			if (opcode == .And)
			{
				let expr = a as ConstantExpr;
				if ((expr != null) && ((expr.mOpcode == .PtrToInt) || (expr.mOpcode == .PtrToAddr)))
				{
					// The low bits of an aligned address are zero.
					let object = expr.GetOperand(0) as GlobalObject;
					uint64 align = 1;
					if (object is GlobalVariable)
						align = Math.Max(object.mAlign, 1);
					else if ((object is IRFunction) && (object.mModule != null) && (object.mModule.mDataLayout.mFunctionPointerAlign == 0))
						align = 4;
					let knownBits = Math.Min(APInt(64, align).LogBase2, type.BitWidth);
					if ((align > 1) && right.mValue.IsIntN(knownBits))
						return context.GetNull(type);
				}
			}
		}
		else if ((left != null) && opcode.IsCommutative)
			return FoldOrGetBinary(opcode, b, a);

		if (left != null)
		{
			if (right != null)
				return FoldIntegers(opcode, left, right);
			if (a.IsNullValue && ((opcode == .Shl) || (opcode == .LShr) || (opcode == .AShr) || opcode.IsIntDivRem))
				return a;
		}
		else if (let first = a as ConstantFP)
		{
			if (let second = b as ConstantFP)
			{
				switch (opcode)
				{
				case .FAdd: return context.GetFP(type, first.mValue.Add(second.mValue));
				case .FSub: return context.GetFP(type, first.mValue.Sub(second.mValue));
				case .FMul: return context.GetFP(type, first.mValue.Mul(second.mValue));
				case .FDiv: return context.GetFP(type, first.mValue.Div(second.mValue));
				case .FRem: return context.GetFP(type, first.mValue.Rem(second.mValue));
				default:
				}
			}
		}

		if (type.IsVector)
		{
			if (let splatB = b.SplatValue)
			{
				if (opcode.IsIntDivRem && splatB.IsNullValue)
					return context.GetPoison(type);
				if (let splatA = a.SplatValue)
				{
					let result = FoldOrGetBinary(opcode, splatA, splatB);
					return (result != null) ? context.GetSplat(type, result) : null;
				}
			}
			if (!type.IsScalableVector)
				return MapLanes(type, scope (lane) => FoldOrGetBinary(opcode, Extract(a, lane), Extract(b, lane)));
		}

		if (let expr = a as ConstantExpr)
		{
			if ((expr.mOpcode == opcode) && ((opcode == .Add) || (opcode == .Xor)))
			{
				let tail = GetBinary(opcode, (Constant)expr.GetOperand(1), b);
				let tailExpr = tail as ConstantExpr;
				if ((tailExpr == null) || (tailExpr.mOpcode != opcode))
					return GetBinary(opcode, (Constant)expr.GetOperand(0), tail);
			}
		}
		else if ((b is ConstantExpr) && opcode.IsCommutative)
			return FoldBinary(opcode, b, a);

		if (type.IsIntegerOf(1))
		{
			switch (opcode)
			{
			case .Add, .Sub: return GetBinary(.Xor, a, b);
			case .Shl, .LShr, .AShr, .SDiv, .UDiv: return a;
			case .URem, .SRem: return context.GetBool(false);
			default:
			}
		}
		return null;
	}

	static Constant FoldIntegers(Opcode opcode, ConstantInt a, ConstantInt b)
	{
		let context = a.Context;
		let type = a.mType;
		let left = a.mValue;
		let right = b.mValue;
		if (opcode.IsShift && (right.LimitedValue() >= (uint64)left.Width))
			return context.GetPoison(type);
		if (((opcode == .SDiv) || (opcode == .SRem)) && right.IsAllOnes && left.IsSignedMin)
			return context.GetPoison(type);
		APInt result;
		switch (opcode)
		{
		case .Add: result = left + right;
		case .Sub: result = left - right;
		case .Mul: result = left * right;
		case .UDiv: result = left.UDiv(right);
		case .SDiv: result = left.SDiv(right);
		case .URem: result = left.URem(right);
		case .SRem: result = left.SRem(right);
		case .And: result = left & right;
		case .Or: result = left | right;
		case .Xor: result = left ^ right;
		case .Shl: result = left.Shl(right);
		case .LShr: result = left.LShr(right);
		case .AShr: result = left.AShr(right);
		default: return null;
		}
		return context.GetInt(type, result);
	}

	// Comparisons

	public static bool CompareIntegers(CmpPredicate predicate, APInt a, APInt b)
	{
		switch (predicate)
		{
		case .IEQ: return a == b;
		case .INE: return a != b;
		case .IUGT: return a.UGt(b);
		case .IUGE: return a.UGe(b);
		case .IULT: return a.ULt(b);
		case .IULE: return a.ULe(b);
		case .ISGT: return a.SGt(b);
		case .ISGE: return a.SGe(b);
		case .ISLT: return a.SLt(b);
		default: return a.SLe(b);
		}
	}

	public static bool CompareFloats(CmpPredicate predicate, APFloat a, APFloat b)
	{
		let order = a.Compare(b);
		switch (predicate)
		{
		case .FFalse: return false;
		case .OEQ: return order == .Equal;
		case .OGT: return order == .Greater;
		case .OGE: return (order == .Greater) || (order == .Equal);
		case .OLT: return order == .Less;
		case .OLE: return (order == .Less) || (order == .Equal);
		case .ONE: return (order == .Less) || (order == .Greater);
		case .ORD: return order != .Unordered;
		case .UNO: return order == .Unordered;
		case .UEQ: return (order == .Unordered) || (order == .Equal);
		case .UGT: return (order == .Unordered) || (order == .Greater);
		case .UGE: return order != .Less;
		case .ULT: return (order == .Unordered) || (order == .Less);
		case .ULE: return order != .Greater;
		case .UNE: return order != .Equal;
		default: return true;
		}
	}

	/// The predicate holds for equal operands.
	public static bool IsTrueWhenEqual(CmpPredicate predicate)
	{
		switch (predicate)
		{
		case .IEQ, .IUGE, .IULE, .ISGE, .ISLE, .FTrue, .UEQ, .UGE, .ULE: return true;
		default: return false;
		}
	}

	static bool IsUnsafeForEquality(GlobalValue global)
	{
		if (global.IsInterposable || (global.mUnnamedAddr == .Global))
			return true;
		if (global is GlobalVariable)
			return !global.mValueType.IsSized || IsEmpty(global.mValueType);
		return false;
	}

	static bool IsEmpty(IRType type)
	{
		if (type.IsArray)
			return (type.NumElements == 0) || IsEmpty(type.ElementType);
		if (!type.IsStruct)
			return false;
		for (let field in type.mContained)
		{
			if (!IsEmpty(field))
				return false;
		}
		return true;
	}

	static bool AreDistinctGlobals(GlobalValue a, GlobalValue b) => (a != b) && !(a is GlobalIndirect) && !(b is GlobalIndirect) && !IsUnsafeForEquality(a) &&
		!IsUnsafeForEquality(b);

	static bool HasAllZeroIndices(ConstantExpr expr)
	{
		for (int i = 1; i < expr.NumOperands; i++)
		{
			let index = expr.GetOperand(i) as ConstantInt;
			if ((index == null) || !index.mValue.IsZero)
				return false;
		}
		return true;
	}

	/// The strongest known relation between two pointers: IEQ, INE or IUGT.
	static bool FindRelation(Constant a, Constant b, out CmpPredicate relation)
	{
		relation = .INE;
		if (a == b)
		{
			relation = .IEQ;
			return true;
		}
		if (!a.mType.IsPointer)
			return false;
		int Complexity(Constant constant) => (constant is ConstantExpr) ? 3 : (constant is GlobalValue) ? 2 : (constant is BlockAddress) ? 1 : 0;
		if (Complexity(a) < Complexity(b))
		{
			if (!FindRelation(b, a, out relation))
				return false;
			relation = relation.Swapped;
			return true;
		}
		if (let address = a as BlockAddress)
			return (b is ConstantPointerNull) || ((b is BlockAddress) && (((BlockAddress)b).Func != address.Func));
		if (let global = a as GlobalValue)
		{
			if (let other = b as GlobalValue)
				return AreDistinctGlobals(global, other);
			if (b is BlockAddress)
				return true;
			relation = .IUGT;
			return (b is ConstantPointerNull) && (global.mLinkage != .ExternalWeak) && !(global is GlobalIndirect) && (global.mType.AddressSpace == 0);
		}
		let expr = a as ConstantExpr;
		if ((expr == null) || (expr.mOpcode != .GetElementPtr))
			return false;
		let global = expr.GetOperand(0) as GlobalValue;
		if (global == null)
			return false;
		if (b is ConstantPointerNull)
		{
			relation = .IUGT;
			return (global.mLinkage != .ExternalWeak) && expr.mFlags.HasFlag(.InBounds);
		}
		if (let other = b as GlobalValue)
			return HasAllZeroIndices(expr) && AreDistinctGlobals(global, other);
		let otherExpr = b as ConstantExpr;
		if ((otherExpr == null) || (otherExpr.mOpcode != .GetElementPtr))
			return false;
		let other = otherExpr.GetOperand(0) as GlobalValue;
		return (other != null) && HasAllZeroIndices(expr) && HasAllZeroIndices(otherExpr) && AreDistinctGlobals(global, other);
	}

	public static Constant FoldCompare(CmpPredicate predicate, Constant a, Constant b)
	{
		let context = a.Context;
		let type = a.mType.WithScalarType(context.Int1Type);
		Constant Bool(bool value) => value ? context.GetAllOnes(type) : context.GetNull(type);
		if (predicate == .FFalse)
			return Bool(false);
		if (predicate == .FTrue)
			return Bool(true);
		if (IsPoison(a) || IsPoison(b))
			return context.GetPoison(type);
		if (IsUndef(a) || IsUndef(b))
		{
			if (predicate.IsEquality || (predicate.IsInt && (a == b)))
				return context.GetUndef(type);
			return Bool(predicate.IsInt ? IsTrueWhenEqual(predicate) : (predicate >= .UNO) && (predicate <= .UNE));
		}
		if (b.IsNullValue && (predicate == .IUGE))
			return Bool(true);
		if (b.IsNullValue && (predicate == .IULT))
			return Bool(false);
		if (a.mType.IsIntOrIntVector && (a.mType.ScalarType.BitWidth == 1))
		{
			if (predicate == .IEQ)
			{
				let ones = context.GetAllOnes(a.mType);
				return (a is ConstantExpr) ? GetBinary(.Xor, a, GetBinary(.Xor, b, ones)) : GetBinary(.Xor, GetBinary(.Xor, a, ones), b);
			}
			if (predicate == .INE)
				return GetBinary(.Xor, a, b);
		}
		if ((a is ConstantInt) && (b is ConstantInt))
			return Bool(CompareIntegers(predicate, ((ConstantInt)a).mValue, ((ConstantInt)b).mValue));
		if ((a is ConstantFP) && (b is ConstantFP))
			return Bool(CompareFloats(predicate, ((ConstantFP)a).mValue, ((ConstantFP)b).mValue));
		if (a.mType.IsVector)
		{
			let splatA = a.SplatValue;
			let splatB = b.SplatValue;
			if ((splatA != null) && (splatB != null))
			{
				let result = FoldCompare(predicate, splatA, splatB);
				if (result != null)
					return context.GetSplat(type, result);
			}
			return MapLanes(type, scope (lane) => FoldCompare(predicate, Extract(a, lane), Extract(b, lane)));
		}
		if (a.mType.IsFloatingPoint)
		{
			if ((a == b) && ((predicate == .ONE) || (predicate == .UEQ)))
				return Bool(predicate == .UEQ);
			return null;
		}
		if (FindRelation(a, b, let relation))
		{
			switch (relation)
			{
			case .IEQ: return Bool(IsTrueWhenEqual(predicate));
			case .INE:
				if (predicate.IsEquality)
					return Bool(predicate == .INE);
			default:
				let expected = (relation == .IUGT) ? predicate : predicate.Swapped;
				if ((expected == .IUGT) || (expected == .INE) || (expected == .IUGE))
					return Bool(true);
				if ((expected == .IULT) || (expected == .IEQ) || (expected == .IULE))
					return Bool(false);
			}
		}
		if ((!(a is ConstantExpr) && (b is ConstantExpr)) || (a.IsNullValue && !b.IsNullValue))
			return FoldCompare(predicate.Swapped, b, a);
		return null;
	}

	// Addresses

	/// Operands are the base pointer followed by the indices.
	public static Constant GetGEP(IRType sourceType, Span<Constant> operands, InstFlags flags, bool hasInRange = false, APInt low = default,
		APInt high = default)
	{
		let pointer = operands[0];
		let context = pointer.Context;
		if (operands.Length == 1)
			return pointer;
		let values = scope List<Value>();
		for (let operand in operands)
			values.Add(operand);
		let type = context.GetGEPType(pointer, values);
		if (IsPoison(pointer))
			return context.GetPoison(type);
		if (IsUndef(pointer))
			return context.GetUndef(type);
		bool isNoOp = !hasInRange;
		for (int i = 1; i < operands.Length; i++)
			isNoOp &= operands[i].IsNullValue || IsUndef(operands[i]);
		if (isNoOp)
			return (type.IsVector && !pointer.mType.IsVector) ? context.GetSplat(type, pointer) : pointer;

		// Struct indices stay scalar, and scalars are splat when anything else is a vector.
		let full = scope List<Constant>();
		full.Add(pointer);
		var indexed = sourceType;
		for (int i = 1; i < operands.Length; i++)
		{
			var index = operands[i];
			let isStruct = (i > 1) && indexed.IsStruct;
			if (isStruct && index.mType.IsVector)
				index = index.SplatValue;
			else if (!isStruct && type.IsVector && !index.mType.IsVector)
				index = context.GetSplat(context.GetVector(index.mType, type.NumElements, type.IsScalableVector), index);
			full.Add(index);
			if (i > 1)
				indexed = isStruct ? indexed.GetTypeAtIndex(((ConstantInt)index).ZExtValue) : indexed.GetTypeAtIndex(0);
		}
		return context.GetGEPExpr(sourceType, full, flags, hasInRange, low, high);
	}
}
