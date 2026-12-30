// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/PatternMatch.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;

namespace BeefLLVM.IR;

/// A matcher for the shape of a value. Patterns are structs built on the stack by the m_ functions below; parts that match are
/// stored in the variables given to m_Value and friends, also when the whole pattern fails later; other variables keep
/// their values.
interface IPattern
{
	bool Match(Value value);
}

/// Matches any value and stores it.
struct AnyValue : IPattern
{
	Value* mResult;

	public this() { mResult = null; }
	public this(Value* result) { mResult = result; }

	[Inline]
	public bool Match(Value value)
	{
		if (mResult != null)
			*mResult = value;
		return true;
	}
}

/// Matches instances of a class and stores them.
struct ClassPattern<C> : IPattern where C : class
{
	C* mResult;

	public this(C* result) { mResult = result; }

	[Inline]
	public bool Match(Value value)
	{
		let found = value as C;
		if (found == null)
			return false;
		if (mResult != null)
			*mResult = found;
		return true;
	}
}

/// Matches one given value.
struct SpecificValue : IPattern
{
	Value mValue;

	public this(Value value) { mValue = value; }

	[Inline]
	public bool Match(Value value) => value == mValue;
}

/// Matches a value that an earlier part of the same pattern stored.
struct DeferredValue : IPattern
{
	Value* mValue;

	public this(Value* value) { mValue = value; }

	[Inline]
	public bool Match(Value value) => value == *mValue;
}

/// Matches a value with a subpattern and stores it.
struct BoundPattern<T> : IPattern where T : IPattern
{
	Value* mResult;
	T mPattern;

	public this(Value* result, T pattern)
	{
		mResult = result;
		mPattern = pattern;
	}

	public bool Match(Value value)
	{
		if (!mPattern.Match(value))
			return false;
		*mResult = value;
		return true;
	}
}

struct BoundInstruction<T> : IPattern where T : IPattern
{
	Instruction* mResult;
	T mPattern;

	public this(Instruction* result, T pattern)
	{
		mResult = result;
		mPattern = pattern;
	}

	public bool Match(Value value)
	{
		let inst = value as Instruction;
		if ((inst == null) || !mPattern.Match(value))
			return false;
		*mResult = inst;
		return true;
	}
}

struct OrPattern<L, R> : IPattern where L : IPattern where R : IPattern
{
	L mLeft;
	R mRight;

	public this(L left, R right)
	{
		mLeft = left;
		mRight = right;
	}

	public bool Match(Value value) => mLeft.Match(value) || mRight.Match(value);
}

struct AndPattern<L, R> : IPattern where L : IPattern where R : IPattern
{
	L mLeft;
	R mRight;

	public this(L left, R right)
	{
		mLeft = left;
		mRight = right;
	}

	public bool Match(Value value) => mLeft.Match(value) && mRight.Match(value);
}

struct NotPattern<T> : IPattern where T : IPattern
{
	T mPattern;

	public this(T pattern) { mPattern = pattern; }
	public bool Match(Value value) => !mPattern.Match(value);
}

struct OneUsePattern<T> : IPattern where T : IPattern
{
	T mPattern;

	public this(T pattern) { mPattern = pattern; }
	public bool Match(Value value) => value.HasOneUse && mPattern.Match(value);
}

/// Kinds of instructions and constants without parts.
enum PatternKind
{
	Undef, UndefValue, Poison, Constant, ConstantInt, ConstantFP, ConstantExpr, ImmConstant, Zero, BasicBlock, Instruction, BinaryOperator, UnaryOperator, Cmp
}

struct KindPattern : IPattern
{
	PatternKind mKind;
	Constant* mConstant;
	Instruction* mInstruction;

	public this(PatternKind kind, Constant* constant = null, Instruction* instruction = null)
	{
		mKind = kind;
		mConstant = constant;
		mInstruction = instruction;
	}

	/// Undef, or an aggregate made only of undef and poison.
	static bool IsUndef(Value value)
	{
		if (value is UndefValue)
			return true;
		if (!(value is ConstantAggregate))
			return false;
		for (let operand in ((ConstantAggregate)value).Operands)
		{
			if (!IsUndef(operand))
				return false;
		}
		return true;
	}

	bool IsKind(Value value)
	{
		let constant = value as Constant;
		switch (mKind)
		{
		case .Undef: return IsUndef(value);
		case .UndefValue: return value is UndefValue;
		case .Poison: return value is PoisonValue;
		case .Constant: return constant != null;
		case .ConstantInt: return value is ConstantInt;
		case .ConstantFP: return value is ConstantFP;
		case .ConstantExpr: return (constant != null) && ((constant is ConstantExpr) || constant.ContainsConstantExpression);
		case .ImmConstant: return (constant != null) && !(constant is ConstantExpr) && !constant.ContainsConstantExpression;
		case .Zero: return (constant != null) && (constant.IsNullValue || PatternMatch.m_ZeroInt().Match(constant));
		case .BasicBlock: return value is BasicBlock;
		case .Instruction: return value is Instruction;
		case .BinaryOperator: return (value is Instruction) && ((Instruction)value).mOpcode.IsBinaryOp;
		case .UnaryOperator: return (value is Instruction) && (((Instruction)value).mOpcode == .FNeg);
		case .Cmp: return value is CmpInst;
		}
	}

	public bool Match(Value value)
	{
		if (!IsKind(value))
			return false;
		if (mConstant != null)
			*mConstant = (Constant)value;
		if (mInstruction != null)
			*mInstruction = (Instruction)value;
		return true;
	}
}

enum IntTest
{
	Any, ShiftedMask, AllOnes, MaxSigned, Negative, NonNegative, StrictlyPositive, NonPositive, One, Zero, Power2, NegatedPower2, NegatedPower2OrZero, Power2OrZero, SignMask,
	LowBitMask, LowBitMaskOrZero, Compare, Custom
}

/// Integer constants with a property that every element of a vector has to have.
struct IntLeaf : IPattern
{
	IntTest mTest;
	bool mAllowPoison;
	/// Compare only.
	CmpPredicate mPredicate;
	APInt mThreshold;
	delegate bool(APInt) mCustom;
	/// Where to store the constant. Storing the number needs a scalar or a splat.
	Constant* mConstant;
	APInt* mNumber;

	public this(IntTest test, bool allowPoison = true, Constant* constant = null, APInt* number = null)
	{
		mTest = test;
		mAllowPoison = allowPoison;
		mPredicate = .IEQ;
		mThreshold = default;
		mCustom = null;
		mConstant = constant;
		mNumber = number;
	}

	public this(CmpPredicate predicate, APInt threshold) : this(.Compare)
	{
		mPredicate = predicate;
		mThreshold = threshold;
	}

	public this(delegate bool(APInt) custom, Constant* constant = null) : this(.Custom, true, constant)
	{
		mCustom = custom;
	}

	bool Test(APInt value)
	{
		switch (mTest)
		{
		case .Any: return true;
		case .ShiftedMask: return value.IsShiftedMask;
		case .AllOnes: return value.IsAllOnes;
		case .MaxSigned: return value.IsSignedMax;
		case .Negative: return value.IsNegative;
		case .NonNegative: return !value.IsNegative;
		case .StrictlyPositive: return value.IsStrictlyPositive;
		case .NonPositive: return !value.IsStrictlyPositive;
		case .One: return value.IsOne;
		case .Zero: return value.IsZero;
		case .Power2: return value.IsPowerOf2;
		case .NegatedPower2: return value.IsNegatedPowerOf2;
		case .NegatedPower2OrZero: return value.IsZero || value.IsNegatedPowerOf2;
		case .Power2OrZero: return value.IsZero || value.IsPowerOf2;
		case .SignMask: return value.IsSignedMin;
		case .LowBitMask: return value.IsMask;
		case .LowBitMaskOrZero: return value.IsZero || value.IsMask;
		case .Compare: return ConstantFold.CompareIntegers(mPredicate, value, mThreshold);
		case .Custom: return mCustom(value);
		}
	}

	public bool Match(Value value)
	{
		if (let scalar = value as ConstantInt)
			return Test(scalar.mValue) && Store(scalar, scalar.mValue);
		if (!value.mType.IsVector || !(value is Constant))
			return false;
		let vector = (Constant)value;
		if (let splat = vector.GetSplatValue(mNumber != null) as ConstantInt)
			return Test(splat.mValue) && Store(vector, splat.mValue);
		if (vector.mType.IsScalableVector || (mNumber != null))
			return false;
		bool hasElements = false;
		for (int i < (int)vector.mType.NumElements)
		{
			let element = vector.GetElement(i);
			if (element == null)
				return false;
			if (mAllowPoison && (element is PoisonValue))
				continue;
			let number = element as ConstantInt;
			if ((number == null) || !Test(number.mValue))
				return false;
			hasElements = true;
		}
		return hasElements && Store(vector, default);
	}

	bool Store(Constant constant, APInt number)
	{
		if (mConstant != null)
			*mConstant = constant;
		if (mNumber != null)
			*mNumber = number;
		return true;
	}
}

enum FPTest
{
	NaN, NonNaN, Inf, NonInf, Finite, FiniteNonZero, AnyZero, PosZero, NegZero, NonZero, NonZeroNotDenormal, Custom
}

struct FPLeaf : IPattern
{
	FPTest mTest;
	delegate bool(APFloat) mCustom;
	Constant* mConstant;
	APFloat* mNumber;

	public this(FPTest test, APFloat* number = null)
	{
		mTest = test;
		mCustom = null;
		mConstant = null;
		mNumber = number;
	}

	public this(delegate bool(APFloat) custom, Constant* constant = null) : this(.Custom)
	{
		mCustom = custom;
		mConstant = constant;
	}

	bool Test(APFloat value)
	{
		switch (mTest)
		{
		case .NaN: return value.IsNaN;
		case .NonNaN: return !value.IsNaN;
		case .Inf: return value.IsInfinity;
		case .NonInf: return !value.IsInfinity;
		case .Finite: return value.IsFinite;
		case .FiniteNonZero: return value.IsFinite && !value.IsZero;
		case .AnyZero: return value.IsZero;
		case .PosZero: return value.IsZero && !value.IsNegative;
		case .NegZero: return value.IsZero && value.IsNegative;
		case .NonZero: return !value.IsZero;
		case .NonZeroNotDenormal: return !value.IsDenormal && !value.IsZero;
		case .Custom: return mCustom(value);
		}
	}

	public bool Match(Value value)
	{
		if (let scalar = value as ConstantFP)
			return Test(scalar.mValue) && Store(scalar, scalar.mValue);
		if (!value.mType.IsVector || !(value is Constant))
			return false;
		let vector = (Constant)value;
		if (let splat = vector.GetSplatValue(mNumber != null) as ConstantFP)
			return Test(splat.mValue) && Store(vector, splat.mValue);
		if (vector.mType.IsScalableVector || (mNumber != null))
			return false;
		bool hasElements = false;
		for (int i < (int)vector.mType.NumElements)
		{
			let element = vector.GetElement(i);
			if (element == null)
				return false;
			if (element is PoisonValue)
				continue;
			let number = element as ConstantFP;
			if ((number == null) || !Test(number.mValue))
				return false;
			hasElements = true;
		}
		return hasElements && Store(vector, default);
	}

	bool Store(Constant constant, APFloat number)
	{
		if (mConstant != null)
			*mConstant = constant;
		if (mNumber != null)
			*mNumber = number;
		return true;
	}
}

/// An integer constant or splat, whose value is stored.
struct APIntPattern : IPattern
{
	APInt* mResult;
	bool mAllowPoison;

	public this(APInt* result, bool allowPoison)
	{
		mResult = result;
		mAllowPoison = allowPoison;
	}

	public bool Match(Value value)
	{
		var number = value as ConstantInt;
		if (number == null)
		{
			if (!value.mType.IsVector || !(value is Constant))
				return false;
			number = ((Constant)value).GetSplatValue(mAllowPoison) as ConstantInt;
			if (number == null)
				return false;
		}
		*mResult = number.mValue;
		return true;
	}
}

struct APFloatPattern : IPattern
{
	APFloat* mResult;
	bool mAllowPoison;

	public this(APFloat* result, bool allowPoison)
	{
		mResult = result;
		mAllowPoison = allowPoison;
	}

	public bool Match(Value value)
	{
		var number = value as ConstantFP;
		if (number == null)
		{
			if (!value.mType.IsVector || !(value is Constant))
				return false;
			number = ((Constant)value).GetSplatValue(mAllowPoison) as ConstantFP;
			if (number == null)
				return false;
		}
		*mResult = number.mValue;
		return true;
	}
}

/// A scalar integer that fits 64 bits, or an integer or splat with a given value.
struct NumberPattern : IPattern
{
	uint64* mResult;
	/// The value to look for, when mResult is null.
	APInt mWanted;
	bool mAllowPoison;

	public this(uint64* result)
	{
		mResult = result;
		mWanted = default;
		mAllowPoison = false;
	}

	public this(APInt wanted, bool allowPoison)
	{
		mResult = null;
		mWanted = wanted;
		mAllowPoison = allowPoison;
	}

	public bool Match(Value value)
	{
		var number = value as ConstantInt;
		if (mResult != null)
		{
			if ((number == null) && value.mType.IsVector)
				number = (value as Constant)?.SplatValue as ConstantInt;
			if ((number == null) || (number.mValue.ActiveBits > 64))
				return false;
			*mResult = number.mValue.GetWord(0);
			return true;
		}
		if ((number == null) && value.mType.IsVector && (value is Constant))
			number = ((Constant)value).GetSplatValue(mAllowPoison) as ConstantInt;
		return (number != null) && APInt.IsSameValue(number.mValue, mWanted);
	}
}

struct SpecificFPPattern : IPattern
{
	double mWanted;

	public this(double wanted) { mWanted = wanted; }

	public bool Match(Value value)
	{
		var number = value as ConstantFP;
		if ((number == null) && value.mType.IsVector && (value is Constant))
			number = ((Constant)value).GetSplatValue() as ConstantFP;
		return (number != null) && number.mValue.IsExactlyValue(mWanted);
	}
}

/// A set of binary operators.
static class BinaryOps
{
	public const uint32 cAll = 0x3FFFF;
	[Inline]
	public static uint32 Of(Opcode opcode) => opcode.IsBinaryOp ? ((uint32)1 << (int32)((int)opcode - (int)Opcode.Add)) : 0;
}

struct BinaryPattern<L, R> : IPattern where L : IPattern where R : IPattern
{
	uint32 mOpcodes;
	InstFlags mFlags;
	bool mCommutes;
	L mLeft;
	R mRight;

	public this(uint32 opcodes, InstFlags flags, bool commutes, L left, R right)
	{
		mOpcodes = opcodes;
		mFlags = flags;
		mCommutes = commutes;
		mLeft = left;
		mRight = right;
	}

	public bool Match(Value value)
	{
		User user;
		if (let inst = value as Instruction)
		{
			if (((BinaryOps.Of(inst.mOpcode) & mOpcodes) == 0) || ((inst.mFlags & mFlags) != mFlags))
				return false;
			user = inst;
		}
		else
		{
			// Only patterns with wrapping flags look through constant expressions.
			let expr = value as ConstantExpr;
			if ((expr == null) || ((mFlags & (.NSW | .NUW)) == 0) || ((BinaryOps.Of(expr.mOpcode) & mOpcodes) == 0) || ((expr.mFlags & mFlags) != mFlags))
				return false;
			user = expr;
		}
		let left = user.GetOperand(0);
		let right = user.GetOperand(1);
		return (mLeft.Match(left) && mRight.Match(right)) || (mCommutes && mLeft.Match(right) && mRight.Match(left));
	}
}

/// xor, or the equivalent sub nuw from a mask of low bits.
struct XorLikePattern<L, R> : IPattern where L : IPattern where R : IPattern
{
	L mLeft;
	R mRight;

	public this(L left, R right)
	{
		mLeft = left;
		mRight = right;
	}

	public bool Match(Value value)
	{
		let inst = value as Instruction;
		if (inst == null)
			return false;
		let isMaskSub = (inst.mOpcode == .Sub) && inst.HasNoUnsignedWrap && PatternMatch.m_LowBitMask().Match(inst.GetOperand(0));
		if (!isMaskSub && (inst.mOpcode != .Xor))
			return false;
		let left = inst.GetOperand(0);
		let right = inst.GetOperand(1);
		return (mLeft.Match(left) && mRight.Match(right)) || (mLeft.Match(right) && mRight.Match(left));
	}
}

struct ExactPattern<T> : IPattern where T : IPattern
{
	T mPattern;

	public this(T pattern) { mPattern = pattern; }

	public bool Match(Value value)
	{
		let user = value as User;
		return (user != null) && user.OperatorFlags.HasFlag(.Exact) && mPattern.Match(value);
	}
}

/// Requires fast-math flags in addition to the pattern.
struct FlagsPattern<T> : IPattern where T : IPattern
{
	InstFlags mFlags;
	T mPattern;

	public this(InstFlags flags, T pattern)
	{
		mFlags = flags;
		mPattern = pattern;
	}

	public bool Match(Value value)
	{
		let inst = value as Instruction;
		return (inst != null) && ((inst.mFlags & mFlags) == mFlags) && mPattern.Match(value);
	}
}

struct FNegPattern<T> : IPattern where T : IPattern
{
	T mPattern;

	public this(T pattern) { mPattern = pattern; }

	public bool Match(Value value)
	{
		let inst = value as Instruction;
		if (inst == null)
			return false;
		if (inst.mOpcode == .FNeg)
			return mPattern.Match(inst.GetOperand(0));
		if (inst.mOpcode != .FSub)
			return false;
		let zero = inst.mFlags.HasFlag(.NoSignedZeros) ? PatternMatch.m_AnyZeroFP() : PatternMatch.m_NegZeroFP();
		return zero.Match(inst.GetOperand(0)) && mPattern.Match(inst.GetOperand(1));
	}
}

/// Shift by a constant, or the value itself with a shift of zero.
struct ShiftOrSelfPattern<T> : IPattern where T : IPattern
{
	Opcode mOpcode;
	T mPattern;
	uint64* mAmount;

	public this(Opcode opcode, T pattern, uint64* amount)
	{
		mOpcode = opcode;
		mPattern = pattern;
		mAmount = amount;
	}

	public bool Match(Value value)
	{
		let inst = value as Instruction;
		if ((inst != null) && (inst.mOpcode == mOpcode))
			return NumberPattern(mAmount).Match(inst.GetOperand(1)) && mPattern.Match(inst.GetOperand(0));
		*mAmount = 0;
		return mPattern.Match(value);
	}
}

struct ComparePattern<L, R> : IPattern where L : IPattern where R : IPattern
{
	/// Which instructions to look at.
	bool mInts;
	bool mFloats;
	bool mCommutes;
	/// Where to store the predicate, or the wanted one when null.
	SameSignPredicate* mResult;
	SameSignPredicate mWanted;
	bool mAnyPredicate;
	L mLeft;
	R mRight;

	public this(bool ints, bool floats, bool commutes, SameSignPredicate* result, L left, R right)
	{
		mInts = ints;
		mFloats = floats;
		mCommutes = commutes;
		mResult = result;
		mWanted = default;
		mAnyPredicate = true;
		mLeft = left;
		mRight = right;
	}

	public this(bool ints, bool floats, bool commutes, SameSignPredicate wanted, L left, R right)
	{
		mInts = ints;
		mFloats = floats;
		mCommutes = commutes;
		mResult = null;
		mWanted = wanted;
		mAnyPredicate = false;
		mLeft = left;
		mRight = right;
	}

	public bool Match(Value value)
	{
		let cmp = value as CmpInst;
		if ((cmp == null) || (cmp.mPredicate.IsInt ? !mInts : !mFloats))
			return false;
		let left = cmp.GetOperand(0);
		let right = cmp.GetOperand(1);
		if ((mAnyPredicate || SameSignPredicate.Matching(cmp.CmpPredicate, mWanted).HasValue) && mLeft.Match(left) && mRight.Match(right))
		{
			if (mResult != null)
				*mResult = cmp.CmpPredicate;
			return true;
		}
		if (mCommutes && (mAnyPredicate || SameSignPredicate.Matching(cmp.CmpPredicate, mWanted.Swapped).HasValue) && mLeft.Match(right) && mRight.Match(left))
		{
			if (mResult != null)
				*mResult = cmp.CmpPredicate.Swapped;
			return true;
		}
		return false;
	}
}

/// An instruction with an opcode and patterns for its first operands.
struct OperandsPattern<A, B, C> : IPattern where A : IPattern where B : IPattern where C : IPattern
{
	Opcode mOpcode;
	int mCount;
	/// The second and third operand may change places.
	bool mCommutes;
	A mFirst;
	B mSecond;
	C mThird;

	public this(Opcode opcode, int count, bool commutes, A first, B second, C third)
	{
		mOpcode = opcode;
		mCount = count;
		mCommutes = commutes;
		mFirst = first;
		mSecond = second;
		mThird = third;
	}

	public bool Match(Value value)
	{
		let inst = value as Instruction;
		if ((inst == null) || (inst.mOpcode != mOpcode) || !mFirst.Match(inst.GetOperand(0)))
			return false;
		if (mCount == 1)
			return true;
		if (mCount == 2)
			return mSecond.Match(inst.GetOperand(1));
		return (mSecond.Match(inst.GetOperand(1)) && mThird.Match(inst.GetOperand(2))) ||
			(mCommutes && mSecond.Match(inst.GetOperand(2)) && mThird.Match(inst.GetOperand(1)));
	}
}

struct GEPPattern<P, I> : IPattern where P : IPattern where I : IPattern
{
	P mPointer;
	I mIndex;

	public this(P pointer, I index)
	{
		mPointer = pointer;
		mIndex = index;
	}

	public bool Match(Value value)
	{
		let gep = value as GetElementPtrInst;
		return (gep != null) && (gep.NumOperands == 2) && mPointer.Match(gep.GetOperand(0)) && mIndex.Match(gep.GetOperand(1));
	}
}

struct PtrAddPattern<P, I> : IPattern where P : IPattern where I : IPattern
{
	P mPointer;
	I mOffset;

	public this(P pointer, I offset)
	{
		mPointer = pointer;
		mOffset = offset;
	}

	public bool Match(Value value)
	{
		let gep = InstCast.AsGEPOperator(value);
		return (gep != null) && gep.GEPSourceType.IsIntegerOf(8) && mPointer.Match(gep.GetOperand(0)) && mOffset.Match(gep.GetOperand(1));
	}
}

/// What a shuffle mask has to look like.
struct MaskPattern
{
	public enum Test { Any, Zero, Specific, SplatOrPoison }
	Test mTest;
	Span<int32> mWanted;
	Span<int32>* mResult;
	int* mSplatIndex;

	public this(Test test, Span<int32> wanted = default, Span<int32>* result = null, int* splatIndex = null)
	{
		mTest = test;
		mWanted = wanted;
		mResult = result;
		mSplatIndex = splatIndex;
	}

	public bool Match(Span<int32> mask)
	{
		switch (mTest)
		{
		case .Any:
			*mResult = mask;
			return true;
		case .Zero:
			for (let lane in mask)
			{
				if (lane > 0)
					return false;
			}
			return true;
		case .Specific:
			if (mask.Length != mWanted.Length)
				return false;
			for (int i < mask.Length)
			{
				if (mask[i] != mWanted[i])
					return false;
			}
			return true;
		case .SplatOrPoison:
			int32 found = -1;
			for (let lane in mask)
			{
				if (lane == -1)
					continue;
				if ((found != -1) && (lane != found))
					return false;
				found = lane;
			}
			if (found == -1)
				return false;
			*mSplatIndex = found;
			return true;
		}
	}
}

struct ShufflePattern<L, R> : IPattern where L : IPattern where R : IPattern
{
	L mLeft;
	R mRight;
	MaskPattern mMask;

	public this(L left, R right, MaskPattern mask)
	{
		mLeft = left;
		mRight = right;
		mMask = mask;
	}

	public bool Match(Value value)
	{
		let shuffle = value as ShuffleVectorInst;
		return (shuffle != null) && mLeft.Match(shuffle.GetOperand(0)) && mRight.Match(shuffle.GetOperand(1)) && mMask.Match(shuffle.mMask);
	}
}

struct CastPattern<T> : IPattern where T : IPattern
{
	Opcode mOpcode;
	InstFlags mFlags;
	bool mAllowExpressions;
	T mPattern;

	public this(Opcode opcode, InstFlags flags, bool allowExpressions, T pattern)
	{
		mOpcode = opcode;
		mFlags = flags;
		mAllowExpressions = allowExpressions;
		mPattern = pattern;
	}

	public bool Match(Value value)
	{
		if (let inst = value as Instruction)
			return (inst.mOpcode == mOpcode) && ((inst.mFlags & mFlags) == mFlags) && mPattern.Match(inst.GetOperand(0));
		if (!mAllowExpressions)
			return false;
		let expr = value as ConstantExpr;
		return (expr != null) && (expr.mOpcode == mOpcode) && mPattern.Match(expr.GetOperand(0));
	}
}

struct PtrToIntSameSizePattern<T> : IPattern where T : IPattern
{
	DataLayout mLayout;
	T mPattern;

	public this(DataLayout layout, T pattern)
	{
		mLayout = layout;
		mPattern = pattern;
	}

	public bool Match(Value value)
	{
		let user = value as User;
		return (user != null) && (user.OperatorOpcode == .PtrToInt) && (mLayout.SizeInBits(user.mType) == mLayout.SizeInBits(user.GetOperand(0).mType)) &&
			mPattern.Match(user.GetOperand(0));
	}
}

/// A bitcast that keeps the number of elements.
struct ElementWiseBitCastPattern<T> : IPattern where T : IPattern
{
	T mPattern;

	public this(T pattern) { mPattern = pattern; }

	public bool Match(Value value)
	{
		let inst = value as Instruction;
		if ((inst == null) || (inst.mOpcode != .BitCast))
			return false;
		let from = inst.GetOperand(0).mType;
		let to = inst.mType;
		return (from.IsVector == to.IsVector) && (!from.IsVector || (from.ElementCount == to.ElementCount)) && mPattern.Match(inst.GetOperand(0));
	}
}

struct BranchPattern<C, T, F> : IPattern where C : IPattern where T : IPattern where F : IPattern
{
	C mCondition;
	T mTrue;
	F mFalse;

	public this(C condition, T ifTrue, F ifFalse)
	{
		mCondition = condition;
		mTrue = ifTrue;
		mFalse = ifFalse;
	}

	public bool Match(Value value)
	{
		let inst = value as Instruction;
		return (inst != null) && (inst.mOpcode == .Br) && (inst.NumOperands == 3) && mCondition.Match(inst.GetOperand(0)) && mTrue.Match(inst.GetOperand(1)) &&
			mFalse.Match(inst.GetOperand(2));
	}
}

struct UnconditionalBranchPattern : IPattern
{
	BasicBlock* mTarget;

	public this(BasicBlock* target) { mTarget = target; }

	public bool Match(Value value)
	{
		let inst = value as Instruction;
		if ((inst == null) || (inst.mOpcode != .Br) || (inst.NumOperands != 1))
			return false;
		*mTarget = (BasicBlock)inst.GetOperand(0);
		return true;
	}
}

enum MinMaxKinds
{
	SMax = 1, SMin = 2, UMax = 4, UMin = 8, OrdFMax = 0x10, OrdFMin = 0x20, UnordFMax = 0x40, UnordFMin = 0x80
}

/// A minimum or maximum, written as an intrinsic or as a compare and select.
struct MinMaxPattern<L, R> : IPattern where L : IPattern where R : IPattern
{
	MinMaxKinds mKinds;
	bool mCommutes;
	L mLeft;
	R mRight;

	public this(MinMaxKinds kinds, bool commutes, L left, R right)
	{
		mKinds = kinds;
		mCommutes = commutes;
		mLeft = left;
		mRight = right;
	}

	static MinMaxKinds KindOf(CmpPredicate predicate)
	{
		switch (predicate)
		{
		case .ISGT, .ISGE: return .SMax;
		case .ISLT, .ISLE: return .SMin;
		case .IUGT, .IUGE: return .UMax;
		case .IULT, .IULE: return .UMin;
		case .OGT, .OGE: return .OrdFMax;
		case .OLT, .OLE: return .OrdFMin;
		case .UGT, .UGE: return .UnordFMax;
		case .ULT, .ULE: return .UnordFMin;
		default: return default;
		}
	}

	public bool Match(Value value)
	{
		let inst = value as Instruction;
		if (inst == null)
			return false;
		Value left = null, right = null;
		if (inst.mOpcode == .Call)
		{
			MinMaxKinds kind;
			switch (inst.IntrinsicID)
			{
			case .Smax: kind = .SMax;
			case .Smin: kind = .SMin;
			case .Umax: kind = .UMax;
			case .Umin: kind = .UMin;
			default: return false;
			}
			if ((mKinds & kind) == 0)
				return false;
			left = inst.GetOperand(0);
			right = inst.GetOperand(1);
		}
		else
		{
			if (inst.mOpcode != .Select)
				return false;
			let cmp = inst.GetOperand(0) as CmpInst;
			if (cmp == null)
				return false;
			let ifTrue = inst.GetOperand(1);
			let ifFalse = inst.GetOperand(2);
			left = cmp.GetOperand(0);
			right = cmp.GetOperand(1);
			if (((ifTrue != left) || (ifFalse != right)) && ((ifTrue != right) || (ifFalse != left)))
				return false;
			if ((mKinds & KindOf((left == ifTrue) ? cmp.mPredicate : cmp.mPredicate.Inverse)) == 0)
				return false;
		}
		return (mLeft.Match(left) && mRight.Match(right)) || (mCommutes && mLeft.Match(right) && mRight.Match(left));
	}
}

struct UAddWithOverflowPattern<L, R, S> : IPattern where L : IPattern where R : IPattern where S : IPattern
{
	L mLeft;
	R mRight;
	S mSum;

	public this(L left, R right, S sum)
	{
		mLeft = left;
		mRight = right;
		mSum = sum;
	}

	public bool Match(Value value)
	{
		let cmp = value as CmpInst;
		if ((cmp == null) || !cmp.mPredicate.IsInt)
			return false;
		let predicate = cmp.mPredicate;
		let left = cmp.GetOperand(0);
		let right = cmp.GetOperand(1);
		Value a = null, b = null;
		// (a + b) u< a, (a + b) u< b
		if ((predicate == .IULT) && PatternMatch.m_Add(AnyValue(&a), AnyValue(&b)).Match(left) && ((right == a) || (right == b)))
			return mLeft.Match(a) && mRight.Match(b) && mSum.Match(left);
		// a >u (a + b), b >u (a + b)
		if ((predicate == .IUGT) && PatternMatch.m_Add(AnyValue(&a), AnyValue(&b)).Match(right) && ((left == a) || (left == b)))
			return mLeft.Match(a) && mRight.Match(b) && mSum.Match(right);
		// (a ^ -1) <u b
		if ((predicate == .IULT) && left.HasOneUse && PatternMatch.m_Not(AnyValue(&a)).Match(left))
			return mLeft.Match(a) && mRight.Match(right) && mSum.Match(left);
		// b > u (a ^ -1)
		if ((predicate == .IUGT) && right.HasOneUse && PatternMatch.m_Not(AnyValue(&a)).Match(right))
			return mLeft.Match(a) && mRight.Match(left) && mSum.Match(right);
		// (a + 1) == 0, (1 + a) == 0
		if (predicate == .IEQ)
		{
			let one = PatternMatch.m_One();
			if (PatternMatch.m_Add(AnyValue(&a), AnyValue(&b)).Match(left) && PatternMatch.m_ZeroInt().Match(right) && (one.Match(a) || one.Match(b)))
				return mLeft.Match(a) && mRight.Match(b) && mSum.Match(left);
			if (PatternMatch.m_ZeroInt().Match(left) && PatternMatch.m_Add(AnyValue(&a), AnyValue(&b)).Match(right) && (one.Match(a) || one.Match(b)))
				return mLeft.Match(a) && mRight.Match(b) && mSum.Match(right);
		}
		return false;
	}
}

struct ArgumentPattern<T> : IPattern where T : IPattern
{
	int mIndex;
	T mPattern;

	public this(int index, T pattern)
	{
		mIndex = index;
		mPattern = pattern;
	}

	public bool Match(Value value)
	{
		let call = value as CallBase;
		return (call != null) && (call.mOpcode == .Call) && mPattern.Match(call.GetOperand(mIndex));
	}
}

/// A call to an intrinsic, with patterns for its first arguments.
struct IntrinsicPattern<A, B, C> : IPattern where A : IPattern where B : IPattern where C : IPattern
{
	IntrinsicID mID;
	int mCount;
	bool mCommutes;
	A mFirst;
	B mSecond;
	C mThird;

	public this(IntrinsicID id, int count, bool commutes, A first, B second, C third)
	{
		mID = id;
		mCount = count;
		mCommutes = commutes;
		mFirst = first;
		mSecond = second;
		mThird = third;
	}

	public bool Match(Value value)
	{
		let inst = value as Instruction;
		if ((inst == null) || (inst.mOpcode != .Call) || (inst.IntrinsicID != mID))
			return false;
		if (mCount == 0)
			return true;
		if (mCount == 1)
			return mFirst.Match(inst.GetOperand(0));
		if (!mFirst.Match(inst.GetOperand(0)) || !mSecond.Match(inst.GetOperand(1)))
			return mCommutes && mFirst.Match(inst.GetOperand(1)) && mSecond.Match(inst.GetOperand(0));
		return (mCount == 2) || mThird.Match(inst.GetOperand(2));
	}
}

struct SignumPattern<T> : IPattern where T : IPattern
{
	T mPattern;

	public this(T pattern) { mPattern = pattern; }

	public bool Match(Value value)
	{
		let bits = value.mType.ScalarType.PrimitiveSizeInBits;
		if (bits == 0)
			return false;
		// (x >> 31) | (-x >>u 31)
		Value x = null;
		let shift = PatternMatch.m_SpecificInt((uint64)bits - 1);
		return PatternMatch.m_c_Or(PatternMatch.m_AShr(AnyValue(&x), shift), PatternMatch.m_LShr(PatternMatch.m_Neg(DeferredValue(&x)), shift)).Match(value) &&
			mPattern.Match(x);
	}
}

struct ExtractValuePattern<T> : IPattern where T : IPattern
{
	/// -1 for any index.
	int mIndex;
	T mPattern;

	public this(int index, T pattern)
	{
		mIndex = index;
		mPattern = pattern;
	}

	public bool Match(Value value)
	{
		let inst = value as ValueIndexInst;
		if ((inst == null) || (inst.mOpcode != .ExtractValue))
			return false;
		return ((mIndex == -1) || ((inst.mIndices.Count == 1) && (inst.mIndices[0] == (uint32)mIndex))) && mPattern.Match(inst.GetOperand(0));
	}
}

struct InsertValuePattern<L, R> : IPattern where L : IPattern where R : IPattern
{
	int mIndex;
	L mAggregate;
	R mElement;

	public this(int index, L aggregate, R element)
	{
		mIndex = index;
		mAggregate = aggregate;
		mElement = element;
	}

	public bool Match(Value value)
	{
		let inst = value as ValueIndexInst;
		return (inst != null) && (inst.mOpcode == .InsertValue) && mAggregate.Match(inst.GetOperand(0)) && mElement.Match(inst.GetOperand(1)) &&
			(inst.mIndices.Count == 1) && (inst.mIndices[0] == (uint32)mIndex);
	}
}

/// and / or of booleans, also when written as a select.
struct LogicalPattern<L, R> : IPattern where L : IPattern where R : IPattern
{
	bool mAnd;
	bool mOr;
	bool mCommutes;
	L mLeft;
	R mRight;

	public this(bool and, bool or, bool commutes, L left, R right)
	{
		mAnd = and;
		mOr = or;
		mCommutes = commutes;
		mLeft = left;
		mRight = right;
	}

	public bool Match(Value value)
	{
		let inst = value as Instruction;
		if ((inst == null) || !inst.mType.ScalarType.IsIntegerOf(1))
			return false;
		Value left = null, right = null;
		switch (inst.mOpcode)
		{
		case .And, .Or:
			if ((inst.mOpcode == .And) ? !mAnd : !mOr)
				return false;
			left = inst.GetOperand(0);
			right = inst.GetOperand(1);
		case .Select:
			left = inst.GetOperand(0);
			if (left.mType != inst.mType)
				return false;
			let ifTrue = inst.GetOperand(1) as Constant;
			let ifFalse = inst.GetOperand(2) as Constant;
			if (mAnd && (ifFalse != null) && ifFalse.IsNullValue)
				right = inst.GetOperand(1);
			else if (mOr && (ifTrue != null) && ifTrue.IsOneValue)
				right = inst.GetOperand(2);
			else
				return false;
		default:
			return false;
		}
		return (mLeft.Match(left) && mRight.Match(right)) || (mCommutes && mLeft.Match(right) && mRight.Match(left));
	}
}

struct SplatPattern<T> : IPattern where T : IPattern
{
	T mPattern;

	public this(T pattern) { mPattern = pattern; }

	public bool Match(Value value)
	{
		let splat = (value as Constant)?.GetSplatValue();
		return (splat != null) && mPattern.Match(splat);
	}
}

/// Constructors for patterns, named as upstream's.
static class PatternMatch
{
	[Inline]
	public static bool Match<T>(Value value, T pattern) where T : IPattern => pattern.Match(value);

	public static bool Match(Span<int32> mask, MaskPattern pattern) => pattern.Match(mask);

	[Inline]
	public static AnyValue m_Value() => .();

	[Inline]
	public static AnyValue m_Value(ref Value value) => .(&value);

	[Inline]
	public static BoundPattern<T> m_Value<T>(ref Value value, T pattern) where T : IPattern => .(&value, pattern);

	[Inline]
	public static SpecificValue m_Specific(Value value) => .(value);
	[Inline]
	public static SpecificValue m_SpecificBB(BasicBlock value) => .(value);

	[Inline]
	public static DeferredValue m_Deferred(ref Value value) => .(&value);

	public static KindPattern m_Undef() => .(.Undef);
	public static KindPattern m_UndefValue() => .(.UndefValue);
	public static KindPattern m_Poison() => .(.Poison);
	public static KindPattern m_Constant() => .(.Constant);
	public static KindPattern m_ConstantInt() => .(.ConstantInt);
	public static KindPattern m_ConstantFP() => .(.ConstantFP);
	public static KindPattern m_ConstantExpr() => .(.ConstantExpr);
	public static KindPattern m_ImmConstant() => .(.ImmConstant);
	public static KindPattern m_Zero() => .(.Zero);
	public static KindPattern m_BasicBlock() => .(.BasicBlock);
	public static KindPattern m_Instruction() => .(.Instruction);
	public static KindPattern m_BinOp() => .(.BinaryOperator);
	public static KindPattern m_UnOp() => .(.UnaryOperator);
	public static KindPattern m_Cmp() => .(.Cmp);

	[Inline]
	public static KindPattern m_Constant(ref Constant constant) => .(.Constant, &constant);

	[Inline]
	public static KindPattern m_ImmConstant(ref Constant constant) => .(.ImmConstant, &constant);

	[Inline]
	public static KindPattern m_Instruction(ref Instruction inst) => .(.Instruction, null, &inst);

	[Inline]
	public static BoundInstruction<T> m_Instruction<T>(ref Instruction inst, T pattern) where T : IPattern => .(&inst, pattern);

	[Inline]
	public static KindPattern m_BinOp(ref Instruction inst) => .(.BinaryOperator, null, &inst);

	[Inline]
	public static KindPattern m_UnOp(ref Instruction inst) => .(.UnaryOperator, null, &inst);

	[Inline]
	public static ClassPattern<BasicBlock> m_BasicBlock(ref BasicBlock block) => .(&block);

	[Inline]
	public static ClassPattern<ConstantInt> m_ConstantInt(ref ConstantInt constant) => .(&constant);

	[Inline]
	public static ClassPattern<ConstantFP> m_ConstantFP(ref ConstantFP constant) => .(&constant);

	[Inline]
	public static NumberPattern m_ConstantInt(ref uint64 number) => .(&number);

	[Inline]
	public static APIntPattern m_APInt(ref APInt number) => .(&number, false);

	[Inline]
	public static APIntPattern m_APIntAllowPoison(ref APInt number) => .(&number, true);

	[Inline]
	public static APIntPattern m_APIntForbidPoison(ref APInt number) => .(&number, false);

	[Inline]
	public static APFloatPattern m_APFloat(ref APFloat number) => .(&number, false);

	[Inline]
	public static APFloatPattern m_APFloatAllowPoison(ref APFloat number) => .(&number, true);

	public static NumberPattern m_SpecificInt(APInt number) => .(number, false);
	public static NumberPattern m_SpecificInt(uint64 number) => .(APInt(64, number), false);
	public static NumberPattern m_SpecificIntAllowPoison(APInt number) => .(number, true);
	public static NumberPattern m_SpecificIntAllowPoison(uint64 number) => .(APInt(64, number), true);
	public static SpecificFPPattern m_SpecificFP(double number) => .(number);
	public static SpecificFPPattern m_FPOne() => .(1.0);

	public static IntLeaf m_CheckedInt(delegate bool(APInt) test) => .(test);
	[Inline]
	public static IntLeaf m_CheckedInt(ref Constant constant, delegate bool(APInt) test) => .(test, &constant);
	public static FPLeaf m_CheckedFp(delegate bool(APFloat) test) => .(test);
	[Inline]
	public static FPLeaf m_CheckedFp(ref Constant constant, delegate bool(APFloat) test) => .(test, &constant);

	public static IntLeaf m_AnyIntegralConstant() => .(.Any);
	public static IntLeaf m_ShiftedMask() => .(.ShiftedMask);
	public static IntLeaf m_AllOnes() => .(.AllOnes);
	public static IntLeaf m_AllOnesForbidPoison() => .(.AllOnes, false);
	public static IntLeaf m_MaxSignedValue() => .(.MaxSigned);
	public static IntLeaf m_Negative() => .(.Negative);
	public static IntLeaf m_NonNegative() => .(.NonNegative);
	public static IntLeaf m_StrictlyPositive() => .(.StrictlyPositive);
	public static IntLeaf m_NonPositive() => .(.NonPositive);
	public static IntLeaf m_One() => .(.One);
	public static IntLeaf m_ZeroInt() => .(.Zero);
	public static IntLeaf m_Power2() => .(.Power2);
	public static IntLeaf m_NegatedPower2() => .(.NegatedPower2);
	public static IntLeaf m_NegatedPower2OrZero() => .(.NegatedPower2OrZero);
	public static IntLeaf m_Power2OrZero() => .(.Power2OrZero);
	public static IntLeaf m_SignMask() => .(.SignMask);
	public static IntLeaf m_LowBitMask() => .(.LowBitMask);
	public static IntLeaf m_LowBitMaskOrZero() => .(.LowBitMaskOrZero);
	public static IntLeaf m_SpecificInt_ICMP(CmpPredicate predicate, APInt threshold) => .(predicate, threshold);

	[Inline]
	static IntLeaf Capture(IntTest test, ref APInt number) => .(test, true, null, &number);

	public static IntLeaf m_MaxSignedValue(ref APInt number) => Capture(.MaxSigned, ref number);
	public static IntLeaf m_Negative(ref APInt number) => Capture(.Negative, ref number);
	public static IntLeaf m_NonNegative(ref APInt number) => Capture(.NonNegative, ref number);
	public static IntLeaf m_StrictlyPositive(ref APInt number) => Capture(.StrictlyPositive, ref number);
	public static IntLeaf m_NonPositive(ref APInt number) => Capture(.NonPositive, ref number);
	public static IntLeaf m_Power2(ref APInt number) => Capture(.Power2, ref number);
	public static IntLeaf m_NegatedPower2(ref APInt number) => Capture(.NegatedPower2, ref number);
	public static IntLeaf m_NegatedPower2OrZero(ref APInt number) => Capture(.NegatedPower2OrZero, ref number);
	public static IntLeaf m_Power2OrZero(ref APInt number) => Capture(.Power2OrZero, ref number);
	public static IntLeaf m_LowBitMask(ref APInt number) => Capture(.LowBitMask, ref number);
	public static IntLeaf m_LowBitMaskOrZero(ref APInt number) => Capture(.LowBitMaskOrZero, ref number);

	public static FPLeaf m_NaN() => .(.NaN);
	public static FPLeaf m_NonNaN() => .(.NonNaN);
	public static FPLeaf m_Inf() => .(.Inf);
	public static FPLeaf m_NonInf() => .(.NonInf);
	public static FPLeaf m_Finite() => .(.Finite);
	public static FPLeaf m_FiniteNonZero() => .(.FiniteNonZero);
	public static FPLeaf m_AnyZeroFP() => .(.AnyZero);
	public static FPLeaf m_PosZeroFP() => .(.PosZero);
	public static FPLeaf m_NegZeroFP() => .(.NegZero);
	public static FPLeaf m_NonZeroFP() => .(.NonZero);
	public static FPLeaf m_NonZeroNotDenormalFP() => .(.NonZeroNotDenormal);

	[Inline]
	public static FPLeaf m_Finite(ref APFloat number) => .(.Finite, &number);

	[Inline]
	public static FPLeaf m_FiniteNonZero(ref APFloat number) => .(.FiniteNonZero, &number);

	[Inline]
	public static SplatPattern<T> m_ConstantSplat<T>(T pattern) where T : IPattern => .(pattern);
	[Inline]
	public static NotPattern<T> m_Unless<T>(T pattern) where T : IPattern => .(pattern);
	[Inline]
	public static OneUsePattern<T> m_OneUse<T>(T pattern) where T : IPattern => .(pattern);
	[Inline]
	public static OrPattern<L, R> m_CombineOr<L, R>(L l, R r) where L : IPattern where R : IPattern => .(l, r);
	[Inline]
	public static AndPattern<L, R> m_CombineAnd<L, R>(L l, R r) where L : IPattern where R : IPattern => .(l, r);
	[Inline]
	public static ExactPattern<T> m_Exact<T>(T pattern) where T : IPattern => .(pattern);
	[Inline]
	public static FlagsPattern<T> m_AllowReassoc<T>(T pattern) where T : IPattern => .(.Reassoc, pattern);
	[Inline]
	public static FNegPattern<T> m_FNeg<T>(T pattern) where T : IPattern => .(pattern);
	[Inline]
	public static XorLikePattern<L, R> m_c_XorLike<L, R>(L l, R r) where L : IPattern where R : IPattern => .(l, r);
	[Inline]
	public static ElementWiseBitCastPattern<T> m_ElementWiseBitCast<T>(T pattern) where T : IPattern => .(pattern);
	[Inline]
	public static PtrToIntSameSizePattern<T> m_PtrToIntSameSize<T>(DataLayout layout, T pattern) where T : IPattern => .(layout, pattern);
	[Inline]
	public static PtrAddPattern<L, R> m_PtrAdd<L, R>(L pointer, R offset) where L : IPattern where R : IPattern => .(pointer, offset);
	[Inline]
	public static SignumPattern<T> m_Signum<T>(T pattern) where T : IPattern => .(pattern);
	[Inline]
	public static ExtractValuePattern<T> m_ExtractValue<T>(T pattern) where T : IPattern => .(-1, pattern);
	[Inline]
	public static ExtractValuePattern<T> m_ExtractValue<T>(int index, T pattern) where T : IPattern => .(index, pattern);
	[Inline]
	public static InsertValuePattern<L, R> m_InsertValue<L, R>(int index, L aggregate, R element) where L : IPattern where R : IPattern => .(index, aggregate, element);
	[Inline]
	public static ArgumentPattern<T> m_Argument<T>(int index, T pattern) where T : IPattern => .(index, pattern);
	[Inline]
	public static UAddWithOverflowPattern<L, R, S> m_UAddWithOverflow<L, R, S>(L l, R r, S sum) where L : IPattern where R : IPattern where S : IPattern => .(l, r, sum);

	[Inline]
	public static ShiftOrSelfPattern<T> m_ShlOrSelf<T>(T pattern, ref uint64 amount) where T : IPattern => .(.Shl, pattern, &amount);

	[Inline]
	public static ShiftOrSelfPattern<T> m_LShrOrSelf<T>(T pattern, ref uint64 amount) where T : IPattern => .(.LShr, pattern, &amount);

	[Inline]
	public static ShiftOrSelfPattern<T> m_AShrOrSelf<T>(T pattern, ref uint64 amount) where T : IPattern => .(.AShr, pattern, &amount);

	[Inline]
	public static MaskPattern m_Mask(ref Span<int32> mask) => .(.Any, default, &mask);
	public static MaskPattern m_ZeroMask() => .(.Zero);
	public static MaskPattern m_SpecificMask(Span<int32> mask) => .(.Specific, mask);
	[Inline]
	public static MaskPattern m_SplatOrPoisonMask(ref int index) => .(.SplatOrPoison, default, null, &index);
	[Inline]
	public static ShufflePattern<L, R> m_Shuffle<L, R>(L l, R r, MaskPattern mask) where L : IPattern where R : IPattern => .(l, r, mask);

	[Inline]
	public static UnconditionalBranchPattern m_UnconditionalBr(ref BasicBlock target) => .(&target);

	[Inline]
	public static BranchPattern<T, ClassPattern<BasicBlock>, ClassPattern<BasicBlock>> m_Br<T>(T condition, ref BasicBlock ifTrue, ref BasicBlock ifFalse) where T : IPattern => .(condition, .(&ifTrue), .(&ifFalse));

	[Inline]
	public static BranchPattern<T, L, R> m_Br<T, L, R>(T condition, L ifTrue, R ifFalse) where T : IPattern where L : IPattern where R : IPattern => .(condition, ifTrue, ifFalse);

	// Comparisons

	[Inline]
	public static ComparePattern<L, R> m_Cmp<L, R>(ref SameSignPredicate predicate, L l, R r) where L : IPattern where R : IPattern => .(true, true, false, &predicate, l, r);

	[Inline]
	public static ComparePattern<L, R> m_ICmp<L, R>(ref SameSignPredicate predicate, L l, R r) where L : IPattern where R : IPattern => .(true, false, false, &predicate, l, r);

	[Inline]
	public static ComparePattern<L, R> m_c_ICmp<L, R>(ref SameSignPredicate predicate, L l, R r) where L : IPattern where R : IPattern => .(true, false, true, &predicate, l, r);

	[Inline]
	public static ComparePattern<L, R> m_FCmp<L, R>(ref SameSignPredicate predicate, L l, R r) where L : IPattern where R : IPattern => .(false, true, false, &predicate, l, r);

	[Inline]
	public static ComparePattern<L, R> m_Cmp<L, R>(L l, R r) where L : IPattern where R : IPattern => .(true, true, false, (SameSignPredicate*)null, l, r);
	[Inline]
	public static ComparePattern<L, R> m_ICmp<L, R>(L l, R r) where L : IPattern where R : IPattern => .(true, false, false, (SameSignPredicate*)null, l, r);
	[Inline]
	public static ComparePattern<L, R> m_c_ICmp<L, R>(L l, R r) where L : IPattern where R : IPattern => .(true, false, true, (SameSignPredicate*)null, l, r);
	[Inline]
	public static ComparePattern<L, R> m_FCmp<L, R>(L l, R r) where L : IPattern where R : IPattern => .(false, true, false, (SameSignPredicate*)null, l, r);
	[Inline]
	public static ComparePattern<L, R> m_SpecificCmp<L, R>(SameSignPredicate wanted, L l, R r) where L : IPattern where R : IPattern => .(true, true, false, wanted, l, r);
	[Inline]
	public static ComparePattern<L, R> m_SpecificICmp<L, R>(SameSignPredicate wanted, L l, R r) where L : IPattern where R : IPattern => .(true, false, false, wanted, l, r);
	[Inline]
	public static ComparePattern<L, R> m_c_SpecificICmp<L, R>(SameSignPredicate wanted, L l, R r) where L : IPattern where R : IPattern => .(true, false, true, wanted, l, r);
	[Inline]
	public static ComparePattern<L, R> m_SpecificFCmp<L, R>(SameSignPredicate wanted, L l, R r) where L : IPattern where R : IPattern => .(false, true, false, wanted, l, r);

	// Intrinsics

	[Inline]
	public static IntrinsicPattern<AnyValue, AnyValue, AnyValue> m_Intrinsic(IntrinsicID id) => .(id, 0, false, .(), .(), .());
	[Inline]
	public static IntrinsicPattern<T, AnyValue, AnyValue> m_Intrinsic<T>(IntrinsicID id, T a) where T : IPattern => .(id, 1, false, a, .(), .());
	[Inline]
	public static IntrinsicPattern<T, U, AnyValue> m_Intrinsic<T, U>(IntrinsicID id, T a, U b) where T : IPattern where U : IPattern => .(id, 2, false, a, b, .());
	[Inline]
	public static IntrinsicPattern<T, U, W> m_Intrinsic<T, U, W>(IntrinsicID id, T a, U b, W c) where T : IPattern where U : IPattern where W : IPattern =>
		.(id, 3, false, a, b, c);
	[Inline]
	public static AndPattern<IntrinsicPattern<T, U, W>, ArgumentPattern<X>> m_Intrinsic<T, U, W, X>(IntrinsicID id, T a, U b, W c, X d) where T : IPattern where U : IPattern
		where W : IPattern where X : IPattern => .(.(id, 3, false, a, b, c), .(3, d));
	[Inline]
	public static IntrinsicPattern<T, U, AnyValue> m_c_Intrinsic<T, U>(IntrinsicID id, T a, U b) where T : IPattern where U : IPattern => .(id, 2, true, a, b, .());
	[Inline]
	public static IntrinsicPattern<AnyValue, AnyValue, AnyValue> m_VScale() => m_Intrinsic(.Vscale);

	// ---- Generated: one constructor per upstream name ----

	[Inline]
	public static BinaryPattern<L, R> m_Add<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Add), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_FAdd<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.FAdd), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_Sub<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Sub), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_FSub<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.FSub), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_Mul<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Mul), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_FMul<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.FMul), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_UDiv<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.UDiv), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_SDiv<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.SDiv), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_FDiv<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.FDiv), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_URem<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.URem), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_SRem<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.SRem), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_FRem<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.FRem), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_And<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.And), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_Or<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Or), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_Xor<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Xor), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_Shl<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Shl), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_LShr<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.LShr), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_AShr<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.AShr), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_c_Add<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Add), .None, true, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_c_FAdd<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.FAdd), .None, true, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_c_Mul<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Mul), .None, true, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_c_FMul<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.FMul), .None, true, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_c_And<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.And), .None, true, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_c_Or<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Or), .None, true, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_c_Xor<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Xor), .None, true, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_Shift<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Shl) | BinaryOps.Of(.LShr) | BinaryOps.Of(.AShr), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_Shr<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.LShr) | BinaryOps.Of(.AShr), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_LogicalShift<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.LShr) | BinaryOps.Of(.Shl), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_BitwiseLogic<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.And) | BinaryOps.Of(.Or) | BinaryOps.Of(.Xor), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_IDiv<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.SDiv) | BinaryOps.Of(.UDiv), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_IRem<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.SRem) | BinaryOps.Of(.URem), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_c_BitwiseLogic<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.And) | BinaryOps.Of(.Or) | BinaryOps.Of(.Xor), .None, true, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_BinOp<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.cAll, .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_c_BinOp<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.cAll, .None, true, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_BinOp<L, R>(Opcode opcode, L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(opcode), .None, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_c_BinOp<L, R>(Opcode opcode, L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(opcode), .None, true, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_NSWAdd<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Add), .NSW, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_NSWSub<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Sub), .NSW, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_NSWMul<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Mul), .NSW, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_NSWShl<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Shl), .NSW, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_c_NSWAdd<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Add), .NSW, true, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_NUWAdd<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Add), .NUW, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_NUWSub<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Sub), .NUW, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_NUWMul<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Mul), .NUW, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_NUWShl<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Shl), .NUW, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_c_NUWAdd<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Add), .NUW, true, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_DisjointOr<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Or), .Disjoint, false, l, r);

	[Inline]
	public static BinaryPattern<L, R> m_c_DisjointOr<L, R>(L l, R r) where L : IPattern where R : IPattern => .(BinaryOps.Of(.Or), .Disjoint, true, l, r);

	[Inline]
	public static OrPattern<BinaryPattern<L, R>, BinaryPattern<L, R>> m_AddLike<L, R>(L l, R r) where L : IPattern where R : IPattern => .(m_Add(l, r), m_DisjointOr(l, r));

	[Inline]
	public static OrPattern<BinaryPattern<L, R>, BinaryPattern<L, R>> m_NSWAddLike<L, R>(L l, R r) where L : IPattern where R : IPattern => .(m_NSWAdd(l, r), m_DisjointOr(l, r));

	[Inline]
	public static OrPattern<BinaryPattern<L, R>, BinaryPattern<L, R>> m_NUWAddLike<L, R>(L l, R r) where L : IPattern where R : IPattern => .(m_NUWAdd(l, r), m_DisjointOr(l, r));

	[Inline]
	public static BinaryPattern<IntLeaf, T> m_Not<T>(T operand) where T : IPattern => m_c_Xor(m_AllOnes(), operand);

	[Inline]
	public static BinaryPattern<IntLeaf, T> m_NotForbidPoison<T>(T operand) where T : IPattern => m_c_Xor(IntLeaf(.AllOnes, false), operand);

	[Inline]
	public static BinaryPattern<IntLeaf, T> m_Neg<T>(T operand) where T : IPattern => m_Sub(m_ZeroInt(), operand);

	[Inline]
	public static BinaryPattern<IntLeaf, T> m_NSWNeg<T>(T operand) where T : IPattern => m_NSWSub(m_ZeroInt(), operand);

	[Inline]
	public static BinaryPattern<FPLeaf, T> m_FNegNSZ<T>(T operand) where T : IPattern => m_FSub(m_AnyZeroFP(), operand);

	[Inline]
	public static CastPattern<T> m_Trunc<T>(T operand) where T : IPattern => .(.Trunc, .None, false, operand);

	[Inline]
	public static CastPattern<T> m_SExt<T>(T operand) where T : IPattern => .(.SExt, .None, false, operand);

	[Inline]
	public static CastPattern<T> m_ZExt<T>(T operand) where T : IPattern => .(.ZExt, .None, false, operand);

	[Inline]
	public static CastPattern<T> m_UIToFP<T>(T operand) where T : IPattern => .(.UIToFP, .None, false, operand);

	[Inline]
	public static CastPattern<T> m_SIToFP<T>(T operand) where T : IPattern => .(.SIToFP, .None, false, operand);

	[Inline]
	public static CastPattern<T> m_FPToUI<T>(T operand) where T : IPattern => .(.FPToUI, .None, false, operand);

	[Inline]
	public static CastPattern<T> m_FPToSI<T>(T operand) where T : IPattern => .(.FPToSI, .None, false, operand);

	[Inline]
	public static CastPattern<T> m_FPTrunc<T>(T operand) where T : IPattern => .(.FPTrunc, .None, false, operand);

	[Inline]
	public static CastPattern<T> m_FPExt<T>(T operand) where T : IPattern => .(.FPExt, .None, false, operand);

	[Inline]
	public static CastPattern<T> m_BitCast<T>(T operand) where T : IPattern => .(.BitCast, .None, true, operand);

	[Inline]
	public static CastPattern<T> m_PtrToInt<T>(T operand) where T : IPattern => .(.PtrToInt, .None, true, operand);

	[Inline]
	public static CastPattern<T> m_PtrToAddr<T>(T operand) where T : IPattern => .(.PtrToAddr, .None, true, operand);

	[Inline]
	public static CastPattern<T> m_IntToPtr<T>(T operand) where T : IPattern => .(.IntToPtr, .None, true, operand);

	[Inline]
	public static CastPattern<T> m_NUWTrunc<T>(T operand) where T : IPattern => .(.Trunc, .NUW, false, operand);

	[Inline]
	public static CastPattern<T> m_NSWTrunc<T>(T operand) where T : IPattern => .(.Trunc, .NSW, false, operand);

	[Inline]
	public static CastPattern<T> m_NNegZExt<T>(T operand) where T : IPattern => .(.ZExt, .NonNeg, false, operand);

	[Inline]
	public static OrPattern<CastPattern<T>, CastPattern<T>> m_PtrToIntOrAddr<T>(T operand) where T : IPattern => .(m_PtrToInt(operand), m_PtrToAddr(operand));

	[Inline]
	public static OrPattern<CastPattern<T>, T> m_ZExtOrSelf<T>(T operand) where T : IPattern => .(m_ZExt(operand), operand);

	[Inline]
	public static OrPattern<CastPattern<T>, T> m_SExtOrSelf<T>(T operand) where T : IPattern => .(m_SExt(operand), operand);

	[Inline]
	public static OrPattern<CastPattern<T>, T> m_TruncOrSelf<T>(T operand) where T : IPattern => .(m_Trunc(operand), operand);

	[Inline]
	public static OrPattern<CastPattern<T>, CastPattern<T>> m_SExtLike<T>(T operand) where T : IPattern => .(m_SExt(operand), m_NNegZExt(operand));

	[Inline]
	public static OrPattern<CastPattern<T>, CastPattern<T>> m_ZExtOrSExt<T>(T operand) where T : IPattern => .(m_ZExt(operand), m_SExt(operand));

	[Inline]
	public static OrPattern<OrPattern<CastPattern<T>, CastPattern<T>>, T> m_ZExtOrSExtOrSelf<T>(T operand) where T : IPattern => .(m_ZExtOrSExt(operand), operand);

	[Inline]
	public static OrPattern<OrPattern<CastPattern<T>, CastPattern<T>>, T> m_ZExtOrTruncOrSelf<T>(T operand) where T : IPattern => .(.(m_ZExt(operand), m_Trunc(operand)), operand);

	[Inline]
	public static MinMaxPattern<L, R> m_SMax<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.SMax, false, l, r);

	[Inline]
	public static MinMaxPattern<L, R> m_c_SMax<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.SMax, true, l, r);

	[Inline]
	public static MinMaxPattern<L, R> m_SMin<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.SMin, false, l, r);

	[Inline]
	public static MinMaxPattern<L, R> m_c_SMin<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.SMin, true, l, r);

	[Inline]
	public static MinMaxPattern<L, R> m_UMax<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.UMax, false, l, r);

	[Inline]
	public static MinMaxPattern<L, R> m_c_UMax<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.UMax, true, l, r);

	[Inline]
	public static MinMaxPattern<L, R> m_UMin<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.UMin, false, l, r);

	[Inline]
	public static MinMaxPattern<L, R> m_c_UMin<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.UMin, true, l, r);

	[Inline]
	public static MinMaxPattern<L, R> m_OrdFMax<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.OrdFMax, false, l, r);

	[Inline]
	public static MinMaxPattern<L, R> m_OrdFMin<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.OrdFMin, false, l, r);

	[Inline]
	public static MinMaxPattern<L, R> m_UnordFMax<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.UnordFMax, false, l, r);

	[Inline]
	public static MinMaxPattern<L, R> m_UnordFMin<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.UnordFMin, false, l, r);

	[Inline]
	public static MinMaxPattern<L, R> m_MaxOrMin<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.SMax | .SMin | .UMax | .UMin, false, l, r);

	[Inline]
	public static MinMaxPattern<L, R> m_c_MaxOrMin<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.SMax | .SMin | .UMax | .UMin, true, l, r);

	[Inline]
	public static MinMaxPattern<L, R> m_OrdOrUnordFMax<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.OrdFMax | .UnordFMax, false, l, r);

	[Inline]
	public static MinMaxPattern<L, R> m_OrdOrUnordFMin<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.OrdFMin | .UnordFMin, false, l, r);

	[Inline]
	public static LogicalPattern<L, R> m_LogicalAnd<L, R>(L l, R r) where L : IPattern where R : IPattern => .(true, false, false, l, r);

	[Inline]
	public static LogicalPattern<L, R> m_c_LogicalAnd<L, R>(L l, R r) where L : IPattern where R : IPattern => .(true, false, true, l, r);

	public static LogicalPattern<AnyValue, AnyValue> m_LogicalAnd() => .(true, false, false, .(), .());

	[Inline]
	public static LogicalPattern<L, R> m_LogicalOr<L, R>(L l, R r) where L : IPattern where R : IPattern => .(false, true, false, l, r);

	[Inline]
	public static LogicalPattern<L, R> m_c_LogicalOr<L, R>(L l, R r) where L : IPattern where R : IPattern => .(false, true, true, l, r);

	public static LogicalPattern<AnyValue, AnyValue> m_LogicalOr() => .(false, true, false, .(), .());

	[Inline]
	public static LogicalPattern<L, R> m_LogicalOp<L, R>(L l, R r) where L : IPattern where R : IPattern => .(true, true, false, l, r);

	[Inline]
	public static LogicalPattern<L, R> m_c_LogicalOp<L, R>(L l, R r) where L : IPattern where R : IPattern => .(true, true, true, l, r);

	public static LogicalPattern<AnyValue, AnyValue> m_LogicalOp() => .(true, true, false, .(), .());

	[Inline]
	public static OperandsPattern<T, U, W> m_Select<T, U, W>(T condition, U ifTrue, W ifFalse) where T : IPattern where U : IPattern where W : IPattern => .(.Select, 3, false, condition, ifTrue, ifFalse);

	[Inline]
	public static OperandsPattern<AnyValue, L, R> m_c_Select<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.Select, 3, true, .(), l, r);

	[Inline]
	public static OperandsPattern<T, U, W> m_InsertElt<T, U, W>(T vector, U element, W index) where T : IPattern where U : IPattern where W : IPattern => .(.InsertElement, 3, false, vector, element, index);

	[Inline]
	public static OperandsPattern<T, U, AnyValue> m_ExtractElt<T, U>(T vector, U index) where T : IPattern where U : IPattern => .(.ExtractElement, 2, false, vector, index, .());

	[Inline]
	public static OperandsPattern<L, R, AnyValue> m_Shuffle<L, R>(L l, R r) where L : IPattern where R : IPattern => .(.ShuffleVector, 2, false, l, r, .());

	[Inline]
	public static OperandsPattern<T, U, AnyValue> m_Store<T, U>(T value, U pointer) where T : IPattern where U : IPattern => .(.Store, 2, false, value, pointer, .());

	[Inline]
	public static GEPPattern<T, U> m_GEP<T, U>(T pointer, U index) where T : IPattern where U : IPattern => .(pointer, index);

	[Inline]
	public static OperandsPattern<T, AnyValue, AnyValue> m_Freeze<T>(T operand) where T : IPattern => .(.Freeze, 1, false, operand, .(), .());

	[Inline]
	public static OperandsPattern<T, AnyValue, AnyValue> m_Load<T>(T operand) where T : IPattern => .(.Load, 1, false, operand, .(), .());

	[Inline]
	public static IntrinsicPattern<T, AnyValue, AnyValue> m_BitReverse<T>(T a) where T : IPattern => m_Intrinsic(.Bitreverse, a);

	[Inline]
	public static IntrinsicPattern<T, AnyValue, AnyValue> m_BSwap<T>(T a) where T : IPattern => m_Intrinsic(.Bswap, a);

	[Inline]
	public static IntrinsicPattern<T, AnyValue, AnyValue> m_FAbs<T>(T a) where T : IPattern => m_Intrinsic(.Fabs, a);

	[Inline]
	public static IntrinsicPattern<T, AnyValue, AnyValue> m_FCanonicalize<T>(T a) where T : IPattern => m_Intrinsic(.Canonicalize, a);

	[Inline]
	public static IntrinsicPattern<T, AnyValue, AnyValue> m_Sqrt<T>(T a) where T : IPattern => m_Intrinsic(.Sqrt, a);

	[Inline]
	public static IntrinsicPattern<T, AnyValue, AnyValue> m_VecReverse<T>(T a) where T : IPattern => m_Intrinsic(.VectorReverse, a);

	[Inline]
	public static IntrinsicPattern<T, AnyValue, AnyValue> m_Deinterleave2<T>(T a) where T : IPattern => m_Intrinsic(.VectorDeinterleave2, a);

	[Inline]
	public static IntrinsicPattern<T, U, AnyValue> m_FMinNum<T, U>(T a, U b) where T : IPattern where U : IPattern => m_Intrinsic(.Minnum, a, b);

	[Inline]
	public static IntrinsicPattern<T, U, AnyValue> m_FMinimum<T, U>(T a, U b) where T : IPattern where U : IPattern => m_Intrinsic(.Minimum, a, b);

	[Inline]
	public static IntrinsicPattern<T, U, AnyValue> m_FMinimumNum<T, U>(T a, U b) where T : IPattern where U : IPattern => m_Intrinsic(.Minimumnum, a, b);

	[Inline]
	public static IntrinsicPattern<T, U, AnyValue> m_FMaxNum<T, U>(T a, U b) where T : IPattern where U : IPattern => m_Intrinsic(.Maxnum, a, b);

	[Inline]
	public static IntrinsicPattern<T, U, AnyValue> m_FMaximum<T, U>(T a, U b) where T : IPattern where U : IPattern => m_Intrinsic(.Maximum, a, b);

	[Inline]
	public static IntrinsicPattern<T, U, AnyValue> m_FMaximumNum<T, U>(T a, U b) where T : IPattern where U : IPattern => m_Intrinsic(.Maximumnum, a, b);

	[Inline]
	public static IntrinsicPattern<T, U, AnyValue> m_CopySign<T, U>(T a, U b) where T : IPattern where U : IPattern => m_Intrinsic(.Copysign, a, b);

	[Inline]
	public static IntrinsicPattern<T, U, AnyValue> m_Interleave2<T, U>(T a, U b) where T : IPattern where U : IPattern => m_Intrinsic(.VectorInterleave2, a, b);

	[Inline]
	public static IntrinsicPattern<T, U, W> m_MaskedLoad<T, U, W>(T a, U b, W c) where T : IPattern where U : IPattern where W : IPattern => m_Intrinsic(.MaskedLoad, a, b, c);

	[Inline]
	public static IntrinsicPattern<T, U, W> m_MaskedStore<T, U, W>(T a, U b, W c) where T : IPattern where U : IPattern where W : IPattern => m_Intrinsic(.MaskedStore, a, b, c);

	[Inline]
	public static IntrinsicPattern<T, U, W> m_MaskedGather<T, U, W>(T a, U b, W c) where T : IPattern where U : IPattern where W : IPattern => m_Intrinsic(.MaskedGather, a, b, c);

	[Inline]
	public static IntrinsicPattern<T, U, W> m_FShl<T, U, W>(T a, U b, W c) where T : IPattern where U : IPattern where W : IPattern => m_Intrinsic(.Fshl, a, b, c);

	[Inline]
	public static IntrinsicPattern<T, U, W> m_FShr<T, U, W>(T a, U b, W c) where T : IPattern where U : IPattern where W : IPattern => m_Intrinsic(.Fshr, a, b, c);

	[Inline]
	public static IntrinsicPattern<T, U, W> m_VectorInsert<T, U, W>(T a, U b, W c) where T : IPattern where U : IPattern where W : IPattern => m_Intrinsic(.VectorInsert, a, b, c);
}

/// Matches what a method accepts, so that a pattern can be used several times.
struct CheckPattern : IPattern
{
	delegate bool(Value value) mCheck;

	public this(delegate bool(Value value) check) { mCheck = check; }

	public bool Match(Value value) => mCheck(value);
}

extension PatternMatch
{
	public static CheckPattern m_Check(delegate bool(Value value) check) => .(check);
}
