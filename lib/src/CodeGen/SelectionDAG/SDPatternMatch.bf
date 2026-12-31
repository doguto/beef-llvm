// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/SDPatternMatch.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// A matcher for the shape of a node. Patterns are structs built on the stack by the m_ functions below; parts that match are stored in the variables given to
/// m_Value and friends, also when the whole pattern fails later; other variables keep their values. Without a context, opcodes are compared as they are.
interface ISDPattern
{
	bool Match(MatchContext* context, SDValue value);
}

/// Matches the operands of a node from an index on; all of them must be there.
interface ISDOperandsPattern
{
	bool MatchFrom(MatchContext* context, SDValue value, int index);
}

/// Matches a whole expression of one operation, whose leaves can be in any order.
interface ISDLeavesPattern
{
	int Count { get; }
	bool MatchLeaves(MatchContext* context, Span<SDValue> leaves, uint32 used);
}

struct SDAnyValue : ISDPattern
{
	SDValue* mResult;

	public this(SDValue* result) { mResult = result; }

	[Inline]
	public bool Match(MatchContext* context, SDValue value)
	{
		if (mResult == null)
			return value.mNode != null;
		*mResult = value;
		return true;
	}
}

struct SDSpecificValue : ISDPattern
{
	SDValue mValue;

	public this(SDValue value)
	{
		Runtime.Assert(value.mNode != null);
		mValue = value;
	}

	[Inline]
	public bool Match(MatchContext* context, SDValue value) => mValue == value;
}

/// Matches the value that another part of the same pattern has stored before.
struct SDDeferredValue : ISDPattern
{
	SDValue* mValue;

	public this(SDValue* value) { mValue = value; }

	[Inline]
	public bool Match(MatchContext* context, SDValue value) => *mValue == value;
}

struct SDResultPattern<P> : ISDPattern where P : ISDPattern
{
	int32 mResult;
	P mPattern;

	public this(int32 result, P pattern) { mResult = result; mPattern = pattern; }

	public bool Match(MatchContext* context, SDValue value) => (value.mResNo == mResult) && mPattern.Match(context, value);
}

struct SDOpcodePattern : ISDPattern
{
	int32 mOpcode;

	public this(int32 opcode) { mOpcode = opcode; }

	[Inline]
	public static bool Matches(MatchContext* context, SDValue value, int32 opcode) => (context == null) ? value.Opcode == opcode : context.Match(value, opcode);

	[Inline]
	public bool Match(MatchContext* context, SDValue value) => Matches(context, value, mOpcode);
}

struct SDAllOf<A, B> : ISDPattern where A : ISDPattern where B : ISDPattern
{
	A mFirst;
	B mSecond;

	public this(A first, B second) { mFirst = first; mSecond = second; }

	public bool Match(MatchContext* context, SDValue value) => mFirst.Match(context, value) && mSecond.Match(context, value);
}

struct SDAnyOf<A, B> : ISDPattern where A : ISDPattern where B : ISDPattern
{
	A mFirst;
	B mSecond;

	public this(A first, B second) { mFirst = first; mSecond = second; }

	public bool Match(MatchContext* context, SDValue value) => mFirst.Match(context, value) || mSecond.Match(context, value);
}

struct SDUnless<P> : ISDPattern where P : ISDPattern
{
	P mPattern;

	public this(P pattern) { mPattern = pattern; }

	public bool Match(MatchContext* context, SDValue value) => !mPattern.Match(context, value);
}

struct SDUsesPattern<P> : ISDPattern where P : ISDPattern
{
	int32 mCount;
	P mPattern;

	public this(int32 count, P pattern) { mCount = count; mPattern = pattern; }

	// Counting the uses is expensive if the node has several results, so the pattern is checked first.
	public bool Match(MatchContext* context, SDValue value) => mPattern.Match(context, value) && value.mNode.HasNUsesOfValue(mCount, value.mResNo);
}

struct SDTypeBind : ISDPattern
{
	EVT* mType;

	public this(EVT* type) { mType = type; }

	public bool Match(MatchContext* context, SDValue value)
	{
		*mType = value.Type;
		return true;
	}
}

enum SDTypeTest : uint8
{
	case Specific, SpecificScalar, SpecificVectorElement, Integer, FloatingPoint, Vector, FixedVector, ScalableVector;
}

struct SDTypePattern<P> : ISDPattern where P : ISDPattern
{
	SDTypeTest mTest;
	EVT mType;
	P mPattern;

	public this(SDTypeTest test, EVT type, P pattern) { mTest = test; mType = type; mPattern = pattern; }

	bool Accepts(EVT type)
	{
		switch (mTest)
		{
		case .Specific: return type == mType;
		case .SpecificScalar: return type.Scalar == mType;
		case .SpecificVectorElement: return type.IsVector && (type.Scalar == mType);
		case .Integer: return type.IsInteger;
		case .FloatingPoint: return type.IsFloatingPoint;
		case .Vector: return type.IsVector;
		case .FixedVector: return type.IsFixedLengthVector;
		case .ScalableVector: return type.IsScalableVector;
		}
	}

	public bool Match(MatchContext* context, SDValue value) => Accepts(value.Type) && mPattern.Match(context, value);
}

struct SDNoOperands : ISDOperandsPattern
{
	public bool MatchFrom(MatchContext* context, SDValue value, int index) => SDPatternMatch.OperandCount(context, value) == index;
}

struct SDOperands<P, R> : ISDOperandsPattern where P : ISDPattern where R : ISDOperandsPattern
{
	P mPattern;
	R mRest;

	public this(P pattern, R rest) { mPattern = pattern; mRest = rest; }

	public bool MatchFrom(MatchContext* context, SDValue value, int index) =>
		(index < value.mNode.NumOperands) && mPattern.Match(context, value.mNode[index]) && mRest.MatchFrom(context, value, index + 1);
}

struct SDNodePattern<R> : ISDPattern where R : ISDOperandsPattern
{
	int32 mOpcode;
	R mOperands;

	public this(int32 opcode, R operands) { mOpcode = opcode; mOperands = operands; }

	public bool Match(MatchContext* context, SDValue value) => SDOpcodePattern.Matches(context, value, mOpcode) && mOperands.MatchFrom(context, value, 0);
}

struct SDUnaryPattern<P> : ISDPattern where P : ISDPattern
{
	int32 mOpcode;
	SDNodeFlags mFlags;
	bool mSkipChain;
	P mPattern;

	public this(int32 opcode, P pattern, SDNodeFlags flags = .None, bool skipChain = false)
	{
		mOpcode = opcode;
		mPattern = pattern;
		mFlags = flags;
		mSkipChain = skipChain;
	}

	public bool Match(MatchContext* context, SDValue value)
	{
		if (!SDOpcodePattern.Matches(context, value, mOpcode))
			return false;
		let first = SDPatternMatch.FirstOperand(context, value, mSkipChain, 1);
		return mPattern.Match(context, value.mNode[first]) && ((mFlags & value.mNode.mFlags) == mFlags);
	}
}

struct SDBinaryPattern<L, R> : ISDPattern where L : ISDPattern where R : ISDPattern
{
	int32 mOpcode;
	SDNodeFlags mFlags;
	bool mCommutable;
	bool mSkipChain;
	L mLeft;
	R mRight;

	public this(int32 opcode, L left, R right, bool commutable = false, SDNodeFlags flags = .None, bool skipChain = false)
	{
		mOpcode = opcode;
		mLeft = left;
		mRight = right;
		mCommutable = commutable;
		mFlags = flags;
		mSkipChain = skipChain;
	}

	public bool Match(MatchContext* context, SDValue value)
	{
		if (!SDOpcodePattern.Matches(context, value, mOpcode))
			return false;
		let first = SDPatternMatch.FirstOperand(context, value, mSkipChain, 2);
		let a = value.mNode[first];
		let b = value.mNode[first + 1];
		if (!(mLeft.Match(context, a) && mRight.Match(context, b)) && !(mCommutable && mLeft.Match(context, b) && mRight.Match(context, a)))
			return false;
		return (mFlags & value.mNode.mFlags) == mFlags;
	}
}

struct SDTernaryPattern<A, B, C> : ISDPattern where A : ISDPattern where B : ISDPattern where C : ISDPattern
{
	int32 mOpcode;
	bool mCommutable;
	A mFirst;
	B mSecond;
	C mThird;

	public this(int32 opcode, A first, B second, C third, bool commutable = false)
	{
		mOpcode = opcode;
		mFirst = first;
		mSecond = second;
		mThird = third;
		mCommutable = commutable;
	}

	public bool Match(MatchContext* context, SDValue value)
	{
		if (!SDOpcodePattern.Matches(context, value, mOpcode))
			return false;
		let index = SDPatternMatch.FirstOperand(context, value, false, 3);
		let a = value.mNode[index];
		let b = value.mNode[index + 1];
		return ((mFirst.Match(context, a) && mSecond.Match(context, b)) || (mCommutable && mFirst.Match(context, b) && mSecond.Match(context, a))) &&
			mThird.Match(context, value.mNode[index + 2]);
	}
}

struct SDMaskPattern
{
	Span<int32>* mResult;
	Span<int32> mMask;

	public this(Span<int32>* result, Span<int32> mask) { mResult = result; mMask = mask; }

	public bool Match(Span<int32> mask)
	{
		if (mResult == null)
			return (mask.Length == mMask.Length) && (Internal.MemCmp(mask.Ptr, mMask.Ptr, mask.Length * sizeof(int32)) == 0);
		*mResult = mask;
		return true;
	}
}

struct SDShufflePattern<A, B> : ISDPattern where A : ISDPattern where B : ISDPattern
{
	A mFirst;
	B mSecond;
	SDMaskPattern mMask;

	public this(A first, B second, SDMaskPattern mask) { mFirst = first; mSecond = second; mMask = mask; }

	public bool Match(MatchContext* context, SDValue value)
	{
		let shuffle = value.mNode as ShuffleVectorSDNode;
		return (shuffle != null) && mFirst.Match(context, shuffle[0]) && mSecond.Match(context, shuffle[1]) && mMask.Match(shuffle.Mask);
	}
}

/// Matches a minimum or maximum that is written as a comparison and a select. The two conditions are the ones that make it that.
struct SDMinMaxPattern<L, R> : ISDPattern where L : ISDPattern where R : ISDPattern
{
	CondCode mStrict;
	CondCode mOrEqual;
	L mLeft;
	R mRight;

	public this(CondCode strict, CondCode orEqual, L left, R right) { mStrict = strict; mOrEqual = orEqual; mLeft = left; mRight = right; }

	bool MatchSelect(MatchContext* context, SDValue left, SDValue right, SDValue trueValue, SDValue falseValue, CondCode condition)
	{
		if (((trueValue != left) || (falseValue != right)) && ((trueValue != right) || (falseValue != left)))
			return false;
		let effective = (trueValue == left) ? condition : condition.GetInverse(left.Type);
		if ((effective != mStrict) && (effective != mOrEqual))
			return false;
		return (mLeft.Match(context, left) && mRight.Match(context, right)) || (mLeft.Match(context, right) && mRight.Match(context, left));
	}

	public bool Match(MatchContext* context, SDValue value)
	{
		if (SDOpcodePattern.Matches(context, value, ISD.SELECT) || SDOpcodePattern.Matches(context, value, ISD.VSELECT))
		{
			let condition = value.mNode[0];
			if (SDOpcodePattern.Matches(context, condition, ISD.SETCC))
				return MatchSelect(context, condition.mNode[0], condition.mNode[1], value.mNode[1], value.mNode[2], ((CondCodeSDNode)condition.mNode[2].mNode).mCondition);
		}
		if (SDOpcodePattern.Matches(context, value, ISD.SELECT_CC))
			return MatchSelect(context, value.mNode[0], value.mNode[1], value.mNode[2], value.mNode[3], ((CondCodeSDNode)value.mNode[4].mNode).mCondition);
		return false;
	}
}

/// Matches an integer constant or a splat of one.
struct SDConstantInt : ISDPattern
{
	APInt* mResult;

	public this(APInt* result) { mResult = result; }

	public static bool Find(SDValue value, out APInt number)
	{
		if (let constant = value.mNode as ConstantSDNode)
		{
			number = constant.APIntValue;
			return true;
		}
		return SDPattern.IsConstantSplatVector(value.mNode, out number);
	}

	public bool Match(MatchContext* context, SDValue value)
	{
		if (!Find(value, let number))
			return false;
		if (mResult != null)
			*mResult = number;
		return true;
	}
}

struct SDSpecificInt : ISDPattern
{
	APInt mNumber;

	public this(APInt number) { mNumber = number; }

	public bool Match(MatchContext* context, SDValue value) => SDConstantInt.Find(value, let number) && APInt.IsSameValue(mNumber, number);
}

struct SDSpecificFP : ISDPattern
{
	double mNumber;

	public this(double number) { mNumber = number; }

	public bool Match(MatchContext* context, SDValue value) => SDPattern.IsConstOrConstSplatFP(value, true)?.IsExactlyValue(mNumber) == true;
}

enum SDSplatTest : uint8
{
	case Zero, One, AllOnes;
}

struct SDSplatPattern : ISDPattern
{
	SDSplatTest mTest;
	bool mAllowUndefs;

	public this(SDSplatTest test, bool allowUndefs) { mTest = test; mAllowUndefs = allowUndefs; }

	public bool Match(MatchContext* context, SDValue value)
	{
		switch (mTest)
		{
		case .Zero: return SDPattern.IsZeroOrZeroSplat(value, mAllowUndefs);
		case .One: return SDPattern.IsOnesOrOnesSplat(value, mAllowUndefs);
		case .AllOnes: return SDPattern.IsAllOnesOrAllOnesSplat(value, mAllowUndefs);
		}
	}
}

struct SDConditionPattern : ISDPattern
{
	CondCode? mCondition;
	CondCode* mResult;

	public this(CondCode? condition, CondCode* result) { mCondition = condition; mResult = result; }

	public bool Match(MatchContext* context, SDValue value)
	{
		let node = value.mNode as CondCodeSDNode;
		if ((node == null) || (mCondition.HasValue && (mCondition.Value != node.mCondition)))
			return false;
		if (mResult != null)
			*mResult = node.mCondition;
		return true;
	}
}

/// Matches the negative of a value: also a constant whose elements are the negatives of the value's.
struct SDSpecificNeg : ISDPattern
{
	SDValue mValue;

	public this(SDValue value) { mValue = value; }

	public bool Match(MatchContext* context, SDValue value) => SDPatternMatch.m_Neg(SDPatternMatch.m_Specific(mValue)).Match(context, value) ||
		SDPattern.MatchBinaryPredicate(mValue, value, scope (a, b) => a.APIntValue == -b.APIntValue);
}

struct SDNoLeaves : ISDLeavesPattern
{
	public int Count => 0;
	public bool MatchLeaves(MatchContext* context, Span<SDValue> leaves, uint32 used) => true;
}

struct SDLeaves<P, R> : ISDLeavesPattern where P : ISDPattern where R : ISDLeavesPattern
{
	P mPattern;
	R mRest;

	public this(P pattern, R rest) { mPattern = pattern; mRest = rest; }

	public int Count => mRest.Count + 1;

	public bool MatchLeaves(MatchContext* context, Span<SDValue> leaves, uint32 used)
	{
		for (let index < leaves.Length)
		{
			if (((used >> index) & 1) != 0)
				continue;
			if (mPattern.Match(context, leaves[index]) && mRest.MatchLeaves(context, leaves, used | ((uint32)1 << index)))
				return true;
		}
		return false;
	}
}

struct SDReassociatablePattern<R> : ISDPattern where R : ISDLeavesPattern
{
	int32 mOpcode;
	R mLeaves;

	public this(int32 opcode, R leaves) { mOpcode = opcode; mLeaves = leaves; }

	bool Collect(SDValue value, List<SDValue> leaves, int count)
	{
		if (value.Opcode != mOpcode)
		{
			if (leaves.Count == count)
				return false;
			leaves.Add(value);
			return true;
		}
		for (let operand in value.mNode.Operands)
		{
			if ((leaves.Count == count) || !Collect(operand, leaves, count))
				return false;
		}
		return true;
	}

	public bool Match(MatchContext* context, SDValue value)
	{
		let leaves = scope List<SDValue>(8);
		return Collect(value, leaves, mLeaves.Count) && (leaves.Count == mLeaves.Count) && mLeaves.MatchLeaves(context, leaves, 0);
	}
}

/// Constructors for patterns, named as upstream's.
static class SDPatternMatch
{
	[Inline]
	public static bool SDMatch<P>(SDValue value, P pattern) where P : ISDPattern => pattern.Match(null, value);
	[Inline]
	public static bool SDMatch<P>(SDNode node, P pattern) where P : ISDPattern => pattern.Match(null, .(node, 0));

	public static bool SDContextMatch<P>(SDValue value, MatchContext context, P pattern) where P : ISDPattern
	{
		var context;
		return pattern.Match(&context, value);
	}

	/// The operands without the mask and the length that a vector-predicated node has in a context for such nodes.
	public static int OperandCount(MatchContext* context, SDValue value) => (context == null) ? value.mNode.NumOperands : context.GetNumOperands(value);

	/// The index of the first operand that counts: chains and glue don't if they are to be skipped.
	public static int FirstOperand(MatchContext* context, SDValue value, bool skipChain, int expected)
	{
		let total = OperandCount(context, value);
		if (!skipChain)
		{
			Runtime.Assert(total == expected);
			return 0;
		}
		int size = 0;
		int first = total;
		for (let index < total)
		{
			let type = value.mNode[index].Type;
			if ((type == .(.Glue)) || (type == .(.Other)))
				continue;
			size++;
			if (first == total)
				first = index;
		}
		Runtime.Assert(size == expected);
		return first;
	}

	[Inline]
	public static SDAnyValue m_Value() => .(null);
	[Inline]
	public static SDAnyValue m_Value(ref SDValue value) => .(&value);
	[Inline]
	public static SDSpecificValue m_Specific(SDValue value) => .(value);
	[Inline]
	public static SDDeferredValue m_Deferred(ref SDValue value) => .(&value);
	[Inline]
	public static SDOpcodePattern m_Opc(int32 opcode) => .(opcode);
	[Inline]
	public static SDOpcodePattern m_Poison() => .(ISD.POISON);
	[Inline]
	public static SDAnyOf<SDOpcodePattern, SDOpcodePattern> m_Undef() => .(.(ISD.UNDEF), .(ISD.POISON));
	[Inline]
	public static SDUnless<P> m_Unless<P>(P pattern) where P : ISDPattern => .(pattern);
	public static SDAllOf<A, B> m_AllOf<A, B>(A a, B b) where A : ISDPattern where B : ISDPattern => .(a, b);
	public static SDAllOf<A, SDAllOf<B, C>> m_AllOf<A, B, C>(A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(a, .(b, c));
	public static SDAllOf<A, SDAllOf<B, SDAllOf<C, D>>> m_AllOf<A, B, C, D>(A a, B b, C c, D d) where A : ISDPattern where B : ISDPattern where C : ISDPattern where D : ISDPattern => .(a, .(b, .(c, d)));
	public static SDAllOf<A, SDAllOf<B, SDAllOf<C, SDAllOf<D, E>>>> m_AllOf<A, B, C, D, E>(A a, B b, C c, D d, E e) where A : ISDPattern where B : ISDPattern where C : ISDPattern where D : ISDPattern where E : ISDPattern => .(a, .(b, .(c, .(d, e))));
	public static SDAnyOf<A, B> m_AnyOf<A, B>(A a, B b) where A : ISDPattern where B : ISDPattern => .(a, b);
	public static SDAnyOf<A, SDAnyOf<B, C>> m_AnyOf<A, B, C>(A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(a, .(b, c));
	public static SDAnyOf<A, SDAnyOf<B, SDAnyOf<C, D>>> m_AnyOf<A, B, C, D>(A a, B b, C c, D d) where A : ISDPattern where B : ISDPattern where C : ISDPattern where D : ISDPattern => .(a, .(b, .(c, d)));
	public static SDAnyOf<A, SDAnyOf<B, SDAnyOf<C, SDAnyOf<D, E>>>> m_AnyOf<A, B, C, D, E>(A a, B b, C c, D d, E e) where A : ISDPattern where B : ISDPattern where C : ISDPattern where D : ISDPattern where E : ISDPattern => .(a, .(b, .(c, .(d, e))));
	[Inline]
	public static SDUsesPattern<SDAnyValue> m_OneUse() => .(1, .(null));
	[Inline]
	public static SDUsesPattern<P> m_OneUse<P>(P pattern) where P : ISDPattern => .(1, pattern);
	[Inline]
	public static SDUsesPattern<P> m_NUses<P>(int32 count, P pattern) where P : ISDPattern => .(count, pattern);
	[Inline]
	public static SDResultPattern<P> m_Result<P>(int32 result, P pattern) where P : ISDPattern => .(result, pattern);
	[Inline]
	public static SDTypeBind m_VT(ref EVT type) => .(&type);
	[Inline]
	public static SDTypePattern<SDAnyValue> m_SpecificVT(EVT type) => .(.Specific, type, .(null));
	[Inline]
	public static SDTypePattern<P> m_SpecificVT<P>(EVT type, P pattern) where P : ISDPattern => .(.Specific, type, pattern);
	[Inline]
	public static SDTypePattern<SDAnyValue> m_SpecificScalarVT(EVT type) => .(.SpecificScalar, type, .(null));
	[Inline]
	public static SDTypePattern<P> m_SpecificScalarVT<P>(EVT type, P pattern) where P : ISDPattern => .(.SpecificScalar, type, pattern);
	[Inline]
	public static SDTypePattern<SDAnyValue> m_SpecificVectorElementVT(EVT type) => .(.SpecificVectorElement, type, .(null));
	[Inline]
	public static SDTypePattern<P> m_SpecificVectorElementVT<P>(EVT type, P pattern) where P : ISDPattern => .(.SpecificVectorElement, type, pattern);
	[Inline]
	public static SDTypePattern<SDAnyValue> m_IntegerVT() => .(.Integer, .(), .(null));
	[Inline]
	public static SDTypePattern<P> m_IntegerVT<P>(P pattern) where P : ISDPattern => .(.Integer, .(), pattern);
	[Inline]
	public static SDTypePattern<SDAnyValue> m_FloatingPointVT() => .(.FloatingPoint, .(), .(null));
	[Inline]
	public static SDTypePattern<P> m_FloatingPointVT<P>(P pattern) where P : ISDPattern => .(.FloatingPoint, .(), pattern);
	[Inline]
	public static SDTypePattern<SDAnyValue> m_VectorVT() => .(.Vector, .(), .(null));
	[Inline]
	public static SDTypePattern<P> m_VectorVT<P>(P pattern) where P : ISDPattern => .(.Vector, .(), pattern);
	[Inline]
	public static SDTypePattern<SDAnyValue> m_FixedVectorVT() => .(.FixedVector, .(), .(null));
	[Inline]
	public static SDTypePattern<P> m_FixedVectorVT<P>(P pattern) where P : ISDPattern => .(.FixedVector, .(), pattern);
	[Inline]
	public static SDTypePattern<SDAnyValue> m_ScalableVectorVT() => .(.ScalableVector, .(), .(null));
	[Inline]
	public static SDTypePattern<P> m_ScalableVectorVT<P>(P pattern) where P : ISDPattern => .(.ScalableVector, .(), pattern);

	public static SDNodePattern<SDOperands<A, SDNoOperands>> m_Node<A>(int32 opcode, A a) where A : ISDPattern => .(opcode, .(a, .()));
	public static SDNodePattern<SDOperands<A, SDOperands<B, SDNoOperands>>> m_Node<A, B>(int32 opcode, A a, B b) where A : ISDPattern where B : ISDPattern => .(opcode, .(a, .(b, .())));
	public static SDNodePattern<SDOperands<A, SDOperands<B, SDOperands<C, SDNoOperands>>>> m_Node<A, B, C>(int32 opcode, A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(opcode, .(a, .(b, .(c, .()))));
	public static SDNodePattern<SDOperands<A, SDOperands<B, SDOperands<C, SDOperands<D, SDNoOperands>>>>> m_Node<A, B, C, D>(int32 opcode, A a, B b, C c, D d) where A : ISDPattern where B : ISDPattern where C : ISDPattern where D : ISDPattern => .(opcode, .(a, .(b, .(c, .(d, .())))));
	public static SDNodePattern<SDOperands<A, SDOperands<B, SDOperands<C, SDOperands<D, SDOperands<E, SDNoOperands>>>>>> m_Node<A, B, C, D, E>(int32 opcode, A a, B b, C c, D d, E e) where A : ISDPattern where B : ISDPattern where C : ISDPattern where D : ISDPattern where E : ISDPattern => .(opcode, .(a, .(b, .(c, .(d, .(e, .()))))));

	[Inline]
	public static SDTernaryPattern<A, B, C> m_SetCC<A, B, C>(A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(ISD.SETCC, a, b, c);
	[Inline]
	public static SDTernaryPattern<A, B, C> m_c_SetCC<A, B, C>(A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(ISD.SETCC, a, b, c, true);
	[Inline]
	public static SDTernaryPattern<A, B, C> m_Select<A, B, C>(A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(ISD.SELECT, a, b, c);
	[Inline]
	public static SDTernaryPattern<A, B, C> m_VSelect<A, B, C>(A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(ISD.VSELECT, a, b, c);
	[Inline]
	public static SDTernaryPattern<A, B, C> m_InsertElt<A, B, C>(A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(ISD.INSERT_VECTOR_ELT, a, b, c);
	[Inline]
	public static SDTernaryPattern<A, B, C> m_InsertSubvector<A, B, C>(A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(ISD.INSERT_SUBVECTOR, a, b, c);
	[Inline]
	public static SDAnyOf<SDTernaryPattern<A, B, C>, SDTernaryPattern<A, B, C>> m_SelectLike<A, B, C>(A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(m_Select(a, b, c), m_VSelect(a, b, c));
	[Inline]
	public static SDResultPattern<SDTernaryPattern<A, B, C>> m_Load<A, B, C>(A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(0, .(ISD.LOAD, a, b, c));
	[Inline]
	public static SDTernaryPattern<A, B, C> m_TernaryOp<A, B, C>(int32 opcode, A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(opcode, a, b, c);
	[Inline]
	public static SDTernaryPattern<A, B, C> m_c_TernaryOp<A, B, C>(int32 opcode, A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(opcode, a, b, c, true);
	[Inline]
	public static SDNodePattern<SDOperands<L, SDOperands<R, SDOperands<T, SDOperands<F, SDOperands<C, SDNoOperands>>>>>> m_SelectCC<L, R, T, F, C>(L left, R right, T trueValue, F falseValue, C condition) where L : ISDPattern where R : ISDPattern where T : ISDPattern where F : ISDPattern where C : ISDPattern => m_Node(ISD.SELECT_CC, left, right, trueValue, falseValue, condition);
	[Inline]
	public static SDAnyOf<SDTernaryPattern<SDTernaryPattern<L, R, C>, T, F>, SDNodePattern<SDOperands<L, SDOperands<R, SDOperands<T, SDOperands<F, SDOperands<C, SDNoOperands>>>>>>> m_SelectCCLike<L, R, T, F, C>(L left, R right, T trueValue, F falseValue, C condition) where L : ISDPattern where R : ISDPattern where T : ISDPattern where F : ISDPattern where C : ISDPattern => .(m_Select(m_SetCC(left, right, condition), trueValue, falseValue), m_SelectCC(left, right, trueValue, falseValue, condition));

	[Inline]
	public static SDBinaryPattern<L, R> m_BinOp<L, R>(int32 opcode, L left, R right) where L : ISDPattern where R : ISDPattern => .(opcode, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_c_BinOp<L, R>(int32 opcode, L left, R right) where L : ISDPattern where R : ISDPattern => .(opcode, left, right, true);
	[Inline]
	public static SDBinaryPattern<L, R> m_ChainedBinOp<L, R>(int32 opcode, L left, R right) where L : ISDPattern where R : ISDPattern => .(opcode, left, right, false, .None, true);
	[Inline]
	public static SDBinaryPattern<L, R> m_c_ChainedBinOp<L, R>(int32 opcode, L left, R right) where L : ISDPattern where R : ISDPattern => .(opcode, left, right, true, .None, true);
	[Inline]
	public static SDBinaryPattern<L, R> m_Add<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.ADD, left, right, true);
	[Inline]
	public static SDBinaryPattern<L, R> m_Sub<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.SUB, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_Mul<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.MUL, left, right, true);
	[Inline]
	public static SDBinaryPattern<L, R> m_And<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.AND, left, right, true);
	[Inline]
	public static SDBinaryPattern<L, R> m_Or<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.OR, left, right, true);
	[Inline]
	public static SDBinaryPattern<L, R> m_Xor<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.XOR, left, right, true);
	[Inline]
	public static SDBinaryPattern<L, R> m_SMin<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.SMIN, left, right, true);
	[Inline]
	public static SDBinaryPattern<L, R> m_SMax<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.SMAX, left, right, true);
	[Inline]
	public static SDBinaryPattern<L, R> m_UMin<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.UMIN, left, right, true);
	[Inline]
	public static SDBinaryPattern<L, R> m_UMax<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.UMAX, left, right, true);
	[Inline]
	public static SDBinaryPattern<L, R> m_UDiv<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.UDIV, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_SDiv<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.SDIV, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_URem<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.UREM, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_SRem<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.SREM, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_Shl<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.SHL, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_Sra<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.SRA, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_Srl<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.SRL, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_Rotl<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.ROTL, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_Rotr<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.ROTR, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_Clmul<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.CLMUL, left, right, true);
	[Inline]
	public static SDBinaryPattern<L, R> m_FAdd<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.FADD, left, right, true);
	[Inline]
	public static SDBinaryPattern<L, R> m_FSub<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.FSUB, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_FMul<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.FMUL, left, right, true);
	[Inline]
	public static SDBinaryPattern<L, R> m_FDiv<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.FDIV, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_FRem<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.FREM, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_Shuffle<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.VECTOR_SHUFFLE, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_ExtractElt<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.EXTRACT_VECTOR_ELT, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_ExtractSubvector<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.EXTRACT_SUBVECTOR, left, right);
	[Inline]
	public static SDBinaryPattern<L, R> m_DisjointOr<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(ISD.OR, left, right, true, .Disjoint);
	[Inline]
	public static SDAnyOf<SDBinaryPattern<L, R>, SDBinaryPattern<L, R>> m_AddLike<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(m_Add(left, right), m_DisjointOr(left, right));
	[Inline]
	public static SDAnyOf<SDBinaryPattern<L, R>, SDAnyOf<SDBinaryPattern<L, R>, SDBinaryPattern<L, R>>> m_BitwiseLogic<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(m_And(left, right), .(m_Or(left, right), m_Xor(left, right)));
	[Inline]
	public static SDAnyOf<SDBinaryPattern<L, R>, SDBinaryPattern<L, R>> m_ExactSr<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(.(ISD.SRA, left, right, false, .Exact), .(ISD.SRL, left, right, false, .Exact));
	[Inline]
	public static SDAnyOf<SDBinaryPattern<L, R>, SDMinMaxPattern<L, R>> m_SMinLike<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(m_SMin(left, right), .(.SETLT, .SETLE, left, right));
	[Inline]
	public static SDAnyOf<SDBinaryPattern<L, R>, SDMinMaxPattern<L, R>> m_SMaxLike<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(m_SMax(left, right), .(.SETGT, .SETGE, left, right));
	[Inline]
	public static SDAnyOf<SDBinaryPattern<L, R>, SDMinMaxPattern<L, R>> m_UMinLike<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(m_UMin(left, right), .(.SETULT, .SETULE, left, right));
	[Inline]
	public static SDAnyOf<SDBinaryPattern<L, R>, SDMinMaxPattern<L, R>> m_UMaxLike<L, R>(L left, R right) where L : ISDPattern where R : ISDPattern => .(m_UMax(left, right), .(.SETUGT, .SETUGE, left, right));
	[Inline]
	public static SDShufflePattern<A, B> m_Shuffle<A, B>(A a, B b, SDMaskPattern mask) where A : ISDPattern where B : ISDPattern => .(a, b, mask);
	[Inline]
	public static SDMaskPattern m_Mask(ref Span<int32> mask) => .(&mask, .());
	[Inline]
	public static SDMaskPattern m_SpecificMask(Span<int32> mask) => .(null, mask);

	[Inline]
	public static SDUnaryPattern<P> m_UnaryOp<P>(int32 opcode, P pattern) where P : ISDPattern => .(opcode, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_ChainedUnaryOp<P>(int32 opcode, P pattern) where P : ISDPattern => .(opcode, pattern, .None, true);
	[Inline]
	public static SDUnaryPattern<P> m_BitCast<P>(P pattern) where P : ISDPattern => .(ISD.BITCAST, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_BSwap<P>(P pattern) where P : ISDPattern => .(ISD.BSWAP, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_BitReverse<P>(P pattern) where P : ISDPattern => .(ISD.BITREVERSE, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_ZExt<P>(P pattern) where P : ISDPattern => .(ISD.ZERO_EXTEND, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_SExt<P>(P pattern) where P : ISDPattern => .(ISD.SIGN_EXTEND, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_AnyExt<P>(P pattern) where P : ISDPattern => .(ISD.ANY_EXTEND, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_Trunc<P>(P pattern) where P : ISDPattern => .(ISD.TRUNCATE, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_Abs<P>(P pattern) where P : ISDPattern => .(ISD.ABS, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_FAbs<P>(P pattern) where P : ISDPattern => .(ISD.FABS, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_VScale<P>(P pattern) where P : ISDPattern => .(ISD.VSCALE, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_FPToUI<P>(P pattern) where P : ISDPattern => .(ISD.FP_TO_UINT, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_FPToSI<P>(P pattern) where P : ISDPattern => .(ISD.FP_TO_SINT, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_Ctpop<P>(P pattern) where P : ISDPattern => .(ISD.CTPOP, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_Ctlz<P>(P pattern) where P : ISDPattern => .(ISD.CTLZ, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_Cttz<P>(P pattern) where P : ISDPattern => .(ISD.CTTZ, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_FNeg<P>(P pattern) where P : ISDPattern => .(ISD.FNEG, pattern);
	[Inline]
	public static SDUnaryPattern<P> m_NNegZExt<P>(P pattern) where P : ISDPattern => .(ISD.ZERO_EXTEND, pattern, .NonNeg);
	[Inline]
	public static SDAnyOf<SDUnaryPattern<P>, P> m_ZExtOrSelf<P>(P pattern) where P : ISDPattern => .(m_ZExt(pattern), pattern);
	[Inline]
	public static SDAnyOf<SDUnaryPattern<P>, P> m_SExtOrSelf<P>(P pattern) where P : ISDPattern => .(m_SExt(pattern), pattern);
	[Inline]
	public static SDAnyOf<SDUnaryPattern<P>, P> m_AExtOrSelf<P>(P pattern) where P : ISDPattern => .(m_AnyExt(pattern), pattern);
	[Inline]
	public static SDAnyOf<SDUnaryPattern<P>, P> m_TruncOrSelf<P>(P pattern) where P : ISDPattern => .(m_Trunc(pattern), pattern);
	[Inline]
	public static SDAnyOf<SDUnaryPattern<P>, SDUnaryPattern<P>> m_SExtLike<P>(P pattern) where P : ISDPattern => .(m_SExt(pattern), m_NNegZExt(pattern));

	[Inline]
	public static SDConstantInt m_ConstInt() => .(null);
	[Inline]
	public static SDConstantInt m_ConstInt(ref APInt number) => .(&number);
	[Inline]
	public static SDSpecificInt m_SpecificInt(APInt number) => .(number);
	[Inline]
	public static SDSpecificInt m_SpecificInt(uint64 number) => .(APInt(64, number));
	[Inline]
	public static SDSpecificFP m_SpecificFP(double number) => .(number);
	[Inline]
	public static SDSplatPattern m_Zero(bool allowUndefs = false) => .(.Zero, allowUndefs);
	[Inline]
	public static SDSplatPattern m_One(bool allowUndefs = false) => .(.One, allowUndefs);
	[Inline]
	public static SDSplatPattern m_AllOnes(bool allowUndefs = false) => .(.AllOnes, allowUndefs);
	[Inline]
	public static SDConditionPattern m_CondCode() => .(null, null);
	[Inline]
	public static SDConditionPattern m_CondCode(ref CondCode condition) => .(null, &condition);
	[Inline]
	public static SDConditionPattern m_SpecificCondCode(CondCode condition) => .(condition, null);
	[Inline]
	public static SDBinaryPattern<SDSplatPattern, P> m_Neg<P>(P pattern) where P : ISDPattern => m_Sub(m_Zero(), pattern);
	[Inline]
	public static SDBinaryPattern<P, SDSplatPattern> m_Not<P>(P pattern) where P : ISDPattern => m_Xor(pattern, m_AllOnes());
	[Inline]
	public static SDSpecificNeg m_SpecificNeg(SDValue value) => .(value);

	public static SDReassociatablePattern<SDLeaves<A, SDLeaves<B, SDNoLeaves>>> m_ReassociatableAdd<A, B>(A a, B b) where A : ISDPattern where B : ISDPattern => .(ISD.ADD, .(a, .(b, .())));
	public static SDReassociatablePattern<SDLeaves<A, SDLeaves<B, SDLeaves<C, SDNoLeaves>>>> m_ReassociatableAdd<A, B, C>(A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(ISD.ADD, .(a, .(b, .(c, .()))));
	public static SDReassociatablePattern<SDLeaves<A, SDLeaves<B, SDNoLeaves>>> m_ReassociatableOr<A, B>(A a, B b) where A : ISDPattern where B : ISDPattern => .(ISD.OR, .(a, .(b, .())));
	public static SDReassociatablePattern<SDLeaves<A, SDLeaves<B, SDLeaves<C, SDNoLeaves>>>> m_ReassociatableOr<A, B, C>(A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(ISD.OR, .(a, .(b, .(c, .()))));
	public static SDReassociatablePattern<SDLeaves<A, SDLeaves<B, SDNoLeaves>>> m_ReassociatableAnd<A, B>(A a, B b) where A : ISDPattern where B : ISDPattern => .(ISD.AND, .(a, .(b, .())));
	public static SDReassociatablePattern<SDLeaves<A, SDLeaves<B, SDLeaves<C, SDNoLeaves>>>> m_ReassociatableAnd<A, B, C>(A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(ISD.AND, .(a, .(b, .(c, .()))));
	public static SDReassociatablePattern<SDLeaves<A, SDLeaves<B, SDNoLeaves>>> m_ReassociatableMul<A, B>(A a, B b) where A : ISDPattern where B : ISDPattern => .(ISD.MUL, .(a, .(b, .())));
	public static SDReassociatablePattern<SDLeaves<A, SDLeaves<B, SDLeaves<C, SDNoLeaves>>>> m_ReassociatableMul<A, B, C>(A a, B b, C c) where A : ISDPattern where B : ISDPattern where C : ISDPattern => .(ISD.MUL, .(a, .(b, .(c, .()))));
}
