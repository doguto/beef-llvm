// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/DAGISelMatcher.h and llvm/utils/TableGen/DAGISelMatcher.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// One step of the program that finds patterns in the DAG. The steps to take afterwards follow in mNext.
/// The allocator of CodeGenDAGPatterns owns all matchers.
class Matcher
{
	/// The opcodes in the generated table have these names, too. Their order decides which one of two matchers knows whether they contradict each other.
	public enum Kind
	{
		/// Tries the children one after the other.
		Scope,
		/// Keeps the current node for later.
		RecordNode,
		RecordChild,
		RecordMemRef,
		CaptureGlueInput,
		// Go to another node.
		MoveChild,
		MoveSibling,
		MoveParent,

		// Fail if something is different.
		CheckSame,
		CheckChildSame,
		CheckPatternPredicate,
		CheckPredicate,
		CheckOpcode,
		/// Goes on with the child for the opcode.
		SwitchOpcode,
		CheckType,
		SwitchType,
		CheckChildType,
		CheckInteger,
		CheckChildInteger,
		CheckCondCode,
		CheckChild2CondCode,
		CheckValueType,
		CheckComplexPat,
		CheckAndImm,
		CheckOrImm,
		CheckImmAllOnesV,
		CheckImmAllZerosV,
		CheckFoldableChainNode,

		// Create nodes.
		EmitInteger,
		EmitRegister,
		EmitConvertToTarget,
		EmitMergeInputChains,
		EmitCopyToReg,
		EmitNode,
		EmitNodeXForm,
		/// Replaces the matched node.
		CompleteMatch,
		/// EmitNode and CompleteMatch in one.
		MorphNodeTo
	}

	public enum NodeFlags
	{
		None = 0,
		HasChain = 1,
		HasInGlue = 2,
		HasOutGlue = 4,
		HasMemRefs = 8
	}

	public Kind mKind;
	public Matcher mNext;
	/// The number of bytes in the table, for the children of scopes and switches.
	public int mSize;
	/// The operand for MoveChild, MoveSibling and the checks of children, and the result for CheckType.
	public int32 mIndex;
	/// The number of the recorded value that is used.
	public int32 mSlot;
	/// The number that the first recorded value gets.
	public int32 mResult;
	public int32 mType;
	public int64 mValue;
	/// The name of an opcode, a condition code or a value, or the code of a predicate.
	public StringView mText;
	/// What is recorded, for a comment.
	public StringView mComment;
	/// The SDNodeInfo, TreePredicateFn, ComplexPattern, CodeGenRegister, CodeGenInstruction or Record that this is about.
	public Object mObject;
	/// The numbers of recorded values for operands and results.
	public Span<int32> mSlots;
	/// The types of the results, or those that a SwitchType tells apart.
	public Span<int32> mTypes;
	/// The opcodes that a SwitchOpcode tells apart.
	public Span<StringView> mOpcodes;
	public Span<Matcher> mChildren;
	public NodeFlags mFlags;
	/// The number of operands before the variable ones, or -1.
	public int32 mFixedOperandCount = -1;
	/// The pattern that is complete.
	public PatternToMatch mPattern;

	public this(Kind kind)
	{
		mKind = kind;
	}

	/// Whether two matchers do the same, without those that follow.
	public bool IsEqual(Matcher other)
	{
		if (mKind != other.mKind)
			return false;
		switch (mKind)
		{
		case .Scope, .SwitchOpcode, .SwitchType:
			return false;
		case .CheckOpcode:
			// Several records can stand for the same opcode.
			return mText == other.mText;
		case .CheckType:
			return mType == other.mType;
		case .CheckPredicate:
			return mObject == other.mObject;
		default:
			return (mIndex == other.mIndex) && (mSlot == other.mSlot) && (mType == other.mType) && (mValue == other.mValue) &&
				(mObject == other.mObject) && (mFlags == other.mFlags) && (mFixedOperandCount == other.mFixedOperandCount) &&
				(mText == other.mText) && AreEqual(mSlots, other.mSlots) && AreEqual(mTypes, other.mTypes) &&
				((mKind != .CompleteMatch) || (mPattern == other.mPattern));
		}
	}

	static bool AreEqual(Span<int32> a, Span<int32> b)
	{
		if (a.Length != b.Length)
			return false;
		for (int i < a.Length)
		{
			if (a[i] != b[i])
				return false;
		}
		return true;
	}

	/// Whether this is a check that changes nothing else.
	public bool IsSimplePredicate
	{
		get
		{
			switch (mKind)
			{
			case .CheckSame, .CheckChildSame, .CheckPatternPredicate, .CheckPredicate, .CheckOpcode, .CheckType, .CheckChildType,
				.CheckInteger, .CheckChildInteger, .CheckCondCode, .CheckChild2CondCode, .CheckValueType, .CheckAndImm, .CheckOrImm,
				.CheckImmAllOnesV, .CheckImmAllZerosV, .CheckFoldableChainNode:
				return true;
			default:
				return false;
			}
		}
	}

	public bool IsSimplePredicateOrRecord => IsSimplePredicate || (mKind == .RecordNode) || (mKind == .RecordChild);

	/// Takes a matcher out of the list that starts here. Returns the new start of the list.
	public Matcher Unlink(Matcher other)
	{
		if (this == other)
		{
			let next = mNext;
			mNext = null;
			return next;
		}
		Matcher previous = this;
		while (previous.mNext != other)
			previous = previous.mNext;
		previous.mNext = other.mNext;
		other.mNext = null;
		return this;
	}

	/// Whether this can go in front of a matcher that comes earlier in the same list.
	public bool CanMoveBefore(Matcher other)
	{
		for (var current = other; current != this; current = current.mNext)
		{
			if (!IsSimplePredicate || !current.IsSimplePredicateOrRecord)
				return false;
		}
		return true;
	}

	/// Finds the first matcher of a kind in the list that starts here.
	public Matcher Find(Kind kind)
	{
		for (var current = this; current != null; current = current.mNext)
		{
			if (current.mKind == kind)
				return current;
		}
		return null;
	}

	/// Whether two checks can't both succeed.
	public bool IsContradictory(Matcher other, ValueTypes types) =>
		(mKind < other.mKind) ? Contradicts(other, types) : other.Contradicts(this, types);

	bool Contradicts(Matcher other, ValueTypes types)
	{
		if (mKind == other.mKind)
		{
			switch (mKind)
			{
			case .CheckOpcode, .CheckCondCode, .CheckChild2CondCode:
				return mText != other.mText;
			case .CheckType:
				return AreContradictory(mType, other.mType, types);
			case .CheckChildType:
				return (mIndex == other.mIndex) && AreContradictory(mType, other.mType, types);
			case .CheckInteger:
				return mValue != other.mValue;
			case .CheckChildInteger:
				return (mIndex == other.mIndex) && (mValue != other.mValue);
			case .CheckValueType:
				return mType != other.mType;
			default:
				return false;
			}
		}
		if ((mKind == .CheckOpcode) && (other.mKind == .CheckType))
		{
			let info = (SDNodeInfo)mObject;
			if (other.mIndex >= info.mResultCount)
				return true;
			let type = info.GetKnownType(types);
			return (type != types.mOther) && AreContradictory(type, other.mType, types);
		}
		return (mKind == .CheckImmAllOnesV) && (other.mKind == .CheckImmAllZerosV);
	}

	static bool AreContradictory(int32 a, int32 b, ValueTypes types)
	{
		if (a == b)
			return false;
		if (a == types.mAnyPointer)
			return AreContradictory(types.mPointer, b, types) && AreContradictory(types.mCapabilityPointer, b, types);
		if (b == types.mAnyPointer)
			return AreContradictory(a, types.mPointer, types) && AreContradictory(a, types.mCapabilityPointer, types);
		// These can be any scalar integer or capability.
		if (a == types.mPointer)
			return !types.mIntegers[b] || types.mVectors[b];
		if (b == types.mPointer)
			return !types.mIntegers[a] || types.mVectors[a];
		if (a == types.mCapabilityPointer)
			return !types.mCapabilities[b] || types.mVectors[b];
		if (b == types.mCapabilityPointer)
			return !types.mCapabilities[a] || types.mVectors[a];
		return true;
	}
}
