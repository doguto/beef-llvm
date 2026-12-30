// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of hasSameSpecialState, isIdenticalTo and isSameOperationAs in llvm/lib/IR/Instruction.cpp
using System;
using System.Collections;

namespace BeefLLVM.IR;

extension Instruction
{
	/// Compares everything that is neither operand, type nor flag. Attributes of calls only have to be combinable with intersectAttrs.
	public bool HasSameSpecialState(Instruction other, bool ignoreAlignment = false, bool intersectAttrs = false)
	{
		switch (mOpcode)
		{
		case .Alloca:
			let a = (AllocaInst)this, b = (AllocaInst)other;
			return (a.mAllocatedType == b.mAllocatedType) && (ignoreAlignment || (a.mAlign == b.mAlign));
		case .Load, .Store, .Fence, .AtomicCmpXchg, .AtomicRMW:
			let a = (MemoryInst)this, b = (MemoryInst)other;
			return (IsVolatile == other.IsVolatile) && (ignoreAlignment || (a.mAlign == b.mAlign)) && (a.mOrdering == b.mOrdering) &&
				(a.mFailureOrdering == b.mFailureOrdering) && (a.mWeak == b.mWeak) && (a.mOperation == b.mOperation) &&
				((a.mSyncScope == b.mSyncScope) || ((a.mSyncScope != null) && (b.mSyncScope != null) && a.mSyncScope.Equals(b.mSyncScope)));
		case .ICmp, .FCmp: return ((CmpInst)this).mPredicate == ((CmpInst)other).mPredicate;
		case .Call, .Invoke, .CallBr: return ((CallBase)this).HasSameCallState((CallBase)other, intersectAttrs);
		case .Switch:
			for (int i < Math.Min(NumCases, other.NumCases))
			{
				if (GetCaseValue(i) != other.GetCaseValue(i))
					return false;
			}
			return true;
		case .InsertValue, .ExtractValue:
			let a = ((ValueIndexInst)this).mIndices, b = ((ValueIndexInst)other).mIndices;
			if (a.Count != b.Count)
				return false;
			for (int i < a.Count)
			{
				if (a[i] != b[i])
					return false;
			}
			return true;
		case .ShuffleVector:
			let a = ((ShuffleVectorInst)this).mMask, b = ((ShuffleVectorInst)other).mMask;
			if (a.Count != b.Count)
				return false;
			for (int i < a.Count)
			{
				if (a[i] != b[i])
					return false;
			}
			return true;
		case .GetElementPtr: return ((GetElementPtrInst)this).mSourceType == ((GetElementPtrInst)other).mSourceType;
		default: return true;
		}
	}

	/// The same operation on the same operands, so that the results are equal unless a flag makes one of them poison.
	public bool IsIdenticalToWhenDefined(Instruction other, bool intersectAttrs = false)
	{
		if ((mOpcode != other.mOpcode) || (NumOperands != other.NumOperands) || (mType != other.mType))
			return false;
		// For phis this includes the blocks.
		for (int i < NumOperands)
		{
			if (GetOperand(i) != other.GetOperand(i))
				return false;
		}
		return HasSameSpecialState(other, false, intersectAttrs);
	}

	public bool IsIdenticalTo(Instruction other) => (mFlags == other.mFlags) && IsIdenticalToWhenDefined(other);

	/// The same operation on operands of the same types.
	public bool IsSameOperationAs(Instruction other, bool ignoreAlignment = false, bool useScalarTypes = false, bool intersectAttrs = false)
	{
		bool IsSame(IRType a, IRType b) => useScalarTypes ? (a.ScalarType == b.ScalarType) : (a == b);

		if ((mOpcode != other.mOpcode) || (NumOperands != other.NumOperands) || !IsSame(mType, other.mType))
			return false;
		for (int i < NumOperands)
		{
			if (!IsSame(GetOperand(i).mType, other.GetOperand(i).mType))
				return false;
		}
		return HasSameSpecialState(other, ignoreAlignment, intersectAttrs);
	}
}

extension CallBase
{
	public bool HasSameCallState(CallBase other, bool intersectAttrs)
	{
		if ((mOpcode == .Call) && ((mTailKind == .Tail) || (mTailKind == .MustTail)) != ((other.mTailKind == .Tail) || (other.mTailKind == .MustTail)))
			return false;
		if ((mCallingConv != other.mCallingConv) || !HasIdenticalBundleSchema(other))
			return false;
		bool IsSame(AttributeSet a, AttributeSet b)
		{
			if (a == b)
				return true;
			return intersectAttrs && AttributeSet.Intersect(Context, a, b, ?);
		}
		if (!IsSame(mAttributes.mFn, other.mAttributes.mFn) || !IsSame(mAttributes.mRet, other.mAttributes.mRet))
			return false;
		for (int i < Math.Max(mAttributes.mParams.Count, other.mAttributes.mParams.Count))
		{
			if (!IsSame(mAttributes.GetParam(i), other.mAttributes.GetParam(i)))
				return false;
		}
		return true;
	}

	/// The same kinds of bundles with the same numbers of operands.
	public bool HasIdenticalBundleSchema(CallBase other)
	{
		let count = mBundles?.Count ?? 0;
		if ((count != (other.mBundles?.Count ?? 0)) || (mNumArgs != other.mNumArgs))
			return false;
		for (int i < count)
		{
			let a = mBundles[i], b = other.mBundles[i];
			if ((a.mBegin != b.mBegin) || (a.mCount != b.mCount) || !a.mTag.Equals(b.mTag))
				return false;
		}
		return true;
	}
}
