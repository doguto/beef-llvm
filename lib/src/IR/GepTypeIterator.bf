// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/GetElementPtrTypeIterator.h
using System;
using BeefLLVM.IR;

namespace BeefLLVM.IR;

/// Walks the indices of a GEP together with the types that they index into.
struct GepTypeIterator
{
	User mGep;
	int mIndex;
	/// The struct or vector indexed, or null for arrays and the first index.
	IRType mContainer;
	IRType mElement;

	public this(User gep, int index)
	{
		mGep = gep;
		mIndex = index;
		mContainer = null;
		mElement = gep.GEPSourceType;
	}

	public Value Operand => mGep.GetOperand(mIndex);
	/// Number of the operand of the GEP.
	public int OperandIndex => mIndex;
	public bool IsStruct => (mContainer != null) && mContainer.IsStruct;
	public bool IsVector => (mContainer != null) && mContainer.IsVector;
	public bool IsSequential => !IsStruct;
	public IRType StructType => mContainer;
	public IRType StructTypeOrNull => IsStruct ? mContainer : null;

	public IRType IndexedType
	{
		get
		{
			if (mContainer == null)
				return mElement;
			if (mContainer.IsVector)
				return mContainer.ElementType;
			// The index may be a vector of equal numbers.
			let index = (Operand as ConstantInt) ?? (((Constant)Operand).GetSplatValue() as ConstantInt);
			return mContainer.GetTypeAtIndex(index.ZExtValue);
		}
	}

	public TypeSize GetSequentialElementStride(DataLayout layout) => IsVector ? layout.TypeStoreSize(IndexedType) : layout.TypeAllocSize(IndexedType);

	/// Changes this iterator.
	public void Next() mut
	{
		let type = IndexedType;
		mContainer = null;
		mElement = null;
		if (type.IsArray)
			mElement = type.ElementType;
		else if (type.IsVector || type.IsStruct)
			mContainer = type;
		mIndex++;
	}

	public static Self operator++(Self self)
	{
		var self;
		self.Next();
		return self;
	}

	public static bool operator==(Self a, Self b) => a.mIndex == b.mIndex;
	public static bool operator!=(Self a, Self b) => a.mIndex != b.mIndex;
}

static class GepTypes
{
	public static GepTypeIterator GepTypeBegin(User gep) => .(gep, 1);
	public static GepTypeIterator GepTypeEnd(User gep) => .(gep, gep.NumOperands);
}
