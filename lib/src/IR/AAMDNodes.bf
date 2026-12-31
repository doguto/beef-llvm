// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of AAMDNodes in llvm/include/llvm/IR/Metadata.h and llvm/lib/Analysis/TypeBasedAliasAnalysis.cpp
using System;
using System.Collections;

namespace BeefLLVM.IR;

/// The metadata of a memory access that says what it does not alias.
struct AAMDNodes
{
	public MDNode mTBAA, mTBAAStruct, mScope, mNoAlias, mNoAliasAddrSpace;

	public this(Instruction inst)
	{
		mTBAA = inst.GetMetadata((.)MDKind.TBAA);
		mTBAAStruct = inst.GetMetadata((.)MDKind.TBAAStruct);
		mScope = inst.GetMetadata((.)MDKind.AliasScope);
		mNoAlias = inst.GetMetadata((.)MDKind.NoAlias);
		mNoAliasAddrSpace = inst.GetMetadata((.)MDKind.NoAliasAddrSpace);
	}

	public bool IsEmpty => (mTBAA == null) && (mTBAAStruct == null) && (mScope == null) && (mNoAlias == null) && (mNoAliasAddrSpace == null);

	public bool IsSame(Self other) => (mTBAA == other.mTBAA) && (mTBAAStruct == other.mTBAAStruct) && (mScope == other.mScope)
		&& (mNoAlias == other.mNoAlias) && (mNoAliasAddrSpace == other.mNoAliasAddrSpace);

	/// What holds for both of two accesses. Struct descriptions are lost.
	public Self Merge(Self other)
	{
		var result = this;
		result.mTBAA = BeefLLVM.Analysis.TypeBasedAA.GetMostGeneric(mTBAA, other.mTBAA);
		result.mTBAAStruct = null;
		result.mScope = MetadataMerge.AliasScope(mScope, other.mScope);
		result.mNoAlias = MetadataMerge.Intersect(mNoAlias, other.mNoAlias);
		result.mNoAliasAddrSpace = MetadataMerge.NoAliasAddrSpace(mNoAliasAddrSpace, other.mNoAliasAddrSpace);
		return result;
	}

	/// For an access that covers both of two others, which are next to each other. What describes the type is lost.
	public Self Concat(Self other)
	{
		var result = Merge(other);
		result.mTBAA = null;
		return result;
	}

	/// For an access of another length that starts at the same address. A negative one stands for an unknown length.
	public Self ExtendTo(int64 length)
	{
		var result = this;
		result.mTBAA = (mTBAA != null) ? BeefLLVM.Analysis.TypeBasedAA.ExtendTo(mTBAA, length) : null;
		return result;
	}

	/// Replaces what inst says, also by nothing.
	public void ApplyTo(Instruction inst)
	{
		inst.SetMetadata((.)MDKind.TBAA, mTBAA);
		inst.SetMetadata((.)MDKind.TBAAStruct, mTBAAStruct);
		inst.SetMetadata((.)MDKind.AliasScope, mScope);
		inst.SetMetadata((.)MDKind.NoAlias, mNoAlias);
		inst.SetMetadata((.)MDKind.NoAliasAddrSpace, mNoAliasAddrSpace);
	}

	static ConstantInt GetInt(MDNode node, int index) =>
		(index < node.mOperands.Count) ? (node.mOperands[index] as ValueAsMetadata)?.Value as ConstantInt : null;

	/// The fields behind offset, which becomes the new start.
	static MDNode ShiftStruct(MDNode node, uint64 offset)
	{
		if (offset == 0)
			return node;
		let context = node.mContext;
		let fields = scope List<Metadata>();
		for (int i = 0; i < node.mOperands.Count; i += 3)
		{
			let start = GetInt(node, i), size = GetInt(node, i + 1);
			let end = start.ZExtValue + size.ZExtValue;
			if (end <= offset)
				continue;
			let newStart = (start.ZExtValue < offset) ? 0 : start.ZExtValue - offset;
			fields.Add(context.GetValueMetadata(context.GetInt(start.mType, newStart)));
			fields.Add(context.GetValueMetadata(context.GetInt(size.mType, end - offset - newStart)));
			fields.Add(node.mOperands[i + 2]);
		}
		return context.GetTuple(params fields);
	}

	/// For an access that starts offset bytes later.
	public Self Shift(uint64 offset)
	{
		var result = this;
		if (mTBAAStruct != null)
			result.mTBAAStruct = ShiftStruct(mTBAAStruct, offset);
		return result;
	}

	/// For an access of a part. Turns a struct description into the type of the only field accessed.
	public Self AdjustForAccess(uint64 offset, uint64 size)
	{
		var result = Shift(offset);
		let fields = result.mTBAAStruct;
		if ((mTBAA == null) && (fields != null) && (fields.mOperands.Count >= 3))
		{
			let start = GetInt(fields, 0), length = GetInt(fields, 1);
			if ((start != null) && start.IsNullValue && (length != null) && (length.mValue.LimitedValue() == size))
			{
				if (let tag = fields.mOperands[2] as MDNode)
					result.mTBAA = tag;
			}
		}
		result.mTBAAStruct = null;
		return result;
	}

	public Self AdjustForAccess(uint64 offset, IRType type, DataLayout layout)
	{
		if ((layout.SizeInBits(type) != layout.StoreSize(type) * 8) || type.IsScalable)
			return Shift(offset);
		return AdjustForAccess(offset, layout.StoreSize(type));
	}
}
