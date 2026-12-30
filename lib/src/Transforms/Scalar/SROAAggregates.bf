// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of AggLoadStoreRewriter and getTypePartition in llvm/lib/Transforms/Scalar/SROA.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Scalar;

/// Splits loads and stores of structs and arrays into accesses to their fields, and moves GEPs with a select or phi node
/// among their operands ahead of it.
class SROAAggregates
{
	DataLayout mLayout;
	Context mContext;
	FoldingBuilder mBuilder ~ delete _;
	List<Use*> mQueue = new .() ~ delete _;
	HashSet<Instruction> mVisited = new .() ~ delete _;

	// The access being split.
	MemoryInst mAccess;
	Value mPointer;
	AAMDNodes mTags;
	List<uint32> mIndices = new .() ~ delete _;
	List<Value> mGEPIndices = new .() ~ delete _;
	List<Value> mComponents = new .() ~ delete _;

	public this(DataLayout layout, Context context)
	{
		mLayout = layout;
		mContext = context;
		mBuilder = new .(context);
	}

	public bool Rewrite(AllocaInst alloca)
	{
		EnqueueUsers(alloca);
		bool changed = false;
		while (!mQueue.IsEmpty)
		{
			let use = mQueue.PopBack();
			let inst = (Instruction)use.mUser;
			switch (inst.mOpcode)
			{
			case .Load: changed |= SplitLoad((.)inst, use.mValue);
			case .Store: changed |= SplitStore((.)inst, use.mValue);
			case .GetElementPtr:
				let gep = (GetElementPtrInst)inst;
				if (UnfoldSelect(gep) || UnfoldPhi(gep))
					changed = true;
				else
					EnqueueUsers(gep);
			case .BitCast, .AddrSpaceCast, .PHI, .Select: EnqueueUsers(inst);
			default:
			}
		}
		return changed;
	}

	void EnqueueUsers(Instruction inst)
	{
		for (let use in inst.Uses)
		{
			if (mVisited.Add((.)use.mUser))
				mQueue.Add(use);
		}
	}

	// Aggregate accesses

	void Start(MemoryInst access, Value pointer)
	{
		mAccess = access;
		mPointer = pointer;
		mTags = .(access);
		mIndices.Clear();
		mGEPIndices.Clear();
		mGEPIndices.Add(mBuilder.GetInt32(0));
		mBuilder.SetInsertPoint(access);
	}

	/// Accesses every field of a scalar or vector type below the current position.
	void Split(IRType type, ref Value aggregate, StringView name)
	{
		if (type.IsSingleValue)
		{
			if (mAccess.mOpcode == .Load)
				LoadField(type, ref aggregate, name);
			else
				StoreField(aggregate, name);
			return;
		}
		if (!type.IsAggregate)
			Runtime.FatalError(scope $"sroa: unknown aggregate type {type}");
		let count = type.IsArray ? type.NumElements : (uint64)type.mContained.Count;
		for (uint64 i < count)
		{
			mIndices.Add((.)i);
			mGEPIndices.Add(mBuilder.GetInt32(i));
			Split(type.GetTypeAtIndex(i), ref aggregate, scope $"{name}.{i}");
			mGEPIndices.PopBack();
			mIndices.PopBack();
		}
	}

	uint64 GetOffset()
	{
		var offset = APInt(mLayout.IndexBits(mPointer.mType.AddressSpace), 0);
		GEPOperator.AccumulateConstantOffset(mAccess.AccessType, mGEPIndices, mLayout, ref offset);
		return offset.ZExtValue;
	}

	Value GetFieldPointer(StringView name) => mBuilder.GEP(mAccess.AccessType, mPointer, mGEPIndices, scope $"{name}.gep", .InBounds | .NUSW);

	void LoadField(IRType type, ref Value aggregate, StringView name)
	{
		let offset = GetOffset();
		let load = mBuilder.Load(type, GetFieldPointer(name), SROAValues.CommonAlignment(mAccess.mAlign, offset), scope $"{name}.load");
		if (!mTags.IsEmpty)
			mTags.AdjustForAccess(offset, type, mLayout).ApplyTo(load);
		mComponents.Add(load);
		aggregate = mBuilder.InsertValue(aggregate, load, mIndices, scope $"{name}.insert");
	}

	void StoreField(Value aggregate, StringView name)
	{
		let offset = GetOffset();
		let value = mBuilder.ExtractValue(aggregate, mIndices, scope $"{name}.extract");
		let store = mBuilder.Store(value, GetFieldPointer(name), SROAValues.CommonAlignment(mAccess.mAlign, offset));
		if (!mTags.IsEmpty)
			mTags.AdjustForAccess(offset, value.mType, mLayout).ApplyTo(store);
		if (let alloca = mAccess.Pointer.StripInBoundsOffsets() as AllocaInst)
			SROADebugInfo.Migrate(alloca, true, offset * 8, mLayout.SizeInBits(value.mType), mAccess, store, store.Pointer, value);
	}

	bool SplitLoad(MemoryInst load, Value pointer)
	{
		if (!load.IsSimpleAccess || load.mType.IsSingleValue)
			return false;
		Start(load, pointer);
		mComponents.Clear();
		let fakeUses = scope List<Instruction>();
		for (let use in load.Uses)
		{
			let call = use.mUser as CallBase;
			if ((call != null) && (call.IntrinsicBase == "llvm.fake.use"))
				fakeUses.Add(call);
		}
		Value value = mContext.GetPoison(load.mType);
		Split(load.mType, ref value, scope $"{load.Name}.fca");
		for (let fakeUse in fakeUses)
		{
			mBuilder.SetInsertPoint(fakeUse);
			for (let component in mComponents)
				mBuilder.CallIntrinsic("llvm.fake.use", default, scope Value[](component));
			fakeUse.EraseFromParent();
		}
		mVisited.Remove(load);
		load.ReplaceAllUsesWith(value);
		load.EraseFromParent();
		return true;
	}

	bool SplitStore(MemoryInst store, Value pointer)
	{
		var value = store.GetOperand(0);
		if (!store.IsSimpleAccess || (store.Pointer != pointer) || value.mType.IsSingleValue)
			return false;
		Start(store, pointer);
		Split(value.mType, ref value, scope $"{value.Name}.fca");
		mVisited.Remove(store);
		DebugInfo.DeleteAssignMarkers(store);
		store.EraseFromParent();
		return true;
	}

	// GEPs of selects and phi nodes

	/// The GEP with its operand from replaced by to.
	Value CreateGEP(GetElementPtrInst gep, Value from, Value to, StringView name)
	{
		let operands = scope List<Value>();
		for (int i < gep.NumOperands)
			operands.Add((gep.GetOperand(i) == from) ? to : gep.GetOperand(i));
		return mBuilder.GEP(gep.mSourceType, operands[0], ((Span<Value>)operands).Slice(1), name, gep.mFlags);
	}

	void Replace(GetElementPtrInst gep, Instruction by)
	{
		mVisited.Remove(gep);
		gep.ReplaceAllUsesWith(by);
		gep.EraseFromParent();
		mVisited.Add(by);
		EnqueueUsers(by);
	}

	/// Turns the GEP of one select, or of one extended condition, into a select of two GEPs.
	bool UnfoldSelect(GetElementPtrInst gep)
	{
		Instruction select = gep.GetOperand(0) as Instruction;
		if (select?.mOpcode != .Select)
			select = null;
		for (int i = 1; i < gep.NumOperands; i++)
		{
			let index = gep.GetOperand(i);
			if (index is ConstantInt)
				continue;
			let inst = index as Instruction;
			if ((inst == null) || (select != null))
				return false;
			let suitable = (inst.mOpcode == .Select) ? (inst.GetOperand(1) is ConstantInt) && (inst.GetOperand(2) is ConstantInt) :
				(inst.mOpcode == .ZExt) && inst.GetOperand(0).mType.IsIntegerOf(1);
			if (!suitable)
				return false;
			select = inst;
		}
		if (select == null)
			return false;

		let isSelect = select.mOpcode == .Select;
		let ifTrue = isSelect ? select.GetOperand(1) : mContext.GetInt(select.mType, 1);
		let ifFalse = isSelect ? select.GetOperand(2) : mContext.GetInt(select.mType, 0);
		mBuilder.SetInsertPoint(gep);
		let newTrue = CreateGEP(gep, select, ifTrue, scope $"{ifTrue.Name}.sroa.gep");
		let newFalse = CreateGEP(gep, select, ifFalse, scope $"{ifFalse.Name}.sroa.gep");
		let name = scope $"{select.Name}.sroa.sel";
		let result = isSelect ? mBuilder.Select(select.GetOperand(0), newTrue, newFalse, name, select) :
			mBuilder.SelectWithUnknownProfile(select.GetOperand(0), newTrue, newFalse, "sroa", name);
		Replace(gep, (.)result);
		return true;
	}

	/// An instruction that is not available where the function starts.
	static bool IsLateInstruction(Value value)
	{
		if (let alloca = value as AllocaInst)
			return !alloca.IsStatic;
		return value is Instruction;
	}

	/// Turns the GEP of one phi node into a phi node of GEPs, which go into the entry block.
	bool UnfoldPhi(GetElementPtrInst gep)
	{
		var phi = gep.GetOperand(0) as PHINode;
		if (phi != null)
		{
			for (int i < phi.NumIncoming)
			{
				if (IsLateInstruction(phi.GetIncomingValue(i)))
					return false;
			}
		}
		else if (IsLateInstruction(gep.GetOperand(0)))
			return false;
		for (int i = 1; i < gep.NumOperands; i++)
		{
			let index = gep.GetOperand(i);
			if (index is ConstantInt)
				continue;
			let indexPhi = index as PHINode;
			if ((indexPhi == null) || (phi != null))
				return false;
			for (int j < indexPhi.NumIncoming)
			{
				if (!(indexPhi.GetIncomingValue(j) is ConstantInt))
					return false;
			}
			phi = indexPhi;
		}
		if (phi == null)
			return false;

		mBuilder.SetInsertPoint(phi);
		let result = mBuilder.Phi(gep.mType, scope $"{phi.Name}.sroa.phi");
		mBuilder.SetInsertPoint(gep.Func.mFirst.Terminator);
		for (int i < phi.NumIncoming)
		{
			let block = phi.GetIncomingBlock(i);
			let known = result.GetValueFor(block);
			result.AddIncoming(known ?? CreateGEP(gep, phi, phi.GetIncomingValue(i), scope:: $"{phi.Name}.sroa.gep"), block);
		}
		Replace(gep, result);
		return true;
	}

	// Types

	/// Drops structs and arrays around a type that add nothing to its size.
	static IRType StripWrapping(DataLayout layout, IRType type)
	{
		if (!type.IsAggregate)
			return type;
		if (type.IsStruct && type.mContained.IsEmpty)
			return type;
		let inner = type.IsArray ? type.ElementType : type.mContained[layout.GetStructLayout(type).FieldContaining(0)];
		if ((layout.AllocSize(type) > layout.AllocSize(inner)) || (layout.SizeInBits(type) > layout.SizeInBits(inner)))
			return type;
		return StripWrapping(layout, inner);
	}

	/// The part of a type that takes up exactly the bytes given, or null when there is none.
	public static IRType GetTypePartition(DataLayout layout, IRType type, uint64 start, uint64 size)
	{
		var offset = start;
		if ((offset == 0) && (layout.AllocSize(type) == size))
			return StripWrapping(layout, type);
		if ((offset > layout.AllocSize(type)) || (layout.AllocSize(type) - offset < size))
			return null;

		if (type.IsArray || type.IsVector)
		{
			let element = type.ElementType;
			let elementSize = layout.AllocSize(element);
			if (elementSize == 0)
				return null;
			let skipped = offset / elementSize;
			if (skipped >= type.NumElements)
				return null;
			offset -= skipped * elementSize;
			if ((offset > 0) || (size < elementSize))
				return (offset + size > elementSize) ? null : GetTypePartition(layout, element, offset, size);
			if (size == elementSize)
				return StripWrapping(layout, element);
			return (size % elementSize == 0) ? type.mContext.GetArray(element, size / elementSize) : null;
		}

		if (!type.IsStruct || type.IsScalable)
			return null;
		let fields = layout.GetStructLayout(type);
		let end = offset + size;
		if ((offset >= fields.mSize) || (end > fields.mSize))
			return null;
		let index = fields.FieldContaining(offset);
		offset -= fields.mOffsets[index];
		let field = type.mContained[index];
		let fieldSize = layout.AllocSize(field);
		// In the padding.
		if (offset >= fieldSize)
			return null;
		if ((offset > 0) || (size < fieldSize))
			return (offset + size > fieldSize) ? null : GetTypePartition(layout, field, offset, size);
		if (size == fieldSize)
			return StripWrapping(layout, field);
		var limit = type.mContained.Count;
		if (end < fields.mSize)
		{
			limit = fields.FieldContaining(end);
			if ((limit == index) || (fields.mOffsets[limit] != end))
				return null;
		}
		let part = type.mContext.GetStruct(((Span<IRType>)type.mContained).Slice(index, limit - index), type.mPacked);
		return (layout.GetStructLayout(part).mSize == size) ? part : null;
	}
}
