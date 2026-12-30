// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of AllocaSliceRewriter and migrateDebugInfo in llvm/lib/Transforms/Scalar/SROA.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// Works out which part of a variable a part of an alloca holds.
static class SROADebugInfo
{
	/// Fails when the new storage lies outside of the current fragment. A result of null stands for the whole variable.
	public static bool GetFragment(MDNode variable, uint64 offset, uint64 size, DIFragment? storage, DIFragment? current, out DIFragment? result)
	{
		var target = DIFragment(size, offset);
		if (storage.HasValue)
			target = .(Math.Min(size, storage.Value.mSize), offset + storage.Value.mOffset);
		result = target;
		var whole = current;
		if (!whole.HasValue)
		{
			let variableSize = DebugInfo.GetVariableSize(variable);
			if (variableSize.HasValue)
			{
				whole = DIFragment(variableSize.Value, 0);
				if (target == whole.Value)
				{
					result = null;
					return true;
				}
			}
		}
		return !whole.HasValue || ((target.mOffset >= whole.Value.mOffset)
			&& (target.mOffset + target.mSize <= whole.Value.mOffset + whole.Value.mSize));
	}

	/// Gives the assign records of an old store to the one that replaces a part of it. Null for value means that it is
	/// not known.
	public static void Migrate(AllocaInst oldAlloca, bool isSplit, uint64 offsetInBits, uint64 sizeInBits, Instruction oldInst, Instruction inst,
		Value dest, Value value)
	{
		let markers = DebugInfo.GetAssignMarkers(oldInst, .. scope .());
		if (markers.IsEmpty)
			return;
		let context = inst.Context;
		let storage = scope Dictionary<DebugVariable, DIFragment?>();
		for (let record in DebugInfo.GetAssignMarkers(oldAlloca, .. scope .()))
			storage[.(record, false)] = DIExpr.GetFragment(record.Expression);

		MDNode id = null;
		for (let record in markers)
		{
			var expression = record.Expression;
			bool kill = false;
			if (isSplit)
			{
				if (!storage.TryGetValue(.(record, false), let storageFragment))
					continue;
				let current = DIExpr.GetFragment(expression);
				if (!GetFragment(record.Variable, offsetInBits, sizeInBits, storageFragment, current, let fragment))
					continue;
				if (fragment.HasValue && !(current.HasValue && (current.Value == fragment.Value)))
				{
					let offset = fragment.Value.mOffset - (current.HasValue ? current.Value.mOffset : 0);
					expression = DIExpr.CreateFragment(record.Expression, offset, fragment.Value.mSize);
					if (expression == null)
					{
						expression = DIExpr.CreateFragment(DIExpr.Get(context, default), offset, fragment.Value.mSize);
						kill = true;
					}
				}
			}
			if (id == null)
			{
				id = DebugInfo.CreateAssignID(context);
				inst.SetMetadata((.)MDKind.DIAssignID, id);
			}
			let isSimple = !(record.Location is DIArgList) && DIExpr.GetSingleLocationElements(record.Expression, scope .());
			var target = record;
			if (isSplit)
			{
				Metadata location = record.Location;
				if (value != null)
					location = context.GetValueMetadata(value);
				else if (let list = location as DIArgList)
					location = list.mArgs[0];
				target = new DbgRecord("assign", location, record.Variable, expression, id, context.GetValueMetadata(dest),
					DIExpr.Get(context, default), record.DebugLoc);
				let carrier = record.mInst;
				carrier.mDbgRecords.Insert(carrier.mDbgRecords.IndexOf(record), target);
				target.Track(carrier);
			}
			else
			{
				let carrier = record.mInst;
				record.Untrack();
				record.mArgs[3] = id;
				record.mArgs[4] = context.GetValueMetadata(dest);
				if (value != null)
				{
					if (let list = record.Location as DIArgList)
						list.mArgs[0] = context.GetValueMetadata(value);
					else
						record.mArgs[0] = context.GetValueMetadata(value);
				}
				record.Track(carrier);
			}
			if (kill || ((value != null) && !isSimple))
				target.KillLocation();
		}
	}
}

/// Rewrites the uses of a partition's slices to the new alloca made for it.
class SROARewriter
{
	SROA mPass;
	DataLayout mLayout;
	Context mContext;
	AllocaInst mOldAlloca, mNewAlloca;
	/// The bytes of the old alloca that the new one takes over.
	uint64 mAllocaBegin, mAllocaEnd;
	IRType mAllocaType;
	/// Set when the alloca is treated as one integer.
	IRType mIntType;
	/// Set when the alloca is treated as a vector, with the size of its elements in bytes.
	IRType mVectorType;
	uint64 mElementSize;

	// The current slice. The new range is the part of it inside the new alloca.
	uint64 mBegin, mEnd, mNewBegin, mNewEnd;
	bool mSplittable, mIsSplit;
	Use* mOldUse;
	Instruction mOldPointer;

	public SetVector<PHINode> mPhis = new .() ~ delete _;
	public SetVector<Instruction> mSelects = new .() ~ delete _;
	FoldingBuilder mBuilder ~ delete _;

	public this(SROA pass, AllocaInst oldAlloca, AllocaInst newAlloca, uint64 begin, uint64 end, bool asInteger, IRType vectorType)
	{
		mPass = pass;
		mLayout = pass.mLayout;
		mContext = oldAlloca.Context;
		mOldAlloca = oldAlloca;
		mNewAlloca = newAlloca;
		mAllocaBegin = begin;
		mAllocaEnd = end;
		mAllocaType = newAlloca.mAllocatedType;
		if (asInteger)
			mIntType = mContext.GetInt((int)mLayout.SizeInBits(mAllocaType));
		mVectorType = vectorType;
		if (vectorType != null)
			mElementSize = mLayout.SizeInBits(vectorType.ElementType) / 8;
		mBuilder = new .(mContext);
	}

	uint64 SliceSize => mNewEnd - mNewBegin;
	/// Where the rewritten part starts in the new alloca, and in the old access.
	uint64 AllocaOffset => mNewBegin &- mAllocaBegin;
	uint64 AccessOffset => mNewBegin - mBegin;
	uint64 SliceAlign => SROAValues.CommonAlignment(mNewAlloca.mAlign, AllocaOffset);
	bool CoversAlloca => (mNewBegin == mAllocaBegin) && (mNewEnd == mAllocaEnd);

	/// Returns whether the new alloca can still be promoted.
	public bool Rewrite(Slice slice)
	{
		mBegin = slice.mBegin;
		mEnd = slice.mEnd;
		mSplittable = slice.mSplittable;
		mIsSplit = (mBegin < mAllocaBegin) || (mEnd > mAllocaEnd);
		mNewBegin = Math.Max(mBegin, mAllocaBegin);
		mNewEnd = Math.Min(mEnd, mAllocaEnd);
		mOldUse = slice.mUse;
		mOldPointer = (.)mOldUse.mValue;
		let user = slice.User;
		mBuilder.SetInsertPoint(user);
		mBuilder.mPrefix.Clear();
		mBuilder.mPrefix.AppendF($"{mNewAlloca.Name}.{mBegin}.");
		switch (user.mOpcode)
		{
		case .Load: return RewriteLoad((.)user);
		case .Store: return RewriteStore((.)user);
		case .PHI: return RewritePhi((.)user);
		case .Select: return RewriteSelect(user);
		default:
			let call = (CallBase)user;
			if (call.IsMemSet)
				return RewriteMemSet(call);
			if (call.IsMemTransfer)
				return RewriteMemTransfer(call);
			return RewriteIntrinsic(call);
		}
	}

	// Addresses

	/// A volatile access keeps its address space.
	Value GetNewAlloca(int addressSpace, bool isVolatile)
	{
		if (!isVolatile || (addressSpace == mNewAlloca.mType.AddressSpace))
			return mNewAlloca;
		return mBuilder.Cast(.AddrSpaceCast, mNewAlloca, mContext.GetPointer(addressSpace));
	}

	public static Value GetAdjustedPointer(FoldingBuilder builder, Value pointer, APInt offset, IRType type, StringView prefix)
	{
		var result = pointer;
		if (!offset.IsZero)
			result = builder.PtrAdd(result, builder.mContext.GetInt(builder.mContext.GetInt(offset.Width), offset), scope:: $"{prefix}sroa_idx", .InBounds | .NUSW);
		return builder.PointerCast(result, type, scope $"{prefix}sroa_cast");
	}

	static bool SkipNumber(ref StringView text)
	{
		int i = 0;
		while ((i < text.Length) && text[i].IsDigit)
			i++;
		if ((i == text.Length) || (text[i] != '.'))
			return false;
		text = text.Substring(i + 1);
		return true;
	}

	/// The address of the slice in the new alloca, named after the old one.
	Value GetSlicePointer(IRType type)
	{
		// Strip what earlier rounds added.
		var name = mOldPointer.Name;
		bool stripped = false;
		for (int i = name.IndexOf(".sroa."); i != -1; i = name.IndexOf(".sroa."))
		{
			// The last dot may start another one.
			name = name.Substring(i + ".sroa".Length);
			stripped = true;
		}
		if (stripped)
		{
			name = name.Substring(1);
			if (SkipNumber(ref name))
				SkipNumber(ref name);
		}
		let suffix = name.IndexOf(".sroa_");
		if (suffix != -1)
			name = name.Substring(0, suffix);
		return GetAdjustedPointer(mBuilder, mNewAlloca, APInt(mLayout.IndexBits(type.AddressSpace), AllocaOffset), type, scope $"{name}.");
	}

	uint64 GetIndex(uint64 offset) => (offset - mAllocaBegin) / mElementSize;

	/// The type of the elements that the slice covers.
	IRType GetElementsType()
	{
		let count = GetIndex(mNewEnd) - GetIndex(mNewBegin);
		return (count == 1) ? mVectorType.ElementType : mContext.GetVector(mVectorType.ElementType, count);
	}

	void DeleteIfDead(Value value)
	{
		let inst = (Instruction)value;
		if (Local.IsTriviallyDead(inst))
			mPass.AddDead(inst);
	}

	// Loads

	MemoryInst LoadAlloca(StringView name) => mBuilder.Load(mAllocaType, mNewAlloca, mNewAlloca.mAlign, name);

	static void CopyParallelism(Instruction to, Instruction from) => to.CopyMetadata(from, .MemParallelLoopAccess, .AccessGroup);

	void SetAliasTags(Instruction inst, AAMDNodes tags, IRType type)
	{
		if (!tags.IsEmpty)
			tags.AdjustForAccess(AccessOffset, type, mLayout).ApplyTo(inst);
	}

	static void CopyOrdering(MemoryInst to, MemoryInst from)
	{
		to.mOrdering = from.mOrdering;
		delete to.mSyncScope;
		to.mSyncScope = (from.mSyncScope != null) ? new .(from.mSyncScope) : null;
	}

	Value LoadVectorPart(MemoryInst load)
	{
		let whole = LoadAlloca("load");
		CopyParallelism(whole, load);
		return SROAValues.ExtractVector(mBuilder, whole, GetIndex(mNewBegin), GetIndex(mNewEnd), "vec");
	}

	Value LoadIntegerPart(MemoryInst load)
	{
		var value = SROAValues.Convert(mLayout, mBuilder, LoadAlloca("load"), mIntType);
		if ((AllocaOffset > 0) || (mNewEnd < mAllocaEnd))
			value = SROAValues.ExtractInteger(mLayout, mBuilder, value, mContext.GetInt((int)SliceSize * 8), AllocaOffset, "extract");
		return mBuilder.Cast(.ZExt, value, load.mType);
	}

	bool RewriteLoad(MemoryInst load)
	{
		let tags = AAMDNodes(load);
		let space = load.Pointer.mType.AddressSpace;
		let type = mIsSplit ? mContext.GetInt((int)SliceSize * 8) : load.mType;
		bool adjusted = false;
		Value value;
		if (mVectorType != null)
			value = LoadVectorPart(load);
		else if ((mIntType != null) && load.mType.IsInteger)
			value = LoadIntegerPart(load);
		else if (CoversAlloca && (SROAValues.CanConvert(mLayout, mAllocaType, type)
			|| (mAllocaType.IsInteger && type.IsInteger && (mLayout.StoreSize(type) > SliceSize) && !load.IsVolatile)))
		{
			let result = mBuilder.Load(mAllocaType, GetNewAlloca(space, load.IsVolatile), mNewAlloca.mAlign, load.Name, load.IsVolatile);
			if (load.IsVolatile)
				CopyOrdering(result, load);
			if (result.IsAtomic)
				result.mAlign = load.mAlign;
			Local.CopyMetadataForLoad(result, load);
			SetAliasTags(result, tags, result.mType);
			value = result;
			if (mAllocaType.IsInteger && type.IsInteger && (mAllocaType.BitWidth < type.BitWidth))
			{
				// The load reaches behind the alloca, where the bits are undefined.
				value = mBuilder.Cast(.ZExt, value, type, "load.ext");
				if (mLayout.mBigEndian)
					value = mBuilder.Binary(.Shl, value, (uint64)(type.BitWidth - mAllocaType.BitWidth), "endian_shift");
			}
		}
		else
		{
			let pointer = GetSlicePointer(mContext.GetPointer(space));
			let result = mBuilder.Load(type, pointer, SliceAlign, load.Name, load.IsVolatile);
			SetAliasTags(result, tags, result.mType);
			if (load.IsVolatile)
				CopyOrdering(result, load);
			CopyParallelism(result, load);
			value = result;
			adjusted = true;
		}
		value = SROAValues.Convert(mLayout, mBuilder, value, type);

		if (mIsSplit)
		{
			// Behind the old load, put the part in place of its bits there. Until its uses are replaced, something else has
			// to stand for the old load.
			mBuilder.SetInsertPoint(load.mParent, load.mNext, true);
			let placeholder = scope MemoryInst(.Load, load.mType, mContext.GetPoison(mContext.GetPointer(space)));
			value = SROAValues.InsertInteger(mLayout, mBuilder, placeholder, value, AccessOffset, "insert");
			load.ReplaceAllUsesWith(value);
			placeholder.ReplaceAllUsesWith(load);
			placeholder.DropAllReferences();
		}
		else
			load.ReplaceAllUsesWith(value);
		mPass.AddDead(load);
		DeleteIfDead(mOldPointer);
		return !load.IsVolatile && !adjusted;
	}

	// Stores

	/// The new store takes over what is known about the old one.
	void FinishStore(MemoryInst store, Instruction old, AAMDNodes tags, Value value)
	{
		CopyParallelism(store, old);
		SetAliasTags(store, tags, store.AccessType);
		SROADebugInfo.Migrate(mOldAlloca, mIsSplit, mNewBegin * 8, SliceSize * 8, old, store, store.Pointer, value);
	}

	void StoreVectorPart(Value value, MemoryInst old, AAMDNodes tags)
	{
		var stored = value;
		if (value.mType != mVectorType)
		{
			stored = SROAValues.Convert(mLayout, mBuilder, stored, GetElementsType());
			stored = SROAValues.InsertVector(mBuilder, LoadAlloca("load"), stored, GetIndex(mNewBegin), "vec");
		}
		FinishStore(mBuilder.Store(stored, mNewAlloca, mNewAlloca.mAlign), old, tags, value);
	}

	void StoreIntegerPart(Value value, MemoryInst old, AAMDNodes tags)
	{
		var stored = value;
		if (mLayout.SizeInBits(value.mType) != (uint64)mIntType.BitWidth)
		{
			let whole = SROAValues.Convert(mLayout, mBuilder, LoadAlloca("oldload"), mIntType);
			stored = SROAValues.InsertInteger(mLayout, mBuilder, whole, old.GetOperand(0), mBegin - mAllocaBegin, "insert");
		}
		stored = SROAValues.Convert(mLayout, mBuilder, stored, mAllocaType);
		FinishStore(mBuilder.Store(stored, mNewAlloca, mNewAlloca.mAlign), old, tags, stored);
	}

	bool RewriteStore(MemoryInst store)
	{
		let tags = AAMDNodes(store);
		var value = store.GetOperand(0);
		// Once this alloca is promoted, the one whose address it held may become promotable.
		if (value.mType.IsPointer)
		{
			if (let alloca = value.StripInBoundsOffsets() as AllocaInst)
				mPass.mPostPromotionWorklist.Add(alloca);
		}
		if (!value.mType.IsScalable && (SliceSize < mLayout.StoreSize(value.mType)))
			value = SROAValues.ExtractInteger(mLayout, mBuilder, value, mContext.GetInt((int)SliceSize * 8), AccessOffset, "extract");

		mPass.AddDead(store);
		if (mVectorType != null)
		{
			StoreVectorPart(value, store, tags);
			return true;
		}
		if ((mIntType != null) && value.mType.IsInteger)
		{
			StoreIntegerPart(value, store, tags);
			return true;
		}
		let space = store.Pointer.mType.AddressSpace;
		MemoryInst result;
		if (CoversAlloca && SROAValues.CanConvert(mLayout, value.mType, mAllocaType))
		{
			value = SROAValues.Convert(mLayout, mBuilder, value, mAllocaType);
			result = mBuilder.Store(value, GetNewAlloca(space, store.IsVolatile), mNewAlloca.mAlign, store.IsVolatile);
		}
		else
			result = mBuilder.Store(value, GetSlicePointer(mContext.GetPointer(space)), SliceAlign, store.IsVolatile);
		if (store.IsVolatile)
			CopyOrdering(result, store);
		if (result.IsAtomic)
			result.mAlign = store.mAlign;
		FinishStore(result, store, tags, value);
		DeleteIfDead(mOldPointer);
		return (result.Pointer == mNewAlloca) && (value.mType == mAllocaType) && !store.IsVolatile;
	}

	// Memory intrinsics

	/// Repeats a byte.
	Value GetIntegerSplat(Value value, uint64 size)
	{
		if (size == 1)
			return value;
		let type = mContext.GetInt((int)size * 8);
		let extended = mBuilder.Cast(.ZExt, value, type, "zext");
		let ones = mBuilder.Binary(.UDiv, mContext.GetAllOnes(type), mBuilder.Cast(.ZExt, mContext.GetAllOnes(value.mType), type));
		return mBuilder.Binary(.Mul, extended, ones, "isplat");
	}

	bool RewriteMemSet(CallBase call)
	{
		let tags = AAMDNodes(call);
		let length = call.GetOperand(2) as ConstantInt;
		if (length == null)
		{
			call.SetOperand(0, GetSlicePointer(mOldPointer.mType));
			call.SetParamAlign(0, SliceAlign);
			DeleteIfDead(mOldPointer);
			return false;
		}
		mPass.AddDead(call);
		let isVolatile = call.IsVolatileMemIntrinsic;
		let scalar = mAllocaType.ScalarType;
		bool CanStore()
		{
			if ((mVectorType != null) || (mIntType != null))
				return true;
			if ((mBegin > mAllocaBegin) || (mEnd < mAllocaEnd))
				return false;
			let bytes = length.mValue.LimitedValue();
			return (bytes <= uint32.MaxValue) && SROAValues.CanConvert(mLayout, mContext.GetVector(mContext.Int8Type, bytes), mAllocaType)
				&& mLayout.IsLegalInteger((int)mLayout.SizeInBits(scalar));
		}
		let byte = call.GetOperand(1);
		if (!CanStore())
		{
			let result = mBuilder.MemSet(GetSlicePointer(mOldPointer.mType), byte, mContext.GetInt(length.mType, SliceSize), SliceAlign, isVolatile);
			if (!tags.IsEmpty)
				tags.AdjustForAccess(AccessOffset, SliceSize).ApplyTo(result);
			SROADebugInfo.Migrate(mOldAlloca, mIsSplit, mNewBegin * 8, SliceSize * 8, call, result, result.GetOperand(0), null);
			return false;
		}

		Value value;
		if (mVectorType != null)
		{
			value = SROAValues.Convert(mLayout, mBuilder, GetIntegerSplat(byte, mElementSize), mVectorType.ElementType);
			let count = GetIndex(mNewEnd) - GetIndex(mNewBegin);
			if (count > 1)
				value = mBuilder.VectorSplat(count, value, "vsplat");
			value = SROAValues.InsertVector(mBuilder, LoadAlloca("oldload"), value, GetIndex(mNewBegin), "vec");
		}
		else if (mIntType != null)
		{
			value = GetIntegerSplat(byte, SliceSize);
			// Upstream loads the old value also when the slice covers all of it.
			let whole = SROAValues.Convert(mLayout, mBuilder, LoadAlloca("oldload"), mIntType);
			value = SROAValues.InsertInteger(mLayout, mBuilder, whole, value, AllocaOffset, "insert");
			value = SROAValues.Convert(mLayout, mBuilder, value, mAllocaType);
		}
		else
		{
			value = GetIntegerSplat(byte, mLayout.SizeInBits(scalar) / 8);
			if (mAllocaType.IsVector)
				value = mBuilder.VectorSplat(mAllocaType.NumElements, value, "vsplat");
			value = SROAValues.Convert(mLayout, mBuilder, value, mAllocaType);
		}
		let store = mBuilder.Store(value, GetNewAlloca(mOldPointer.mType.AddressSpace, isVolatile), mNewAlloca.mAlign, isVolatile);
		FinishStore(store, call, tags, value);
		return !isVolatile;
	}

	/// For a transfer from the alloca, whose destination may be part of another one.
	void MigrateTransfer(CallBase call, Instruction inst, Value dest, Value value, bool isDest)
	{
		if (isDest)
		{
			SROADebugInfo.Migrate(mOldAlloca, mIsSplit, mNewBegin * 8, SliceSize * 8, call, inst, dest, value);
			return;
		}
		var offset = APInt(mLayout.IndexBits(dest.mType.AddressSpace), 0);
		if (let alloca = dest.StripAndAccumulateConstantOffsets(mLayout, ref offset, true) as AllocaInst)
			SROADebugInfo.Migrate(alloca, mIsSplit, offset.ZExtValue * 8, SliceSize * 8, call, inst, dest, value);
	}

	bool RewriteMemTransfer(CallBase call)
	{
		let tags = AAMDNodes(call);
		let isDest = mOldUse.OperandIndex == 0;
		if (!mSplittable)
		{
			let pointer = GetSlicePointer(mOldPointer.mType);
			if (isDest)
			{
				for (let record in DebugInfo.GetAssignMarkers(call, .. scope .()))
					record.ReplaceLocationValue(mOldPointer, pointer);
			}
			let index = isDest ? 0 : 1;
			call.SetOperand(index, pointer);
			call.SetParamAlign(index, SliceAlign);
			DeleteIfDead(mOldPointer);
			return false;
		}
		let asTransfer = (mVectorType == null) && (mIntType == null) && ((mBegin > mAllocaBegin) || (mEnd < mAllocaEnd)
			|| (SliceSize != mLayout.StoreSize(mAllocaType)) || (mLayout.SizeInBits(mAllocaType) != mLayout.StoreSize(mAllocaType) * 8)
			|| !mAllocaType.IsSingleValue);
		let lengthType = call.GetOperand(2).mType;
		// Nothing to gain from an equal copy.
		if (asTransfer && (mOldAlloca == mNewAlloca))
		{
			if (mNewEnd != mEnd)
				call.SetOperand(2, mContext.GetInt(lengthType, SliceSize));
			return false;
		}
		mPass.AddDead(call);

		var other = call.GetOperand(isDest ? 1 : 0);
		if (let alloca = other.StripInBoundsOffsets() as AllocaInst)
			mPass.mWorklist.Add(alloca);
		let otherType = other.mType;
		let otherOffset = APInt(mLayout.IndexBits(otherType.AddressSpace), AccessOffset);
		let otherAlign = SROAValues.CommonAlignment(call.GetParamAlign(isDest ? 1 : 0), AccessOffset);
		let isVolatile = call.IsVolatileMemIntrinsic;
		other = GetAdjustedPointer(mBuilder, other, otherOffset, otherType, scope $"{other.Name}.");
		if (asTransfer)
		{
			let ours = GetSlicePointer(mOldPointer.mType);
			let size = mContext.GetInt(lengthType, SliceSize);
			let result = isDest ? mBuilder.MemTransfer("llvm.memcpy", ours, SliceAlign, other, otherAlign, size, isVolatile) :
				mBuilder.MemTransfer("llvm.memcpy", other, otherAlign, ours, SliceAlign, size, isVolatile);
			if (!tags.IsEmpty)
				tags.Shift(AccessOffset).ApplyTo(result);
			MigrateTransfer(call, result, result.GetOperand(0), null, isDest);
			return false;
		}

		let part = !CoversAlloca;
		let ours = GetNewAlloca(mOldPointer.mType.AddressSpace, isVolatile);
		Value value;
		if (part && !isDest && (mVectorType != null))
			value = SROAValues.ExtractVector(mBuilder, LoadAlloca("load"), GetIndex(mNewBegin), GetIndex(mNewEnd), "vec");
		else if (part && !isDest && (mIntType != null))
		{
			let whole = SROAValues.Convert(mLayout, mBuilder, LoadAlloca("load"), mIntType);
			value = SROAValues.ExtractInteger(mLayout, mBuilder, whole, mContext.GetInt((int)SliceSize * 8), AllocaOffset, "extract");
		}
		else
		{
			var type = mAllocaType;
			if (part && (mVectorType != null))
				type = GetElementsType();
			else if (part && (mIntType != null))
				type = mContext.GetInt((int)SliceSize * 8);
			let load = mBuilder.Load(type, isDest ? other : ours, isDest ? otherAlign : SliceAlign, "copyload", isVolatile);
			CopyParallelism(load, call);
			SetAliasTags(load, tags, load.mType);
			value = load;
		}
		if (part && isDest && (mVectorType != null))
			value = SROAValues.InsertVector(mBuilder, LoadAlloca("oldload"), value, GetIndex(mNewBegin), "vec");
		else if (part && isDest && (mIntType != null))
		{
			let whole = SROAValues.Convert(mLayout, mBuilder, LoadAlloca("oldload"), mIntType);
			value = SROAValues.InsertInteger(mLayout, mBuilder, whole, value, AllocaOffset, "insert");
			value = SROAValues.Convert(mLayout, mBuilder, value, mAllocaType);
		}
		let store = mBuilder.Store(value, isDest ? ours : other, isDest ? SliceAlign : otherAlign, isVolatile);
		CopyParallelism(store, call);
		SetAliasTags(store, tags, value.mType);
		MigrateTransfer(call, store, store.Pointer, value, isDest);
		return !isVolatile;
	}

	/// Lifetime markers, and assumptions that go.
	bool RewriteIntrinsic(CallBase call)
	{
		mPass.AddDead(call);
		if (call.IsDroppable)
		{
			for (int i < call.NumOperands)
			{
				if (call.GetOperand(i) == mOldPointer)
					call.DropUse(&call.mOperands[i]);
			}
			return true;
		}
		let pointer = GetSlicePointer(mContext.GetPointer(mOldPointer.mType.AddressSpace));
		mBuilder.CallIntrinsic(call.IntrinsicBase, scope IRType[](pointer.mType), scope Value[](pointer));
		return true;
	}

	// Phi nodes and selects

	/// The accesses behind root may be less aligned now.
	void LowerAlignment(Instruction root)
	{
		let visited = scope HashSet<Instruction>();
		let work = scope List<Instruction>();
		visited.Add(root);
		work.Add(root);
		while (!work.IsEmpty)
		{
			let inst = work.PopBack();
			if ((inst.mOpcode == .Load) || (inst.mOpcode == .Store))
			{
				let access = (MemoryInst)inst;
				access.mAlign = Math.Min(access.mAlign, SliceAlign);
				continue;
			}
			for (let use in inst.Uses)
			{
				let user = (Instruction)use.mUser;
				if (visited.Add(user))
					work.Add(user);
			}
		}
	}

	bool RewritePhi(PHINode phi)
	{
		// The new address must dominate the predecessor, so it goes where the old one is.
		if (mOldPointer.mOpcode == .PHI)
			mBuilder.SetInsertPoint(mOldPointer.mParent, mOldPointer.mParent.FirstInsertionPoint);
		else
			mBuilder.SetInsertPoint(mOldPointer);
		mBuilder.mLocation = mOldPointer.DebugLoc;
		let pointer = GetSlicePointer(mOldPointer.mType);
		for (int i < phi.NumIncoming)
		{
			if (phi.GetIncomingValue(i) == mOldPointer)
				phi.SetIncomingValue(i, pointer);
		}
		DeleteIfDead(mOldPointer);
		LowerAlignment(phi);
		mPhis.Add(phi);
		return true;
	}

	bool RewriteSelect(Instruction select)
	{
		let pointer = GetSlicePointer(mOldPointer.mType);
		for (int i = 1; i <= 2; i++)
		{
			if (select.GetOperand(i) == mOldPointer)
				select.SetOperand(i, pointer);
		}
		DeleteIfDead(mOldPointer);
		LowerAlignment(select);
		mSelects.Add(select);
		return true;
	}

	// Tree structured merge

	/// When several stores fill the alloca with vectors that one load reads, joins the vectors pairwise and stores them
	/// once. Returns whether it did, with the old accesses in deleted.
	public bool RewriteMerge(Partition partition, List<Instruction> deleted)
	{
		if (!partition.mTails.IsEmpty)
			return false;
		let element = (mAllocaType.mKind == .FixedVector) ? mAllocaType.ElementType : mContext.Int8Type;
		let elementBits = mLayout.SizeInBits(element);
		bool IsSuitable(IRType type) => (type.mKind == .FixedVector) && (mLayout.SizeInBits(type.ElementType) % 8 == 0) && !type.ElementType.IsPointer;
		MemoryInst load = null;
		let stores = scope List<Slice>();
		for (let slice in partition.Slices)
		{
			let access = slice.User as MemoryInst;
			if ((access == null) || ((access.mOpcode != .Load) && (access.mOpcode != .Store)) || access.IsVolatile || !IsSuitable(access.AccessType))
				return false;
			if (access.mOpcode == .Load)
			{
				if ((load != null) || (slice.mBegin != mAllocaBegin) || (slice.mEnd != mAllocaEnd))
					return false;
				load = access;
			}
			else
			{
				if (access.AccessType.NumElements * mLayout.SizeInBits(access.AccessType.ElementType) % elementBits != 0)
					return false;
				stores.Add(slice);
			}
		}
		if ((load == null) || (stores.Count < 2))
			return false;
		// Slices are sorted by start already.
		var expected = mAllocaBegin;
		let block = stores[0].User.mParent;
		for (let slice in stores)
		{
			if ((slice.mBegin != expected) || (slice.User.mParent != block) || ((block == load.mParent) && !slice.User.ComesBefore(load)))
				return false;
			expected = slice.mEnd;
		}
		if (expected != mAllocaEnd)
			return false;

		let builder = scope FoldingBuilder(stores.Back.User);
		var values = scope List<Value>();
		for (let slice in stores)
		{
			deleted.Add(slice.User);
			values.Add(slice.User.GetOperand(0));
		}
		while (values.Count > 1)
		{
			int count = 0;
			for (int i = 0; i + 1 < values.Count; i += 2)
				values[count++] = SROAValues.MergeVectors(values[i], values[i + 1], mLayout, element, builder);
			if (values.Count % 2 == 1)
				values[count++] = values.Back;
			values.Count = count;
		}
		builder.Store(values[0], mNewAlloca, SliceAlign);
		builder.SetInsertPoint(load);
		load.ReplaceAllUsesWith(builder.Load(load.mType, mNewAlloca, SliceAlign, scope $"{load.Name}.sroa.new.load"));
		deleted.Add(load);
		return true;
	}
}
