// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/VNCoercion.cpp
using System;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// Takes the value of a load out of a value of another type that is known to be in memory. Offsets are in bytes, from
/// the start of the known value; -1 means that the load cannot be served from it.
static class VNCoercion
{
	static bool IsAggregateOrScalable(IRType type) => type.IsStruct || type.IsArray || type.IsScalable;

	static bool IsFixedVector(IRType type) => type.IsVector && !type.IsScalable;

	/// Whether a load of the address that stored was written to can be replaced.
	public static bool CanCoerce(Value stored, IRType loadType, IRFunction func)
	{
		let storedType = stored.mType;
		if (storedType == loadType)
			return true;
		let layout = func.mModule.mDataLayout;
		if (storedType.IsScalable && loadType.IsScalable && storedType.IsVector && loadType.IsVector
			&& (layout.SizeInBits(storedType) == layout.SizeInBits(loadType)))
			return true;

		// These may be the minimum of a scalable size, if that is known.
		var storedSize = layout.SizeInBits(storedType);
		let loadSize = layout.SizeInBits(loadType);
		if (storedType.IsVector && storedType.IsScalable && IsFixedVector(loadType))
		{
			if (storedType.ScalarType != loadType.ScalarType)
				return false;
			storedSize *= (.)(func.mAttributes.mFn?.Get(.VScaleRange)?.VScaleRangeMin ?? 1);
		}
		else if (IsAggregateOrScalable(loadType) || IsAggregateOrScalable(storedType))
			return false;
		if ((storedSize % 8 != 0) || (storedSize < loadSize))
			return false;

		let isStoredOpaque = layout.IsNonIntegralPointerType(storedType.ScalarType);
		let isLoadOpaque = layout.IsNonIntegralPointerType(loadType.ScalarType);
		if (isStoredOpaque != isLoadOpaque)
			return (stored is Constant) && ((Constant)stored).IsNullValue;
		if (isStoredOpaque && ((storedType.AddressSpace != loadType.AddressSpace) || storedType.IsScalable || (storedSize != loadSize)))
			return false;
		return !storedType.IsTargetExt && !loadType.IsTargetExt;
	}

	static Value Fold(Value value, DataLayout layout) => (value is Constant) ? ConstantFolding.ConstantFoldConstant((.)value, layout) : value;

	/// Converts the start of the stored value.
	static Value Coerce(Value stored, IRType loadType, FoldingBuilder builder, IRFunction func)
	{
		let layout = func.mModule.mDataLayout;
		let context = func.Context;
		var value = Fold(stored, layout);
		if (value.mType.IsVector && value.mType.IsScalable && IsFixedVector(loadType))
			return builder.CallIntrinsic("llvm.vector.extract", scope IRType[](loadType, value.mType), scope Value[](value, builder.GetInt64(0)));

		let storedSize = layout.SizeInBits(value.mType), loadSize = layout.SizeInBits(loadType);
		if (storedSize == loadSize)
		{
			if (value.mType.IsPtrOrPtrVector && loadType.IsPtrOrPtrVector)
				value = builder.Cast(.BitCast, value, loadType);
			else
			{
				if (value.mType.IsPtrOrPtrVector)
					value = builder.Cast(.PtrToInt, value, layout.GetIntPtrType(value.mType));
				value = builder.Cast(.BitCast, value, loadType.IsPtrOrPtrVector ? layout.GetIntPtrType(loadType) : loadType);
				if (loadType.IsPtrOrPtrVector)
					value = builder.Cast(.IntToPtr, value, loadType);
			}
			return Fold(value, layout);
		}

		// Cut the bits out of an integer.
		if (value.mType.IsPtrOrPtrVector)
			value = builder.Cast(.PtrToInt, value, layout.GetIntPtrType(value.mType));
		if (!value.mType.IsInteger)
			value = builder.Cast(.BitCast, value, context.GetInt((.)storedSize));
		if (layout.mBigEndian)
			value = builder.Binary(.LShr, value, (layout.StoreSize(value.mType) - layout.StoreSize(loadType)) * 8);
		value = builder.Cast(.Trunc, value, context.GetInt((.)loadSize));
		if (loadType.IsPtrOrPtrVector)
			value = builder.Cast(.IntToPtr, value, loadType);
		else
			value = builder.Cast(.BitCast, value, loadType);
		return Fold(value, layout);
	}

	static int AnalyzeWrite(IRType loadType, Value loadPointer, Value writePointer, uint64 writeBits, DataLayout layout)
	{
		if (IsAggregateOrScalable(loadType))
			return -1;
		let writeBase = ValueTracking.GetPointerBaseWithConstantOffset(writePointer, let writeOffset, layout);
		let loadBase = ValueTracking.GetPointerBaseWithConstantOffset(loadPointer, let loadOffset, layout);
		if (writeBase != loadBase)
			return -1;
		let loadBits = layout.SizeInBits(loadType);
		if (((writeBits | loadBits) & 7) != 0)
			return -1;
		if ((writeOffset > loadOffset) || (writeOffset + (int64)(writeBits / 8) < loadOffset + (int64)(loadBits / 8)))
			return -1;
		return (.)(loadOffset - writeOffset);
	}

	/// For a store or load that writes or reads more than the load.
	public static int AnalyzeAccess(IRType loadType, Value loadPointer, MemoryInst access, DataLayout layout)
	{
		let value = (access.mOpcode == .Store) ? access.GetOperand(0) : access;
		if (IsAggregateOrScalable(value.mType) || !CanCoerce(value, loadType, access.Func))
			return -1;
		return AnalyzeWrite(loadType, loadPointer, access.Pointer, layout.SizeInBits(value.mType), layout);
	}

	/// For a memset, or a transfer from constant memory.
	public static int AnalyzeMemIntrinsic(IRType loadType, Value loadPointer, CallBase call, DataLayout layout)
	{
		let length = call.GetOperand(2) as ConstantInt;
		if (length == null)
			return -1;
		let bits = length.ZExtValue &* 8;
		if (InstCast.IsMemSetInst(call))
		{
			if (layout.IsNonIntegralPointerType(loadType.ScalarType))
			{
				let value = call.GetOperand(1) as ConstantInt;
				if ((value == null) || !value.IsNullValue)
					return -1;
			}
			return AnalyzeWrite(loadType, loadPointer, call.GetOperand(0), bits, layout);
		}
		let source = call.GetOperand(1) as Constant;
		if (source == null)
			return -1;
		let global = ValueTracking.GetUnderlyingObject(source) as GlobalVariable;
		if ((global == null) || !global.mIsConstant || !global.HasDefinitiveInitializer)
			return -1;
		let offset = AnalyzeWrite(loadType, loadPointer, call.GetOperand(0), bits, layout);
		return ((offset != -1) && (FoldFromConstant(source, offset, loadType, layout) != null)) ? offset : -1;
	}

	static Constant FoldFromConstant(Constant source, int offset, IRType loadType, DataLayout layout) =>
		ConstantFolding.ConstantFoldLoadFromConstPtr(source, loadType, APInt(layout.IndexBits(source.mType.AddressSpace), (.)offset), layout);

	/// The part of a value from offset on, as the type of the load. Instructions go in front of before.
	public static Value GetValue(Value source, int offset, IRType loadType, Instruction before, IRFunction func)
	{
		let layout = func.mModule.mDataLayout;
		let context = func.Context;
		let builder = scope FoldingBuilder(before);
		var value = source;
		let isUsedWhole = (value.mType.IsPointer && loadType.IsPointer && (value.mType.AddressSpace == loadType.AddressSpace))
			|| loadType.IsScalable || value.mType.IsScalable;
		if (!isUsedWhole)
		{
			let storeSize = (layout.SizeInBits(value.mType) + 7) / 8, loadSize = (layout.SizeInBits(loadType) + 7) / 8;
			if (value.mType.IsPtrOrPtrVector)
				value = builder.Cast(.PtrToInt, value, layout.GetIntPtrType(value.mType));
			if (!value.mType.IsInteger)
				value = builder.Cast(.BitCast, value, context.GetInt((.)storeSize * 8));
			let shift = layout.mBigEndian ? storeSize - loadSize - (.)offset : (uint64)offset;
			if (shift != 0)
				value = builder.Binary(.LShr, value, shift * 8);
			if (loadSize != storeSize)
				value = builder.Cast(.Trunc, value, context.GetInt((.)loadSize * 8));
		}
		return Coerce(value, loadType, builder, func);
	}

	/// The same for the memory that a memset or transfer writes.
	public static Value GetMemIntrinsicValue(CallBase call, int offset, IRType loadType, Instruction before, DataLayout layout)
	{
		if (!InstCast.IsMemSetInst(call))
			return FoldFromConstant((.)call.GetOperand(1), offset, loadType, layout);
		let builder = scope FoldingBuilder(before);
		let size = layout.SizeInBits(loadType) / 8;
		var value = call.GetOperand(1);
		if (size != 1)
			value = builder.Cast(.ZExt, value, call.Context.GetInt((.)size * 8));
		let single = value;
		// Double the number of bytes as long as possible.
		for (uint64 count = 1; count != size; )
		{
			if (count * 2 <= size)
			{
				value = builder.Binary(.Or, value, builder.Binary(.Shl, value, count * 8));
				count *= 2;
				continue;
			}
			value = builder.Binary(.Or, single, builder.Binary(.Shl, value, 8));
			count++;
		}
		return Coerce(value, loadType, builder, before.Func);
	}
}
