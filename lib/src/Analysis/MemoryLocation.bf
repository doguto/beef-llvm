// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/MemoryLocation.cpp and llvm/include/llvm/Analysis/MemoryLocation.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// How many bytes are accessed from a pointer on: exactly, at most, or an unknown number.
struct LocationSize : IHashable
{
	const uint64 cBeforeOrAfterPointer = uint64.MaxValue;
	const uint64 cScalable = 1UL << 62;
	const uint64 cAfterPointer = 0xFFFFFFFFFFFFFFFEUL & ~cScalable;
	const uint64 cImprecise = 1UL << 63;
	const uint64 cMaxValue = 0xFFFFFFFFFFFFFFFBUL & ~(cImprecise | cScalable);

	uint64 mRaw;

	this(uint64 raw) { mRaw = raw; }

	public static Self Precise(uint64 size, bool isScalable = false) =>
		(size > cMaxValue) ? AfterPointer : .(size | (isScalable ? cScalable : 0));

	/// The size of a stored value.
	public static Self Precise(DataLayout layout, IRType type) => Precise(layout.StoreSize(type), type.IsScalable);

	public static Self UpperBound(uint64 size, bool isScalable = false)
	{
		if (isScalable || (size > cMaxValue))
			return AfterPointer;
		return (size == 0) ? Precise(0) : .(size | cImprecise);
	}

	/// Any number of bytes from the pointer on.
	public static Self AfterPointer => .(cAfterPointer);
	/// Any bytes of the object, also in front of the pointer.
	public static Self BeforeOrAfterPointer => .(cBeforeOrAfterPointer);

	public bool HasValue => (mRaw != cAfterPointer) && (mRaw != cBeforeOrAfterPointer);
	public bool IsScalable => (mRaw & cScalable) != 0;
	public bool IsPrecise => (mRaw & cImprecise) == 0;
	public bool MayBeBeforePointer => mRaw == cBeforeOrAfterPointer;
	/// The bytes, in units of vscale if IsScalable.
	public uint64 Value => mRaw & ~(cImprecise | cScalable);
	public bool IsZero => HasValue && (Value == 0);

	public Self UnionWith(Self other)
	{
		if (other == this)
			return this;
		if (MayBeBeforePointer || other.MayBeBeforePointer)
			return BeforeOrAfterPointer;
		if (!HasValue || !other.HasValue || IsScalable || other.IsScalable)
			return AfterPointer;
		return UpperBound(Math.Max(Value, other.Value));
	}

	public static bool operator==(Self a, Self b) => a.mRaw == b.mRaw;
	public int GetHashCode() => (int)(mRaw &* 0x9E3779B97F4A7C15);

	public override void ToString(String text)
	{
		if (mRaw == cBeforeOrAfterPointer)
			text.Append("LocationSize::beforeOrAfterPointer");
		else if (mRaw == cAfterPointer)
			text.Append("LocationSize::afterPointer");
		else
			text.AppendF("LocationSize::{}({}{})", IsPrecise ? "precise" : "upperBound", IsScalable ? "vscale x " : "", Value);
	}
}

/// Memory that an instruction accesses, with what its metadata says about aliasing.
struct MemoryLocation : IHashable
{
	/// Null for memory that nothing is known about.
	public Value mPtr;
	public LocationSize mSize;
	public AAMDNodes mTags;

	public this(Value ptr, LocationSize size, AAMDNodes tags = default)
	{
		mPtr = ptr;
		mSize = size;
		mTags = tags;
	}

	public static Self Unknown => .(null, .BeforeOrAfterPointer);
	public static Self GetAfter(Value ptr, AAMDNodes tags = default) => .(ptr, .AfterPointer, tags);
	public static Self GetBeforeOrAfter(Value ptr, AAMDNodes tags = default) => .(ptr, .BeforeOrAfterPointer, tags);

	public Self WithSize(LocationSize size) => .(mPtr, size, mTags);
	public Self WithPtr(Value ptr) => .(ptr, mSize, mTags);
	public Self WithoutTags => .(mPtr, mSize);

	public static bool operator==(Self a, Self b) => (a.mPtr == b.mPtr) && (a.mSize == b.mSize) && a.mTags.IsSame(b.mTags);
	public int GetHashCode() => (mPtr == null) ? 0 : (int)Internal.UnsafeCastToPtr(mPtr) / 16 * 31 + mSize.GetHashCode();

	/// The memory of a load, store, va_arg, cmpxchg or atomicrmw, or null for any other instruction.
	public static Self? GetOrNone(Instruction inst)
	{
		if (inst.mOpcode == .VAArg)
			return Self(inst.GetOperand(0), .AfterPointer, .(inst));
		if (let access = inst as MemoryInst)
		{
			if (access.mOpcode != .Fence)
				return Self(access.Pointer, .Precise(inst.Module.mDataLayout, access.AccessType), .(inst));
		}
		return null;
	}

	public static Self Get(Instruction inst) => GetOrNone(inst).Value;

	/// Of a memcpy or memmove.
	public static Self GetForSource(CallBase call) => GetForArgument(call, 1, null);
	/// Of a memory intrinsic.
	public static Self GetForDest(CallBase call) => GetForArgument(call, 0, null);

	/// The only memory that a call writes, through an argument, or null.
	public static Self? GetForWrites(CallBase call, TargetLibraryInfo library)
	{
		if (!ModRefEffects(call.MemoryEffects & ModRefEffects.WriteOnly.mBits).OnlyAccessesArgPointees)
			return null;
		if ((call.mBundles != null) && !call.mBundles.IsEmpty)
			return null;
		Value used = null;
		int usedIndex = -1;
		for (int i < call.mNumArgs)
		{
			let arg = call.GetOperand(i);
			if (!arg.mType.IsPointer || call.OnlyReadsMemory(i))
				continue;
			if (used == null)
			{
				used = arg;
				usedIndex = i;
				continue;
			}
			// The same pointer may be passed twice.
			usedIndex = -1;
			if (used != arg)
				return null;
		}
		if (used == null)
			return null;
		return (usedIndex >= 0) ? GetForArgument(call, usedIndex, library) : GetBeforeOrAfter(used, .(call));
	}

	/// The size of the lanes that a constant mask of a masked access leaves active.
	static LocationSize GetMaskedSize(DataLayout layout, Value mask, IRType type)
	{
		if (let call = mask as CallBase)
		{
			if (call.IntrinsicBase == "llvm.get.active.lane.mask")
			{
				let low = call.GetOperand(0) as ConstantInt, high = call.GetOperand(1) as ConstantInt;
				if ((low != null) && (high != null) && high.mValue.UGt(low.mValue))
				{
					let count = high.mValue - low.mValue;
					let isMore = (count.ActiveBits > 64) || (count.ZExtValue > (.)type.mNumber);
					if (!isMore || !type.IsScalable)
					{
						let known = type.mContext.GetVector(type.ElementType, isMore ? type.mNumber : (.)count.ZExtValue, false);
						return .Precise(layout, known);
					}
				}
			}
		}
		return .UpperBound(layout.StoreSize(type), type.IsScalable);
	}

	/// What a call accesses through a pointer argument, if it accesses it at all.
	public static Self GetForArgument(CallBase call, int index, TargetLibraryInfo library)
	{
		let tags = AAMDNodes(call);
		let arg = call.GetOperand(index);

		Self Length(int operand, uint64 unit = 1)
		{
			if (let length = call.GetOperand(operand) as ConstantInt)
				return .(arg, .Precise(length.ZExtValue * unit), tags);
			return GetAfter(arg, tags);
		}
		Self AtMost(int operand)
		{
			if (let length = call.GetOperand(operand) as ConstantInt)
				return .(arg, .UpperBound(length.ZExtValue), tags);
			return GetAfter(arg, tags);
		}

		if (call.CalledFunction?.mIntrinsic != null)
		{
			let layout = call.Module.mDataLayout;
			switch (call.IntrinsicBase)
			{
			case "llvm.memset", "llvm.memset.inline", "llvm.memcpy", "llvm.memcpy.inline", "llvm.memmove", "llvm.memcpy.element.unordered.atomic",
				"llvm.memmove.element.unordered.atomic", "llvm.memset.element.unordered.atomic":
				return Length(2);
			case "llvm.experimental.memset.pattern": return Length(2, layout.AllocSize(call.GetOperand(1).mType));
			case "llvm.lifetime.start", "llvm.lifetime.end":
				let alloca = arg as AllocaInst;
				if (alloca == null)
					return GetBeforeOrAfter(arg);
				if (alloca.GetAllocationSize(layout, let size))
					return .(arg, .Precise(size, alloca.mAllocatedType.IsScalable), tags);
				return GetAfter(arg, tags);
			case "llvm.invariant.start": return Length(0);
			case "llvm.invariant.end": return (index == 0) ? .(arg, .Precise(0), tags) : Length(1);
			case "llvm.masked.load": return .(arg, GetMaskedSize(layout, call.GetOperand(1), call.mType), tags);
			case "llvm.masked.store": return .(arg, GetMaskedSize(layout, call.GetOperand(2), call.GetOperand(0).mType), tags);
			case "llvm.arm.neon.vld1": return .(arg, .Precise(layout, call.mType), tags);
			case "llvm.arm.neon.vst1": return .(arg, .Precise(layout, call.GetOperand(1).mType), tags);
			case "llvm.matrix.column.major.load", "llvm.matrix.column.major.store":
				let isLoad = call.IntrinsicBase == "llvm.matrix.column.major.load";
				let stride = call.GetOperand(isLoad ? 1 : 2) as ConstantInt;
				if (stride == null)
					return GetAfter(arg, tags);
				let rows = ((ConstantInt)call.GetOperand(isLoad ? 3 : 4)).ZExtValue;
				let columns = ((ConstantInt)call.GetOperand(isLoad ? 4 : 5)).ZExtValue;
				let vector = isLoad ? call.mType : call.GetOperand(0).mType;
				let size = layout.AllocSize(vector.ElementType) * (stride.ZExtValue * (columns - 1) + rows);
				return .(arg, (stride.ZExtValue == rows) ? .Precise(size) : .UpperBound(size), tags);
			}
		}

		LibFunc known = default;
		if ((library != null) && library.GetLibFunc(call, out known) && library.Has(known))
		{
			switch (known)
			{
			case .Strcpy, .Strcat, .Strncat: return GetAfter(arg, tags);
			case .MemsetChk, .MemcpyChk: return AtMost(2);
			// strncpy pads the destination, and may read less from the source.
			case .Strncpy: return (index == 0) ? Length(2) : AtMost(2);
			case .MemsetPattern16, .MemsetPattern4, .MemsetPattern8:
				if (index == 1)
					return .(arg, .Precise((known == .MemsetPattern4) ? 4 : (known == .MemsetPattern8) ? 8 : 16), tags);
				return Length(2);
			case .Bcmp, .Memcmp, .Memchr: return Length(2);
			case .Memccpy: return AtMost(3);
			default:
			}
		}
		return GetBeforeOrAfter(arg, tags);
	}
}
