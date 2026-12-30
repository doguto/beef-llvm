// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/MachineMemOperand.h and of its part in llvm/lib/CodeGen/MachineOperand.cpp
using System;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Where a memory access is, as far as that is known.
struct MachinePointerInfo
{
	/// At most one of the two is set.
	public Value mValue;
	public PseudoSourceValue mPseudo;
	public int64 mOffset;
	public int32 mAddressSpace;
	public uint8 mStackID;

	public this()
	{
		this = default;
	}

	public this(Value value, int64 offset = 0, uint8 stackID = 0)
	{
		this = default;
		mValue = value;
		mOffset = offset;
		mAddressSpace = (.)((value != null) ? value.mType.ScalarType.AddressSpace : 0);
		mStackID = stackID;
	}

	public this(PseudoSourceValue value, int64 offset = 0, uint8 stackID = 0)
	{
		this = default;
		mPseudo = value;
		mOffset = offset;
		mAddressSpace = (.)value.mAddressSpace;
		mStackID = stackID;
	}

	/// Something in an address space.
	public static Self Unknown(int addressSpace = 0, int64 offset = 0)
	{
		Self result = default;
		result.mAddressSpace = (.)addressSpace;
		result.mOffset = offset;
		return result;
	}

	public bool IsUnknown => (mValue == null) && (mPseudo == null);

	public Self WithOffset(int64 offset)
	{
		var result = this;
		result.mOffset += offset;
		return result;
	}

	public static Self ConstantPool(MachineFunction func) => .(func.mPseudoSourceValues.ConstantPool);
	public static Self JumpTable(MachineFunction func) => .(func.mPseudoSourceValues.JumpTable);
	public static Self GOT(MachineFunction func) => .(func.mPseudoSourceValues.GOT);
	public static Self FixedStack(MachineFunction func, int frameIndex, int64 offset = 0) => .(func.mPseudoSourceValues.GetFixedStack(frameIndex), offset);
	/// An offset from the stack pointer.
	public static Self Stack(MachineFunction func, int64 offset, uint8 stackID = 0) => .(func.mPseudoSourceValues.Stack, offset, stackID);
	public static Self UnknownStack(MachineFunction func) => Unknown(func.mSource.mModule.mDataLayout.mAllocaAddressSpace);
}

/// An access of memory by a machine instruction. Belongs to the function (see MachineFunction.CreateMemOperand).
class MachineMemOperand
{
	public enum Flags : uint16
	{
		case None = 0;
		case Load = 1 << 0;
		case Store = 1 << 1;
		case Volatile = 1 << 2;
		case NonTemporal = 1 << 3;
		case Dereferenceable = 1 << 4;
		case Invariant = 1 << 5;
		case Target1 = 1 << 6;
		case Target2 = 1 << 7;
		case Target3 = 1 << 8;
		case Target4 = 1 << 9;
	}

	public MachinePointerInfo mPointer;
	/// Invalid if the size is not known.
	public LLT mType;
	public Flags mFlags;
	/// Of the address without the offset.
	public uint64 mBaseAlign;
	public AAMDNodes mAAInfo;
	public MDNode mRanges;
	/// Null for the whole system.
	public String mSyncScope;
	public AtomicOrdering mOrdering;
	public AtomicOrdering mFailureOrdering;

	public this(MachinePointerInfo pointer, Flags flags, LLT type, uint64 baseAlign, AAMDNodes aaInfo = default, MDNode ranges = null,
		String syncScope = null, AtomicOrdering ordering = .NotAtomic, AtomicOrdering failureOrdering = .NotAtomic)
	{
		Runtime.Assert((flags & (.Load | .Store)) != 0, "neither a load nor a store");
		mPointer = pointer;
		mFlags = flags;
		mType = type;
		mBaseAlign = baseAlign;
		mAAInfo = aaInfo;
		mRanges = ranges;
		mSyncScope = syncScope;
		mOrdering = ordering;
		mFailureOrdering = failureOrdering;
	}

	/// The type of accesses of so many bytes.
	/// The stronger one of the orderings for success and failure.
	public AtomicOrdering MergedOrdering
	{
		get
		{
			if (mFailureOrdering == .SequentiallyConsistent)
				return .SequentiallyConsistent;
			if (mFailureOrdering == .Acquire)
			{
				if (mOrdering == .Monotonic)
					return .Acquire;
				if (mOrdering == .Release)
					return .AcquireRelease;
			}
			return mOrdering;
		}
	}

	public static LLT TypeOf(LocationSize size)
	{
		if (!size.HasValue)
			return .None;
		return size.IsScalable ? .Vector(1, 8 * (int)size.Value, true) : .Scalar(8 * (int)size.Value);
	}

	public Value Value => mPointer.mValue;
	public PseudoSourceValue PseudoValue => mPointer.mPseudo;
	public int64 Offset => mPointer.mOffset;
	public int AddressSpace => mPointer.mAddressSpace;
	/// Precise, or BeforeOrAfterPointer.
	public LocationSize Size => mType.IsValid ? .Precise((.)mType.Bytes, mType.IsScalableVector) : .BeforeOrAfterPointer;
	public uint64 Align
	{
		get
		{
			let bits = mBaseAlign | (uint64)Offset;
			return bits & (0 &- bits);
		}
	}

	public bool IsLoad => (mFlags & .Load) != 0;
	public bool IsStore => (mFlags & .Store) != 0;
	public bool IsVolatile => (mFlags & .Volatile) != 0;
	public bool IsNonTemporal => (mFlags & .NonTemporal) != 0;
	public bool IsDereferenceable => (mFlags & .Dereferenceable) != 0;
	public bool IsInvariant => (mFlags & .Invariant) != 0;
	public bool IsAtomic => mOrdering != .NotAtomic;
	public bool IsUnordered => ((mOrdering == .NotAtomic) || (mOrdering == .Unordered)) && !IsVolatile;

	/// Takes over a larger alignment of the same access, together with the address it is about.
	public void RefineAlignment(MachineMemOperand other)
	{
		if (other.mBaseAlign >= mBaseAlign)
		{
			mBaseAlign = other.mBaseAlign;
			mPointer = other.mPointer;
		}
	}

	public bool IsSame(MachineMemOperand other) => (Value == other.Value) && (PseudoValue == other.PseudoValue) && (Size == other.Size) &&
		(Offset == other.Offset) && (mFlags == other.mFlags) && mAAInfo.IsSame(other.mAAInfo) && (mRanges == other.mRanges) &&
		(Align == other.Align) && (AddressSpace == other.AddressSpace);
}
