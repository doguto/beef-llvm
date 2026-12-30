// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/TargetCallingConv.h
using System;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// How a part of an argument or a returned value is passed.
struct ArgFlags
{
	public bool mIsZExt, mIsSExt, mIsNoExt, mIsInReg, mIsSRet, mIsByVal, mIsByRef, mIsNest, mIsReturned;
	/// The first and the last part of a value that takes several registers.
	public bool mIsSplit, mIsSplitEnd;
	public bool mIsInAlloca, mIsPreallocated, mIsSwiftSelf, mIsSwiftAsync, mIsSwiftError, mIsCFGuardTarget;
	/// A field of a homogeneous vector aggregate, and the first one.
	public bool mIsHva, mIsHvaStart;
	public bool mIsSecArgPass;
	public bool mIsInConsecutiveRegs, mIsInConsecutiveRegsLast;
	public bool mIsCopyElisionCandidate;
	public bool mIsPointer;
	/// Not one of the named parameters.
	public bool mIsVarArg;
	/// 0 if none is known.
	public uint64 mMemAlign;
	public uint64 mOrigAlign;
	/// Of what is passed with byval or byref.
	public uint32 mByValSize;
	public int32 mPointerAddressSpace;

	public uint64 NonZeroMemAlign => Math.Max(mMemAlign, 1);
	public uint64 NonZeroOrigAlign => Math.Max(mOrigAlign, 1);
	public uint64 NonZeroByValAlign
	{
		get
		{
			Runtime.Assert(mMemAlign != 0, "a byval argument has no alignment");
			return mMemAlign;
		}
	}
}

/// A register or a piece of memory that comes in: a part of a formal argument or of what a call returns.
struct InputArg
{
	public const int cNoArgIndex = -1;

	public ArgFlags mFlags;
	public MVT mVT = .Other;
	/// The type of the value before it was split.
	public EVT mArgVT;
	public IRType mOrigType;
	public bool mIsUsed;
	/// The argument of the function in IR, or cNoArgIndex.
	public int mOrigArgIndex;
	/// Offset in bytes of this part in the value.
	public int mPartOffset;

	public this(ArgFlags flags, MVT type, EVT argType, IRType origType, bool isUsed, int origArgIndex, int partOffset)
	{
		mFlags = flags;
		mVT = type;
		mArgVT = argType;
		mOrigType = origType;
		mIsUsed = isUsed;
		mOrigArgIndex = origArgIndex;
		mPartOffset = partOffset;
	}

	public bool IsOrigArg => mOrigArgIndex != cNoArgIndex;
}

/// A register or a piece of memory that goes out: a part of an argument of a call or of what the function returns.
struct OutputArg
{
	public ArgFlags mFlags;
	public MVT mVT;
	public EVT mArgVT;
	public IRType mOrigType;
	public int mOrigArgIndex;
	public int mPartOffset;

	public this(ArgFlags flags, MVT type, EVT argType, IRType origType, int origArgIndex, int partOffset)
	{
		mFlags = flags;
		mVT = type;
		mArgVT = argType;
		mOrigType = origType;
		mOrigArgIndex = origArgIndex;
		mPartOffset = partOffset;
	}
}
