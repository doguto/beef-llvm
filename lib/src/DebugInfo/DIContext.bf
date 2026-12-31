// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/DebugInfo/DIContext.h
using System;

namespace BeefLLVM.DebugInfo;

/// Which name of an entry is wanted.
enum DINameKind { None, ShortName, LinkageName }

/// How the path of a source file is written.
enum FileLineInfoKind { None, RawValue, BaseNameOnly, RelativeFilePath, AbsoluteFilePath }

struct DIDumpOptions
{
	/// Without a limit for the depth.
	public const uint32 cNoLimit = uint32.MaxValue;

	/// One bit for each kind of section.
	public uint32 mDumpType = uint32.MaxValue;
	public uint32 mChildRecurseDepth = cNoLimit, mParentRecurseDepth = cNoLimit;
	/// What is assumed for sections that do not say it.
	public uint16 mVersion = 0;
	public uint8 mAddrSize = 4;
	public bool mShowAddresses = true;
	public bool mShowChildren, mShowParents, mShowForm, mSummarizeTypes, mVerbose, mRawContents, mIsEH, mDumpNonSkeleton, mShowAggregateErrors, mRegistersOnly;
	public StringView mJsonErrorSummaryFile = "";
	/// If there are any, other children are left out.
	public Span<uint32> mFilterChildTags = default;
	/// Names of registers by their DWARF numbers, or null. Empty if a number has none.
	public delegate StringView(uint64 number, bool isEH) mRegisterNames = null;

	/// With depths of zero where nothing else was asked for.
	public Self NoImplicitRecursion
	{
		get
		{
			var result = this;
			if ((mChildRecurseDepth == cNoLimit) && !mShowChildren)
				result.mChildRecurseDepth = 0;
			if ((mParentRecurseDepth == cNoLimit) && !mShowParents)
				result.mParentRecurseDepth = 0;
			return result;
		}
	}
}
