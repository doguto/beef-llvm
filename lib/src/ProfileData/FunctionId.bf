// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ProfileData/FunctionId.h
using System;
using BeefLLVM.MC;

namespace BeefLLVM.ProfileData;

/// The name of a function, or its MD5 hash if that is all that the profile has. The memory of names belongs to others.
struct FunctionId : IHashable
{
	char8* mData;
	/// The length of the name, or the hash
	uint64 mValue;

	public this()
	{
		mData = null;
		mValue = 0;
	}

	public this(StringView name)
	{
		mData = name.Ptr;
		mValue = (.)name.Length;
	}

	public this(uint64 hash)
	{
		mData = null;
		mValue = hash;
	}

	public bool IsEmpty => mValue == 0;
	public bool IsName => mData != null;
	/// Empty if only the hash is known.
	public StringView Name => (mData != null) ? .(mData, (.)mValue) : "";
	/// The MD5 hash of the name
	public uint64 Hash => (mData != null) ? MCPseudoProbe.GetGUID(Name) : mValue;

	static int CompareMemory(char8* a, char8* b, uint64 length)
	{
		if (a == b)
			return 0;
		if (a == null)
			return -1;
		if (b == null)
			return 1;
		return Internal.MemCmp(a, b, (.)length);
	}

	public static int operator<=>(Self a, Self b)
	{
		let result = CompareMemory(a.mData, b.mData, Math.Min(a.mValue, b.mValue));
		return (result != 0) ? result : a.mValue <=> b.mValue;
	}

	public static bool operator==(Self a, Self b) => (a.mValue == b.mValue) && (CompareMemory(a.mData, b.mData, a.mValue) == 0);

	public int GetHashCode() => (mData != null) ? Name.GetHashCode() : (int)mValue;

	public override void ToString(String strBuffer)
	{
		if (mData != null)
			strBuffer.Append(Name);
		else if (mValue != 0)
			mValue.ToString(strBuffer);
	}
}
