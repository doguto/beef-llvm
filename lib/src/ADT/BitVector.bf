// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/BitVector.h
using System;
using System.Collections;

namespace BeefLLVM.ADT;

/// A list of flags. What upstream does on whole words is done on single flags: the uses are small.
class BitVector
{
	List<bool> mFlags = new .() ~ delete _;

	public this(int count = 0, bool value = false) { Resize(count, value); }

	/// The number of flags.
	public int Count => mFlags.Count;

	public bool this[int index]
	{
		get => mFlags[index];
		set => mFlags[index] = value;
	}

	/// Keeps the flags that exist already.
	public void Resize(int count, bool value = false)
	{
		while (mFlags.Count > count)
			mFlags.PopBack();
		while (mFlags.Count < count)
			mFlags.Add(value);
	}

	public void Set(int index) { mFlags[index] = true; }
	public void Reset(int index) { mFlags[index] = false; }
	public bool Test(int index) => mFlags[index];

	public void SetAll()
	{
		for (var flag in ref mFlags)
			flag = true;
	}

	public bool All
	{
		get
		{
			for (let flag in mFlags)
			{
				if (!flag)
					return false;
			}
			return true;
		}
	}

	public bool Any
	{
		get
		{
			for (let flag in mFlags)
			{
				if (flag)
					return true;
			}
			return false;
		}
	}

	/// The first flag at or after index that is set, or -1.
	public int FindNext(int index)
	{
		for (int i = index; i < mFlags.Count; i++)
		{
			if (mFlags[i])
				return i;
		}
		return -1;
	}
}
