// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AllocationOrder.cpp and llvm/lib/CodeGen/AllocationOrder.h
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// The physical registers to try for a virtual register: first those that would save copies, and then those of its class.
class AllocationOrder
{
	List<MCRegister> mHints = new .() ~ delete _;
	/// All registers of the class.
	public readonly Span<MCRegister> mOrder;
	/// Whether only the hints can be used.
	bool mIsHard;

	public this(Register register, VirtRegMap map, RegisterClassInfo classes, LiveRegMatrix matrix)
	{
		let func = map.mFunc;
		mOrder = classes.GetOrder(func.mRegInfo.GetClass(register));
		mIsHard = func.mRegisterInfo.GetAllocationHints(register, mOrder, mHints, func, map, matrix);
	}

	public bool IsHint(Register register) => register.IsPhysical && mHints.Contains(register.Physical);

	public Enumerator GetEnumerator() => Take(mOrder.Length);
	/// The hints and those of the first registers of the class that are not hints.
	public Enumerator Take(int count) => .(this, mIsHard ? 0 : count);

	public struct Enumerator : IEnumerator<MCRegister>
	{
		AllocationOrder mOrder;
		int mIndex;
		int mCount;

		public this(AllocationOrder order, int count)
		{
			mOrder = order;
			mIndex = -order.mHints.Count - 1;
			mCount = count;
		}

		/// Whether the current register is a hint.
		public bool IsHint => mIndex < 0;

		public Result<MCRegister> GetNext() mut
		{
			mIndex++;
			if (mIndex < 0)
				return mOrder.mHints[mOrder.mHints.Count + mIndex];
			while ((mIndex < mCount) && mOrder.mHints.Contains(mOrder.mOrder[mIndex]))
				mIndex++;
			if (mIndex >= mCount)
				return .Err;
			return mOrder.mOrder[mIndex];
		}
	}
}
