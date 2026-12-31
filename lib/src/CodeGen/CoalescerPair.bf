// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/RegisterCoalescer.h and CoalescerPair in llvm/lib/CodeGen/RegisterCoalescer.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Two registers that a copy could make one, as mSource:mSourceIndex and mDest:mDestIndex of the result.
class CoalescerPair
{
	readonly TargetRegisterInfo mRegisterInfo;
	/// Remains after joining, maybe a physical register.
	public Register mDest;
	/// Always a virtual register.
	public Register mSource;
	/// Which part of the result the registers are, or 0. Only the one of the source is set if there is just one.
	public int mDestIndex;
	public int mSourceIndex;
	/// Whether the copy only copies a part of a register.
	public bool mIsPartial;
	/// Whether the class of a register changes.
	public bool mIsCrossClass;
	/// Whether source and destination are the other way around in the copy.
	public bool mIsFlipped;
	/// The class of the result, or null for a physical register.
	public TargetRegisterClass mNewClass;

	public this(TargetRegisterInfo registerInfo)
	{
		mRegisterInfo = registerInfo;
	}

	public bool IsPhysical => mDest.IsPhysical;

	/// The registers that an instruction like a copy moves, and which parts.
	public static bool IsMove(MachineInstr inst, TargetRegisterInfo registerInfo, out Register source, out Register dest, out int sourceSub, out int destSub)
	{
		source = dest = .None;
		sourceSub = destSub = 0;
		if (inst.IsCopy)
		{
			dest = inst[0].Reg;
			destSub = inst[0].SubReg;
			source = inst[1].Reg;
			sourceSub = inst[1].SubReg;
			return true;
		}
		if (inst.IsSubregToReg)
		{
			dest = inst[0].Reg;
			destSub = registerInfo.ComposeSubRegIndices(inst[0].SubReg, (.)inst[3].Imm);
			source = inst[2].Reg;
			sourceSub = inst[2].SubReg;
			return true;
		}
		return false;
	}

	/// Takes the registers of a copy. Returns false if they cannot be joined.
	public bool SetRegisters(MachineInstr inst)
	{
		mSource = mDest = .None;
		mSourceIndex = mDestIndex = 0;
		mNewClass = null;
		mIsFlipped = mIsCrossClass = false;
		if (!IsMove(inst, mRegisterInfo, var source, var dest, var sourceSub, var destSub))
			return false;
		mIsPartial = (sourceSub != 0) || (destSub != 0);
		// A physical register must be the destination.
		if (source.IsPhysical)
		{
			if (dest.IsPhysical)
				return false;
			Swap!(source, dest);
			Swap!(sourceSub, destSub);
			mIsFlipped = true;
		}
		let regInfo = inst.Func.mRegInfo;
		let sourceClass = regInfo.GetClass(source);
		if (dest.IsPhysical)
		{
			// Eliminate the index of the destination.
			if (destSub != 0)
			{
				dest = mRegisterInfo.GetSubReg(dest.Physical, destSub);
				if (!dest.IsValid)
					return false;
			}
			// And that of the source by taking a larger physical register.
			if (sourceSub != 0)
			{
				dest = mRegisterInfo.GetMatchingSuperReg(dest.Physical, sourceSub, sourceClass);
				if (!dest.IsValid)
					return false;
			}
			else if (!sourceClass.Contains(dest.Physical))
				return false;
		}
		else
		{
			let destClass = regInfo.GetClass(dest);
			if ((sourceSub != 0) && (destSub != 0))
			{
				// Copies between different parts of the same register cannot go away.
				if ((source == dest) && (sourceSub != destSub))
					return false;
				mNewClass = mRegisterInfo.GetCommonSuperRegClass(sourceClass, sourceSub, destClass, destSub, out mSourceIndex, out mDestIndex);
			}
			else if (destSub != 0)
			{
				mSourceIndex = destSub;
				mNewClass = mRegisterInfo.GetMatchingSuperRegClass(destClass, sourceClass, destSub);
			}
			else if (sourceSub != 0)
			{
				mDestIndex = sourceSub;
				mNewClass = mRegisterInfo.GetMatchingSuperRegClass(sourceClass, destClass, sourceSub);
			}
			else
				mNewClass = mRegisterInfo.GetCommonSubClass(destClass, sourceClass);
			if (mNewClass == null)
				return false;
			// The larger register should be the destination.
			if ((mDestIndex != 0) && (mSourceIndex == 0))
			{
				Swap!(source, dest);
				Swap!(mSourceIndex, mDestIndex);
				mIsFlipped = !mIsFlipped;
			}
			mIsCrossClass = (mNewClass != destClass) || (mNewClass != sourceClass);
		}
		mSource = source;
		mDest = dest;
		return true;
	}

	/// Exchanges both registers if possible.
	public void Flip()
	{
		if (mDest.IsPhysical)
			return;
		Swap!(mSource, mDest);
		Swap!(mSourceIndex, mDestIndex);
		mIsFlipped = !mIsFlipped;
	}

	/// Whether an instruction copies the same parts of the registers, in one direction or the other, so that it would go away with the copy.
	public bool IsCoalescable(MachineInstr inst)
	{
		if (inst == null)
			return false;
		if (!IsMove(inst, mRegisterInfo, var source, var dest, var sourceSub, var destSub))
			return false;
		if (dest == mSource)
		{
			Swap!(source, dest);
			Swap!(sourceSub, destSub);
		}
		else if (source != mSource)
			return false;
		if (mDest.IsPhysical)
		{
			if (!dest.IsPhysical)
				return false;
			if (destSub != 0)
				dest = mRegisterInfo.GetSubReg(dest.Physical, destSub);
			if (sourceSub == 0)
				return mDest == dest;
			return Register(mRegisterInfo.GetSubReg(mDest.Physical, sourceSub)) == dest;
		}
		return (mDest == dest) &&
			(mRegisterInfo.ComposeSubRegIndices(mSourceIndex, sourceSub) == mRegisterInfo.ComposeSubRegIndices(mDestIndex, destSub));
	}
}
