// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/RegisterScavenging.cpp: finding a register after register allocation, by going backwards through a block
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Knows which registers are used at a place in a block, and can free one by spilling it to an emergency slot (MachineFrameInfo.mScavengingSlots). Virtual registers
/// that frame index elimination makes on other targets (scavengeFrameVirtualRegs) are not handled.
public class RegScavenger
{
	struct Scavenged : this(int32 mSlot, MCRegister mRegister, MachineInstr mRestore)
	{
	}

	readonly MachineBasicBlock mBlock;
	readonly MachineFunction mFunc;
	readonly TargetRegisterInfo mRegisterInfo;
	readonly LiveRegUnits mLive ~ delete _;
	readonly List<Scavenged> mScavenged = new .() ~ delete _;
	/// The registers are known in front of it. Null is the end of the block.
	MachineInstr mPlace;

	/// Starts at the end of a block.
	public this(MachineBasicBlock block)
	{
		mBlock = block;
		mFunc = block.mFunc;
		mRegisterInfo = mFunc.mRegisterInfo;
		mLive = new .(mRegisterInfo);
		mLive.AddLiveOuts(block);
		for (let slot in mFunc.mFrame.mScavengingSlots)
			mScavenged.Add(.(slot, 0, null));
	}

	public void SetRegUsed(MCRegister register) => mLive.Add(register);

	MachineInstr Previous(MachineInstr place) => (place == null) ? mBlock.mLast : mBlock.GetPrevious(place);

	public void Backward()
	{
		mPlace = Previous(mPlace);
		mLive.StepBackward(mPlace);
		// The slots of registers which are restored there are free again.
		for (var scavenged in ref mScavenged)
		{
			if (scavenged.mRestore == mPlace)
			{
				scavenged.mRegister = 0;
				scavenged.mRestore = null;
			}
		}
	}

	/// Goes back until the place is in front of an instruction.
	public void Backward(MachineInstr to)
	{
		while (mPlace != to)
			Backward();
	}

	/// Searches backwards for a register of the order that is not used from `to` until `from`. If there is none that is free after that, continues and picks the one
	/// that is not used for the longest time. Returns the register and the earliest place where we know it to be free, or null if it needs no spill.
	(MCRegister register, MachineInstr place) FindSurvivorBackwards(MachineInstr from, MachineInstr to, Span<MCRegister> order, bool restoreAfter)
	{
		const int cLimit = 25;
		var countdown = cLimit;
		bool foundTo = false;
		MCRegister survivor = 0;
		MachineInstr place = null;
		let used = scope LiveRegUnits(mRegisterInfo);
		for (var inst = from; true; inst = mBlock.GetPrevious(inst))
		{
			used.Accumulate(inst);
			if (inst == to)
			{
				// See if one of the registers wasn't used so far.
				for (let register in order)
				{
					if (!mFunc.mRegInfo.IsReserved(register) && used.IsAvailable(register) && mLive.IsAvailable(register))
						return (register, null);
				}
				// Otherwise we will continue to find the register which is not used for the longest time.
				foundTo = true;
				place = to;
				// The restore can only be after `from`, so that the registers of the next instruction count too.
				if (restoreAfter)
					used.Accumulate(from.NextBundle);
			}
			if (foundTo)
			{
				// The spill must not be before the prologue.
				if (!from.mFlags.HasFlag(.FrameSetup) && inst.mFlags.HasFlag(.FrameSetup))
					break;
				if ((survivor == 0) || !used.IsAvailable(survivor))
				{
					MCRegister available = 0;
					for (let register in order)
					{
						if (!mFunc.mRegInfo.IsReserved(register) && used.IsAvailable(register))
						{
							available = register;
							break;
						}
					}
					if (available == 0)
						break;
					survivor = available;
				}
				if (--countdown == 0)
					break;
				// Keep searching when we find a virtual register, since the spilled register will be useful for this other one as well later.
				for (let operand in inst.mOperands)
				{
					if (operand.IsReg && operand.Reg.IsVirtual)
					{
						countdown = cLimit;
						place = inst;
						break;
					}
				}
				if (inst == mBlock.mFirst)
					break;
			}
			Runtime.Assert(inst != mBlock.mFirst, "Did not find target instruction while iterating backwards");
		}
		return (survivor, place);
	}

	void EliminateFrameIndex(MachineInstr inst, int64 adjustment)
	{
		int index = 0;
		while (!inst[index].IsFrameIndex)
			index++;
		mRegisterInfo.EliminateFrameIndex(inst, adjustment, index);
	}

	/// Saves the register before an instruction, and restores it before another one or at the end of the block. Returns the index in mScavenged.
	int Spill(MCRegister register, TargetRegisterClass regClass, int64 adjustment, MachineInstr before, MachineInstr use)
	{
		// The slot that fits best, so that the large ones stay for large registers.
		int best = -1;
		uint64 bestDifference = uint64.MaxValue;
		let size = (uint64)regClass.mSpillSize / 8, align = (uint64)regClass.mSpillAlignment / 8;
		for (int i < mScavenged.Count)
		{
			let object = ref mFunc.mFrame[mScavenged[i].mSlot];
			if ((mScavenged[i].mRegister != 0) || (size > (uint64)object.mSize) || (align > object.mAlign))
				continue;
			let difference = ((uint64)object.mSize - size) + (object.mAlign - align);
			if (difference < bestDifference)
			{
				best = i;
				bestDifference = difference;
			}
		}
		if (best < 0)
			CodeGenError.Fatal(scope $"Error while trying to spill {mRegisterInfo.GetName(register)}: Cannot scavenge register without an emergency spill slot!");
		// Avoid infinite regress
		mScavenged[best].mRegister = register;
		let slot = mScavenged[best].mSlot;
		mFunc.mInstrInfo.StoreRegToStackSlot(mBlock, before, register, true, slot, regClass);
		EliminateFrameIndex(Previous(before), adjustment);
		mFunc.mInstrInfo.LoadRegFromStackSlot(mBlock, use, register, slot, regClass);
		EliminateFrameIndex(Previous(use), adjustment);
		return best;
	}

	/// Makes a register of the class available from `to` until the current place. Returns 0 if that needs a spill and there may be none.
	public MCRegister ScavengeRegisterBackwards(TargetRegisterClass regClass, MachineInstr to, bool restoreAfter, int64 adjustment, bool allowSpill = true)
	{
		let (register, before) = FindSurvivorBackwards(Previous(mPlace), to, regClass.GetRawAllocationOrder(), restoreAfter);
		if ((register != 0) && (before == null))
			return register;
		if (!allowSpill)
			return 0;
		Runtime.Assert(register != 0, "No register left to scavenge!");
		let index = Spill(register, regClass, adjustment, before, restoreAfter ? mPlace.NextBundle : mPlace);
		mScavenged[index].mRestore = Previous(before);
		mLive.Remove(register);
		return register;
	}
}
