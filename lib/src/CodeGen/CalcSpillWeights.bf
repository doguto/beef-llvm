// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/CalcSpillWeights.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Computes what it costs to spill registers, and which physical registers would be good for them.
class VirtRegAuxInfo
{
	/// Whether all registers that an instruction reads have the same values at another index.
	public static bool AllUsesAvailableAt(MachineInstr inst, SlotIndex at, LiveIntervals intervals)
	{
		let func = inst.Func;
		let original = intervals.mIndexes[inst].GetRegSlot(true);
		let use = SlotIndex.Max(at, at.GetRegSlot(true));
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsValid || !operand.ReadsReg)
				continue;
			if (operand.Reg.IsPhysical)
			{
				// Nothing is known about the values of other physical registers.
				if (func.mRegInfo.IsConstantPhysReg(operand.Reg.Physical))
					continue;
				return false;
			}
			let interval = intervals[operand.Reg];
			let value = interval.GetValue(original);
			if (value == null)
				continue;
			// Do not execute an instruction again right after it was, which would be a chain without end.
			if (SlotIndex.IsSameInstr(original, use))
				return false;
			if (value != interval.GetValue(use))
				return false;
			// Parts of the register may end before the whole one does.
			var lanes = (operand.SubReg != 0) ? func.mRegisterInfo.GetLaneMask(operand.SubReg) : func.mRegInfo.GetMaxLaneMask(operand.Reg);
			for (let range in interval.SubRanges)
			{
				if ((range.mLanes & lanes) == 0)
					continue;
				if (!range.IsLiveAt(use))
					return false;
				lanes &= ~range.mLanes;
				if (lanes == 0)
					break;
			}
		}
		return true;
	}
}
