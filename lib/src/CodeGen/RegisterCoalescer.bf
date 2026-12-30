// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/RegisterCoalescer.cpp, limited to registers that are never live at the same time
using System;
using System.Collections;

namespace BeefLLVM.CodeGen;

/// Gives source and destination of copies the same register where possible, which makes the copy unnecessary.
static class RegisterCoalescer
{
	public static void Run(MachineFunction func, LiveIntervals intervals, TargetInstrInfo instrInfo)
	{
		let count = func.mVirtualRegisters.Count;
		let representative = scope int32[count];
		for (int i < count)
			representative[i] = (.)i;
		int Find(int index)
		{
			var current = index;
			while (representative[current] != current)
			{
				representative[current] = representative[representative[current]];
				current = representative[current];
			}
			return current;
		}

		for (let block in func.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if ((inst.Opcode != instrInfo.CopyOpcode) || !inst[0].mReg.IsVirtual || !inst[1].mReg.IsVirtual || (inst[1].mSubReg != 0) || inst[1].mIsUndef)
					continue;
				let dest = Find(inst[0].mReg.VirtualIndex), source = Find(inst[1].mReg.VirtualIndex);
				if (dest == source)
					continue;
				if (func.mVirtualRegisters[dest] != func.mVirtualRegisters[source])
					continue;
				let destInterval = intervals.mIntervals[dest], sourceInterval = intervals.mIntervals[source];
				if (destInterval.Overlaps(sourceInterval))
					continue;
				destInterval.Join(sourceInterval);
				delete sourceInterval;
				intervals.mIntervals[source] = null;
				representative[source] = (.)dest;
			}
		}

		for (let block in func.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				for (var operand in ref inst.mOperands)
				{
					if (operand.IsReg && operand.mReg.IsVirtual)
						operand.mReg = .Virtual(Find(operand.mReg.VirtualIndex));
				}
				if ((inst.Opcode == instrInfo.CopyOpcode) && (inst[0].mReg == inst[1].mReg) && (inst[1].mSubReg == 0))
					inst.Erase();
			}
		}
	}
}
