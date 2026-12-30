// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/RegisterCoalescer.cpp, limited to registers that are never live at the same time
using System;
using System.Collections;

namespace BeefLLVM.CodeGen;

/// Gives source and destination of copies the same register where possible, which makes the copy unnecessary.
static class SimpleRegisterCoalescer
{
	public static void Run(MachineFunction func, SimpleLiveIntervals intervals, SimpleTarget instrInfo)
	{
		let count = func.mRegInfo.NumVirtual;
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

		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if ((inst.Opcode != instrInfo.CopyOpcode) || !inst[0].Reg.IsVirtual || !inst[1].Reg.IsVirtual || (inst[1].SubReg != 0) || inst[1].IsUndef)
					continue;
				let dest = Find(inst[0].Reg.VirtualIndex), source = Find(inst[1].Reg.VirtualIndex);
				if (dest == source)
					continue;
				if (func.GetClass(.Virtual(dest)) != func.GetClass(.Virtual(source)))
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

		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				for (var operand in ref inst.mOperands)
				{
					if (operand.IsReg && operand.Reg.IsVirtual)
						operand.Reg = .Virtual(Find(operand.Reg.VirtualIndex));
				}
				if ((inst.Opcode == instrInfo.CopyOpcode) && (inst[0].Reg == inst[1].Reg) && (inst[1].SubReg == 0))
					inst.Erase();
			}
		}
	}
}
