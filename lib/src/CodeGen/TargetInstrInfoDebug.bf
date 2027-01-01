// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/TargetInstrInfo.cpp (what debug information needs)
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

extension TargetInstrInfo
{
	/// The operand of a call that says what is called.
	public MachineOperand GetCalleeOperand(MachineInstr call)
	{
		switch (call.Opcode)
		{
		case TargetOpcode.STATEPOINT, TargetOpcode.STACKMAP, TargetOpcode.PATCHPOINT: return call[3];
		default: return call[0];
		}
	}

	/// Describes what an instruction puts into a register: the value of an operand with an expression applied to it. The expression may be null.
	public virtual bool DescribeLoadedValue(MachineInstr inst, Register register, out MachineOperand value, out MDNode expression)
	{
		let func = inst.mParent.mFunc;
		value = default;
		expression = DIExpr.Get(func.mSource.mModule.mContext, .());
		if (IsCopyInstr(inst))
		{
			// If the copy destination is the forwarding reg, describe the forwarding reg using the copy source as the backup location.
			value = inst[1];
			return inst[0].Reg == register;
		}
		if (inst.MemOperands.Length != 1)
			return false;
		// Only describe memory which provably does not escape the function. As described in llvm.org/PR43343, escaped memory may be clobbered by the
		// callee (or by another thread).
		let memory = inst.MemOperands[0];
		if ((memory.PseudoValue == null) || memory.PseudoValue.MayAlias(func))
			return false;
		if (!GetMemOperandWithOffset(inst, out value, let offset))
			return false;
		// Can currently only handle mem instructions with a single define.
		if (inst.NumExplicitDefs != 1)
			return false;
		let ops = scope List<uint64>();
		DIExpr.AppendOffset(ops, offset);
		ops.Add(DIExpr.cDerefSize);
		ops.Add(memory.Size.HasValue ? memory.Size.Value : uint64.MaxValue);
		expression = DIExpr.Get(expression.mContext, ops);
		return true;
	}
}
