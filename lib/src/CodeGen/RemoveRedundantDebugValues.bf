// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/RemoveRedundantDebugValues.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Removes debug values that repeat what holds already, or that others follow at once.
static class RemoveRedundantDebugValues
{
	public static bool Run(MachineFunction func)
	{
		let subprogram = func.mSource.Subprogram;
		if ((subprogram == null) || (subprogram.GetNode("unit").GetUInt("emissionKind") == 0))
			return false;
		bool changed = false;
		for (let block in func.Blocks)
		{
			changed |= ScanBackward(block);
			changed |= ScanForward(block);
		}
		return changed;
	}

	static bool EraseAll(List<MachineInstr> instructions)
	{
		for (let inst in instructions)
			inst.Erase();
		return !instructions.IsEmpty;
	}

	/// The first DBG_VALUE of a variable is valid until something changes its register; equal ones up to there can go.
	static bool ScanForward(MachineBasicBlock block)
	{
		let redundant = scope List<MachineInstr>();
		let values = scope Dictionary<DebugVariable, (Register mRegister, MDNode mExpression)>();
		let registerInfo = block.mFunc.mRegisterInfo;
		for (let inst in block.Instructions)
		{
			if (inst.IsDebugValue)
			{
				let variable = DebugVariable((MDNode)inst.DebugVariable.Metadata, null, inst.mDebugLoc.GetNode("inlinedAt"));
				let isKnown = values.TryGetValue(variable, let known);
				// Just stop tracking this variable, until we cover DBG_VALUE_LIST.
				if (inst.IsDebugValueList && isKnown)
				{
					values.Remove(variable);
					continue;
				}
				// If it's not a register, just stop tracking such variable. Upstream looks at the first operand of lists too.
				let (first, end) = inst.DebugOperandRange;
				if ((first == end) || !inst[first].IsReg)
				{
					values.Remove(variable);
					continue;
				}
				let register = inst[first].Reg;
				let expression = (MDNode)inst.DebugExpression.Metadata;
				// We have found a new value for a variable.
				if (!isKnown || (known.mRegister != register) || (known.mExpression != expression))
				{
					values[variable] = (register, expression);
					continue;
				}
				redundant.Add(inst);
			}
			if (inst.IsMetaInstruction)
				continue;
			// Stop tracking any location that is clobbered by this instruction.
			let clobbered = scope List<DebugVariable>();
			for (let entry in values)
			{
				if (inst.ModifiesRegister(entry.value.mRegister, registerInfo))
					clobbered.Add(entry.key);
			}
			for (let variable in clobbered)
				values.Remove(variable);
		}
		return EraseAll(redundant);
	}

	/// Of consecutive DBG_VALUEs of a variable only the last one counts.
	static bool ScanBackward(MachineBasicBlock block)
	{
		let redundant = scope List<MachineInstr>();
		let variables = scope HashSet<DebugVariable>();
		for (var inst = block.mLast; inst != null; inst = inst.mPrev)
		{
			if (!inst.IsDebugValue)
			{
				variables.Clear();
				continue;
			}
			let variable = inst.DescribedVariable;
			let isNew = variables.Add(variable);
			// DBG_VALUEs describing a constant are no candidates for redundant removal.
			if (inst.IsNonListDebugValue && !inst[0].IsReg)
			{
				// If we have already encountered this variable, just stop tracking it.
				if (!isNew)
					variables.Remove(variable);
				continue;
			}
			// We have already encountered the value for this variable, so this one can be deleted.
			if (!isNew)
				redundant.Add(inst);
		}
		return EraseAll(redundant);
	}
}
