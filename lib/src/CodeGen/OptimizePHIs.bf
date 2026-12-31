// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/OptimizePHIs.cpp
using System;
using System.Collections;

namespace BeefLLVM.CodeGen;

/// Removes PHI cycles that instruction selection left: those with a single value, and those that nobody reads.
class OptimizePHIs
{
	const int cMaxCycle = 16;

	MachineRegisterInfo mRegInfo;
	HashSet<MachineInstr> mCycle = new .() ~ delete _;

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations)
			return;
		let pass = scope Self() { mRegInfo = func.mRegInfo };
		for (let block in func.Blocks)
			pass.RunOnBlock(block);
	}

	/// Whether all values around a cycle of PHI instructions, maybe with copies between them, are copies of one register.
	bool IsSingleValueCycle(MachineInstr inst, ref Register value)
	{
		let dest = inst[0].Reg;
		if (!mCycle.Add(inst))
			return true;
		// Do not scan large graphs.
		if (mCycle.Count == cMaxCycle)
			return false;
		for (int i = 1; i < inst.NumOperands; i += 2)
		{
			var source = inst[i].Reg;
			if (source == dest)
				continue;
			var def = mRegInfo.GetVirtualDef(source);
			if ((def != null) && def.IsFullCopy && def[1].Reg.IsVirtual)
			{
				source = def[1].Reg;
				def = mRegInfo.GetVirtualDef(source);
			}
			if (def == null)
				return false;
			if (def.IsPHI)
			{
				if (!IsSingleValueCycle(def, ref value))
					return false;
			}
			else
			{
				if (value.IsValid && (value != source))
					return false;
				value = source;
			}
		}
		return true;
	}

	/// Whether the value is only used by PHI instructions that nobody else uses.
	bool IsDeadCycle(MachineInstr inst)
	{
		if (!mCycle.Add(inst))
			return true;
		if (mCycle.Count == cMaxCycle)
			return false;
		for (let user in mRegInfo.UseInstructionsNoDebug(inst[0].Reg))
		{
			if (!user.IsPHI || !IsDeadCycle(user))
				return false;
		}
		return true;
	}

	void RunOnBlock(MachineBasicBlock block)
	{
		MachineInstr next;
		for (var inst = block.mFirst; (inst != null) && inst.IsPHI; inst = next)
		{
			next = inst.mNext;
			Register value = .None;
			mCycle.Clear();
			if (IsSingleValueCycle(inst, ref value) && value.IsValid)
			{
				let old = inst[0].Reg;
				if (mRegInfo.ConstrainClass(value, mRegInfo.GetClass(old)) == null)
					continue;
				mRegInfo.ReplaceRegister(old, value);
				inst.Erase();
				// The value lives longer now.
				mRegInfo.ClearKillFlags(value);
				continue;
			}
			mCycle.Clear();
			if (IsDeadCycle(inst))
			{
				while ((next != null) && mCycle.Contains(next))
					next = next.mNext;
				for (let phi in mCycle)
					phi.Erase();
			}
		}
	}
}
