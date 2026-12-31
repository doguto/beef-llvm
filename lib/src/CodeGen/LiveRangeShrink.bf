// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LiveRangeShrink.cpp
using System;
using System.Collections;

namespace BeefLLVM.CodeGen;

/// Moves instructions up behind the definitions of their operands where these have no other use, as that shortens more live ranges than it extends.
static class LiveRangeShrink
{
	/// Numbers the instructions up to the next one with unknown side effects. An instruction that moves gets the number of the one in front of which it goes.
	static void Number(MachineInstr start, Dictionary<MachineInstr, int> order)
	{
		order.Clear();
		for (var inst = start; (inst != null) && !IsBarrier(inst); inst = inst.NextBundle)
			order[inst] = order.Count;
	}

	static bool IsBarrier(MachineInstr inst) => inst.HasUnmodeledSideEffects && !inst.IsPseudoProbe;

	/// The later one of two instructions, of which the old one may be null. Instructions without a number do not count.
	static MachineInstr GetLater(MachineInstr inst, MachineInstr old, Dictionary<MachineInstr, int> order)
	{
		if (!order.TryGetValue(inst, let number))
			return old;
		if (old == null)
			return inst;
		let oldNumber = order[old];
		if (oldNumber != number)
			return (oldNumber < number) ? inst : old;
		for (var next = old.NextBundle; (next != null) && order.ContainsKey(next) && (order[next] == number); next = next.NextBundle)
		{
			if (next == inst)
				return inst;
		}
		return old;
	}

	/// The last definition of an operand if the instruction could go behind it, or null.
	static MachineInstr FindPlace(MachineFunction func, MachineInstr inst, Dictionary<MachineInstr, int> order)
	{
		let regInfo = func.mRegInfo;
		MachineOperand* def = null;
		MachineInstr place = null;
		// How many live ranges get shorter. Copies are left to the register coalescer.
		int count = 0;
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || operand.IsDead || operand.IsDebug)
				continue;
			let register = operand.Reg;
			if (!register.IsVirtual)
			{
				if (!register.IsValid || regInfo.IsConstantPhysReg(register.Physical))
					continue;
				return null;
			}
			if (operand.IsDef)
			{
				if (def != null)
					return null;
				def = &operand;
				continue;
			}
			if ((def == null) || !regInfo.HasOneUseNoDebug(register) || !regInfo.DefInstructions(register).IsSingle ||
				(regInfo.GetClass(def.Reg) != regInfo.GetClass(register)))
				return null;
			let source = regInfo.DefInstructions(register).First;
			if (!func.mInstrInfo.IsCopyInstr(source))
				count++;
			place = GetLater(source, place, order);
		}
		return (count > 1) ? place : null;
	}

	static void RunOnBlock(MachineFunction func, MachineBasicBlock block, Dictionary<MachineInstr, int> order, Dictionary<Register, (int mOrder, MachineInstr mInst)> lastUses)
	{
		var next = block.mFirst;
		if (block.mIsEHPad)
			next = block.SkipPHIsLabelsAndDebug(next);
		if (next == null)
			return;
		Number(next, order);
		next = block.SkipPHIsLabelsAndDebug(next);
		lastUses.Clear();
		bool hasStore = false;
		while (next != null)
		{
			let inst = next;
			next = block.SkipPHIsLabelsAndDebug(inst.NextBundle);
			// Dead definitions keep the instruction behind the last use of the old value.
			int barrier = 0;
			MachineInstr barrierInst = null;
			for (let operand in ref inst.mOperands)
			{
				if (!operand.IsReg || operand.IsDebug)
					continue;
				if (operand.IsUse)
					lastUses[operand.Reg] = (order.GetValueOrDefault(inst), inst);
				else if (operand.IsDead && lastUses.TryGetValue(operand.Reg, let user) && (barrier < user.mOrder))
					(barrier, barrierInst) = user;
			}
			if (!inst.IsSafeToMove(ref hasStore))
			{
				if (IsBarrier(inst) && (next != null))
				{
					Number(next, order);
					hasStore = false;
				}
				continue;
			}
			let place = FindPlace(func, inst, order);
			if ((place == null) || (barrier > order[place]))
				continue;
			bool isBlocked = false;
			for (var i = place; (i != null) && (order.GetValueOrDefault(i) == barrier); i = i.NextBundle)
				isBlocked |= i == barrierInst;
			if (isBlocked)
				continue;
			var before = place.NextBundle;
			while ((before != null) && (before.IsPHI || before.IsDebugOrPseudoInstr))
				before = before.NextBundle;
			if (before == inst)
				continue;
			let number = order.GetValueOrDefault(before);
			order[inst] = number;
			// Debug values of the result go along.
			var end = inst.NextBundle;
			while ((end != null) && end.IsDebugValue && UsesInDebug(end, inst[0].Reg))
			{
				order[end] = number;
				end = end.NextBundle;
			}
			block.Splice(before, block, inst, end);
		}
	}

	static bool UsesInDebug(MachineInstr value, Register register)
	{
		for (let operand in ref value.mOperands)
		{
			if (operand.IsReg && (operand.Reg == register))
				return true;
		}
		return false;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations)
			return;
		let order = scope Dictionary<MachineInstr, int>();
		let lastUses = scope Dictionary<Register, (int mOrder, MachineInstr mInst)>();
		for (let block in func.Blocks)
			RunOnBlock(func, block, order, lastUses);
	}
}
