// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/GlobalISel/{InstructionSelector,InstructionSelect}.h and llvm/lib/CodeGen/GlobalISel/InstructionSelect.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Replaces generic instructions by those of a target.
abstract class InstructionSelector : GIMatchTableExecutor
{
	public this(uint8[] table, Span<LLT> types) : base(table, types)
	{
	}

	/// Replaces an instruction, which may then be erased. Also gives the registers of copies classes. Returns whether it could.
	public abstract bool Select(MachineInstr inst);
}

/// Selects all instructions of a function.
static class InstructionSelect
{
	/// Keeps a place in front of the instruction that is being selected, even if the one there is erased.
	class Cursor : MachineFunctionObserver
	{
		public MachineInstr mNext;

		public override void OnInsert(MachineInstr inst)
		{
		}

		public override void OnRemove(MachineInstr inst)
		{
			if (mNext == inst)
				mNext = inst.mPrev;
		}
	}

	static bool SelectInstr(InstructionSelector selector, MachineInstr inst)
	{
		let regInfo = selector.mFunc.mRegInfo;
		// It may have been folded into others already.
		if (GISel.IsTriviallyDead(inst, regInfo))
		{
			GISel.SalvageDebugInfo(regInfo, inst);
			inst.Erase();
			return true;
		}
		if (GISel.IsAssertMI(inst) || (inst.Opcode == TargetOpcode.G_CONSTANT_FOLD_BARRIER))
		{
			// The register of the result may have a class by now.
			let (dest, source) = inst.GetFirst2Regs();
			let regClass = regInfo.GetClass(dest);
			if (regClass != null)
				regInfo.SetClass(source, regClass);
			inst.Erase();
			regInfo.ReplaceRegister(dest, source);
			return true;
		}
		if (inst.Opcode == TargetOpcode.G_INVOKE_REGION_START)
		{
			inst.Erase();
			return true;
		}
		return selector.Select(inst);
	}

	public static void Run(MachineFunction func)
	{
		defer func.SetProperty(.Selected);
		if (func.Has(.FailedISel))
			return;
		let selector = func.mSubtarget.InstructionSelector;
		selector.SetupMF(func);
		let regInfo = func.mRegInfo;
		let reached = scope HashSet<MachineBasicBlock>();
		let order = scope List<MachineBasicBlock>();
		GraphUtils.GetReversePostOrder(func.FirstBlock, order);
		{
			let cursor = scope Cursor();
			let previous = func.mObserver;
			func.mObserver = cursor;
			defer { func.mObserver = previous; }
			// Uses come before definitions, so that what is folded is dead when it is its turn.
			for (int i = order.Count - 1; i >= 0; i--)
			{
				let block = order[i];
				reached.Add(block);
				cursor.mNext = block.mLast;
				while (cursor.mNext != null)
				{
					let inst = cursor.mNext;
					cursor.mNext = inst.mPrev;
					if (!SelectInstr(selector, inst))
					{
						GISel.ReportFailure(func, "cannot select", inst);
						return;
					}
				}
			}
		}
		for (let block in func.Blocks)
		{
			if (block.IsEmpty)
				continue;
			if (!reached.Contains(block))
			{
				// Another block or an address may still refer to the block, so only its instructions go away.
				while (block.mFirst != null)
					block.mFirst.Erase();
				continue;
			}
			// Copies between registers of the same class are not needed.
			MachineInstr next;
			for (var inst = block.mFirst; inst != null; inst = next)
			{
				next = inst.mNext;
				if (inst.Opcode != TargetOpcode.COPY)
					continue;
				let source = inst[1].Reg, dest = inst[0].Reg;
				if (source.IsVirtual && dest.IsVirtual && (regInfo.GetClass(source) == regInfo.GetClass(dest)))
				{
					regInfo.ReplaceRegister(dest, source);
					inst.Erase();
				}
			}
		}
		// All registers need a class of the right size now.
		for (int i < regInfo.NumVirtual)
		{
			let reg = Register.Virtual(i);
			MachineInstr inst = null;
			if (!regInfo.HasNoDefs(reg))
				inst = regInfo.GetVirtualDef(reg);
			else
			{
				for (let user in regInfo.UseInstructionsNoDebug(reg))
				{
					inst = user;
					break;
				}
			}
			if (inst == null)
				continue;
			let regClass = regInfo.GetClass(reg);
			if (regClass == null)
			{
				GISel.ReportFailure(func, "VReg has no regclass after selection", inst);
				return;
			}
			let type = regInfo.GetType(reg);
			if (type.IsValid && (type.Bits > regClass.mRegSize))
			{
				GISel.ReportFailure(func, "VReg's low-level type and register class have different sizes", inst);
				return;
			}
		}
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if ((inst.IsCall && !inst.IsReturn) || inst.IsStackAligningInlineAsm)
					func.mFrame.mHasCalls = true;
				if (inst.IsInlineAsm)
					func.mHasInlineAsm = true;
			}
		}
		func.mSubtarget.FinalizeLowering(func);
		// Nobody needs the types any more, and the printer would write them.
		regInfo.ClearTypes();
	}
}
