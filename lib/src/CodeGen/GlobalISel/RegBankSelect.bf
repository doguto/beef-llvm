// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/GlobalISel/RegBankSelect.h and llvm/lib/CodeGen/GlobalISel/RegBankSelect.cpp
using System;
using System.Collections;
using BeefLLVM.Support;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.ADT;

namespace BeefLLVM.CodeGen;

/// Assigns each generic virtual register to a register bank. Where an operand is on the wrong bank for an instruction, a copy is put in between.
class RegBankSelect
{
	public enum Mode
	{
		case Fast, Greedy;
	}

	/// What an operand needs before its instruction can have a mapping.
	struct Repairing
	{
		public int mOperand;
		/// The register has no bank yet and gets one. Otherwise a copy is inserted.
		public bool mOnlyAssigns;
	}

	/// An option.
	public static Mode sMode = .Fast;

	readonly MachineFunction mFunc;
	readonly MachineRegisterInfo mRegInfo;
	readonly TargetRegisterInfo mRegisterInfo;
	readonly RegisterBankInfo mBankInfo;
	readonly MachineIRBuilder mBuilder ~ delete _;
	readonly Mode mMode;

	this(MachineFunction func)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mRegisterInfo = func.mRegisterInfo;
		mBankInfo = func.mSubtarget.RegBankInfo;
		mBuilder = new .(func);
		mMode = func.mSource.HasFnAttribute(.OptimizeNone) ? .Fast : sMode;
	}

	public static bool Run(MachineFunction func)
	{
		func.SetProperty(.NoPHIs, false);
		defer func.SetProperty(.RegBankSelected);
		// If the ISel pipeline failed, do not bother running that pass.
		if (func.Has(.FailedISel))
			return false;
		scope RegBankSelect(func).AssignRegisterBanks();
		return true;
	}

	/// Tells what has to be done to give an instruction a mapping, and what that costs. Returns false if it is not possible.
	bool ComputeMapping(MachineInstr inst, InstructionMapping mapping, List<Repairing> repairings, out int cost)
	{
		cost = mapping.mCost;
		repairings.Clear();
		if (!mapping.mIsValid)
			return false;
		for (let value in mapping.mOperands)
		{
			let index = @value.Index;
			let operand = inst[index];
			if (!operand.IsReg || !operand.Reg.IsValid || !mRegInfo.GetType(operand.Reg).IsValid)
				continue;
			let current = mBankInfo.GetRegBank(operand.Reg, mRegInfo, mRegisterInfo);
			if (current == value.mRegBank)
				continue;
			if (current == null)
			{
				repairings.Add(.() { mOperand = index, mOnlyAssigns = true });
				continue;
			}
			// The blocks would have to be split for this.
			if (inst.IsPHI || (inst.IsTerminator && operand.IsDef))
				return false;
			repairings.Add(.() { mOperand = index });
			let bits = mBankInfo.GetSizeInBits(operand.Reg, mRegInfo, mRegisterInfo);
			cost += operand.IsDef ? mBankInfo.CopyCost(current, value.mRegBank, bits) : mBankInfo.CopyCost(value.mRegBank, current, bits);
		}
		return true;
	}

	/// Copies an operand from or to a new register on the right bank, which the instruction gets instead.
	void Repair(MachineInstr inst, int index, ValueMapping value)
	{
		let operand = &inst[index];
		let old = operand.Reg;
		let added = mRegInfo.CreateGeneric(.Scalar(value.mBits));
		mRegInfo.SetBank(added, value.mRegBank);
		let copy = mBuilder.BuildInstrNoInsert(TargetOpcode.COPY);
		copy.Def(operand.IsDef ? old : added).Use(operand.IsDef ? added : old);
		var position = operand.IsDef ? inst.mNext : inst;
		if (inst.IsTerminator)
		{
			while ((position.mPrev != null) && position.mPrev.IsTerminator)
				position = position.mPrev;
		}
		inst.mParent.Insert(copy, position);
	}

	bool AssignInstr(MachineInstr inst)
	{
		if ((inst.Opcode >= TargetOpcode.PRE_ISEL_GENERIC_OPTIMIZATION_HINT_START) && (inst.Opcode <= TargetOpcode.PRE_ISEL_GENERIC_OPTIMIZATION_HINT_END))
		{
			// The only correct mapping for these is to always use the source register bank.
			mRegInfo.SetBank(inst[0].Reg, mBankInfo.GetRegBank(inst[1].Reg, mRegInfo, mRegisterInfo));
			return true;
		}
		var mapping = scope InstructionMapping();
		var repairings = scope List<Repairing>();
		mBankInfo.GetInstrMapping(inst, mapping);
		var found = ComputeMapping(inst, mapping, repairings, var cost);
		if (mMode == .Greedy)
		{
			let alternative = scope:: InstructionMapping();
			if (mBankInfo.GetInstrAlternativeMapping(inst, alternative))
			{
				let others = scope:: List<Repairing>();
				if (ComputeMapping(inst, alternative, others, let otherCost) && (!found || (otherCost < cost)))
				{
					found = true;
					mapping = alternative;
					repairings = others;
				}
			}
		}
		if (!found)
			return false;
		// All copies first: an instruction may have the same register twice.
		let added = scope List<(int operand, Register reg)>();
		for (let repairing in repairings)
		{
			let value = mapping.mOperands[repairing.mOperand];
			if (repairing.mOnlyAssigns)
				mRegInfo.SetBank(inst[repairing.mOperand].Reg, value.mRegBank);
			else if (!inst.IsDebugInstr)
			{
				Repair(inst, repairing.mOperand, value);
				added.Add((repairing.mOperand, .Virtual(mRegInfo.NumVirtual - 1)));
			}
		}
		for (let (index, reg) in added)
		{
			let type = mRegInfo.GetType(inst[index].Reg);
			inst[index].Reg = reg;
			// The type was a plain scalar.
			mRegInfo.SetType(reg, type);
		}
		return true;
	}

	void AssignRegisterBanks()
	{
		// In reverse post-order, so that all registers are assigned before we choose the best mapping of the current instruction.
		let order = scope List<MachineBasicBlock>();
		GraphUtils.GetReversePostOrder(mFunc.FirstBlock, order);
		let work = scope List<MachineInstr>();
		for (let block in order)
		{
			mBuilder.SetMBB(block);
			work.Clear();
			for (let inst in block.Instructions)
				work.Add(inst);
			for (let inst in work)
			{
				// Ignore target-specific post-isel instructions: they should use proper regclasses.
				if ((inst.Opcode > TargetOpcode.GENERIC_OP_END) && !inst.IsPreISelOpcode)
					continue;
				// These should use physical registers or have a class.
				if (inst.IsInlineAsm || inst.IsImplicitDef)
					continue;
				// A value on entry lives in a physical register, which has its class.
				if (inst.IsDebugValue && inst[0].IsReg && inst[0].Reg.IsPhysical)
					continue;
				if (!AssignInstr(inst))
				{
					GISel.ReportFailure(mFunc, "unable to map instruction", inst);
					return;
				}
			}
		}
	}
}
