// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/BreakFalseDeps.cpp
using System;
using System.Collections;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Some instructions wait for the old value of a register although it does not matter. This uses a register that has not been written for long instead, or
/// clears the register in front of them.
class BreakFalseDeps
{
	readonly MachineFunction mFunc;
	readonly TargetInstrInfo mInstrInfo;
	readonly TargetRegisterInfo mRegisterInfo;
	ReachingDefs mReachingDefs ~ delete _;
	RegisterClassInfo mClassInfo ~ delete _;
	/// Reads of undefined registers in the block for which there was no better register.
	List<(MachineInstr mInst, int mOperand)> mUndefReads = new .() ~ delete _;

	this(MachineFunction func)
	{
		mFunc = func;
		mInstrInfo = func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mReachingDefs = new .(func);
		mClassInfo = new .(func, true);
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations)
			return;
		let pass = scope BreakFalseDeps(func);
		let reachable = scope HashSet<MachineBasicBlock>();
		for (let block in GraphUtils.GetPostOrder(func.FirstBlock, .. scope List<MachineBasicBlock>()))
			reachable.Add(block);
		for (let block in func.Blocks)
		{
			if (reachable.Contains(block))
				pass.Visit(block);
		}
	}

	void Visit(MachineBasicBlock block)
	{
		mUndefReads.Clear();
		for (let inst in block.Instructions)
		{
			if (!inst.IsDebugInstr)
				Visit(inst);
		}
		if (mUndefReads.IsEmpty || mFunc.mSource.HasMinSize)
			return;

		// The register can only be cleared if its value is not needed later.
		let live = scope LivePhysRegs(mRegisterInfo);
		live.AddLiveOutsNoPristines(block);
		for (var inst = block.LastBundle; inst != null; inst = inst.PrevBundle)
		{
			live.StepBackward(inst);
			let read = mUndefReads.Back;
			if (read.mInst != inst)
				continue;
			if (!live.Contains(inst[read.mOperand].Reg.Physical))
				mInstrInfo.BreakPartialRegDependency(inst, read.mOperand);
			mUndefReads.PopBack();
			if (mUndefReads.IsEmpty)
				return;
		}
	}

	void Visit(MachineInstr inst)
	{
		let desc = inst.mDesc;
		for (int i = desc.mNumDefs; i < desc.NumOperands; i++)
		{
			let operand = ref inst[i];
			if (!operand.IsReg || !operand.Reg.IsValid || !operand.IsUse || !operand.IsUndef)
				continue;
			let wanted = mInstrInfo.GetUndefRegClearance(inst, i);
			if ((wanted != 0) && !ChooseRegister(inst, i, wanted) && (mReachingDefs.GetClearance(inst, operand.Reg.Physical) < wanted))
				mUndefReads.Add((inst, i));
		}
		// Clearing registers makes the code larger.
		if (mFunc.mSource.HasMinSize)
			return;
		let count = desc.IsVariadic ? inst.NumOperands : desc.mNumDefs;
		for (int i < count)
		{
			let operand = ref inst[i];
			if (!operand.IsReg || !operand.Reg.IsValid || operand.IsUse)
				continue;
			let wanted = mInstrInfo.GetPartialRegUpdateClearance(inst, i);
			if ((wanted != 0) && (mReachingDefs.GetClearance(inst, operand.Reg.Physical) < wanted))
				mInstrInfo.BreakPartialRegDependency(inst, i);
		}
	}

	/// Finds the best register for an undefined operand. Returns true if it is one that the instruction has to wait for anyway.
	bool ChooseRegister(MachineInstr inst, int index, int wanted)
	{
		if (inst.IsRegTiedToDef(index) || !inst[index].IsRenamable)
			return false;
		let original = inst[index].Reg.Physical;
		// Registers with several roots are not replaced.
		for (let unit in mRegisterInfo.GetUnits(original))
		{
			if (mRegisterInfo.GetUnitRoots(unit.mUnit).Length > 1)
				return false;
		}
		let regClass = mInstrInfo.GetRegClass(inst.mDesc, index);
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.IsUse || operand.IsUndef || !operand.Reg.IsValid || !regClass.Contains(operand.Reg.Physical))
				continue;
			inst[index].Reg = operand.Reg;
			return true;
		}
		int32 best = 0;
		var bestRegister = original;
		for (let register in mClassInfo.GetOrder(regClass))
		{
			let clearance = mReachingDefs.GetClearance(inst, register);
			if (clearance <= best)
				continue;
			best = clearance;
			bestRegister = register;
			if (best > wanted)
				break;
		}
		if (bestRegister != original)
			inst[index].Reg = bestRegister;
		return false;
	}
}
