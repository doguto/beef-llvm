// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86DynAllocaExpander.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// Expands DYN_ALLOCA for functions that call one that touches the pages of the stack. The call is left out where the size is known and small.
class X86DynAllocaExpander
{
	enum Lowering
	{
		/// Moves the stack pointer only.
		case Sub;
		/// Touches the page first.
		case TouchAndSub;
		case Probe;
	}

	/// The distance to the last access is not known.
	const int64 cUnknown = int32.MaxValue;

	readonly MachineFunction mFunc;
	readonly MachineRegisterInfo mRegInfo;
	readonly int64 mProbeSize;
	readonly bool mNoProbe;
	readonly int64 mSlotSize;
	readonly MCRegister mStackPointer;
	List<(MachineInstr mInst, Lowering mLowering)> mLowerings = new .() ~ delete _;

	this(MachineFunction func)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mSlotSize = X86RegisterInfo.Of(func).mSlotSize;
		mStackPointer = X86RegisterInfo.Of(func).mStackPointer;
		mNoProbe = func.mSource.HasFnAttribute("no-stack-arg-probe");
		mProbeSize = mNoProbe ? int64.MaxValue : (int64)X86FrameLowering.GetStackProbeSize(func);
	}

	static bool IsAlloca(MachineInstr inst) => (inst.Opcode == X86.DYN_ALLOCA_32) || (inst.Opcode == X86.DYN_ALLOCA_64);

	/// The size, or -1 if it is not constant.
	int64 GetAmount(MachineInstr inst)
	{
		let def = mRegInfo.GetUniqueDef(inst[0].Reg);
		return ((def != null) && ((def.Opcode == X86.MOV32ri) || (def.Opcode == X86.MOV64ri)) && def[1].IsImm) ? def[1].Imm : -1;
	}

	Lowering GetLowering(int64 offset, int64 amount)
	{
		if ((amount < 0) || (amount > mProbeSize))
			return .Probe;
		return (offset + amount <= mProbeSize) ? .Sub : .TouchAndSub;
	}

	static bool IsPushOrPop(int opcode)
	{
		switch (opcode)
		{
		case X86.PUSH32r, X86.PUSH32rmm, X86.PUSH32rmr, X86.PUSH32i, X86.PUSH64r, X86.PUSH64rmm, X86.PUSH64rmr, X86.PUSH64i32, X86.POP32r, X86.POP64r: return true;
		default: return false;
		}
	}

	void ComputeLowerings()
	{
		/// How far the stack pointer is below the last access at the end of each block.
		let offsets = scope Dictionary<MachineBasicBlock, int64>();
		for (let block in GraphUtils.GetReversePostOrder(mFunc.FirstBlock, .. scope List<MachineBasicBlock>()))
		{
			int64 offset = -1;
			for (let pred in block.mPredecessors)
				offset = Math.Max(offset, offsets.TryGetValue(pred, let known) ? known : cUnknown);
			if (offset == -1)
				offset = cUnknown;
			for (let inst in block.Instructions)
			{
				if (IsAlloca(inst))
				{
					let amount = GetAmount(inst);
					let lowering = GetLowering(offset, amount);
					mLowerings.Add((inst, lowering));
					switch (lowering)
					{
					case .Sub: offset += amount;
					case .TouchAndSub: offset = amount;
					case .Probe: offset = 0;
					}
				}
				else if (inst.IsCall || IsPushOrPop(inst.Opcode))
					offset = 0;
				else if (mFunc.mInstrInfo.IsFrameInstr(inst))
					offset += mFunc.mInstrInfo.IsFrameSetup(inst) ? inst[0].Imm : -inst[0].Imm;
				else if (inst.ModifiesRegister(mStackPointer, mFunc.mRegisterInfo))
					offset = cUnknown;
			}
			offsets[block] = offset;
		}
	}

	void Lower(MachineInstr inst, Lowering lowering)
	{
		let block = inst.mParent;
		var amount = GetAmount(inst);
		if (amount == 0)
		{
			block.Erase(inst);
			return;
		}
		let is64 = inst.Opcode == X86.DYN_ALLOCA_64;
		let size = inst[0].Reg;
		MachineInstr Build(int opcode) => mFunc.Build(block, inst, opcode, inst.mDebugLoc);
		// x32 has 64-bit pushes, but allocates with 32-bit registers.
		void TouchByPush() => Build((mSlotSize == 8) ? X86.PUSH64r : X86.PUSH32r).Reg((mSlotSize == 8) ? X86.RAX : X86.EAX, .Undef);
		if (lowering == .Probe)
		{
			if (mNoProbe)
				Build(is64 ? X86.SUB64rr : X86.SUB32rr).Def(mStackPointer).Reg(mStackPointer).Reg(size);
			else
			{
				Build(TargetOpcode.COPY).Def(is64 ? X86.RAX : X86.EAX).Reg(size);
				X86FrameBuilder((.)mFunc.mFrameLowering, block, inst, inst.mDebugLoc).ProbeCall(X86FrameLowering.GetStackProbeSymbol(mFunc), .None);
				if (inst.mDebugInstrNum != 0)
				{
					// This is the subtraction, or in 32-bit code for Windows the call, which defines the stack pointer with its last operand but one.
					let change = inst.PrevBundle;
					mFunc.mDebugSubstitutions.Add(.() { mSourceInst = inst.mDebugInstrNum, mSourceOperand = 2, mDestInst = mFunc.GetDebugInstrNum(change),
						mDestOperand = change.IsCall ? (.)change.NumOperands - 2 : 0 });
				}
			}
		}
		else
		{
			if (lowering == .TouchAndSub)
			{
				TouchByPush();
				amount -= mSlotSize;
			}
			if (amount == mSlotSize)
				TouchByPush();
			else if (amount != 0)
				Build(is64 ? X86.SUB64ri32 : X86.SUB32ri).Def(mStackPointer).Reg(mStackPointer).Imm(amount);
		}
		block.Erase(inst);
		if (mRegInfo.HasNoUses(size))
		{
			let def = mRegInfo.GetUniqueDef(size);
			if (def != null)
				def.mParent.Erase(def);
		}
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (!((X86MachineFunctionInfo)func.mInfo).mHasDynAlloca)
			return;
		let expander = scope X86DynAllocaExpander(func);
		expander.ComputeLowerings();
		for (let (inst, lowering) in expander.mLowerings)
			expander.Lower(inst, lowering);
	}
}
