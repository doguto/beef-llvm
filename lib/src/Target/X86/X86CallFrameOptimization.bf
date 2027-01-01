// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86CallFrameOptimization.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Passes arguments on the stack by pushes instead of stores where that makes the function smaller.
class X86CallFrameOptimization
{
	readonly int mSlotSize;
	readonly bool mIs64Bit;

	class Call
	{
		public MachineInstr mSetup;
		public MachineInstr mCall;
		/// A copy of the stack pointer that the stores use, or null.
		public MachineInstr mStackCopy;
		/// The bytes that pushes would write.
		public int mPushed;
		/// The store into each slot.
		public MachineInstr[] mStores ~ delete _;
		public bool mUsesPush;
	}

	enum Kind { case Convert, Skip, Exit; }

	readonly MachineFunction mFunc;
	readonly MachineRegisterInfo mRegInfo;
	readonly TargetInstrInfo mInstrInfo;
	readonly X86FrameLowering mLowering;

	this(MachineFunction func)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mInstrInfo = func.mInstrInfo;
		mLowering = (.)func.mFrameLowering;
		mSlotSize = mLowering.mSlotSize;
		mIs64Bit = mLowering.mIs64Bit;
	}

	/// Frame sequences must not be nested or go over several blocks.
	bool IsLegal()
	{
		let probeSize = X86FrameLowering.GetStackProbeSymbol(mFunc).IsEmpty ? uint64.MaxValue : X86FrameLowering.GetStackProbeSize(mFunc);
		for (let block in mFunc.Blocks)
		{
			bool isInside = false;
			for (let inst in block.Instructions)
			{
				if (!mInstrInfo.IsFrameInstr(inst))
					continue;
				let isSetup = mInstrInfo.IsFrameSetup(inst);
				if ((isSetup == isInside) || (isSetup && ((uint64)mInstrInfo.GetFrameSize(inst) >= probeSize)))
					return false;
				isInside = isSetup;
			}
			if (isInside)
				return false;
		}
		return true;
	}

	bool IsProfitable(List<Call> calls)
	{
		// Without a reserved area the stack pointer changes for each call anyway.
		if (mFunc.mFrame.mHasVariableSizedObjects)
			return true;
		int advantage = 0;
		for (let call in calls)
		{
			if (call.mStores == null)
				continue;
			if (!call.mUsesPush)
			{
				// The function has no reserved area any more, so this call has to move the stack pointer down and up.
				advantage -= 6;
				continue;
			}
			// The stack pointer goes up behind the call, and down before the first push if the size is not aligned.
			advantage -= 3;
			if (call.mPushed % (int)mLowering.mStackAlign != 0)
				advantage -= 3;
			advantage += call.mPushed / mSlotSize * 3;
		}
		return advantage >= 0;
	}

	Kind Classify(MachineInstr inst, List<MCRegister> used)
	{
		// Shorter forms of moves of 0 and -1.
		switch (inst.Opcode)
		{
		case X86.AND16mi, X86.AND32mi, X86.AND64mi32: return (inst[X86.AddrNumOperands].Imm == 0) ? .Convert : .Exit;
		case X86.OR16mi, X86.OR32mi, X86.OR64mi32: return (inst[X86.AddrNumOperands].Imm == -1) ? .Convert : .Exit;
		case X86.MOV32mi, X86.MOV32mr, X86.MOV64mi32, X86.MOV64mr: return .Convert;
		}
		if (inst.IsCall || inst.MayStore)
			return .Exit;
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsPhysical)
				continue;
			if (mFunc.mRegisterInfo.Overlap(operand.Reg.Physical, mLowering.mStackPointer))
				return .Exit;
			if (!operand.IsDef)
				continue;
			// The stores move down to the call.
			for (let register in used)
			{
				if (mFunc.mRegisterInfo.Overlap(operand.Reg.Physical, register))
					return .Exit;
			}
		}
		return .Skip;
	}

	/// Finds out whether the arguments of a call can be pushed.
	void Collect(Call call)
	{
		let slots = (int)mInstrInfo.GetFrameSize(call.mSetup) / mSlotSize;
		if (slots == 0)
			return;
		call.mStores = new .[Math.Max(slots, 4)];
		var inst = call.mSetup.NextBundle;
		// A lea can be for the setup of a global base register.
		while ((inst.Opcode == X86.LEA32r) || inst.IsDebugInstr)
			inst = inst.NextBundle;
		var stackPointer = (Register)mLowering.mStackPointer;
		for (var i = inst; !i.IsCall; i = i.NextBundle)
		{
			if (i.IsCopy && (i[1].Reg == stackPointer))
			{
				call.mStackCopy = i;
				stackPointer = i[0].Reg;
				break;
			}
		}

		let used = scope List<MCRegister>();
		for (; inst != null; inst = inst.NextBundle)
		{
			if (inst == call.mStackCopy)
				continue;
			let kind = Classify(inst, used);
			if (kind == .Exit)
				break;
			if (kind == .Skip)
				continue;
			if (!inst[X86.AddrBaseReg].IsReg || (inst[X86.AddrBaseReg].Reg != stackPointer) || !inst[X86.AddrScaleAmt].IsImm || (inst[X86.AddrScaleAmt].Imm != 1) ||
				inst[X86.AddrIndexReg].Reg.IsValid || inst[X86.AddrSegmentReg].Reg.IsValid || !inst[X86.AddrDisp].IsImm)
				return;
			let offset = (int)inst[X86.AddrDisp].Imm;
			if ((offset % mSlotSize != 0) || (call.mStores[offset / mSlotSize] != null))
				return;
			call.mStores[offset / mSlotSize] = inst;
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsReg && operand.IsUse && operand.Reg.IsPhysical)
					used.Add(operand.Reg.Physical);
			}
		}
		if ((inst == null) || !inst.IsCall)
			return;
		call.mCall = inst;
		if ((inst.NextBundle == null) || (inst.NextBundle.Opcode != mInstrInfo.mCallFrameDestroyOpcode))
			return;
		// The stores must fill the lower part of the area.
		int count = 0;
		while ((count < call.mStores.Count) && (call.mStores[count] != null))
			count++;
		for (int i = count; i < call.mStores.Count; i++)
		{
			if (call.mStores[i] != null)
			{
				call.mPushed = count * mSlotSize;
				return;
			}
		}
		call.mPushed = count * mSlotSize;
		call.mUsesPush = count != 0;
	}

	/// The load that is the only definition of a register and can move into its only use at the call, or null.
	MachineInstr GetFoldableLoad(MachineInstr setup, Register register)
	{
		if (!register.IsVirtual || !mRegInfo.HasOneUseNoDebug(register))
			return null;
		let load = mRegInfo.GetVirtualDef(register);
		if (((load.Opcode != X86.MOV32rm) && (load.Opcode != X86.MOV64rm)) || (load.mParent != setup.mParent))
			return null;
		// Between the setup and the call there are no other stores or calls.
		for (var inst = load; inst != setup; inst = inst.NextBundle)
		{
			if (inst.IsLoadFoldBarrier)
				return null;
		}
		return load;
	}

	void Adjust(Call call)
	{
		let block = call.mSetup.mParent;
		let debugLoc = call.mSetup.mDebugLoc;
		call.mSetup[2].Imm = call.mPushed;
		for (int i = call.mPushed / mSlotSize - 1; i >= 0; i--)
		{
			let store = call.mStores[i];
			let value = store[X86.AddrNumOperands];
			MachineInstr push;
			if ((store.Opcode == X86.MOV32mr) || (store.Opcode == X86.MOV64mr))
			{
				var register = value.Reg;
				if (mIs64Bit && (store.Opcode == X86.MOV32mr))
				{
					let regClass = mFunc.mRegisterInfo.GetRegClass(X86RegClass.GR64);
					let undefined = mRegInfo.CreateVirtual(regClass);
					register = mRegInfo.CreateVirtual(regClass);
					mFunc.Build(block, call.mCall, TargetOpcode.IMPLICIT_DEF, debugLoc).Def(undefined);
					mFunc.Build(block, call.mCall, TargetOpcode.INSERT_SUBREG, debugLoc).Def(register).Reg(undefined).Add(value).Imm(X86.sub_32bit);
				}
				let load = ((X86CodeGenSubtarget)mFunc.mSubtarget).mFeatures.SlowTwoMemOps ? null : GetFoldableLoad(call.mSetup, register);
				if (load != null)
				{
					push = mFunc.Build(block, call.mCall, mIs64Bit ? X86.PUSH64rmm : X86.PUSH32rmm, debugLoc);
					let count = load.mDesc.NumOperands;
					for (int operand = count - X86.AddrNumOperands; operand < count; operand++)
						push.Add(load[operand]);
					push.CloneMergedMemOperands(scope List<MachineInstr>() { load, store }, mFunc);
					load.mParent.Erase(load);
				}
				else
				{
					push = mFunc.Build(block, call.mCall, mIs64Bit ? X86.PUSH64r : X86.PUSH32r, debugLoc).Reg(register);
					push.CloneMemOperands(store);
				}
			}
			else
			{
				push = mFunc.Build(block, call.mCall, mIs64Bit ? X86.PUSH64i32 : X86.PUSH32i, debugLoc).Add(value);
				push.CloneMemOperands(store);
			}
			// Without a frame pointer the unwinder has to know of each change.
			if (!mLowering.HasFP(mFunc))
				X86FrameBuilder(mLowering, block, push.NextBundle, debugLoc).CFIOffset(.AdjustCfaOffset, mSlotSize, .None);
			block.Erase(store);
		}
		if ((call.mStackCopy != null) && mRegInfo.HasNoUses(call.mStackCopy[0].Reg))
			block.Erase(call.mStackCopy);
		((X86MachineFunctionInfo)mFunc.mInfo).mHasPushSequences = true;
	}

	void Run()
	{
		if (!IsLegal())
			return;
		let calls = scope List<Call>();
		defer
		{
			ClearAndDeleteItems!(calls);
		}
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!mInstrInfo.IsFrameSetup(inst))
					continue;
				let call = new Call() { mSetup = inst };
				calls.Add(call);
				Collect(call);
			}
		}
		if (!IsProfitable(calls))
			return;
		for (let call in calls)
		{
			if (call.mUsesPush)
				Adjust(call);
		}
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (!func.SkipsOptimizations && !CodeGenTuning.sDisableCallFrameOptimization)
			scope X86CallFrameOptimization(func).Run();
	}
}
