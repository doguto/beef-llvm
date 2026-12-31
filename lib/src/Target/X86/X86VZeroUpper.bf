// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86VZeroUpper.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Clears the upper halves of the vector registers before calls and returns, because old SSE instructions are slow while they are in use.
static class X86VZeroUpper
{
	enum State : uint8
	{
		/// The block neither uses nor clears the upper halves.
		case Untouched, Clean, Dirty;
	}

	struct BlockInfo
	{
		public State mExit;
		public bool mIsQueued;
		/// The first call or return, if it is reached with what the upper halves were at the start.
		public MachineInstr mFirstCall;
	}

	static bool IsWide(MCRegister register) => ((register >= X86.YMM0) && (register <= X86.YMM15)) || ((register >= X86.ZMM0) && (register <= X86.ZMM15));

	static bool ClobbersAllWide(uint8* mask)
	{
		for (int i < 16)
		{
			if (!MachineOperand.Clobbers(mask, (.)(X86.YMM0 + i)) || !MachineOperand.Clobbers(mask, (.)(X86.ZMM0 + i)))
				return false;
		}
		return true;
	}

	static bool UsesWide(MachineInstr inst)
	{
		for (let operand in ref inst.mOperands)
		{
			// The callee may keep something in the registers that it does not clobber.
			if (operand.IsRegMask && inst.IsCall && !ClobbersAllWide(operand.Mask))
				return true;
			if (operand.IsReg && !operand.IsDebug && IsWide(operand.Reg.PhysicalOrNone))
				return true;
		}
		return false;
	}

	static bool IsUsed(MachineFunction func, int regClass)
	{
		for (let register in func.mRegisterInfo.GetRegClass(regClass).mRegisters)
		{
			if (!func.mRegInfo.IsUnusedNoDebug(register))
				return true;
		}
		return false;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let features = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		if (!CodeGenTuning.sUseVZEROUPPER || !features.HasAVX || !features.InsertVZEROUPPER)
			return;
		bool hasWideArguments = false;
		for (let liveIn in func.mRegInfo.mLiveIns)
			hasWideArguments |= IsWide(liveIn.mPhysical);
		if (!hasWideArguments && !IsUsed(func, X86RegClass.VR256) && !IsUsed(func, X86RegClass.VR512_0_15))
			return;

		void Insert(MachineInstr before) => func.Build(before.mParent, before, X86.VZEROUPPER, before.mDebugLoc);
		let blocks = scope BlockInfo[func.NumBlockIDs];
		let dirty = scope List<MachineBasicBlock>();
		void AddDirty(MachineBasicBlock block)
		{
			if (!blocks[block.mNumber].mIsQueued)
			{
				blocks[block.mNumber].mIsQueued = true;
				dirty.Add(block);
			}
		}

		let isInterruptHandler = func.mSource.mCallingConv == CallingConv.cX86Intr;
		for (let block in func.Blocks)
		{
			var state = State.Untouched;
			for (let inst in block.Instructions)
			{
				// Interrupt handlers restore all registers.
				if (isInterruptHandler && inst.IsReturn)
					continue;
				if ((inst.Opcode == X86.VZEROALL) || (inst.Opcode == X86.VZEROUPPER))
				{
					state = .Clean;
					continue;
				}
				let isControlFlow = inst.IsCall || inst.IsReturn;
				if (!isControlFlow && (state == .Dirty))
					continue;
				if (UsesWide(inst))
				{
					state = .Dirty;
					continue;
				}
				// Calls without a mask are those of runtime functions that preserve everything.
				if (!isControlFlow || (inst.IsCall && !inst.HasRegisterMask))
					continue;
				if (state == .Dirty)
					Insert(inst);
				else if (state == .Untouched)
					blocks[block.mNumber].mFirstCall = inst;
				state = .Clean;
			}
			blocks[block.mNumber].mExit = state;
			if (state == .Dirty)
			{
				for (let successor in block.mSuccessors)
					AddDirty(successor);
			}
		}

		if (hasWideArguments)
			AddDirty(func.FirstBlock);
		while (!dirty.IsEmpty)
		{
			let block = dirty.PopBack();
			let info = blocks[block.mNumber];
			if (info.mFirstCall != null)
				Insert(info.mFirstCall);
			if (info.mExit != .Untouched)
				continue;
			for (let successor in block.mSuccessors)
				AddDirty(successor);
		}
	}
}
