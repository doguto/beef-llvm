// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/lib/Target/X86/X86InstrInfo.cpp for the outliner
using System;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

extension X86InstrInfo
{
	/// How outlined functions are called: with a call, after which they return, or with a jump if they end with what leaves the original function.
	const int cOutlinedCall = 0, cOutlinedTailCall = 1;

	public override bool GetOutliningInfo(OutlinedFunction outlined)
	{
		let first = outlined.mCandidates[0];
		// Upstream does not know the sizes of instructions either.
		let end = first.mLast.NextBundle;
		for (var inst = first.mFirst; inst != end; inst = inst.NextBundle)
		{
			if (!inst.IsDebugInstr && !inst.IsKill)
				outlined.mSize++;
		}
		let isTailCall = first.mLast.IsTerminator;
		for (let candidate in outlined.mCandidates)
		{
			candidate.mCallKind = isTailCall ? cOutlinedTailCall : cOutlinedCall;
			candidate.mCallCost = 1;
		}
		outlined.mFrameKind = isTailCall ? cOutlinedTailCall : cOutlinedCall;
		outlined.mFrameCost = isTailCall ? 0 : 1;
		return true;
	}

	/// A call would write to the red zone.
	public override bool IsSafeToOutlineFrom(MachineFunction func, bool withLinkOnceODR) =>
		(!((X86FrameLowering)func.mFrameLowering).HasRedZone(func) || !((X86MachineFunctionInfo)func.mInfo).mUsesRedZone) &&
		(withLinkOnceODR || (func.mSource.mLinkage != .LinkOnceODR));

	protected override OutliningType GetTargetOutliningType(MachineInstr inst)
	{
		if (inst.IsTerminator)
			return .Legal;
		if (inst.IsCFIInstruction)
			return .Illegal;
		// The call changes both. Some instructions are made without the operands that their descriptions have.
		for (let register in MCRegister[?](X86.RSP, X86.RIP))
		{
			if (inst.ReadsRegister(register, inst.Func.mRegisterInfo) || ((register == X86.RSP) && inst.ModifiesRegister(register, inst.Func.mRegisterInfo)))
				return .Illegal;
			for (let other in inst.mDesc.mImplicitUses)
			{
				if (other == register)
					return .Illegal;
			}
			for (let other in inst.mDesc.mImplicitDefs)
			{
				if (other == register)
					return .Illegal;
			}
		}
		return .Legal;
	}

	public override void BuildOutlinedFrame(MachineBasicBlock block, OutlinedFunction outlined)
	{
		if (outlined.mFrameKind != cOutlinedTailCall)
			block.mFunc.Build(block, null, X86.RET64, null);
	}

	public override MachineInstr InsertOutlinedCall(MachineBasicBlock block, MachineInstr before, MachineFunction outlined, OutliningCandidate candidate) =>
		block.mFunc.Build(block, before, (candidate.mCallKind == cOutlinedTailCall) ? X86.TAILJMPd64 : X86.CALL64pcrel32, null).Add(.Global(outlined.mSource, 0));
}
