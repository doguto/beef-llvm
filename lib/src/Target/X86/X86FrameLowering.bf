// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FrameLowering.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Stack frames of System V x86-64.
class X86FrameLowering : TargetFrameLowering
{
	public readonly X86Subtarget mSubtarget;

	public this(X86Subtarget subtarget) : base(subtarget.StackAlignment, -8)
	{
		mSubtarget = subtarget;
	}

	static X86MachineFunctionInfo Info(MachineFunction func) => (X86MachineFunctionInfo)func.mInfo;

	static StringView FramePointerAttribute(MachineFunction func) => func.mSource.GetFnAttribute("frame-pointer")?.mString ?? "none";

	/// Port of TargetOptions::DisableFramePointerElim: whether the attributes ask for a frame pointer.
	static bool WantsFramePointer(MachineFunction func)
	{
		switch (FramePointerAttribute(func))
		{
		case "all": return true;
		case "non-leaf", "non-leaf-no-reserve": return func.mFrame.mHasCalls;
		default: return false;
		}
	}

	/// Port of TargetOptions::FramePointerIsReserved: whether rbp must not hold anything else.
	public static bool IsFramePointerReserved(MachineFunction func)
	{
		switch (FramePointerAttribute(func))
		{
		case "all", "non-leaf", "reserved": return true;
		case "non-leaf-no-reserve": return func.mFrame.mHasCalls;
		default: return false;
		}
	}

	protected override bool HasFPImpl(MachineFunction func)
	{
		let frame = func.mFrame;
		let info = Info(func);
		return WantsFramePointer(func) || func.mRegisterInfo.HasStackRealignment(func) || frame.mHasVariableSizedObjects || frame.mIsFrameAddressTaken ||
			frame.mHasOpaqueSPAdjustment || info.mForceFramePointer || info.mHasPreallocatedCall || func.mCallsUnwindInit || func.mHasEHFunclets ||
			func.mCallsEHReturn || frame.mHasStackMap || frame.mHasPatchPoint;
	}

	public override bool HasReservedCallFrame(MachineFunction func) =>
		!func.mFrame.mHasVariableSizedObjects && !Info(func).mHasPushSequences && !Info(func).mHasPreallocatedCall;

	public override bool CanSimplifyCallFramePseudos(MachineFunction func) =>
		HasReservedCallFrame(func) || Info(func).mHasPreallocatedCall || (HasFP(func) && !func.mRegisterInfo.HasStackRealignment(func)) ||
			func.mRegisterInfo.HasBasePointer(func);

	public override bool NeedsFrameIndexResolution(MachineFunction func) => func.mFrame.HasObjects || Info(func).mHasPushSequences;
}
