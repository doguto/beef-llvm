// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/lib/Target/X86/X86Subtarget.h that own the other parts of the target
using System;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

/// The parts of the target for functions with the same features.
class X86CodeGenSubtarget : TargetSubtargetInfo
{
	public readonly X86Subtarget mFeatures;
	readonly X86InstrInfo mInstrInfo ~ delete _;
	readonly X86FrameLowering mFrameLowering ~ delete _;

	/// The features belong to the caller.
	public this(X86Subtarget features)
	{
		mFeatures = features;
		mInstrInfo = new .(features);
		mFrameLowering = new .(features);
	}

	public override TargetMachine TargetMachine => mFeatures.mTM;
	public override TargetInstrInfo InstrInfo => mInstrInfo;
	public override TargetRegisterInfo RegisterInfo => X86MCTargetDesc.RegisterInfo;
	public override TargetFrameLowering FrameLowering => mFrameLowering;
	public override uint64 PrefFunctionAlign => 16;
	public override MachineFunctionInfo CreateFunctionInfo(MachineFunction func) => new X86MachineFunctionInfo();
}
