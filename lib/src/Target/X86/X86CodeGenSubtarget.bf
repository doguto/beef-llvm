// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/lib/Target/X86/X86Subtarget.h that own the other parts of the target
using System;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// The parts of the target for functions with the same features.
class X86CodeGenSubtarget : TargetSubtargetInfo
{
	public readonly X86Subtarget mFeatures;
	readonly X86InstrInfo mInstrInfo ~ delete _;
	readonly X86FrameLowering mFrameLowering ~ delete _;
	X86Subtarget mOwnedFeatures ~ delete _;
	static RegisterBank[3] sRegBanks = .(new .("GPR"), new .("PSR"), new .("VECR")) ~ { for (let bank in _) delete bank; };

	public override uint8 MaxNopSize => mFeatures.Is16Bit ? 4 : (!mFeatures.HasNOPL && !mFeatures.Is64Bit) ? 1 : mFeatures.HasFast7ByteNOP ? 7 : mFeatures.HasFast15ByteNOP ? 15 :
		mFeatures.HasFast11ByteNOP ? 11 : 10;

	/// The features belong to the caller.
	public this(X86Subtarget features)
	{
		mFeatures = features;
		mInstrInfo = new .(features);
		mFrameLowering = new .(features);
	}

	/// With the features that the attributes of the function ask for.
	public this(IRFunction func, TargetMachine machine) : this(new X86Subtarget(func, null, machine, "x86_64-unknown-linux-gnu"))
	{
		mOwnedFeatures = mFeatures;
	}

	public override Span<RegisterBank> RegBanks => sRegBanks;
	public override TargetMachine TargetMachine => mFeatures.mTM;
	public override TargetInstrInfo InstrInfo => mInstrInfo;
	public override TargetRegisterInfo RegisterInfo => X86MCTargetDesc.RegisterInfo;
	public override TargetFrameLowering FrameLowering => mFrameLowering;
	public override uint64 PrefFunctionAlign => 16;
	public override uint64 GetPrefLoopAlign(MachineLoop loop)
	{
		if ((CodeGenTuning.sInnermostLoopAlignment != null) && loop.IsInnermost)
			return 1UL << CodeGenTuning.sInnermostLoopAlignment.Value;
		return CodeGenTuning.sLoopAlignment ?? 16;
	}
	public override MCSchedModel SchedModel => X86SchedModels.Get(mFeatures.mSchedModel);
	public override bool HoldsSchedPredicate(int condition, MachineInstr inst) => X86SchedPredicates.Holds(condition, inst);
	public override bool CanFuse(MachineInstr first, MachineInstr branch) => X86MacroFusion.CanFuse(mFeatures, first, branch);
	public override TargetRegisterClass LargestIntClass => X86MCTargetDesc.RegisterInfo.GetRegClass(X86RegClass.GR64);
	public override MachineFunctionInfo CreateFunctionInfo(MachineFunction func) => new X86MachineFunctionInfo();
	public override MachineBasicBlock EmitInstrWithCustomInserter(MachineInstr inst, MachineBasicBlock block) => X86CustomInserter(mFeatures, inst, block).Run();
}
