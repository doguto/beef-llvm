// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of X86TargetLowering::{supportSplitCSR,initializeSplitCSR,insertCopiesSplitCSR} in llvm/lib/Target/X86/X86ISelLowering.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	public override bool SupportsSplitCSR(MachineFunction func) => (func.mSource.mCallingConv == CallingConv.cCXXFastTLS) && func.mSource.HasFnAttribute(.NoUnwind);

	public override void InitializeSplitCSR(MachineBasicBlock entry)
	{
		if (mSubtarget.Is64Bit)
			((X86MachineFunctionInfo)entry.mFunc.mInfo).mIsSplitCSR = true;
	}

	public override void InsertCopiesSplitCSR(MachineBasicBlock entry, List<MachineBasicBlock> exits)
	{
		let func = entry.mFunc;
		let first = entry.mFirst;
		for (let register in ((X86RegisterInfo)func.mRegisterInfo).GetCalleeSavedRegsViaCopy(func))
		{
			// These functions do not unwind, so there is no need to say where the values are.
			let copy = func.mRegInfo.CreateVirtual(func.mRegisterInfo.GetRegClass(X86RegClass.GR64));
			entry.AddLiveIn(register);
			func.Build(entry, first, TargetOpcode.COPY, null).Def(copy).Reg(register);
			// Insert the copy-back instructions right before the terminator.
			for (let exit in exits)
				func.Build(exit, exit.FirstTerminator, TargetOpcode.COPY, null).Def(register).Reg(copy);
		}
	}
}
