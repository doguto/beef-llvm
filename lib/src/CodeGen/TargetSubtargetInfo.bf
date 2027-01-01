// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/{TargetSubtargetInfo,TargetFrameLowering}.h and llvm/lib/CodeGen/TargetFrameLoweringImpl.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// What a function is compiled for: the parts of the target, which know the features of the processor.
abstract class TargetSubtargetInfo
{
	/// The longest instruction without effect that the processor decodes fast.
	public virtual uint8 MaxNopSize => 15;
	public abstract TargetMachine TargetMachine { get; }
	public abstract TargetInstrInfo InstrInfo { get; }
	public abstract TargetRegisterInfo RegisterInfo { get; }
	public abstract TargetFrameLowering FrameLowering { get; }
	/// Of functions, unless the attributes ask for more.
	public virtual uint64 MinFunctionAlign => 1;
	public virtual uint64 PrefFunctionAlign => 1;
	public virtual uint64 GetPrefLoopAlign(MachineLoop loop) => 1;
	/// The information of the target about a function, which the function deletes.
	public virtual MachineFunctionInfo CreateFunctionInfo(MachineFunction func) => null;
	public virtual bool EnableSubRegLiveness => false;
	public virtual bool EnableEarlyIfConversion => false;
	/// Of the processor to optimize for.
	public virtual MCSchedModel SchedModel => .sDefault;
	/// Whether a condition of the scheduling model holds for an instruction.
	public virtual bool HoldsSchedPredicate(int condition, MachineInstr inst) => Runtime.FatalError("the scheduling model has no conditions");
	/// Whether the processor may run a branch together with the instruction in front of it. That may be null, to ask whether there is any.
	public virtual bool CanFuse(MachineInstr first, MachineInstr branch) => false;
	/// The registers for the largest legal integers, or null.
	public virtual TargetRegisterClass LargestIntClass => null;
	/// Classes whose registers the aggressive renaming before the scheduling after register allocation only changes on the critical path.
	public virtual void AddCriticalPathClasses(List<TargetRegisterClass> classes) { }
	// For GlobalISel. Null if the target does not support it.
	public virtual RegisterBankInfo RegBankInfo => null;
	public virtual LegalizerInfo LegalizerInfo => null;
	public virtual TargetLowering TargetLowering => null;
	public virtual CallLowering CallLowering => null;
	public virtual InstructionSelector InstructionSelector => null;
	/// The target flags for a reference to a function that is not called.
	public virtual int32 ClassifyGlobalFunctionReference(GlobalValue global) => 0;
	/// Called when all blocks have been selected.
	public virtual void FinalizeLowering(MachineFunction func) => func.mRegInfo.FreezeReservedRegs();
	/// Replaces an instruction that has the flag UsesCustomInserter, and returns the block to go on in: the one it was in, or a new one with the
	/// instructions that followed. Returns null if there is no code for that yet.
	public virtual MachineBasicBlock EmitInstrWithCustomInserter(MachineInstr inst, MachineBasicBlock block) => null;
}

/// Information about a function that only the target understands.
abstract class MachineFunctionInfo
{
	/// Reads or writes the parts that machine IR files have.
	public virtual void MapYaml(BeefLLVM.Support.YamlIO io)
	{
	}
}
