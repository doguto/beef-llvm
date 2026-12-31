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
	public abstract TargetMachine TargetMachine { get; }
	public abstract TargetInstrInfo InstrInfo { get; }
	public abstract TargetRegisterInfo RegisterInfo { get; }
	public abstract TargetFrameLowering FrameLowering { get; }
	/// Of functions, unless the attributes ask for more.
	public virtual uint64 MinFunctionAlign => 1;
	public virtual uint64 PrefFunctionAlign => 1;
	/// The information of the target about a function, which the function deletes.
	public virtual MachineFunctionInfo CreateFunctionInfo(MachineFunction func) => null;
	public virtual bool EnableSubRegLiveness => false;
	/// For GlobalISel.
	public virtual Span<RegisterBank> RegBanks => .();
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

/// How the target lays out stack frames.
abstract class TargetFrameLowering
{
	/// Of the stack pointer on entry to a function.
	public readonly uint64 mStackAlign;
	/// What the stack pointer must have at any time.
	public readonly uint64 mTransientStackAlign;
	/// Where the local area starts relative to the stack pointer on entry.
	public readonly int mLocalAreaOffset;
	public readonly bool mIsStackRealignable = true;

	public this(uint64 stackAlign, int localAreaOffset, uint64 transientStackAlign = 1, bool isStackRealignable = true)
	{
		mStackAlign = stackAlign;
		mTransientStackAlign = transientStackAlign;
		mLocalAreaOffset = localAreaOffset;
		mIsStackRealignable = isStackRealignable;
	}

	public uint64 TransientStackAlign => mTransientStackAlign;
	/// Whether the function needs a frame pointer.
	public bool HasFP(MachineFunction func) => HasFPImpl(func);
	protected abstract bool HasFPImpl(MachineFunction func);
	/// Whether the prologue makes room for the arguments of all calls.
	public virtual bool HasReservedCallFrame(MachineFunction func) => !HasFP(func);
	public virtual bool CanSimplifyCallFramePseudos(MachineFunction func) => HasReservedCallFrame(func) || HasFP(func);
	public virtual bool NeedsFrameIndexResolution(MachineFunction func) => func.mFrame.HasObjects;
}
