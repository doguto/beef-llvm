// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/TargetFrameLowering.h and llvm/lib/CodeGen/TargetFrameLoweringImpl.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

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
	/// Naked functions have no prologue that could set it up.
	public bool HasFP(MachineFunction func) => !func.mSource.HasFnAttribute(.Naked) && HasFPImpl(func);
	protected abstract bool HasFPImpl(MachineFunction func);
	/// Whether the prologue makes room for the arguments of all calls.
	public virtual bool HasReservedCallFrame(MachineFunction func) => !HasFP(func);
	public virtual bool CanSimplifyCallFramePseudos(MachineFunction func) => HasReservedCallFrame(func) || HasFP(func);
	public virtual bool NeedsFrameIndexResolution(MachineFunction func) => func.mFrame.HasObjects;

	/// Tells where all registers are that the prologue saved, for a block that the unwinder sees on its own.
	public virtual void EmitFullCFA(MachineBasicBlock block, MachineInstr before) => CodeGenError.Fatal("the target has no unwind information for sections of blocks");

	/// The canonical frame address on entry to a function is this far from a register.
	/// Where the frame base of the debugger is relative to the CFA, or null if it is the frame register.
	public virtual int64? GetDwarfFrameBaseCFA(MachineFunction func) => null;
	public abstract int64 InitialCFAOffset { get; }
	public abstract MCRegister InitialCFARegister { get; }

	/// What saves registers around calls and inline assembly that destroy frame or base pointer.
	public virtual void SpillFramePointers(MachineFunction func)
	{
	}

	/// Adds the registers that the prologue must save.
	public virtual void DetermineCalleeSaves(MachineFunction func, BitVector saved)
	{
		let source = func.mSource;
		saved.Resize(func.mRegisterInfo.NumRegisters);
		// With register allocation across functions, callers save what they need, except for what the function may have to restore to return.
		let registers = (func.TargetMachine.mOptions.mEnableIPRA && RegisterUsageInfo.IsSafeWithoutSaving(source)) ?
			func.mRegisterInfo.GetIPRACalleeSavedRegs(func) : func.mRegInfo.CalleeSavedRegs;
		if (source.HasFnAttribute(.Naked))
			return;
		// Such a function neither returns nor is unwound.
		if (source.HasFnAttribute(.NoReturn) && source.HasFnAttribute(.NoUnwind) && !source.HasFnAttribute(.UWTable) && EnablesCalleeSaveSkip(func))
			return;
		for (let register in registers)
		{
			if (func.mCallsUnwindInit || func.mRegInfo.IsPhysRegModified(register))
				saved.Add(register);
		}
	}
	public virtual bool EnablesCalleeSaveSkip(MachineFunction func) => false;

	/// Gives saved registers their places in the frame. The target can remove registers that it saves another way.
	public abstract void AssignCalleeSavedSpillSlots(MachineFunction func, List<CalleeSavedInfo> saved);
	public abstract void SpillCalleeSavedRegisters(MachineBasicBlock block, MachineInstr before, List<CalleeSavedInfo> saved);
	public abstract void RestoreCalleeSavedRegisters(MachineBasicBlock block, MachineInstr before, List<CalleeSavedInfo> saved);

	/// Before the objects in the frame get their places.
	public virtual void ProcessBeforeFrameFinalized(MachineFunction func)
	{
	}
	public virtual void ProcessBeforeFrameIndicesReplaced(MachineFunction func)
	{
	}
	/// Sorts objects for their places in the frame.
	public virtual void OrderFrameObjects(MachineFunction func, List<int32> objects)
	{
	}

	public abstract void EmitPrologue(MachineFunction func, MachineBasicBlock block);
	public abstract void EmitEpilogue(MachineFunction func, MachineBasicBlock block);
	/// Adds code that gets more stack if there is not enough for the function.
	public virtual void AdjustForSegmentedStacks(MachineFunction func, MachineBasicBlock prologue)
	{
	}
	/// The same for the runtime system of Erlang.
	public virtual void AdjustForHiPEPrologue(MachineFunction func, MachineBasicBlock prologue)
	{
	}
	/// Touches the pages of a large frame in the prologue if the function wants that.
	public virtual void InlineStackProbe(MachineFunction func, MachineBasicBlock prologue)
	{
	}
	public abstract void EmitZeroCallUsedRegs(BitVector registers, MachineBasicBlock block);

	/// Replaces an instruction that sets up or destroys the frame of a call. Returns the one after it.
	public abstract MachineInstr EliminateCallFramePseudo(MachineFunction func, MachineBasicBlock block, MachineInstr inst);

	/// Address of an object as register and offset.
	public abstract int64 GetFrameIndexReference(MachineFunction func, int index, out MCRegister register);

	/// The same, but relative to the stack pointer where that is possible.
	public virtual int64 GetFrameIndexReferencePreferSP(MachineFunction func, int index, out MCRegister register, bool ignoresUpdates = false) =>
		GetFrameIndexReference(func, index, out register);

	/// Where a funclet has the address of the frame of the function that it belongs to.
	public virtual uint64 GetWinEHParentFrameOffset(MachineFunction func) => Runtime.FatalError("funclets for this target are not supported");

	/// Whether prologue and epilogue can be in other blocks than the first one and those that return.
	public virtual bool EnablesShrinkWrapping(MachineFunction func) => false;
	public virtual bool CanUseAsPrologue(MachineBasicBlock block) => true;
	public virtual bool CanUseAsEpilogue(MachineBasicBlock block) => true;

	/// The change of the stack pointer for the frame of a call.
	public int AlignSPAdjust(int amount) =>
		(amount < 0) ? -(int)MathExtras.AlignTo((.)-amount, mStackAlign) : (int)MathExtras.AlignTo((.)amount, mStackAlign);
}
