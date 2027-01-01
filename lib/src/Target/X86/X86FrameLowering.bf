// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FrameLowering.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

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

	/// Whether the 128 bytes below the stack pointer belong to the function.
	public bool HasRedZone(MachineFunction func) => (func.mSource.mCallingConv != CallingConv.cWin64) && !func.mSource.HasFnAttribute(.NoRedZone);

	public override int64? GetDwarfFrameBaseCFA(MachineFunction func)
	{
		if ((func.mRegisterInfo.GetFrameRegister(func) != InitialCFARegister) || !Info(func).mHasCFIAdjustCfa)
			return null;
		return -(int64)func.mFrame.mStackSize - InitialCFAOffset;
	}
	public override int64 InitialCFAOffset => X86RegisterInfo.cSlotSize;
	public override MCRegister InitialCFARegister => X86.RSP;

	public static bool HasInlineStackProbe(MachineFunction func) =>
		!func.mSource.HasFnAttribute("no-stack-arg-probe") && (func.mSource.GetFnAttribute("probe-stack")?.mString == "inline-asm");

	/// The function that touches the pages of large frames, or an empty name.
	public static StringView GetStackProbeSymbol(MachineFunction func) =>
		HasInlineStackProbe(func) ? "" : (func.mSource.GetFnAttribute("probe-stack")?.mString ?? "");

	public static uint64 GetStackProbeSize(MachineFunction func)
	{
		let attribute = func.mSource.GetFnAttribute("stack-probe-size");
		if ((attribute != null) && (uint64.Parse(attribute.mString) case .Ok(let size)))
			return size;
		return 4096;
	}

	/// The alignment of the stack pointer after a prologue that aligns it.
	public uint64 CalculateMaxStackAlign(MachineFunction func)
	{
		let align = func.mFrame.mMaxAlign;
		if (!func.mSource.HasFnAttribute("stackrealign"))
			return align;
		return Math.Max(align, func.mFrame.mHasCalls ? mStackAlign : (uint64)X86RegisterInfo.cSlotSize);
	}

	public override void DetermineCalleeSaves(MachineFunction func, BitVector saved)
	{
		base.DetermineCalleeSaves(func, saved);
		if (func.mRegisterInfo.HasBasePointer(func))
			saved.Add(X86RegisterInfo.cBasePointer);
	}

	/// Address of an object relative to the stack pointer of the frame, or to the one on entry with adjustment 0.
	public static int64 GetFrameIndexReferenceSP(MachineFunction func, int index, int64 adjustment) =>
		func.mFrame[index].mOffset + X86RegisterInfo.cSlotSize + adjustment;

	public override int64 GetFrameIndexReference(MachineFunction func, int index, out MCRegister register)
	{
		let registerInfo = func.mRegisterInfo;
		let isRealigned = registerInfo.HasStackRealignment(func);
		let hasBasePointer = registerInfo.HasBasePointer(func);
		// The distance to fixed objects is only known from the frame pointer, that to the others from the aligned stack pointer.
		if (hasBasePointer || isRealigned)
			register = MachineFrameInfo.IsFixedIndex(index) ? X86RegisterInfo.cFramePointer :
				hasBasePointer ? X86RegisterInfo.cBasePointer : X86RegisterInfo.cStackPointer;
		else
			register = registerInfo.GetFrameRegister(func);
		var offset = func.mFrame[index].mOffset - mLocalAreaOffset;
		// x86_intrcc: there is no return address below the arguments.
		if ((func.mSource.mCallingConv == 83) && (offset >= 0))
			offset += mLocalAreaOffset;
		if (register == X86RegisterInfo.cFramePointer)
		{
			// Skip the saved frame pointer, and the space for the arguments of tail calls.
			offset += X86RegisterInfo.cSlotSize;
			return offset - Math.Min(Info(func).mTailCallReturnAddressDelta, 0);
		}
		return offset + (int64)func.mFrame.mStackSize;
	}

	public override int64 GetFrameIndexReferencePreferSP(MachineFunction func, int index, out MCRegister register)
	{
		// With a realigned stack, only objects that are not fixed have a known distance to the stack pointer. If the stack pointer moves for calls, the
		// distance depends on where in the function it is asked for.
		if ((MachineFrameInfo.IsFixedIndex(index) && func.mRegisterInfo.HasStackRealignment(func)) || !HasReservedCallFrame(func))
			return GetFrameIndexReference(func, index, out register);
		register = X86RegisterInfo.cStackPointer;
		return GetFrameIndexReferenceSP(func, index, (.)func.mFrame.mStackSize);
	}

	/// Objects that are used often for their size go to the stack pointer, where offsets are small.
	public override void OrderFrameObjects(MachineFunction func, List<int32> objects)
	{
		if (objects.IsEmpty)
			return;
		let frame = func.mFrame;
		let uses = scope uint32[frame.IndexEnd];
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.IsDebugInstr)
					continue;
				for (int i < inst.NumOperands)
				{
					if (inst[i].IsFrameIndex && (inst[i].Index >= 0) && (inst[i].Index < frame.IndexEnd))
						uses[inst[i].Index]++;
				}
			}
		}
		// Sizes have 32 bits here, so that of a huge object can be 0, too.
		uint64 Size(int32 index) => ((uint32)frame[index].mSize == 0) ? 4 : (uint32)frame[index].mSize;
		// The order has to be the same for objects that are equal, hence the index. They are in ascending order.
		objects.Sort(scope (left, right) =>
			{
				let leftDensity = (uint64)uses[left] * Size(right);
				let rightDensity = (uint64)uses[right] * Size(left);
				if (leftDensity != rightDensity)
					return leftDensity <=> rightDensity;
				let order = frame[left].mAlign <=> frame[right].mAlign;
				return (order != 0) ? order : left <=> right;
			});
		// Addresses relative to the frame pointer are small at the other end.
		if (!func.mRegisterInfo.HasStackRealignment(func) && HasFP(func))
			GraphUtils.Reverse(objects);
	}

	public override void ProcessBeforeFrameFinalized(MachineFunction func)
	{
		func.mHasWinCFI = false;
		// Larger offsets need a register, which may have to be freed.
		if (func.mFrame.EstimateStackSize(func) > int32.MaxValue)
			func.mFrame.mScavengingSlots.Add((.)func.mFrame.CreateObject(8, 8));
	}

	public override void ProcessBeforeFrameIndicesReplaced(MachineFunction func)
	{
		if (Info(func).mStackPointerSave == null)
			return;
		Info(func).mStackPointerSave.Erase();
		Info(func).mStackPointerSave = null;
	}

	public override bool CanUseAsPrologue(MachineBasicBlock block)
	{
		if (!block.IsLiveIn(X86.EFLAGS))
			return true;
		// Probes and the alignment of the stack pointer change the flags.
		return !HasInlineStackProbe(block.mFunc) && GetStackProbeSymbol(block.mFunc).IsEmpty &&
			!block.mFunc.mRegisterInfo.HasStackRealignment(block.mFunc) && !Info(block.mFunc).mHasSwiftAsyncContext;
	}
	public override bool CanUseAsEpilogue(MachineBasicBlock block) =>
		!Info(block.mFunc).mHasSwiftAsyncContext || !X86FrameBuilder.NeedsFlags(block);
	public override bool EnablesShrinkWrapping(MachineFunction func) =>
		(func.mSource.mCallingConv != 11) && !func.mSource.HasFnAttribute("split-stack");
}
