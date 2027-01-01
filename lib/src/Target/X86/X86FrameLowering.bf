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

/// Stack frames of the System V ABIs.
class X86FrameLowering : TargetFrameLowering
{
	public readonly X86Subtarget mSubtarget;

	public readonly bool mIs64Bit;
	/// Whether the stack pointer is rsp.
	public readonly bool mHas64BitPointers;
	/// Whether prologues and epilogues must look like the unwinder of 64-bit Windows wants them.
	public readonly bool mUsesWindowsCFI;
	public readonly int mSlotSize;
	public readonly MCRegister mStackPointer;
	public readonly MCRegister mFramePointer;
	public readonly MCRegister mBasePointer;

	public this(X86Subtarget subtarget) : base(subtarget.StackAlignment, subtarget.Is64Bit ? -8 : -4)
	{
		mSubtarget = subtarget;
		let registers = X86MCTargetDesc.GetRegisterInfo(subtarget.Width);
		mIs64Bit = subtarget.Is64Bit;
		mHas64BitPointers = subtarget.IsTarget64BitLP64;
		mUsesWindowsCFI = subtarget.Is64Bit && subtarget.IsTargetCOFF && ((subtarget.mTM == null) || (subtarget.mTM.mOptions.mExceptionModel == .WinEH));
		mSlotSize = registers.mSlotSize;
		mStackPointer = registers.mStackPointer;
		mFramePointer = registers.mFramePointer;
		mBasePointer = registers.mBasePointer;
	}

	/// What does the same as an instruction for 64-bit pointers does with the pointers and stack slots of the target.
	public int Adapt(int opcode)
	{
		if (mHas64BitPointers)
			return opcode;
		switch (opcode)
		{
		case X86.ADD64ri32: return X86.ADD32ri;
		case X86.SUB64ri32: return X86.SUB32ri;
		case X86.AND64ri32: return X86.AND32ri;
		case X86.ADD64rr: return X86.ADD32rr;
		case X86.SUB64rr: return X86.SUB32rr;
		case X86.CMP64rr: return X86.CMP32rr;
		case X86.MOV64rr: return X86.MOV32rr;
		case X86.LEA64r: return X86.LEA32r;
		}
		if (mIs64Bit)
			return opcode;
		switch (opcode)
		{
		case X86.PUSH64r: return X86.PUSH32r;
		case X86.POP64r: return X86.POP32r;
		case X86.PUSH64rmm: return X86.PUSH32rmm;
		case X86.PUSH64i32: return X86.PUSH32i;
		case X86.MOV64mi32: return X86.MOV32mi;
		case X86.MOV64mr: return X86.MOV32mr;
		case X86.MOV64rm: return X86.MOV32rm;
		case X86.CALL64pcrel32: return X86.CALLpcrel32;
		default: return opcode;
		}
	}

	static X86MachineFunctionInfo Info(MachineFunction func) => (X86MachineFunctionInfo)func.mInfo;

	public bool NeedsDwarfCFI(MachineFunction func) => !mUsesWindowsCFI && func.NeedsFrameMoves;

	/// The offset between stack and frame pointer in a frame for the unwinder of Windows, where size bytes are allocated after the pushes.
	// Win64 ABI has a less restrictive limitation of 240; 128 works equally well and might require smaller successive adjustments. UWOP_SET_FPREG needs
	// 16-byte alignment.
	static int64 CalculateSetFPReg(int64 size) => Math.Min(size, 128) & -16;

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
			func.mCallsEHReturn || frame.mHasStackMap || frame.mHasPatchPoint ||
			(mUsesWindowsCFI && frame.mHasCopyImplyingStackAdjustment);
	}

	public override bool HasReservedCallFrame(MachineFunction func) =>
		!func.mFrame.mHasVariableSizedObjects && !Info(func).mHasPushSequences && !Info(func).mHasPreallocatedCall;

	public override bool CanSimplifyCallFramePseudos(MachineFunction func) =>
		HasReservedCallFrame(func) || Info(func).mHasPreallocatedCall || (HasFP(func) && !func.mRegisterInfo.HasStackRealignment(func)) ||
			func.mRegisterInfo.HasBasePointer(func);

	public override bool NeedsFrameIndexResolution(MachineFunction func) => func.mFrame.HasObjects || Info(func).mHasPushSequences;

	/// Whether the 128 bytes below the stack pointer belong to the function.
	public bool HasRedZone(MachineFunction func) => mIs64Bit && !mSubtarget.IsCallingConvWin64(func.mSource.mCallingConv) && !func.mSource.HasFnAttribute(.NoRedZone);

	public override int64 InitialCFAOffset => mSlotSize;
	public override MCRegister InitialCFARegister => mHas64BitPointers ? X86.RSP : X86.ESP;
	public override int64? GetDwarfFrameBaseCFA(MachineFunction func)
	{
		if ((func.mRegisterInfo.GetFrameRegister(func) != InitialCFARegister) || !Info(func).mHasCFIAdjustCfa)
			return null;
		return -(int64)func.mFrame.mStackSize - InitialCFAOffset;
	}

	/// Windows has its own mechanism.
	public static bool HasInlineStackProbe(MachineFunction func) => !((X86FrameLowering)func.mFrameLowering).mSubtarget.IsOSWindows && !((X86FrameLowering)func.mFrameLowering).mSubtarget.IsTargetUEFI &&
		!func.mSource.HasFnAttribute("no-stack-arg-probe") && (func.mSource.GetFnAttribute("probe-stack")?.mString == "inline-asm");

	/// The function that touches the pages of large frames, or an empty name.
	public static StringView GetStackProbeSymbol(MachineFunction func)
	{
		if (HasInlineStackProbe(func))
			return "";
		// If the function specifically requests stack probes, emit them.
		let attribute = func.mSource.GetFnAttribute("probe-stack");
		if (attribute != null)
			return attribute.mString;
		// Generally, if we aren't on Windows, the platform ABI does not include support for stack probes, so don't emit them.
		let subtarget = ((X86FrameLowering)func.mFrameLowering).mSubtarget;
		if ((!subtarget.IsOSWindows && !subtarget.IsTargetUEFI) || subtarget.IsTargetMachO || func.mSource.HasFnAttribute("no-stack-arg-probe"))
			return "";
		if (subtarget.Is64Bit)
			return subtarget.IsTargetCygMing ? "___chkstk_ms" : "__chkstk";
		return subtarget.IsTargetCygMing ? "_alloca" : "_chkstk";
	}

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
		var align = func.mFrame.mMaxAlign;
		let realigns = func.mSource.HasFnAttribute("stackrealign");
		if (realigns)
			align = Math.Max(align, func.mFrame.mHasCalls ? mStackAlign : (uint64)mSlotSize);
		// The processor only aligns the stack pointer for interrupts in 64-bit mode. Without the attribute, 16 bytes are enough for everything.
		if (!mIs64Bit && (func.mSource.mCallingConv == cInterruptHandler))
			return realigns ? Math.Max(align, 16) : 16;
		return align;
	}

	public override void DetermineCalleeSaves(MachineFunction func, BitVector saved)
	{
		base.DetermineCalleeSaves(func, saved);
		if (func.mRegisterInfo.HasBasePointer(func))
			saved.Add(ForSlot(mBasePointer));
	}

	/// Address of an object relative to the stack pointer of the frame, or to the one on entry with adjustment 0.
	public int64 GetFrameIndexReferenceSP(MachineFunction func, int index, int64 adjustment) =>
		func.mFrame[index].mOffset + mSlotSize + adjustment;

	public override int64 GetFrameIndexReference(MachineFunction func, int index, out MCRegister register)
	{
		let registerInfo = func.mRegisterInfo;
		let isRealigned = registerInfo.HasStackRealignment(func);
		let hasBasePointer = registerInfo.HasBasePointer(func);
		// The distance to fixed objects is only known from the frame pointer, that to the others from the aligned stack pointer.
		if (hasBasePointer || isRealigned)
			register = MachineFrameInfo.IsFixedIndex(index) ? mFramePointer :
				hasBasePointer ? mBasePointer : mStackPointer;
		else
			register = registerInfo.GetFrameRegister(func);
		var offset = func.mFrame[index].mOffset - mLocalAreaOffset;
		// x86_intrcc: there is no return address below the arguments.
		if ((func.mSource.mCallingConv == 83) && (offset >= 0))
			offset += mLocalAreaOffset;
		int64 framePointerDelta = 0;
		if (mUsesWindowsCFI)
		{
			var frameSize = (int64)func.mFrame.mStackSize - mSlotSize;
			// If required, include space for extra hidden slot for stashing base pointer.
			if (Info(func).mRestoreBasePointerOffset != 0)
				frameSize += mSlotSize;
			let setOffset = CalculateSetFPReg(frameSize - Info(func).CalleeSavedFrameSize);
			if ((index != 0) && (index == Info(func).mFrameAddressIndex))
				return -setOffset;
			// FPDelta is the offset from the "traditional" FP location of the old base pointer followed by return address and the location required by the
			// restricted Win64 prologue.
			framePointerDelta = frameSize - setOffset;
		}
		if (register == mFramePointer)
		{
			offset += framePointerDelta;
			// Skip the saved frame pointer, and the space for the arguments of tail calls.
			offset += mSlotSize;
			return offset - Math.Min(Info(func).mTailCallReturnAddressDelta, 0);
		}
		return offset + (int64)func.mFrame.mStackSize;
	}

	public override int64 GetFrameIndexReferencePreferSP(MachineFunction func, int index, out MCRegister register, bool ignoresUpdates = false)
	{
		// With a realigned stack, only objects that are not fixed have a known distance to the stack pointer. If the stack pointer moves for calls, the
		// distance depends on where in the function it is asked for.
		if ((MachineFrameInfo.IsFixedIndex(index) && func.mRegisterInfo.HasStackRealignment(func) && !mSubtarget.IsTargetWin64) ||
			(!ignoresUpdates && !HasReservedCallFrame(func)))
			return GetFrameIndexReference(func, index, out register);
		register = mStackPointer;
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
		if (mIs64Bit && (func.mFrame.EstimateStackSize(func) > int32.MaxValue))
			func.mFrame.mScavengingSlots.Add((.)func.mFrame.CreateObject(8, 8));
		// The format doesn't support misaligned stack adjustments.
		if (mUsesWindowsCFI)
			func.mFrame.EnsureMaxAlign((.)mSlotSize);
		if (mIs64Bit && func.mHasEHFunclets && (EHPersonality.Classify(func.mSource.Personality) == .MSVC_CXX))
			AdjustFrameForMsvcCxxEh(func);
	}

	public override void ProcessBeforeFrameIndicesReplaced(MachineFunction func)
	{
		if (!mIs64Bit && func.mHasEHFunclets)
			RestoreWinEHStackPointersInParent(func);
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
	public override bool CanUseAsEpilogue(MachineBasicBlock block)
	{
		// Win64 has strict requirements in terms of epilogue and we are not taking a chance at messing with them. I.e., unless this block is already an exit
		// block, we can't use it as an epilogue.
		if (mSubtarget.IsTargetWin64 && !block.mSuccessors.IsEmpty && !block.IsReturnBlock)
			return false;
		if (!Info(block.mFunc).mHasSwiftAsyncContext && CanUseLEAForSPInEpilogue(block.mFunc))
			return true;
		return !X86FrameBuilder.NeedsFlags(block);
	}
	/// Without a frame pointer, the unwinder of Windows only knows ADD instructions as part of an epilogue.
	public bool CanUseLEAForSPInEpilogue(MachineFunction func) => !mUsesWindowsCFI || HasFP(func);
	public override bool EnablesShrinkWrapping(MachineFunction func) =>
		// Windows with CFI has some limitations that make it impossible to use shrink-wrapping.
		!mUsesWindowsCFI && (func.mSource.mCallingConv != 11) && !func.mSource.HasFnAttribute("split-stack");
}
