// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FrameLowering.cpp: prologues, epilogues and call frames
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// Prologues look like this:
///     push rbp, mov rbp, rsp            if there is a frame pointer
///     push ...                          callee-saved general purpose registers
///     and rsp, -align                   if the frame is aligned more than the caller aligned the stack
///     sub rsp, size
///     mov rbx, rsp                      if there is a base pointer
///     .cfi_offset ...                   for the pushes
extension X86FrameLowering
{
	public int PushOpcode => !mIs64Bit ? X86.PUSH32r : mSubtarget.HasPPX ? X86.PUSHP64r : X86.PUSH64r;
	public int PopOpcode => !mIs64Bit ? X86.POP32r : mSubtarget.HasPPX ? X86.POPP64r : X86.POP64r;
	int Push2Opcode => mSubtarget.HasPPX ? X86.PUSH2P : X86.PUSH2;
	int Pop2Opcode => mSubtarget.HasPPX ? X86.POP2P : X86.POP2;

	const uint32 cInterruptHandler = 83;

	static bool IsGPR(MachineFunction func, MCRegister register) => func.mRegisterInfo.GetRegClass(X86RegClass.GR64).Contains(register) ||
		func.mRegisterInfo.GetRegClass(X86RegClass.GR32).Contains(register);
	/// The register for pushes and pops, also of 64-bit registers that hold 32-bit pointers.
	public MCRegister ForSlot(MCRegister register) => (mIs64Bit && !mHas64BitPointers) ? X86Operand.GetSubSuperRegister(register, 64) : register;

	// Callee-saved registers

	public override void AssignCalleeSavedSpillSlots(MachineFunction func, List<CalleeSavedInfo> saved)
	{
		let frame = func.mFrame;
		let info = Info(func);
		let registerInfo = func.mRegisterInfo;
		let tailCallDelta = info.mTailCallReturnAddressDelta;
		int offset = mLocalAreaOffset + tailCallDelta;
		// Tail calls move the return address to this area:
		//     arg, ..., return address, [moved arguments and return address]
		if (tailCallDelta < 0)
			frame.CreateFixedObject(-tailCallDelta, tailCallDelta - mSlotSize, true);
		// The frame pointer needs a slot if there are a base pointer and funclets.
		if (registerInfo.HasBasePointer(func) && func.mHasEHFunclets)
		{
			info.mSEHFramePointerSaveIndex = (.)frame.CreateObject((.)mSlotSize, (.)mSlotSize, true);
			info.mHasSEHFramePointerSave = true;
		}
		if (HasFP(func))
		{
			// The prologue pushes the frame pointer first.
			offset -= mSlotSize;
			frame.CreateFixedSpillObject(mSlotSize, offset);
			// The async context lives directly before the frame pointer, and we allocate a second slot to preserve stack alignment.
			if (info.mHasSwiftAsyncContext)
			{
				offset -= mSlotSize;
				frame.CreateFixedSpillObject(mSlotSize, offset);
				offset -= mSlotSize;
			}
			for (let entry in saved)
			{
				if (registerInfo.Overlap(entry.mRegister, mFramePointer))
				{
					saved.RemoveAt(@entry.Index);
					break;
				}
			}
		}
		// push2 needs an aligned stack pointer, which can take one more slot.
		int numForPush2 = 0;
		if (mSubtarget.HasPush2Pop2 && (mStackAlign >= 16))
		{
			int count = 0;
			for (let entry in saved)
			{
				if (IsGPR(func, entry.mRegister))
					count++;
			}
			let needsPadding = (offset % 16 != 0) && (count % 2 == 0);
			let usesPush2 = count > (needsPadding ? 2 : 1);
			info.mPadForPush2Pop2 = needsPadding && usesPush2;
			numForPush2 = usesPush2 ? count / 2 * 2 : 0;
			if (info.mPadForPush2Pop2)
			{
				offset -= mSlotSize;
				frame.CreateFixedSpillObject(mSlotSize, offset);
			}
		}
		int32 size = 0;
		for (int i = saved.Count - 1; i >= 0; i--)
		{
			var entry = ref saved[i];
			if (!IsGPR(func, entry.mRegister))
				continue;
			let candidates = info.mCandidatesForPush2Pop2;
			if ((candidates.Count < numForPush2) && ((offset % 16 == 0) || (candidates.Count % 2 != 0)))
				candidates.Add(entry.mRegister);
			offset -= mSlotSize;
			size += (.)mSlotSize;
			entry.mFrameIndex = (.)frame.CreateFixedSpillObject(mSlotSize, offset);
		}
		// The base pointer has a slot of its own if it has to be restored within the function.
		if (info.mRestoreBasePointerOffset != 0)
		{
			offset -= mSlotSize;
			size += (.)mSlotSize;
			frame.CreateFixedSpillObject(mSlotSize, offset);
			info.mRestoreBasePointerOffset = -size;
		}
		info.CalleeSavedFrameSize = size;
		int32 xmmSize = 0;
		frame.mCVBytesOfCalleeSavedRegisters = (.)size;
		for (int i = saved.Count - 1; i >= 0; i--)
		{
			var entry = ref saved[i];
			if (IsGPR(func, entry.mRegister))
				continue;
			let regClass = GetSaveClass(func, entry.mRegister);
			let align = (uint64)regClass.mSpillAlignment / 8;
			let bytes = regClass.mSpillSize / 8;
			offset = -(int)MathExtras.AlignTo((.)-offset, align) - bytes;
			entry.mFrameIndex = (.)frame.CreateFixedSpillObject(bytes, offset);
			frame.EnsureMaxAlign(align);
			// Save the start offset and size of XMM in stack frame for funclets.
			if (registerInfo.GetRegClass(X86RegClass.VR128).Contains(entry.mRegister))
			{
				info.mWinEHXMMSlots[entry.mFrameIndex] = xmmSize;
				xmmSize += (.)bytes;
			}
		}
	}

	/// The class to save a register with. That of mask registers depends on how much of them there is.
	TargetRegisterClass GetSaveClass(MachineFunction func, MCRegister register)
	{
		let registerInfo = func.mRegisterInfo;
		if (registerInfo.GetRegClass(X86RegClass.VK16).Contains(register))
			return registerInfo.GetMinimalClass(register, register, mSubtarget.HasBWI ? MVT.v64i1 : MVT.v16i1);
		return registerInfo.GetMinimalClass(register, register);
	}

	public override void SpillCalleeSavedRegisters(MachineBasicBlock block, MachineInstr before, List<CalleeSavedInfo> saved)
	{
		let func = block.mFunc;
		let info = Info(func);
		let regInfo = func.mRegInfo;
		// The caller saves EBX, EBP, ESI, EDI for 32-bit funclets, and there are no vector registers to save on Win32.
		if (block.mIsEHFuncletEntry && !mIs64Bit && mSubtarget.IsOSWindows)
			return;
		let builder = X86FrameBuilder(this, block, before, MachineBasicBlock.FindDebugLoc(before));
		if (info.mPadForPush2Pop2)
			builder.Build(X86.PUSH64r).Use(X86.RAX, .Undef).With(.FrameSetup);
		// Registers that hold something for the function, like the ones for arguments, are still needed after the push.
		RegState GetKill(MCRegister register)
		{
			if (regInfo.IsLiveIn(register))
				return .None;
			block.AddLiveIn(register);
			for (let alias in func.mRegisterInfo.Aliases(register))
			{
				if ((alias != register) && regInfo.IsLiveIn(alias))
					return .None;
			}
			return .Kill;
		}
		for (int i = saved.Count - 1; i >= 0; i--)
		{
			let register = saved[i].mRegister;
			if (!IsGPR(func, register))
				continue;
			if (info.mCandidatesForPush2Pop2.Contains(register))
			{
				i--;
				let second = saved[i].mRegister;
				builder.Build(Push2Opcode).Use(register, GetKill(register)).Use(second, GetKill(second)).With(.FrameSetup);
			}
			else
				builder.Build(PushOpcode).Use(register, GetKill(register)).With(.FrameSetup);
		}
		if (info.mRestoreBasePointerOffset != 0)
			builder.Build(X86.PUSH64r).Use(ForSlot(mBasePointer), .Kill).With(.FrameSetup);
		for (int i = saved.Count - 1; i >= 0; i--)
		{
			let register = saved[i].mRegister;
			if (IsGPR(func, register))
				continue;
			block.AddLiveIn(register);
			func.mInstrInfo.StoreRegToStackSlot(block, before, register, true, saved[i].mFrameIndex, GetSaveClass(func, register), .None, .FrameSetup);
		}
	}

	public override void RestoreCalleeSavedRegisters(MachineBasicBlock block, MachineInstr before, List<CalleeSavedInfo> saved)
	{
		if (saved.IsEmpty)
			return;
		let func = block.mFunc;
		let info = Info(func);
		if (IsFuncletReturn(before) && mSubtarget.IsOSWindows)
		{
			if (!mIs64Bit)
				return;
			// SEH except blocks do not form funclets. The epilogue code transforms these to normal jumps.
			if ((before.Opcode == X86.CATCHRET) && EHPersonality.Classify(func.mSource.Personality).IsAsynchronous)
				return;
		}
		let builder = X86FrameBuilder(this, block, before, MachineBasicBlock.FindDebugLoc(before));
		for (let entry in saved)
		{
			if (!IsGPR(func, entry.mRegister))
				func.mInstrInfo.LoadRegFromStackSlot(block, before, entry.mRegister, entry.mFrameIndex, GetSaveClass(func, entry.mRegister), .None, 0, .None);
		}
		if (info.mRestoreBasePointerOffset != 0)
			builder.Build(X86.POP64r).Def(ForSlot(mBasePointer)).With(.FrameDestroy);
		for (int i = 0; i < saved.Count; i++)
		{
			let register = saved[i].mRegister;
			if (!IsGPR(func, register))
				continue;
			if (info.mCandidatesForPush2Pop2.Contains(register))
			{
				i++;
				builder.Build(Pop2Opcode).Def(register).Def(saved[i].mRegister).With(.FrameDestroy);
			}
			else
				builder.Build(PopOpcode).Def(register).With(.FrameDestroy);
		}
		if (info.mPadForPush2Pop2)
			builder.Update(mSlotSize, true);
	}

	// Prologue

	static bool IsPush(MachineInstr inst)
	{
		if ((inst == null) || !inst.mFlags.HasFlag(.FrameSetup))
			return false;
		switch (inst.Opcode)
		{
		case X86.PUSH64r, X86.PUSHP64r, X86.PUSH2, X86.PUSH2P, X86.PUSH32r: return true;
		default: return false;
		}
	}

	public override void EmitPrologue(MachineFunction func, MachineBasicBlock block)
	{
		let frame = func.mFrame;
		let source = func.mSource;
		let info = Info(func);
		let registerInfo = func.mRegisterInfo;
		let align = CalculateMaxStackAlign(func);
		var stackSize = (int64)frame.mStackSize;
		let hasFP = HasFP(func);
		let isRealigned = registerInfo.HasStackRealignment(func);
		let needsCFI = NeedsDwarfCFI(func);
		let isFunclet = block.mIsEHFuncletEntry;
		// The instructions of Win64 also stand for the directives with the frames for debuggers of 32-bit Windows.
		let needsWinFPO = !isFunclet && mSubtarget.IsTargetWin32 && source.mModule.HasCodeViewFlag;
		let needsWinCFI = needsWinFPO || (mUsesWindowsCFI && AsmPrinter.NeedsUnwindTable(source));
		let personality = (source.Personality != null) ? EHPersonality.Classify(source.Personality) : EHPersonality.Unknown;
		let hasClrFunclets = func.mHasEHFunclets && (personality == .CoreCLR);
		let isClrFunclet = isFunclet && hasClrFunclets;
		// There is no location, so that debuggers find the end of the prologue at the first one.
		var builder = X86FrameBuilder(this, block, block.mFirst, null);

		// A register with the address of the arguments, if the frame is aligned and neither frame nor base pointer can be used for them.
		let save = info.mStackPointerSave;
		if (save != null)
		{
			let argumentBase = save[0].Reg.Physical;
			X86InstrInfo.AddRegOffset(builder.Build(X86.LEA64r).Def(argumentBase), mStackPointer, false, mSlotSize).With(.FrameSetup);
			if (needsCFI)
				builder.CFI(.DefCfa, argumentBase, 0, .FrameSetup);
			builder.Align(align);
			// A copy of the return address, below which the frame looks like any other.
			X86InstrInfo.AddRegOffset(builder.Build(X86.PUSH64rmm), argumentBase, false, -mSlotSize).With(.FrameSetup);
		}
		if (info.mHasSwiftAsyncContext && !mHas64BitPointers)
			CodeGenError.Fatal(scope $"'{func.mSource.Name}': frames with a context for asynchronous functions are only supported with 64-bit pointers");
		let tailCallReserve = (int64)-info.mTailCallReturnAddressDelta;
		if ((tailCallReserve != 0) && mUsesWindowsCFI)
			CodeGenError.Fatal("Can't handle guaranteed tail call under win64 yet");
		let probeSymbol = GetStackProbeSymbol(func);
		MachineInstr BuildSEH(int opcode)
		{
			func.mHasWinCFI = true;
			return builder.Build(opcode).With(.FrameSetup);
		}

		// The parameter with the frame of the function that the funclet belongs to.
		MCRegister establisher = 0;
		if (isFunclet)
			establisher = isClrFunclet ? (mHas64BitPointers ? X86.RCX : X86.ECX) : (mHas64BitPointers ? X86.RDX : X86.EDX);
		if (mUsesWindowsCFI && isFunclet && !isClrFunclet)
		{
			// Immediately spill establisher into the home slot. The runtime cares about this.
			X86InstrInfo.AddRegOffset(builder.Build(mHas64BitPointers ? X86.MOV64mr : X86.MOV32mr), mStackPointer, true, 16).Use(establisher).With(.FrameSetup);
			block.AddLiveIn(establisher);
		}

		// A bit of the saved frame pointer says that there is a context for asynchronous functions in the frame.
		if (hasFP && info.mHasSwiftAsyncContext && !func.TargetMachine.mOptions.mNeverMarksSwiftAsyncFrames)
			builder.Build(X86.BTS64ri8).Def(mFramePointer).Use(mFramePointer).Imm(60).With(.FrameSetup);

		// The processor aligns the stack for interrupt handlers, and pushes an error code for some.
		if (mIs64Bit && (source.mCallingConv == cInterruptHandler) && (source.mArgs.Count == 2))
		{
			stackSize += 8;
			frame.mStackSize = (.)stackSize;
			builder.Build(X86.PUSH64r).Use(X86.RAX, .Undef).With(.FrameSetup);
		}
		// Leaf functions can use the red zone.
		if (HasRedZone(func) && !isRealigned && !frame.mHasVariableSizedObjects && !frame.mAdjustsStack && probeSymbol.IsEmpty &&
			!frame.mHasCopyImplyingStackAdjustment)
		{
			let minimum = info.CalleeSavedFrameSize + tailCallReserve + (hasFP ? mSlotSize : 0);
			info.mUsesRedZone = (minimum > 0) || (stackSize > 0);
			stackSize = Math.Max(minimum, stackSize - 128);
			frame.mStackSize = (.)stackSize;
		}
		if (tailCallReserve != 0)
			builder.Adjust(-tailCallReserve, false).With(.FrameSetup);

		// What is left to allocate after the pushes.
		var size = stackSize - info.CalleeSavedFrameSize - tailCallReserve;
		if (hasFP)
		{
			size -= mSlotSize;
			// The alignment comes after the pushes.
			if (isRealigned && !mUsesWindowsCFI)
				size = (.)MathExtras.AlignTo((.)size, align);
			builder.Build(PushOpcode).Use(ForSlot(mFramePointer), .Kill).With(.FrameSetup);
			if (needsCFI && (save == null))
			{
				builder.CFIOffset(.DefCfaOffset, 2 * mSlotSize + tailCallReserve, .FrameSetup);
				builder.CFI(.Offset, mFramePointer, -2 * mSlotSize - tailCallReserve, .FrameSetup);
			}
			if (needsWinCFI)
				BuildSEH(X86.SEH_PushReg).Imm(mFramePointer);
			if (isFunclet)
			{
			}
			else if (info.mHasSwiftAsyncContext)
			{
				// Before we update the live frame pointer we have to ensure there's a
				// valid (or null) asynchronous context in its slot just before FP in
				// the frame record, so store it now.
				bool hasContext = false;
				for (let argument in source.mArgs)
					hasContext |= argument.HasAttribute(.SwiftAsync);
				if (hasContext)
				{
					// We have an initial context in r14, store it just before the frame pointer.
					block.AddLiveIn(X86.R14);
					builder.Build(X86.PUSH64r).Use(X86.R14).With(.FrameSetup);
				}
				else
					// No initial context, store null so that there's no pointer that could be misused.
					builder.Build(X86.PUSH64i32).Imm(0).With(.FrameSetup);
				X86InstrInfo.AddRegOffset(builder.Build(X86.LEA64r).Def(mFramePointer), mStackPointer, false, 8).With(.FrameSetup);
				builder.Build(X86.SUB64ri32).Def(mStackPointer).Use(mStackPointer).Imm(8).With(.FrameSetup);
			}
			else if (!mUsesWindowsCFI)
				builder.Build(X86.MOV64rr).Def(mFramePointer).Use(mStackPointer).With(.FrameSetup);
			if (needsCFI && !isFunclet)
			{
				if (save != null)
					builder.CFIFramePointerSaved(mFramePointer);
				else
					builder.CFI(.DefCfaRegister, mFramePointer, 0, .FrameSetup);
			}
			if (needsWinFPO)
				BuildSEH(X86.SEH_SetFrame).Imm(mFramePointer).Imm(0);
		}
		if (!isFunclet)
			frame.mOffsetAdjustment = -((hasFP && isRealigned) ? size : stackSize);
		// Funclets only allocate enough space for outgoing calls.
		let parentSize = size;
		if (isFunclet)
			size = (.)GetWinEHFuncletFrameSize(func);

		// The pushes are there already.
		bool hasPushed = false;
		var cfaOffset = 2 * mSlotSize;
		while (IsPush(builder.mPlace))
		{
			hasPushed = true;
			let push = builder.mPlace;
			let opcode = push.Opcode;
			builder.mPlace = builder.mPlace.NextBundle;
			if (needsWinCFI)
			{
				BuildSEH(X86.SEH_PushReg).Imm(push[0].Reg.Physical);
				if ((opcode == X86.PUSH2) || (opcode == X86.PUSH2P))
					BuildSEH(X86.SEH_PushReg).Imm(push[1].Reg.Physical);
			}
			if (hasFP || !needsCFI)
				continue;
			if ((opcode == X86.PUSH2) || (opcode == X86.PUSH2P))
				cfaOffset += mSlotSize;
			builder.CFIOffset(.DefCfaOffset, cfaOffset, .FrameSetup);
			cfaOffset += mSlotSize;
		}
		// Win64 needs to realign the stack after the prologue.
		if (isRealigned && (save == null) && !mUsesWindowsCFI && !isFunclet)
		{
			builder.Align(align);
			if (needsWinCFI)
				BuildSEH(X86.SEH_StackAlign).Imm((int64)align);
		}

		// The block can start with another change of the stack pointer.
		size = builder.Merge(size, -1, true);
		let alignedSize = (mUsesWindowsCFI && isRealigned && !isFunclet) ? (int64)MathExtras.AlignTo((.)size, align) : size;
		if ((alignedSize >= (.)GetStackProbeSize(func)) && !probeSymbol.IsEmpty)
		{
			let isRaxLive = block.IsLiveIn(X86.RAX) || block.IsLiveIn(X86.EAX) || block.IsLiveIn(X86.AX) || block.IsLiveIn(X86.AH) || block.IsLiveIn(X86.AL);
			if (isRaxLive)
				builder.Build(X86.PUSH64r).Use(builder.SlotAX, .Kill).With(.FrameSetup);
			let rest = isRaxLive ? size - mSlotSize : size;
			builder.Build(mIs64Bit ? X86FrameBuilder.GetMoveOpcode(rest) : X86.MOV32ri).Def(builder.SlotAX).Imm(rest).With(.FrameSetup);
			builder.ProbeCall(probeSymbol);
			if (isRaxLive)
				X86InstrInfo.AddRegOffset(builder.Build(X86.MOV64rm).Def(builder.SlotAX), mStackPointer, false, rest).With(.FrameSetup);
		}
		else if (size != 0)
			builder.Update(-size, false);
		if (needsWinCFI && (size != 0))
			BuildSEH(X86.SEH_StackAlloc).Imm(size);
		int64 setOffset = 0;
		if (isClrFunclet)
		{
			// The establisher parameter passed to a CLR funclet is actually a pointer to the (mostly empty) frame of its nearest enclosing funclet; we have to
			// find the root function establisher frame by loading the PSPSym from the intermediate frame.
			let offset = GetPSPSlotOffset(func);
			block.AddLiveIn(establisher);
			X86InstrInfo.AddRegOffset(builder.Build(X86.MOV64rm).Def(establisher), establisher, false, offset)
				.With(func.CreateMemOperand(MachinePointerInfo(), .Load, LLT.Scalar(64), 8), func);
			// Save the root establisher back into the current funclet's (mostly empty) frame, in case a sub-funclet or the GC needs it.
			X86InstrInfo.AddRegOffset(builder.Build(X86.MOV64mr), mStackPointer, false, offset).Use(establisher)
				.With(func.CreateMemOperand(MachinePointerInfo(), .Store | .Volatile, LLT.Scalar(64), 8), func);
		}
		let source64 = isFunclet ? establisher : mStackPointer;
		if (mUsesWindowsCFI && hasFP)
		{
			// Set RBP to a small fixed offset from RSP. Funclets get the value of RSP from the parent frame at the end of the prologue.
			setOffset = CalculateSetFPReg(parentSize);
			if (setOffset != 0)
				X86InstrInfo.AddRegOffset(builder.Build(X86.LEA64r).Def(mFramePointer), source64, false, setOffset);
			else
				builder.Build(X86.MOV64rr).Def(mFramePointer).Use(source64);
			if (needsWinCFI && !isFunclet)
			{
				BuildSEH(X86.SEH_SetFrame).Imm(mFramePointer).Imm(setOffset);
				if (personality.IsAsynchronous && (func.mWinEHInfo != null))
					func.mWinEHInfo.mSEHSetFrameOffset = (.)setOffset;
			}
		}

		else if (isFunclet && !mIs64Bit)
		{
			// Reset EBP / ESI to something good for funclets.
			RestoreWin32EHStackPointers(builder, func, false);
			// If we're a catch funclet, we can be returned to via catchret. Save ESP into the registration node so that the runtime will restore it for us.
			if (!block.mIsCleanupFuncletEntry)
			{
				let offset = GetFrameIndexReference(func, func.mWinEHInfo.mEHRegNodeFrameIndex, let frameRegister);
				// ESP is the first field, so no extra displacement is needed.
				X86InstrInfo.AddRegOffset(builder.Build(X86.MOV32mr), frameRegister, false, offset).Use(X86.ESP);
			}
		}

		// Stores of other saved registers.
		while ((builder.mPlace != null) && builder.mPlace.mFlags.HasFlag(.FrameSetup))
		{
			let store = builder.mPlace;
			builder.mPlace = store.NextBundle;
			if (!needsWinCFI)
				continue;
			let stored = func.mInstrInfo.IsStoreToStackSlot(store, let slot);
			if (stored.IsValid && registerInfo.GetRegClass(X86RegClass.FR64).Contains(stored.Physical))
				BuildSEH(X86.SEH_SaveXMM).Imm(stored.Physical).Imm(isFunclet ? GetWin64EHFrameIndexReference(func, slot, ?) : GetFrameIndexReference(func, slot, ?) + setOffset);
		}
		if (needsWinCFI && func.mHasWinCFI)
			BuildSEH(X86.SEH_EndPrologue);
		if (hasClrFunclets && !isFunclet)
			// Save the so-called Initial-SP (i.e. the value of the stack pointer immediately after the prolog) into the PSPSlot so that funclets and the GC
			// can recover it.
			X86InstrInfo.AddRegOffset(builder.Build(X86.MOV64mr), mStackPointer, false, GetPSPSlotOffset(func)).Use(mStackPointer)
				.With(func.CreateMemOperand(MachinePointerInfo.FixedStack(func, func.mWinEHInfo.mPSPSymFrameIndex), .Store | .Volatile, LLT.Scalar(64), 8), func);
		if (mUsesWindowsCFI && isRealigned)
			builder.Align(align, source64);
		// We already dealt with stack realignment and funclets above.
		if (isFunclet && !mIs64Bit)
			return;
		if (registerInfo.HasBasePointer(func))
		{
			builder.Build(X86.MOV64rr).Def(mBasePointer).Use(source64).With(.FrameSetup);
			if (info.mRestoreBasePointerOffset != 0)
				X86InstrInfo.AddRegOffset(builder.Build(mHas64BitPointers ? X86.MOV64mr : X86.MOV32mr), mFramePointer, true, info.mRestoreBasePointerOffset).Use(source64).With(.FrameSetup);
			if (info.mHasSEHFramePointerSave && !isFunclet)
				// Stash the value of the frame pointer relative to the base pointer for Win32 EH, which recovers the frame pointer from the base pointer rather
				// than the other way around.
				X86InstrInfo.AddRegOffset(builder.Build(mHas64BitPointers ? X86.MOV64mr : X86.MOV32mr), mBasePointer, true,
					GetFrameIndexReference(func, info.mSEHFramePointerSaveIndex, ?)).Use(mFramePointer).With(.FrameSetup);
		}
		if (save != null)
			X86InstrInfo.AddFrameReference(builder.Build(X86.MOV64mr), save[1].Index, func).Use(save[0].Reg).With(.FrameSetup);
		if (needsCFI && ((!hasFP && (size != 0)) || hasPushed))
		{
			if (!hasFP && (size != 0))
				builder.CFIOffset(.DefCfaOffset, stackSize + mSlotSize, .FrameSetup);
			builder.CalleeSavedMoves(true);
		}
		// Interrupts come with any direction flag.
		if ((source.mCallingConv == cInterruptHandler) && NeedsClearDirection(func))
			builder.Build(X86.CLD).With(.FrameSetup);
	}

	public override void EmitFullCFA(MachineBasicBlock block, MachineInstr before)
	{
		let func = block.mFunc;
		var builder = X86FrameBuilder(this, block, before, null);
		// Offset = space for return address + size of the frame pointer itself.
		if (HasFP(func))
			builder.CFI(.Offset, func.mRegisterInfo.GetFrameRegister(func), -2 * mSlotSize, .None);
		builder.CalleeSavedMoves(true);
	}

	static bool NeedsClearDirection(MachineFunction func)
	{
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.IsCall || inst.IsInlineAsm)
					return true;
				switch (inst.Opcode)
				{
				case X86.REPNE_PREFIX, X86.REP_PREFIX, X86.REP_MOVSB_32, X86.REP_MOVSB_64, X86.REP_MOVSD_32, X86.REP_MOVSD_64, X86.REP_MOVSQ_32,
					X86.REP_MOVSQ_64, X86.REP_MOVSW_32, X86.REP_MOVSW_64, X86.REP_STOSB_32, X86.REP_STOSB_64, X86.REP_STOSD_32, X86.REP_STOSD_64,
					X86.REP_STOSQ_32, X86.REP_STOSQ_64, X86.REP_STOSW_32, X86.REP_STOSW_64:
					return true;
				}
			}
		}
		return false;
	}

	public override void InlineStackProbe(MachineFunction func, MachineBasicBlock prologue)
	{
		for (let inst in prologue.Instructions)
		{
			if (inst.Opcode != X86.STACKALLOC_W_PROBING)
				continue;
			let builder = X86FrameBuilder(this, prologue, inst, MachineBasicBlock.FindDebugLoc(inst));
			let align = func.mRegisterInfo.HasStackRealignment(func) ? CalculateMaxStackAlign(func) : 0;
			builder.ProbeInline(inst[0].Imm, align % GetStackProbeSize(func));
			inst.Erase();
			return;
		}
	}

	// Epilogue

	public static bool IsFuncletReturn(MachineInstr inst) => (inst != null) && ((inst.Opcode == X86.CATCHRET) || (inst.Opcode == X86.CLEANUPRET));

	/// Fills the register for the return value with the address of the block after a catch.
	/// Sets EBP, and ESI if it is the base pointer, from what EBP is when the runtime transfers control: the end of the registration node. (restoreWin32EHStackPointers)
	void RestoreWin32EHStackPointers(X86FrameBuilder builder, MachineFunction func, bool restoresSP)
	{
		if (!mSubtarget.IsTargetWin32 || (func.mWinEHInfo == null) || (func.mWinEHInfo.mEHRegNodeFrameIndex == WinEHFuncInfo.cNone))
			CodeGenError.Fatal(scope $"'{func.mSource.Name}': funclets in 32-bit code need an exception registration node");
		let ehInfo = func.mWinEHInfo;
		let slot = ehInfo.mEHRegNodeFrameIndex;
		let size = (int64)func.mFrame[slot].mSize;
		if (restoresSP)
			X86InstrInfo.AddRegOffset(builder.Build(X86.MOV32rm).Def(X86.ESP), X86.EBP, true, -size).With(.FrameSetup);
		let endOffset = -GetFrameIndexReference(func, slot, let used) - size;
		ehInfo.mEHRegNodeEndOffset = (.)endOffset;
		if (used == mFramePointer)
		{
			let add = builder.Build(X86.ADD32ri).Def(mFramePointer).Use(mFramePointer).Imm(endOffset).With(.FrameSetup);
			add[3].IsDead = true;
		}
		else
		{
			X86InstrInfo.AddRegOffset(builder.Build(X86.LEA32r).Def(mBasePointer), mFramePointer, false, endOffset).With(.FrameSetup);
			let offset = GetFrameIndexReference(func, Info(func).mSEHFramePointerSaveIndex, ?);
			X86InstrInfo.AddRegOffset(builder.Build(X86.MOV32rm).Def(mFramePointer), mBasePointer, true, offset).With(.FrameSetup);
		}
	}

	/// 32-bit functions have to restore stack pointers when control is transferred back to the parent function. These blocks are identified as eh pads that are
	/// not funclet entries.
	void RestoreWinEHStackPointersInParent(MachineFunction func)
	{
		let isSEH = EHPersonality.Classify(func.mSource.Personality).IsAsynchronous;
		for (let block in func.Blocks)
		{
			if (block.mIsEHPad && !block.mIsEHFuncletEntry)
				RestoreWin32EHStackPointers(X86FrameBuilder(this, block, block.mFirst, null), func, isSEH);
		}
	}

	void EmitCatchRetReturnValue(MachineBasicBlock block, MachineInstr before, MachineInstr catchRet)
	{
		let target = catchRet[0].Block;
		if (mIs64Bit)
			// The return takes all of RAX, with pointers of 32 bits, too.
			block.mFunc.Build(block, before, X86.LEA64r, catchRet.mDebugLoc).Def(X86.RAX).Use(X86.RIP).Imm(0).Use(0).Block(target).Use(0);
		else
			block.mFunc.Build(block, before, X86.MOV32ri, catchRet.mDebugLoc).Def(X86.EAX).Block(target);
		// The address is no longer just a reference in a terminator.
		target.mIsMachineBlockAddressTaken = true;
	}

	/// CLR funclets use a special "Previous Stack Pointer Symbol" slot on the stack. It holds a pointer to the bottom of the root function frame, at the same
	/// offset in the frames of all funclets.
	int64 GetPSPSlotOffset(MachineFunction func) => GetFrameIndexReferencePreferSP(func, func.mWinEHInfo.mPSPSymFrameIndex, ?, true);

	/// What a funclet allocates after its pushes.
	uint64 GetWinEHFuncletFrameSize(MachineFunction func)
	{
		let info = Info(func);
		// This is the size of the pushed registers.
		let savedSize = (uint64)info.CalleeSavedFrameSize;
		// CLR funclets need to hold enough space to include the PSPSym, at the same offset from the stack pointer as in the main function. Other funclets just
		// need enough stack for outgoing call arguments.
		let usedSize = (EHPersonality.Classify(func.mSource.Personality) == .CoreCLR) ? (uint64)(GetPSPSlotOffset(func) + mSlotSize) : (uint64)func.mFrame.MaxCallFrameSize;
		// RBP is not included in the callee saved register block. After pushing RBP, everything is 16 byte aligned. Everything we allocate before an outgoing
		// call must also be 16 byte aligned.
		return MathExtras.AlignTo(savedSize + usedSize, mStackAlign) + (uint64)info.mWinEHXMMSlots.Count * 16 - savedSize;
	}

	/// Where the parent's frame is in the frame of a funclet. (getWinEHParentFrameOffset)
	public override uint64 GetWinEHParentFrameOffset(MachineFunction func) =>
		// RDX, the parent frame pointer, is homed into 16(%rsp) in the prologue. RBP is immediately pushed. All callee-saved registers are then pushed.
		16 + (uint64)mSlotSize + (uint64)Info(func).CalleeSavedFrameSize + GetWinEHFuncletFrameSize(func);

	/// Like GetFrameIndexReference, but for the prologues and epilogues of funclets, which save vector registers in their own frames.
	public int64 GetWin64EHFrameIndexReference(MachineFunction func, int index, out MCRegister register)
	{
		if (!Info(func).mWinEHXMMSlots.TryGetValue((.)index, let offset))
			return GetFrameIndexReference(func, index, out register);
		register = mStackPointer;
		return (int64)func.mFrame.MaxCallFrameSize / (int64)mStackAlign * (int64)mStackAlign + offset;
	}

	/// Win64 C++ EH needs the UnwindHelp object at some fixed offset relative to RSP after the prologue. (adjustFrameForMsvcCxxEh)
	void AdjustFrameForMsvcCxxEh(MachineFunction func)
	{
		let frame = func.mFrame;
		let info = func.mWinEHInfo;
		// Find the offset of the last fixed object, so that we can allocate a slot immediately following it. If there were no fixed objects, the slot is
		// immediately after the return address.
		var offset = (int64)-mSlotSize;
		for (int i = frame.IndexBegin; i < 0; i++)
			offset = Math.Min(offset, frame[i].mOffset);
		for (let entry in info.mTryBlockMap)
		{
			for (let handler in entry.mHandlers)
			{
				let index = handler.mCatchFrameIndex;
				if ((index == WinEHFuncInfo.cNone) || (frame[index].mOffset != 0))
					continue;
				offset -= Math.Abs(offset) % (int64)frame[index].mAlign;
				offset -= (int64)frame[index].mSize;
				frame[index].mOffset = offset;
			}
		}
		offset -= Math.Abs(offset) % 8;
		info.mUnwindHelpFrameIndex = (.)frame.CreateFixedObject(mSlotSize, offset - mSlotSize, false);
		// Store -2 into UnwindHelp on function entry. We have to scan forwards past other frame setup instructions.
		let block = func.FirstBlock;
		var place = block.mFirst;
		while ((place != null) && place.mFlags.HasFlag(.FrameSetup))
			place = place.NextBundle;
		X86InstrInfo.AddFrameReference(func.Build(block, place, X86.MOV64mi32, MachineBasicBlock.FindDebugLoc(place)), info.mUnwindHelpFrameIndex, func).Imm(-2);
	}

	static bool IsTailCall(int opcode)
	{
		switch (opcode)
		{
		case X86.TCRETURNri, X86.TCRETURN_WIN64ri, X86.TCRETURN_HIPE32ri, X86.TCRETURNdi, X86.TCRETURNmi, X86.TCRETURNri64, X86.TCRETURNri64_ImpCall,
			X86.TCRETURNdi64, X86.TCRETURNmi64, X86.TCRETURN_WINmi64:
			return true;
		default: return false;
		}
	}

	/// Whether an instruction restores registers in an epilogue.
	static bool IsRestore(MachineInstr inst)
	{
		if (!inst.mFlags.HasFlag(.FrameDestroy))
			return false;
		switch (inst.Opcode)
		{
		case X86.POP64r, X86.POPP64r, X86.POP2, X86.POP2P, X86.BTR64ri8, X86.ADD64ri32, X86.LEA64r, X86.POP32r, X86.ADD32ri, X86.LEA32r: return true;
		default: return false;
		}
	}

	public override void EmitEpilogue(MachineFunction func, MachineBasicBlock block)
	{
		let frame = func.mFrame;
		let info = Info(func);
		let isRealigned = func.mRegisterInfo.HasStackRealignment(func);
		let terminator = block.FirstTerminator;
		var builder = X86FrameBuilder(this, block, terminator, terminator?.mDebugLoc);
		let savedSize = (int64)info.CalleeSavedFrameSize;
		let tailCallReserve = (int64)-info.mTailCallReturnAddressDelta;
		let hasFP = HasFP(func);
		let needsCFI = !mSubtarget.IsOSWindows && !mUsesWindowsCFI && func.NeedsFrameMoves;
		let needsWinCFI = mUsesWindowsCFI && func.mHasWinCFI && AsmPrinter.NeedsUnwindTable(func.mSource);

		let save = info.mStackPointerSave;
		if (save != null)
		{
			X86InstrInfo.AddRegOffset(builder.Build(X86.LEA64r).Def(mStackPointer), save[0].Reg, false, -mSlotSize).With(.FrameDestroy);
			if (needsCFI)
			{
				builder.CFI(.DefCfa, mStackPointer, mSlotSize, .FrameDestroy);
				builder.Back();
			}
			builder.Back();
		}
		let isFunclet = IsFuncletReturn(terminator);
		var size = (int64)frame.mStackSize - savedSize - tailCallReserve;
		if (isFunclet)
			size = (.)GetWinEHFuncletFrameSize(func);
		else if (hasFP)
		{
			size -= mSlotSize;
			// The pushes and the frame together are aligned.
			if (isRealigned && !mUsesWindowsCFI)
				size = (.)MathExtras.AlignTo(frame.mStackSize - (.)mSlotSize, CalculateMaxStackAlign(func));
		}
		let allocatedSize = size;
		// Where the registers have the values of the caller again.
		var afterPops = builder.mPlace;
		if (hasFP)
		{
			if (info.mHasSwiftAsyncContext)
				// Discard the context.
				builder.Update(builder.Merge(16, 1, true), true);
			builder.Build(PopOpcode).Def(ForSlot(mFramePointer)).With(.FrameDestroy);
			// We need to reset FP to its untagged state on return. Bit 60 is currently used to show the presence of an extended frame.
			if (info.mHasSwiftAsyncContext)
				builder.Build(X86.BTR64ri8).Def(mFramePointer).Use(mFramePointer).Imm(60).With(.FrameDestroy);
			if (needsCFI)
			{
				if (save == null)
					builder.CFI(.DefCfa, mStackPointer, mSlotSize, .FrameDestroy);
				if (!block.mSuccessors.IsEmpty && !block.IsReturnBlock)
				{
					var after = builder;
					after.mPlace = afterPops;
					after.CFI(.Restore, mFramePointer, 0, .FrameDestroy);
					builder.Back();
					afterPops = block.GetPrevious(afterPops);
				}
				builder.Back();
			}
		}

		// Go up to the first pop.
		var firstPop = builder.mPlace;
		while (builder.mPlace != block.mFirst)
		{
			let previous = block.GetPrevious(builder.mPlace);
			if ((previous.Opcode != TargetOpcode.DBG_VALUE) && !previous.IsTerminator)
			{
				if (!IsRestore(previous))
					break;
				firstPop = previous;
			}
			builder.mPlace = previous;
		}
		if (save != null)
			X86InstrInfo.AddFrameReference(builder.Build(X86.MOV64rm).Def(save[0].Reg), save[1].Index, func).With(.FrameDestroy);
		builder.mPlace = firstPop;
		if (isFunclet && (terminator.Opcode == X86.CATCHRET))
			EmitCatchRetReturnValue(block, firstPop, terminator);
		if (firstPop != null)
			builder.mDebugLoc = firstPop.mDebugLoc;
		// The block can end with another change of the stack pointer.
		if ((size != 0) || frame.mHasVariableSizedObjects)
			size = builder.Merge(size, 1, true);
		if ((isRealigned || frame.mHasVariableSizedObjects) && !isFunclet)
		{
			// The size is not known.
			if (isRealigned)
				builder.mPlace = firstPop;
			// There are only two legal forms of epilogue for Windows: an addition to the stack pointer and LEA. 'mov %FramePtr, %rsp' will not be recognized as an
			// epilogue sequence. However, we may use this sequence if we have a frame pointer because the effects of the prologue can safely be undone.
			let distance = (mUsesWindowsCFI ? allocatedSize - CalculateSetFPReg(allocatedSize) : -savedSize) - (info.mHasSwiftAsyncContext ? 16 : 0);
			if (distance != 0)
				X86InstrInfo.AddRegOffset(builder.Build(X86.LEA64r).Def(mStackPointer), mFramePointer, false, distance);
			else
				builder.Build(X86.MOV64rr).Def(mStackPointer).Use(mFramePointer);
			builder.Back();
		}
		else if (size != 0)
		{
			builder.Update(size, true);
			if (!hasFP && needsCFI)
				builder.CFIOffset(.DefCfaOffset, savedSize + tailCallReserve + mSlotSize, .FrameDestroy);
			builder.Back();
		}
		if (needsWinCFI)
			builder.Build(X86.SEH_BeginEpilogue);
		if (!hasFP && needsCFI)
		{
			builder.mPlace = firstPop;
			var cfaOffset = savedSize + mSlotSize;
			while (builder.mPlace != null)
			{
				let opcode = builder.mPlace.Opcode;
				builder.mPlace = builder.mPlace.NextBundle;
				switch (opcode)
				{
				case X86.POP64r, X86.POPP64r, X86.POP32r: cfaOffset -= mSlotSize;
				case X86.POP2, X86.POP2P: cfaOffset -= 2 * mSlotSize;
				default: continue;
				}
				builder.CFIOffset(.DefCfaOffset, cfaOffset, .FrameDestroy);
			}
		}
		// Other blocks can follow with the registers of the caller.
		if (needsCFI && !block.mSuccessors.IsEmpty)
		{
			builder.mPlace = afterPops;
			builder.CalleeSavedMoves(false);
		}
		builder.mPlace = terminator;
		// Tail calls have moved the return address themselves.
		if (((terminator == null) || !IsTailCall(terminator.Opcode)) && (tailCallReserve != 0))
			builder.Update(builder.Merge(tailCallReserve, 1, true), true);
		if (info.mAMXProgModel == .ManagedRA)
			builder.Build(X86.TILERELEASE);
		if (needsWinCFI)
			builder.Build(X86.SEH_EndEpilogue);
	}

	// Calls

	/// Whether nothing can come after a place in a block.
	static bool IsEndUnreachable(MachineBasicBlock block, MachineInstr place)
	{
		for (let successor in block.mSuccessors)
		{
			if (!successor.mIsEHPad)
				return false;
		}
		for (var inst = place; inst != null; inst = inst.NextBundle)
		{
			if (!inst.IsMetaInstruction)
				return false;
		}
		return true;
	}

	/// Pops one or two registers that the call has destroyed, which is shorter than an addition.
	bool AdjustWithPops(X86FrameBuilder builder, int64 amount)
	{
		if ((amount != mSlotSize) && (amount != 2 * mSlotSize))
			return false;
		let count = amount / mSlotSize;
		let call = (builder.mPlace == builder.mBlock.mFirst) ? null : builder.mBlock.GetPrevious(builder.mPlace);
		if ((call == null) || !call.IsCall || !call[1].IsRegMask)
			return false;
		let func = builder.mFunc;
		let registers = scope List<MCRegister>();
		for (let candidate in func.mRegisterInfo.GetRegClass(mIs64Bit ? X86RegClass.GR64_NOREX_NOSP : X86RegClass.GR32_NOREX_NOSP).mRegisters)
		{
			if (!MachineOperand.Clobbers(call[1].Mask, candidate) || func.mRegInfo.IsReserved(candidate))
				continue;
			bool isDefined = false;
			for (int i = call.NumExplicitOperands; i < call.NumOperands; i++)
				isDefined |= call[i].IsReg && call[i].IsDef && func.mRegisterInfo.IsSuperOrSubRegisterEq(call[i].Reg.Physical, candidate);
			if (isDefined)
				continue;
			registers.Add(candidate);
			if (registers.Count == count)
				break;
		}
		if (registers.IsEmpty)
			return false;
		// The same register can be popped twice.
		for (int i < count)
			builder.Build(X86.POP64r).Def((i < registers.Count) ? registers[i] : registers[0]);
		return true;
	}

	public override MachineInstr EliminateCallFramePseudo(MachineFunction func, MachineBasicBlock block, MachineInstr inst)
	{
		let instrInfo = func.mInstrInfo;
		let isDestroy = !instrInfo.IsFrameSetup(inst);
		var amount = instrInfo.GetFrameSize(inst);
		let internalAmount = (isDestroy || (amount != 0)) ? instrInfo.GetFrameAdjustment(inst) : 0;
		let debugLoc = inst.mDebugLoc;
		var next = inst.NextBundle;
		inst.Erase();
		var builder = X86FrameBuilder(this, block, MachineBasicBlock.SkipDebugForward(next), debugLoc);
		if (isDestroy && IsEndUnreachable(block, next))
			return next;
		if (HasReservedCallFrame(func))
		{
			if (internalAmount != 0)
			{
				// The callee has popped arguments that belong to the frame.
				builder.mPlace = next;
				while (builder.mPlace != block.mFirst)
				{
					let previous = block.GetPrevious(builder.mPlace);
					if (previous.IsCall)
						break;
					builder.mPlace = previous;
				}
				builder.Adjust(-internalAmount, false);
			}
			return next;
		}
		amount = (.)MathExtras.AlignTo((.)amount, mStackAlign);
		let needsCFI = NeedsDwarfCFI(func);
		// The unwinder has to pop the arguments of a call before it jumps to a landing pad.
		if (!func.mLandingPads.IsEmpty && !mUsesWindowsCFI && !isDestroy && Info(func).mHasPushSequences)
			builder.CFIOffset(.GnuArgsSize, amount, .None);
		if (amount == 0)
			return next;
		amount -= internalAmount;
		if (isDestroy && (internalAmount != 0) && needsCFI && !HasFP(func))
			builder.CFIOffset(.AdjustCfaOffset, -internalAmount, .None);
		var adjustment = isDestroy ? amount : -amount;
		var cfaAdjustment = adjustment;
		if (adjustment != 0)
		{
			adjustment = builder.Merge(adjustment, 1, true, ref cfaAdjustment);
			let isNextPlace = builder.mPlace == next;
			adjustment = builder.Merge(adjustment, 1, false, ref cfaAdjustment);
			// The merged instruction is gone.
			if (isNextPlace)
				next = builder.mPlace;
			if ((adjustment != 0) && !(func.mSource.HasMinSize && AdjustWithPops(builder, adjustment)))
				builder.Adjust(adjustment, false);
		}
		if (needsCFI && !HasFP(func) && (cfaAdjustment != 0))
			builder.CFIOffset(.AdjustCfaOffset, -cfaAdjustment, .None);
		return next;
	}

	public override void EmitZeroCallUsedRegs(BitVector registers, MachineBasicBlock block)
	{
		let func = block.mFunc;
		let registerInfo = func.mRegisterInfo;
		let place = block.FirstTerminator;
		let builder = X86FrameBuilder(this, block, place, place?.mDebugLoc);
		// Fill the x87 stack, then empty it.
		for (let register in registerInfo.GetRegClass(X86RegClass.RFP80).mRegisters)
		{
			if (!registers[register])
				continue;
			for (int i < 8)
				builder.Build(X86.LD_F0);
			for (int i < 8)
				builder.Build(X86.ST_FPrr).Use(X86.ST0);
			break;
		}
		// Only the 32 bit parts, which clear the rest.
		let general = scope BitVector();
		general.Resize(registerInfo.NumRegisters);
		let others = scope List<MCRegister>();
		for (let register in registers)
		{
			if (registerInfo.IsGeneralPurposeRegister(func, (.)register))
				general.Add(X86Operand.GetSubSuperRegister((.)register, 32));
			else
				others.Add((.)register);
		}
		for (let register in general)
			builder.Clear((.)register);
		for (let register in others)
			builder.Clear(register);
	}

	// Inline assembly and calls that destroy frame or base pointer

	static bool Accesses(MachineInstr inst, MCRegister register, TargetRegisterInfo registerInfo) =>
		(register != 0) && ((inst.FindUse(register, registerInfo) >= 0) || (inst.FindDef(register, registerInfo, false, true) >= 0));

	/// Whether an instruction is a call with a landing pad.
	static bool IsInvoke(MachineInstr inst, bool isInsideLabels)
	{
		if (!inst.IsCall)
			return false;
		if (isInsideLabels)
			return true;
		// The labels can be gone, then it is the last call.
		if (!inst.mParent.HasEHPadSuccessor)
			return false;
		for (var next = inst.NextBundle; next != null; next = next.NextBundle)
		{
			if (next.IsCall)
				return false;
		}
		return true;
	}

	public override void SpillFramePointers(MachineFunction func)
	{
		let registerInfo = func.mRegisterInfo;
		let info = Info(func);
		let framePointer = (HasFP(func) && (func.mHasInlineAsm || info.mIsFPClobberedByCall)) ? mFramePointer : (MCRegister)0;
		let basePointer = (registerInfo.HasBasePointer(func) && (func.mHasInlineAsm || info.mIsBPClobberedByCall)) ? mBasePointer :
			(MCRegister)0;
		if ((framePointer == 0) && (basePointer == 0))
			return;
		let instrInfo = func.mInstrInfo;
		for (let block in func.Blocks)
		{
			bool isInsideLabels = false;
			let terminator = block.FirstTerminator;
			if (terminator == block.mFirst)
				continue;
			// From the end to the start.
			var inst = block.GetPrevious(terminator);
			while (inst != null)
			{
				if (inst.mFlags.HasFlag(.FrameSetup) || inst.mFlags.HasFlag(.FrameDestroy) || IsInvoke(inst, isInsideLabels))
				{
					inst = inst.PrevBundle;
					continue;
				}
				if (inst.Opcode == X86.LCMPXCHG16B_SAVE_RBX)
				{
					// It saves rbx itself, in a copy or a stack slot further up.
					while (!((inst.Opcode == TargetOpcode.COPY) && (inst[1].Reg == X86.RBX)) && (instrInfo.IsStoreToStackSlot(inst, ?) != X86.RBX))
						inst = inst.PrevBundle;
					inst = inst.PrevBundle;
					continue;
				}
				if (inst.Opcode == TargetOpcode.EH_LABEL)
				{
					isInsideLabels = !isInsideLabels;
					inst = inst.PrevBundle;
					continue;
				}
				var accessesFP = Accesses(inst, framePointer, registerInfo);
				var accessesBP = Accesses(inst, basePointer, registerInfo);
				if (!accessesFP && !accessesBP)
				{
					inst = inst.PrevBundle;
					continue;
				}
				// From the last use of the other value up to its definition.
				bool isFPLive = false, isBPLive = false, savesFP = false, savesBP = false;
				var last = inst, first = inst;
				repeat
				{
					savesFP |= accessesFP;
					savesBP |= accessesBP;
					void Step(MCRegister register, ref bool isLive)
					{
						if (isLive && (inst.FindDef(register, registerInfo, false, true) >= 0))
							isLive = false;
						if ((register != 0) && (inst.FindUse(register, registerInfo) >= 0))
							isLive = true;
					}
					Step(framePointer, ref isFPLive);
					Step(basePointer, ref isBPLive);
					first = inst;
					inst = inst.PrevBundle;
					if (inst == null)
						break;
					accessesFP = Accesses(inst, framePointer, registerInfo);
					accessesBP = Accesses(inst, basePointer, registerInfo);
				}
				while (isFPLive || isBPLive || accessesFP || accessesBP);
				// The block uses the frame pointer itself.
				if (isFPLive && !savesBP)
					continue;
				// Arguments on the stack need the stack pointer where the call expects it, so save before the frame of the call is made.
				if (last.IsCall && (first != null))
				{
					var setup = first.PrevBundle;
					while ((setup != null) && !instrInfo.IsFrameSetup(setup) && !setup.IsCall)
						setup = setup.PrevBundle;
					if ((setup != null) && instrInfo.IsFrameSetup(setup) && ((instrInfo.GetFrameSize(setup) != 0) || (setup[1].Imm != 0)))
					{
						while (!instrInfo.IsFrameInstr(last))
							last = last.NextBundle;
						first = setup;
						inst = setup.PrevBundle;
					}
				}
				CheckInterference(func, first, last, savesFP, savesBP);
				X86FrameBuilder.SaveAround(this, first, last, savesFP, savesBP);
			}
		}
	}

	/// Objects in the frame cannot be reached while the register that addresses them has another value.
	static void CheckInterference(MachineFunction func, MachineInstr first, MachineInstr last, bool savesFP, bool savesBP)
	{
		if ((first == last) || !(func.mRegisterInfo.HasBasePointer(func) ? savesBP : savesFP))
			return;
		for (var inst = last; inst != first; inst = inst.PrevBundle)
		{
			for (int i < inst.NumOperands)
			{
				if (inst[i].IsFrameIndex)
				{
					func.mContext.ReportError("Interference usage of base pointer/frame pointer.");
					break;
				}
			}
		}
	}
}
