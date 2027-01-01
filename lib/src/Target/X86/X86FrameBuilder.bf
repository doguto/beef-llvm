// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FrameLowering.cpp: the parts that insert instructions
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// Inserts instructions that change the stack pointer, and the unwind information for them.
struct X86FrameBuilder
{
	/// The most that one instruction can add to the stack pointer.
	const int64 cMaxChunk = int32.MaxValue;
	const uint8 cBReg0 = 0x70;
	const uint8 cDeref = 0x06;
	const uint8 cConstS = 0x11;
	const uint8 cPlus = 0x22;
	const uint8 cCfaExpression = 0x10;
	const uint8 cDefCfaExpression = 0x0F;

	public MachineFunction mFunc;
	public MachineBasicBlock mBlock;
	/// The instruction in front of which others are inserted, or null for the end of the block.
	public MachineInstr mPlace;
	public MDNode mDebugLoc;
	public X86FrameLowering mLowering;

	public this(X86FrameLowering lowering, MachineBasicBlock block, MachineInstr place, MDNode debugLoc)
	{
		mFunc = block.mFunc;
		mBlock = block;
		mPlace = place;
		mDebugLoc = debugLoc;
		mLowering = lowering;
	}

	public X86Subtarget Subtarget => mLowering.mSubtarget;

	/// Takes instructions for 64-bit pointers, and adapts them to the target.
	public MachineInstr Build(int opcode) => mFunc.Build(mBlock, mPlace, mLowering.Adapt(opcode), mDebugLoc);

	int64 SlotSize => mLowering.mSlotSize;
	MCRegister SP => mLowering.mStackPointer;
	/// The registers for pointers.
	MCRegister AX => (MCRegister)(mLowering.mHas64BitPointers ? X86.RAX : X86.EAX);
	/// Where a loop that touches the stack ends.
	MCRegister ProbeEnd => (MCRegister)(mLowering.mHas64BitPointers ? X86.R11 : mLowering.mIs64Bit ? X86.R11D : X86.EAX);
	/// For pushes and pops.
	public MCRegister SlotAX => (MCRegister)(mLowering.mIs64Bit ? X86.RAX : X86.EAX);

	/// Goes to the instruction before.
	public void Back() mut
	{
		mPlace = mBlock.GetPrevious(mPlace);
	}

	// Unwind information

	public void CFI(MCCFIInstruction instruction, MachineInstr.Flags flags)
	{
		if (instruction.mOperation == .AdjustCfaOffset)
			((X86MachineFunctionInfo)mFunc.mInfo).mHasCFIAdjustCfa = true;
		Build(TargetOpcode.CFI_INSTRUCTION).Add(.CFI(mFunc.AddFrameInst(instruction))).With(flags);
	}
	public void CFI(MCCFIInstruction.OpType kind, MCRegister register, int64 offset, MachineInstr.Flags flags)
	{
		let instruction = new MCCFIInstruction(kind);
		instruction.mRegister = (register != 0) ? DwarfNumber(register) : 0;
		instruction.mOffset = offset;
		CFI(instruction, flags);
	}
	public void CFIOffset(MCCFIInstruction.OpType kind, int64 offset, MachineInstr.Flags flags) => CFI(kind, 0, offset, flags);

	void Escape(List<uint8> bytes)
	{
		let instruction = new MCCFIInstruction(.Escape);
		instruction.mBytes = bytes;
		CFI(instruction, .FrameSetup);
	}

	/// Of 64-bit registers also where they hold 32-bit pointers.
	int DwarfNumber(MCRegister register) => mFunc.mRegisterInfo.GetDwarfRegNum(mLowering.ForSlot(register));

	/// The register was saved at an offset from another one.
	void CFISavedAt(MCRegister register, MCRegister baseRegister, int64 offset)
	{
		let bytes = new List<uint8>();
		bytes.Add(cCfaExpression);
		LEB128.EncodeULEB128((.)DwarfNumber(register), bytes);
		let start = bytes.Count;
		bytes.Add((.)(cBReg0 + DwarfNumber(baseRegister)));
		LEB128.EncodeSLEB128(offset, bytes);
		// Upstream takes the size for granted.
		bytes.Insert(start, 2);
		Escape(bytes);
	}

	/// The CFA is what is in memory at an offset from a register, plus something.
	void CFILoadedCfa(MCRegister register, int64 offset, int64 added)
	{
		let expression = scope List<uint8>();
		expression.Add((.)(cBReg0 + DwarfNumber(register)));
		LEB128.EncodeSLEB128(offset, expression);
		expression.Add(cDeref);
		if (added != 0)
		{
			expression.Add(cConstS);
			LEB128.EncodeSLEB128(added, expression);
			expression.Add(cPlus);
		}
		let bytes = new List<uint8>();
		bytes.Add(cDefCfaExpression);
		LEB128.EncodeSLEB128(expression.Count, bytes);
		bytes.AddRange(expression);
		Escape(bytes);
	}

	/// Where saved registers are, or that they have the values of the caller again.
	public void CalleeSavedMoves(bool isPrologue)
	{
		let save = ((X86MachineFunctionInfo)mFunc.mInfo).mStackPointerSave;
		for (let info in mFunc.mFrame.mCalleeSaved)
		{
			let offset = mFunc.mFrame[info.mFrameIndex].mOffset;
			if (!isPrologue)
				CFI(.Restore, info.mRegister, 0, .None);
			else if (save == null)
				CFI(.Offset, info.mRegister, offset, .None);
			else
				CFISavedAt(info.mRegister, mFunc.mRegisterInfo.GetFrameRegister(mFunc), offset + 2 * SlotSize);
		}
		if (save != null)
			CFILoadedCfa(mFunc.mRegisterInfo.GetFrameRegister(mFunc), mFunc.mFrame[save[1].Index].mOffset + 2 * SlotSize, 0);
	}

	/// The stack pointer has been saved in a register, and with it the frame pointer below.
	public void CFIFramePointerSaved(MCRegister framePointer) => CFISavedAt(framePointer, framePointer, 0);

	// Changes of the stack pointer

	/// Whether the terminators or the next blocks read the flags that the block has before its terminators.
	public static bool NeedsFlags(MachineBasicBlock block)
	{
		for (var inst = block.FirstTerminator; inst != null; inst = inst.NextBundle)
		{
			bool isDefined = false;
			for (int i < inst.NumOperands)
			{
				if (!inst[i].IsReg || (inst[i].Reg != X86.EFLAGS))
					continue;
				if (!inst[i].IsDef)
					return true;
				isDefined = true;
			}
			if (isDefined)
				return false;
		}
		for (let successor in block.mSuccessors)
		{
			if (successor.IsLiveIn(X86.EFLAGS))
				return true;
		}
		return false;
	}

	/// Adds up to cMaxChunk to the stack pointer.
	public MachineInstr Adjust(int64 amount, bool inEpilogue)
	{
		let keepsFlags = inEpilogue ? NeedsFlags(mBlock) : mBlock.IsLiveIn(X86.EFLAGS);
		if ((Subtarget.UseLeaForSP || keepsFlags) && (!inEpilogue || mLowering.CanUseLEAForSPInEpilogue(mFunc)))
			return X86InstrInfo.AddRegOffset(Build(X86.LEA64r).Def(SP), SP, false, amount);
		let inst = Build((amount < 0) ? X86.SUB64ri32 : X86.ADD64ri32).Def(SP).Use(SP).Imm(Math.Abs(amount));
		inst[3].IsDead = true;
		return inst;
	}

	public static int GetMoveOpcode(int64 value) => ((uint64)value <= uint32.MaxValue) ? X86.MOV32ri64 : (value == (int32)value) ? X86.MOV64ri32 : X86.MOV64ri;

	static bool IsRaxLiveIn(MachineBasicBlock block)
	{
		for (let liveIn in block.mLiveIns)
		{
			switch (liveIn.mRegister)
			{
			case X86.RAX, X86.EAX, X86.AX, X86.AH, X86.AL: return true;
			}
		}
		return false;
	}

	/// Adds any amount to the stack pointer.
	public void Update(int64 amount, bool inEpilogue)
	{
		let isSub = amount < 0;
		var rest = Math.Abs(amount);
		let flags = isSub ? MachineInstr.Flags.FrameSetup : MachineInstr.Flags.FrameDestroy;
		let isTooLarge = !mLowering.mHas64BitPointers && (rest > uint32.MaxValue);
		if (!isTooLarge && !inEpilogue && X86FrameLowering.HasInlineStackProbe(mFunc))
		{
			// InlineStackProbe replaces it.
			Build(X86.STACKALLOC_W_PROBING).Imm(rest);
			return;
		}
		let registerInfo = (X86RegisterInfo)mFunc.mRegisterInfo;
		// This might be unreachable code, so don't complain now; just trap if it's reached at runtime.
		if (isTooLarge)
		{
			Build(X86.TRAP);
			return;
		}
		if (rest > cMaxChunk)
		{
			let register = (isSub && !IsRaxLiveIn(mBlock)) ? AX : registerInfo.FindDeadCallerSavedReg(mBlock, mPlace);
			if (register != 0)
			{
				Build(mLowering.mHas64BitPointers ? GetMoveOpcode(rest) : X86.MOV32ri).Def(register).Imm(rest).With(flags);
				Build(isSub ? X86.SUB64rr : X86.ADD64rr).Def(SP).Use(SP).Use(register)[3].IsDead = true;
				return;
			}
			if (rest > 8 * cMaxChunk)
			{
				// Compute the new stack pointer in rax, then swap that with the saved value of rax.
				Build(X86.PUSH64r).Use(X86.RAX, .Kill).With(flags);
				let offset = isSub ? SlotSize - rest : SlotSize + rest;
				Build(GetMoveOpcode(offset)).Def(X86.RAX).Imm(offset).With(flags);
				Build(X86.ADD64rr).Def(X86.RAX).Use(X86.RAX).Use(SP)[3].IsDead = true;
				X86InstrInfo.AddRegOffset(Build(X86.XCHG64rm).Def(X86.RAX).Use(X86.RAX), SP, false, 0);
				X86InstrInfo.AddRegOffset(Build(X86.MOV64rm).Def(SP), SP, false, 0);
				return;
			}
		}
		while (rest != 0)
		{
			if (rest == SlotSize)
			{
				// A push or pop is the shortest instruction for that.
				let register = isSub ? SlotAX : registerInfo.FindDeadCallerSavedReg(mBlock, mPlace);
				if (register != 0)
				{
					if (isSub)
						Build(X86.PUSH64r).Use(register, .Undef).With(flags);
					else
						Build(X86.POP64r).Def(register).With(flags);
					return;
				}
			}
			let chunk = Math.Min(rest, cMaxChunk);
			Adjust(isSub ? -chunk : chunk, inEpilogue).With(flags);
			rest -= chunk;
		}
	}

	/// Removes an instruction before or at the place that adds something to the stack pointer. Returns amount + sign * that, or amount if there
	/// is none. All that has been looked at is added to found.
	public int64 Merge(int64 amount, int sign, bool before, ref int64 found) mut
	{
		if (before ? (mPlace == mBlock.mFirst) : (mPlace == null))
			return amount;
		var inst = MachineBasicBlock.SkipDebugBackward(before ? mBlock.GetPrevious(mPlace) : mPlace);
		// TODO: There can be several CFI instructions.
		if (before && (inst != mBlock.mFirst) && inst.IsCFIInstruction)
			inst = inst.PrevBundle;
		int64 offset;
		while (true)
		{
			let opcode = inst.Opcode;
			let isLEA = ((opcode == X86.LEA32r) || (opcode == X86.LEA64_32r)) && (inst[1].Reg == SP) && (inst[2].Imm == 1) && (inst[3].Reg == 0) &&
				(inst[5].Reg == 0);
			if ((!isLEA && (opcode != X86.ADD64ri32) && (opcode != X86.ADD32ri) && (opcode != X86.SUB64ri32) && (opcode != X86.SUB32ri)) || (inst[0].Reg != SP))
				return amount;
			if (isLEA)
				offset = inst[4].Imm;
			else
				offset = ((opcode == X86.ADD64ri32) || (opcode == X86.ADD32ri)) ? inst[2].Imm : -inst[2].Imm;
			found += offset;
			if (Math.Abs(amount + sign * offset) < cMaxChunk)
				break;
			inst = before ? inst.PrevBundle : inst.NextBundle;
			if (inst == null)
				return amount;
		}
		MachineInstr Erase(MachineInstr erased, ref MachineInstr place)
		{
			let next = erased.NextBundle;
			if (place == erased)
				place = next;
			erased.Erase();
			return next;
		}
		var next = Erase(inst, ref mPlace);
		// The unwind information for it.
		if ((next != null) && next.IsCFIInstruction)
		{
			let kind = mFunc.mFrameInstructions[next[0].Index].mOperation;
			if ((kind == .DefCfaOffset) || (kind == .AdjustCfaOffset))
				next = Erase(next, ref mPlace);
		}
		if (!before)
			mPlace = MachineBasicBlock.SkipDebugForward(next);
		return amount + sign * offset;
	}
	public int64 Merge(int64 amount, int sign, bool before) mut
	{
		int64 found = 0;
		return Merge(amount, sign, before, ref found);
	}

	// Alignment and probes

	void Touch() => X86InstrInfo.AddRegOffset(Build(X86.MOV64mi32).With(.FrameSetup), SP, false, 0).Imm(0);
	void Jump(MachineBasicBlock target, int condition) => Build(X86.JCC_1).Block(target).Imm(condition).With(.FrameSetup);
	void Compare(MCRegister left, MCRegister right) => Build(X86.CMP64rr).Use(left).Use(right).With(.FrameSetup);

	/// The other register is the stack pointer of the parent, in funclets.
	public void Align(uint64 align, MCRegister register = 0)
	{
		let value = -(int64)align;
		let probeSize = X86FrameLowering.GetStackProbeSize(mFunc);
		if (!X86FrameLowering.HasInlineStackProbe(mFunc) || (align < probeSize))
		{
			let aligned = (register != 0) ? register : SP;
			Build(X86.AND64ri32).Def(aligned).Use(aligned).Imm(value).With(.FrameSetup)[3].IsDead = true;
			return;
		}
		// The stack pointer moves by more than a page, so that all pages on the way have to be touched. r11 is where it ends.
		let final = ProbeEnd;
		MachineBasicBlock Before()
		{
			let block = mFunc.CreateBlock(mBlock.mSource);
			mFunc.InsertBlock(block, mBlock);
			return block;
		}
		let entry = Before(), head = Before(), body = Before(), foot = Before();
		if (mPlace != mBlock.mFirst)
			entry.Splice(null, mBlock, mBlock.mFirst, mPlace);
		{
			let builder = Self(mLowering, entry, null, mDebugLoc);
			builder.Build(TargetOpcode.COPY).Def(final).Use(SP).With(.FrameSetup);
			builder.Build(X86.AND64ri32).Def(final).Use(final).Imm(value).With(.FrameSetup)[3].IsDead = true;
			builder.Compare(final, SP);
			builder.Jump(mBlock, X86.COND_E);
			entry.AddSuccessor(head);
			entry.AddSuccessor(mBlock);
		}
		{
			let builder = Self(mLowering, head, null, mDebugLoc);
			builder.Build(X86.SUB64ri32).Def(SP).Use(SP).Imm((.)probeSize).With(.FrameSetup);
			builder.Compare(SP, final);
			builder.Jump(foot, X86.COND_B);
			head.AddSuccessor(body);
			head.AddSuccessor(foot);
		}
		{
			let builder = Self(mLowering, body, null, mDebugLoc);
			builder.Touch();
			builder.Build(X86.SUB64ri32).Def(SP).Use(SP).Imm((.)probeSize).With(.FrameSetup);
			builder.Compare(final, SP);
			builder.Jump(body, X86.COND_B);
			body.AddSuccessor(body);
			body.AddSuccessor(foot);
		}
		{
			let builder = Self(mLowering, foot, null, mDebugLoc);
			builder.Build(TargetOpcode.COPY).Def(SP).Use(final).With(.FrameSetup);
			builder.Touch();
			foot.AddSuccessor(mBlock);
		}
		LivePhysRegs.RecomputeLiveIns(MachineBasicBlock[?](foot, body, head, mBlock));
	}

	/// Calls the function that touches the pages of the frame. rax has the size of the frame.
	public void ProbeCall(StringView symbol, MachineInstr.Flags flags = .FrameSetup)
	{
		if (Subtarget.IsTargetWindowsCoreCLR)
		{
			// In a prologue, InlineStackProbe replaces it.
			if (flags == .FrameSetup)
				Build(X86.STACKALLOC_W_PROBING).Imm(0);
			else
				ProbeCoreCLR64(false);
			return;
		}
		let name = mFunc.CreateSymbolName(symbol);
		let isLarge = mLowering.mIs64Bit && (mFunc.TargetMachine.mCodeModel == .Large);
		if (isLarge && Subtarget.UseIndirectThunkCalls)
			Runtime.FatalError("Emitting stack probe calls on 64-bit with the large code model and indirect thunks not yet implemented.");
		MachineInstr call;
		if (isLarge)
		{
			Build(X86.MOV64ri).Def(X86.R11).Add(.External(name)).With(flags);
			call = Build(X86.CALL64r).Use(X86.R11);
		}
		else
			call = Build(X86.CALL64pcrel32).Add(.External(name));
		call.ImplicitUse(AX).ImplicitUse(SP).ImplicitDef(AX).ImplicitDef(SP).ImplicitDef(X86.EFLAGS).With(flags);
		// _chkstk of 32-bit MSVC and _alloca of Cygwin and MinGW move the stack pointer themselves.
		if (Subtarget.IsTargetWin64 || !Subtarget.IsOSWindows)
			Build(X86.SUB64rr).Def(SP).Use(SP).Use(AX).With(flags);
	}

	/// Moves the stack pointer down and touches every page on the way. Below that the caller has touched the first one except for alignOffset.
	public void ProbeInline(int64 size, uint64 alignOffset)
	{
		if (Subtarget.IsTargetWindowsCoreCLR && Subtarget.Is64Bit)
		{
			ProbeCoreCLR64(true);
			return;
		}
		let probeSize = (int64)X86FrameLowering.GetStackProbeSize(mFunc);
		if (size > probeSize * 8)
			ProbeLoop(size, (.)alignOffset, probeSize);
		else
			ProbeBlock(size, (.)alignOffset, probeSize);
	}

	void ProbeCoreCLR64(bool inProlog)
	{
		// RAX contains the number of bytes of desired stack adjustment.
		// The handling here assumes this value has already been updated so as to
		// maintain stack alignment.
		//
		// We need to exit with RSP modified by this amount and execute suitable
		// page touches to notify the OS that we're growing the stack responsibly.
		// All stack probing must be done without modifying RSP.
		//
		// MBB:
		//    SizeReg = RAX;
		//    ZeroReg = 0
		//    CopyReg = RSP
		//    Flags, TestReg = CopyReg - SizeReg
		//    FinalReg = !Flags.Ovf ? TestReg : ZeroReg
		//    LimitReg = gs magic thread env access
		//    if FinalReg >= LimitReg goto ContinueMBB
		// RoundBB:
		//    RoundReg = page address of FinalReg
		// LoopMBB:
		//    LoopReg = PHI(LimitReg,ProbeReg)
		//    ProbeReg = LoopReg - PageSize
		//    [ProbeReg] = 0
		//    if (ProbeReg > RoundReg) goto LoopMBB
		// ContinueMBB:
		//    RSP = RSP - RAX
		//    [rest of original MBB]
		if (!Subtarget.Is64Bit)
			CodeGenError.Fatal(scope $"'{mFunc.mSource.Name}': stack probes for CoreCLR in 32-bit mode are not supported");
		let round = mFunc.AddBlock(mBlock.mSource, mBlock);
		let loop = mFunc.AddBlock(mBlock.mSource, round);
		let rest = mFunc.AddBlock(mBlock.mSource, loop);
		// Split MBB and move the tail portion down to ContinueMBB.
		rest.Splice(null, mBlock, mPlace, null);
		rest.TransferSuccessorsAndUpdatePHIs(mBlock);

		const int64 cThreadEnvironmentStackLimit = 0x10;
		const int64 cPageSize = 0x1000;
		const int64 cPageMask = ~(cPageSize - 1);

		// Registers we need. For the normal case we use virtual registers. For the prolog expansion we use RAX, RCX and RDX.
		Register New(MCRegister physical) => inProlog ? Register(physical) : mFunc.mRegInfo.CreateVirtual(mFunc.mRegisterInfo.GetRegClass(X86RegClass.GR64));
		let sizeReg = New(X86.RAX), zeroReg = New(X86.RCX), copyReg = New(X86.RDX), testReg = New(X86.RDX), finalReg = New(X86.RDX);
		let roundedReg = New(X86.RDX), limitReg = New(X86.RCX), joinReg = New(X86.RCX), probeReg = New(X86.RCX);

		let here = Self(mLowering, mBlock, null, mDebugLoc);
		// SP-relative offsets where we can save RCX and RDX.
		int64 rcxShadowSlot = 0, rdxShadowSlot = 0;
		let before = mBlock.LastBundle;
		// If inlining in the prolog, save RCX and RDX.
		if (inProlog)
		{
			// Compute the offsets. We need to account for things already pushed onto the stack at this point: return address, frame pointer (if used), and
			// callee saves.
			let calleeSaveSize = (int64)((X86MachineFunctionInfo)mFunc.mInfo).CalleeSavedFrameSize;
			// Here we assume that no earlier prologue instruction changes RCX and/or RDX, so checking the block live-ins is enough.
			let isRCXLiveIn = mBlock.IsLiveIn(X86.RCX), isRDXLiveIn = mBlock.IsLiveIn(X86.RDX);
			let initSlot = 8 + calleeSaveSize + (mLowering.HasFP(mFunc) ? 8 : 0);
			// Assign the initial slot to both registers, then change RDX's slot if both need to be spilled.
			if (isRCXLiveIn)
				rcxShadowSlot = initSlot;
			if (isRDXLiveIn)
				rdxShadowSlot = isRCXLiveIn ? initSlot + 8 : initSlot;
			// Emit the saves if needed.
			if (isRCXLiveIn)
				X86InstrInfo.AddRegOffset(here.Build(X86.MOV64mr), X86.RSP, false, rcxShadowSlot).Reg(X86.RCX);
			if (isRDXLiveIn)
				X86InstrInfo.AddRegOffset(here.Build(X86.MOV64mr), X86.RSP, false, rdxShadowSlot).Reg(X86.RDX);
		}
		else
			here.Build(X86.MOV64rr).Def(sizeReg).Reg(X86.RAX);

		// Add code to MBB to check for overflow and set the new target stack pointer to zero if so.
		here.Build(X86.XOR64rr).Def(zeroReg).Reg(zeroReg, .Undef).Reg(zeroReg, .Undef);
		here.Build(X86.MOV64rr).Def(copyReg).Reg(X86.RSP);
		here.Build(X86.SUB64rr).Def(testReg).Reg(copyReg).Reg(sizeReg);
		here.Build(X86.CMOV64rr).Def(finalReg).Reg(testReg).Reg(zeroReg).Imm(X86.COND_B);

		// FinalReg now holds final stack pointer value, or zero if
		// allocation would overflow. Compare against the current stack
		// limit from the thread environment block. Note this limit is the
		// lowest touched page on the stack, not the point at which the OS
		// will cause an overflow exception, so this is just an optimization
		// to avoid unnecessarily touching pages that are below the current
		// SP but already committed to the stack by the OS.
		here.Build(X86.MOV64rm).Def(limitReg).Reg(0).Imm(1).Reg(0).Imm(cThreadEnvironmentStackLimit).Reg(X86.GS);
		here.Build(X86.CMP64rr).Reg(finalReg).Reg(limitReg);
		// Jump if the desired stack pointer is at or above the stack limit.
		here.Build(X86.JCC_1).Block(rest).Imm(X86.COND_AE);

		// Add code to roundMBB to round the final stack pointer to a page boundary.
		if (inProlog)
			round.AddLiveIn(X86.RDX);
		let rounding = Self(mLowering, round, null, mDebugLoc);
		rounding.Build(X86.AND64ri32).Def(roundedReg).Reg(finalReg).Imm(cPageMask);
		rounding.Build(X86.JMP_1).Block(loop);

		// LimitReg now holds the current stack limit, RoundedReg page-rounded final RSP value. Add code to loopMBB to decrement LimitReg page-by-page and
		// probe until we reach RoundedReg.
		let looping = Self(mLowering, loop, null, mDebugLoc);
		if (!inProlog)
			looping.Build(X86.PHI).Def(joinReg).Reg(limitReg).Block(round).Reg(probeReg).Block(loop);
		else
			loop.AddLiveIn(X86.RCX);
		X86InstrInfo.AddRegOffset(looping.Build(X86.LEA64r).Def(probeReg), joinReg, false, -cPageSize);
		// Probe by storing a byte onto the stack.
		looping.Build(X86.MOV8mi).Reg(probeReg).Imm(1).Reg(0).Imm(0).Reg(0).Imm(0);
		if (inProlog)
			loop.AddLiveIn(X86.RDX);
		looping.Build(X86.CMP64rr).Reg(roundedReg).Reg(probeReg);
		looping.Build(X86.JCC_1).Block(loop).Imm(X86.COND_NE);

		let ending = Self(mLowering, rest, rest.mFirst, mDebugLoc);
		// If in prolog, restore RDX and RCX.
		if (rcxShadowSlot != 0)
			X86InstrInfo.AddRegOffset(ending.Build(X86.MOV64rm).Def(X86.RCX), X86.RSP, false, rcxShadowSlot);
		if (rdxShadowSlot != 0)
			X86InstrInfo.AddRegOffset(ending.Build(X86.MOV64rm).Def(X86.RDX), X86.RSP, false, rdxShadowSlot);
		// Now that the probing is done, add code to continueMBB to update the stack pointer for real.
		ending.Build(X86.SUB64rr).Def(X86.RSP).Reg(X86.RSP).Reg(sizeReg);

		mBlock.AddSuccessor(rest);
		mBlock.AddSuccessor(round);
		round.AddSuccessor(loop);
		loop.AddSuccessor(rest);
		loop.AddSuccessor(loop);
		if (inProlog)
		{
			scope LivePhysRegs(mFunc.mRegisterInfo).ComputeAndAddLiveIns(rest);
			// Mark all the instructions added to the prolog as frame setup.
			for (var inst = (before == null) ? mBlock.mFirst : before.mNext; inst != null; inst = inst.mNext)
				inst.With(.FrameSetup);
			for (let inst in round.Instructions)
				inst.With(.FrameSetup);
			for (let inst in loop.Instructions)
				inst.With(.FrameSetup);
			for (var inst = rest.mFirst; inst != mPlace; inst = inst.mNext)
				inst.With(.FrameSetup);
		}
	}

	bool NeedsCfaOffset => !mLowering.HasFP(mFunc) && mLowering.NeedsDwarfCFI(mFunc);

	void ProbeBlock(int64 size, int64 alignOffset, int64 probeSize)
	{
		let needsCFI = NeedsCfaOffset;
		void Page(int64 amount)
		{
			Adjust(-amount, false).With(.FrameSetup);
			if (needsCFI)
				CFIOffset(.AdjustCfaOffset, amount, .None);
			Touch();
		}
		int64 done = 0;
		if (probeSize < size + alignOffset)
		{
			done = probeSize - alignOffset;
			Page(done);
		}
		// Calls push a return address, which touches the last page.
		for (; done + probeSize < size; done += probeSize)
			Page(probeSize);
		let rest = size - done;
		if (rest == SlotSize)
			Build(X86.PUSH64r).Use(SlotAX, .Undef).With(.FrameSetup);
		else
			Adjust(-rest, false).With(.FrameSetup);
	}

	void ProbeLoop(int64 size, int64 alignOffset, int64 probeSize)
	{
		var size;
		if (alignOffset != 0)
		{
			Adjust(-alignOffset, false).With(.FrameSetup);
			Touch();
			size -= alignOffset;
		}
		let test = mFunc.AddBlock(mBlock.mSource, mBlock);
		let tail = mFunc.AddBlock(mBlock.mSource, test);
		// Where the loop ends.
		let final = ProbeEnd;
		let bound = size / probeSize * probeSize;
		if (bound <= (mLowering.mHas64BitPointers ? (int64)int32.MaxValue : uint32.MaxValue))
		{
			Build(TargetOpcode.COPY).Def(final).Use(SP).With(.FrameSetup);
			Build(X86.SUB64ri32).Def(final).Use(final).Imm(bound).With(.FrameSetup);
		}
		else
		{
			Build(X86.MOV64ri).Def(final).Imm(-bound).With(.FrameSetup);
			Build(X86.ADD64rr).Def(final).Use(final).Use(SP).With(.FrameSetup);
		}
		let needsCFI = NeedsCfaOffset;
		if (needsCFI)
		{
			CFI(.DefCfaRegister, mLowering.mIs64Bit ? X86.R11 : final, 0, .None);
			CFIOffset(.AdjustCfaOffset, bound, .None);
		}
		{
			let builder = Self(mLowering, test, null, mDebugLoc);
			builder.Adjust(-probeSize, false).With(.FrameSetup);
			builder.Touch();
			builder.Compare(SP, final);
			builder.Jump(test, X86.COND_NE);
			test.AddSuccessor(test);
			test.AddSuccessor(tail);
		}
		tail.Splice(null, mBlock, mPlace, null);
		tail.TransferSuccessorsAndUpdatePHIs(mBlock);
		mBlock.AddSuccessor(test);
		let builder = Self(mLowering, tail, tail.mFirst, mDebugLoc);
		if (size % probeSize != 0)
			builder.Adjust(-(size % probeSize), false).With(.FrameSetup);
		if (needsCFI)
			builder.CFI(.DefCfaRegister, SP, 0, .None);
		LivePhysRegs.RecomputeLiveIns(MachineBasicBlock[?](tail, test));
	}

	// Frame and base pointer around code that destroys them

	/// Pushes the pointers before an instruction, and pops them after another one.
	public static void SaveAround(X86FrameLowering lowering, MachineInstr first, MachineInstr last, bool savesFP, bool savesBP)
	{
		let func = first.Func;
		let push = lowering.PushOpcode, pop = lowering.PopOpcode;
		let count = (savesFP ? 1 : 0) + (savesBP ? 1 : 0);
		// The stack stays aligned for calls.
		let gap = (int64)MathExtras.AlignTo((.)(count * lowering.mSlotSize), lowering.mStackAlign) - count * lowering.mSlotSize;
		let needsCFI = savesFP && lowering.NeedsDwarfCFI(func);
		var before = Self(lowering, first.mParent, first, first.mDebugLoc);
		if (savesFP)
			before.Build(push).Use(lowering.ForSlot(lowering.mFramePointer));
		if (savesBP)
			before.Build(push).Use(lowering.ForSlot(lowering.mBasePointer));
		if (gap != 0)
			before.Update(-gap, false);
		if (needsCFI)
		{
			before.Build(TargetOpcode.CFI_INSTRUCTION).Add(.CFI(func.AddFrameInst(new .(.RememberState))));
			// The saved frame pointer is above the padding, the base pointer and the frame of the call.
			var offset = gap + (savesBP ? lowering.mSlotSize : 0);
			if (func.mInstrInfo.IsFrameSetup(first))
			{
				offset += (.)MathExtras.AlignTo((.)func.mInstrInfo.GetFrameSize(first), lowering.mStackAlign);
				before.mPlace = first.NextBundle;
			}
			before.CFILoadedCfa(lowering.mStackPointer, offset, lowering.mSlotSize * 2);
		}
		let after = Self(lowering, last.mParent, last.NextBundle, last.mDebugLoc);
		if (gap != 0)
			after.Update(gap, false);
		if (savesBP)
			after.Build(pop).Def(lowering.ForSlot(lowering.mBasePointer));
		if (savesFP)
			after.Build(pop).Def(lowering.ForSlot(lowering.mFramePointer));
		if (needsCFI)
			after.Build(TargetOpcode.CFI_INSTRUCTION).Add(.CFI(func.AddFrameInst(new .(.RestoreState))));
	}

	/// Port of X86InstrInfo::buildClearRegister: sets a register to 0. The flags can change.
	public void Clear(MCRegister register)
	{
		let registerInfo = mFunc.mRegisterInfo;
		bool IsIn(int regClass) => registerInfo.GetRegClass(regClass).Contains(register);
		if (Subtarget.HasMMX && IsIn(X86RegClass.VR64))
			return;
		if (registerInfo.IsGeneralPurposeRegister(mFunc, register))
		{
			let part = X86Operand.GetSubSuperRegister(register, 32);
			Build(X86.XOR32rr).Def(part).Use(part, .Undef).Use(part, .Undef);
		}
		else if (IsIn(X86RegClass.VR128))
		{
			if (Subtarget.HasSSE1)
				Build(X86.V_SET0).Def(register);
		}
		else if (IsIn(X86RegClass.VR256))
		{
			if (Subtarget.HasAVX)
				Build(X86.AVX_SET0).Def(register);
		}
		else if (IsIn(X86RegClass.VR512))
		{
			if (Subtarget.HasAVX512)
				Build(X86.AVX512_512_SET0).Def(register);
		}
		else if (IsIn(X86RegClass.VK16) && Subtarget.HasVLX)
			Build(Subtarget.HasBWI ? X86.KSET0Q : X86.KSET0W).Def(register);
	}
}
