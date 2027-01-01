// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86RegisterInfo.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

class X86RegisterInfo : TargetRegisterInfo
{
	public readonly X86Width mWidth;
	public readonly bool mIs64Bit;
	/// The size of what a push writes.
	public readonly int mSlotSize;
	public readonly MCRegister mStackPointer;
	public readonly MCRegister mFramePointer;
	/// Addresses the frame when neither stack nor frame pointer can.
	public readonly MCRegister mBasePointer;

	public this(StringView text, StringView targetText, X86Width width) : base(text, targetText, width.Is64Bit ? X86.RIP : X86.EIP, width.Is64Bit ? 0 : 1)
	{
		mWidth = width;
		mIs64Bit = width.Is64Bit;
		mSlotSize = mIs64Bit ? 8 : 4;
		let isLP64 = width == .LP64;
		mStackPointer = (MCRegister)(isLP64 ? X86.RSP : X86.ESP);
		mFramePointer = (MCRegister)(isLP64 ? X86.RBP : X86.EBP);
		if (!mIs64Bit)
		{
			// The second halves of AX to DX are as good as the first.
			for (int i < NumRegClasses)
			{
				let target = GetRegClass(i);
				if (target.mAlternativeOrderCondition == .In64BitMode)
					target.mAlternativeOrderCondition = .Never;
			}
		}
		mBasePointer = (MCRegister)(isLP64 ? X86.RBX : (mIs64Bit ? X86.EBX : X86.ESI));
	}

	public static Self Of(MachineFunction func) => (.)func.mRegisterInfo;

	static X86Subtarget Subtarget(MachineFunction func) => ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
	static X86MachineFunctionInfo Info(MachineFunction func) => (X86MachineFunctionInfo)func.mInfo;

	// Classes

	public override TargetRegisterClass GetPointerRegClass(int kind = 0) =>
		GetRegClass((mWidth == .LP64) ? X86RegClass.GR64 : (mIs64Bit ? X86RegClass.LOW32_ADDR_ACCESS : X86RegClass.GR32));

	/// In 32-bit code only the registers with a high byte have a low one.
	public override TargetRegisterClass GetSubClassWithSubReg(TargetRegisterClass regClass, int index) =>
		base.GetSubClassWithSubReg(regClass, (!mIs64Bit && (index == X86.sub_8bit)) ? X86.sub_8bit_hi : index);

	public override TargetRegisterClass GetMatchingSuperRegClass(TargetRegisterClass regClass, TargetRegisterClass subClass, int index)
	{
		var regClass;
		if (!mIs64Bit && (index == X86.sub_8bit))
		{
			regClass = base.GetSubClassWithSubReg(regClass, X86.sub_8bit_hi);
			if (regClass == null)
				return null;
		}
		return base.GetMatchingSuperRegClass(regClass, subClass, index);
	}

	/// Flags are copied through a general purpose register.
	public override TargetRegisterClass GetCrossCopyRegClass(TargetRegisterClass regClass) =>
		(regClass.mID == X86RegClass.CCR) ? GetRegClass(mIs64Bit ? X86RegClass.GR64 : X86RegClass.GR32) : regClass;

	public override bool GetAllocationHints(Register register, Span<MCRegister> order, List<MCRegister> result, MachineFunction func, VirtRegMap map,
		LiveRegMatrix matrix)
	{
		let regClass = func.mRegInfo.GetClass(register);
		if (regClass == GetRegClass(X86RegClass.TILE))
			return GetTileHints(register, order, result, func, map, matrix);
		let isComplete = base.GetAllocationHints(register, order, result, func, map, matrix);
		if ((map == null) || CodeGenTuning.sDisableNDDHints || !Subtarget(func).HasNDD || !IsGeneralPurposeClass(regClass))
			return isComplete;
		// Instructions with a new data destination can be compressed if it is the same as the first source, or as the second if they can be exchanged.
		let regInfo = func.mRegInfo;
		let hints = scope HashSet<MCRegister>();
		void AddHint(MachineOperand operand)
		{
			let physical = operand.Reg.IsPhysical ? operand.Reg : map.GetPhysical(operand.Reg);
			if (physical.IsPhysical && !regInfo.IsReserved(physical) && !result.Contains(physical.Physical))
				hints.Add(physical.Physical);
		}
		for (let operand in regInfo.OperandsNoDebug(register))
		{
			let inst = operand.mParent;
			if (X86InstrMapping.GetWithoutNewDest(inst.Opcode) == 0)
				continue;
			let index = inst.IndexOf(operand);
			if (index == 0)
			{
				AddHint(inst[1]);
				if (inst.IsCommutable)
					AddHint(inst[2]);
			}
			else if ((index == 1) || ((index == 2) && inst.IsCommutable))
				AddHint(inst[0]);
		}
		for (let physical in order)
		{
			if (hints.Contains(physical))
				result.Add(physical);
		}
		return isComplete;
	}

	static TileShape GetTileShape(Register register, VirtRegMap map, MachineRegisterInfo regInfo)
	{
		if (map.mShapes.TryGetValue(register, let known))
			return known;
		let def = regInfo.Defs(register).First.mParent;
		let shape = def.IsCopy ? GetTileShape(def[1].Reg, map, regInfo) : TileShape(regInfo, def[1].Reg, def[2].Reg);
		map.mShapes[register] = shape;
		return shape;
	}

	/// A register can have only one shape in the whole function. So the hints are all registers that are free or have the right one, and no other can be used.
	bool GetTileHints(Register register, Span<MCRegister> order, List<MCRegister> result, MachineFunction func, VirtRegMap map, LiveRegMatrix matrix)
	{
		let regInfo = func.mRegInfo;
		let regClass = regInfo.GetClass(register);
		base.GetAllocationHints(register, order, result, func, map, matrix);
		let shape = GetTileShape(register, map, regInfo);
		void AddHint(MCRegister physical)
		{
			if (!regClass.Contains(physical) || regInfo.IsReserved(physical))
				return;
			let other = matrix.GetOneVirtual(physical);
			if (!other.IsValid || GetTileShape(other, map, regInfo).Matches(shape))
				result.Add(physical);
		}
		// Copies come first.
		let copies = scope List<MCRegister>(result.GetEnumerator());
		if (copies.Count > 4)
			copies.Sort();
		result.Clear();
		for (let physical in copies)
			AddHint(physical);
		for (let physical in order)
		{
			if (!copies.Contains(physical))
				AddHint(physical);
		}
		return true;
	}

	public override bool IsGeneralPurposeClass(TargetRegisterClass regClass) =>
		GetRegClass(X86RegClass.GR64).HasSubClassEq(regClass) || GetRegClass(X86RegClass.GR32).HasSubClassEq(regClass) ||
			GetRegClass(X86RegClass.GR16).HasSubClassEq(regClass) || GetRegClass(X86RegClass.GR8).HasSubClassEq(regClass);

	static bool IsNonRex2(TargetRegisterClass regClass)
	{
		switch (regClass.mID)
		{
		case X86RegClass.GR8_NOREX2, X86RegClass.GR16_NOREX2, X86RegClass.GR32_NOREX2, X86RegClass.GR64_NOREX2, X86RegClass.GR32_NOREX2_NOSP,
			X86RegClass.GR64_NOREX2_NOSP, X86RegClass.GR64_with_sub_16bit_in_GR16_NOREX2:
			return true;
		default: return false;
		}
	}

	/// The class without the registers from r16 on.
	public TargetRegisterClass ConstrainRegClassToNonRex2(TargetRegisterClass regClass)
	{
		switch (regClass.mID)
		{
		case X86RegClass.GR8: return GetRegClass(X86RegClass.GR8_NOREX2);
		case X86RegClass.GR16: return GetRegClass(X86RegClass.GR16_NOREX2);
		case X86RegClass.GR32: return GetRegClass(X86RegClass.GR32_NOREX2);
		case X86RegClass.GR64: return GetRegClass(X86RegClass.GR64_NOREX2);
		case X86RegClass.GR32_NOSP: return GetRegClass(X86RegClass.GR32_NOREX2_NOSP);
		case X86RegClass.GR64_NOSP: return GetRegClass(X86RegClass.GR64_NOREX2_NOSP);
		default: return regClass;
		}
	}

	/// The largest class around regClass whose registers can be spilled and copied in the same way.
	public override TargetRegisterClass GetLargestLegalSuperClass(TargetRegisterClass regClass, MachineFunction func)
	{
		// Values that could be in ah must stay out of registers that need a REX prefix.
		if ((regClass.mID == X86RegClass.GR8_NOREX) || IsNonRex2(regClass))
			return regClass;
		let subtarget = Subtarget(func);
		bool IsCandidate(int id)
		{
			switch (id)
			{
			case X86RegClass.FR32, X86RegClass.FR64: return !subtarget.HasAVX512;
			case X86RegClass.VR128, X86RegClass.VR256: return !subtarget.HasVLX;
			case X86RegClass.VR128X, X86RegClass.VR256X: return subtarget.HasVLX;
			case X86RegClass.FR32X, X86RegClass.FR64X: return subtarget.HasAVX512;
			case X86RegClass.GR8, X86RegClass.GR16, X86RegClass.GR32, X86RegClass.GR64, X86RegClass.GR8_NOREX2, X86RegClass.GR16_NOREX2,
				X86RegClass.GR32_NOREX2, X86RegClass.GR64_NOREX2, X86RegClass.RFP32, X86RegClass.RFP64, X86RegClass.RFP80, X86RegClass.VR512_0_15,
				X86RegClass.VR512:
				return true;
			default: return false;
			}
		}
		if (IsCandidate(regClass.mID))
			return regClass;
		for (let id in regClass.mSuperClasses)
		{
			let around = GetRegClass(id);
			if (IsCandidate(id) && (around.mRegSize == regClass.mRegSize))
				return around;
		}
		return regClass;
	}

	public override int GetRegPressureLimit(TargetRegisterClass regClass, MachineFunction func)
	{
		let framePointer = func.mFrameLowering.HasFP(func) ? 1 : 0;
		switch (regClass.mID)
		{
		case X86RegClass.GR32: return 4 - framePointer;
		case X86RegClass.GR64: return 12 - framePointer;
		case X86RegClass.VR128: return mIs64Bit ? 10 : 4;
		case X86RegClass.VR64: return 4;
		default: return 0;
		}
	}

	// Calling conventions

	/// Name of the list of registers that a function with a calling convention preserves, without "CSR_". ofCall is about a call of
	/// such a function, otherwise the question is about the function that is compiled.
	void GetPreservedName(MachineFunction func, uint32 convention, bool ofCall, String name)
	{
		let subtarget = Subtarget(func);
		let hasSSE = subtarget.HasSSE1;
		let hasAVX = subtarget.HasAVX;
		let hasAVX512 = subtarget.HasAVX512;
		let isWin64 = subtarget.IsTargetWin64;
		if (!mIs64Bit)
		{
			switch (convention)
			{
			case 92: name.Append(hasSSE ? "32_RegCall" : "32_RegCall_NoSSE"); return;
			case 83: name.Append(hasAVX512 ? "32_AllRegs_AVX512" : hasAVX ? "32_AllRegs_AVX" : hasSSE ? "32_AllRegs_SSE" : "32_AllRegs"); return;
			case CallingConv.cCXXFastTLS, 77, CallingConv.cCold: name.Append((!ofCall && func.mCallsEHReturn) ? "32EHRet" : "32"); return;
			case 20: name.Append("32"); return;
			}
		}
		switch (convention)
		{
		// ghccc, hipecc
		case 10, 11: name.Append("NoRegs"); return;
		// anyregcc
		case 13: name.Append(hasAVX ? "64_AllRegs_AVX" : "64_AllRegs"); return;
		// preserve_mostcc, preserve_allcc, preserve_nonecc
		case 14: name.Append(isWin64 ? "Win64_RT_MostRegs" : "64_RT_MostRegs"); return;
		case 15: name.Append(hasAVX ? "64_RT_AllRegs_AVX" : "64_RT_AllRegs"); return;
		case 21: name.Append("64_NoneRegs"); return;
		// cxx_fast_tlscc
		case 17: name.Append((!ofCall && Info(func).mIsSplitCSR) ? "64_CXX_TLS_Darwin_PE" : "64_TLS_Darwin"); return;
		// intel_ocl_bicc
		case 77:
			if (isWin64 && !hasAVX)
				break;
			name.Append(isWin64 ? "Win64" : "64", hasAVX512 ? "_Intel_OCL_BI_AVX512" : hasAVX ? "_Intel_OCL_BI_AVX" : "_Intel_OCL_BI");
			return;
		// x86_regcallcc
		case 92: name.Append(isWin64 ? "Win64" : "SysV64", hasSSE ? "_RegCall" : "_RegCall_NoSSE"); return;
		// cfguard_checkcc
		case 19: name.Append(hasSSE ? "Win32_CFGuard_Check" : "Win32_CFGuard_Check_NoSSE"); return;
		case CallingConv.cCold: name.Append("64_MostRegs"); return;
		case CallingConv.cWin64: name.Append((hasSSE || ofCall) ? "Win64" : "Win64_NoSSE"); return;
		// swifttailcc
		case 20: name.Append(isWin64 ? "Win64_SwiftTail" : "64_SwiftTail"); return;
		case CallingConv.cX86_64SysV: name.Append((!ofCall && func.mCallsEHReturn) ? "64EHRet" : "64"); return;
		// x86_intrcc
		case 83: name.Append(hasAVX512 ? "64_AllRegs_AVX512" : hasAVX ? "64_AllRegs_AVX" : hasSSE ? "64_AllRegs" : "64_AllRegs_NoSSE"); return;
		}
		if (mIs64Bit && HasSwiftErrorArgument(func.mSource))
			name.Append(isWin64 ? "Win64_SwiftError" : "64_SwiftError");
		else if (isWin64 || subtarget.IsTargetUEFI64)
			name.Append((hasSSE || ofCall) ? "Win64" : "Win64_NoSSE");
		else if (!mIs64Bit)
			name.Append((!ofCall && func.mCallsEHReturn) ? "32EHRet" : "32");
		else
			name.Append((!ofCall && func.mCallsEHReturn) ? "64EHRet" : "64");
	}

	static bool HasSwiftErrorArgument(BeefLLVM.IR.IRFunction func)
	{
		for (let argument in func.mArgs)
		{
			if (func.mAttributes.HasParam(argument.mIndex, .SwiftError))
				return true;
		}
		return false;
	}

	public override Span<MCRegister> GetCalleeSavedRegs(MachineFunction func)
	{
		if (func.mSource.HasFnAttribute("no_callee_saved_registers"))
			return GetSaveList("CSR_NoRegs");
		let name = scope String("CSR_");
		GetPreservedName(func, func.mSource.HasFnAttribute("no_caller_saved_registers") ? 83 : func.mSource.mCallingConv, false, name);
		return GetSaveList(name);
	}

	public override Span<MCRegister> GetIPRACalleeSavedRegs(MachineFunction func) => GetSaveList(mIs64Bit ? "CSR_IPRA_64" : "CSR_IPRA_32");

	/// The registers that copies save if IsSplitCSR is set.
	public Span<MCRegister> GetCalleeSavedRegsViaCopy(MachineFunction func) =>
		((func.mSource.mCallingConv == CallingConv.cCXXFastTLS) && Info(func).mIsSplitCSR) ? GetSaveList("CSR_64_CXX_TLS_Darwin_ViaCopy") : default;

	public override uint8* GetCallPreservedMask(MachineFunction func, uint32 callingConv)
	{
		let name = scope String("CSR_");
		GetPreservedName(func, callingConv, true, name);
		return FindMask(name);
	}

	/// The Itanium unwinder passes both in the first two return registers.
	public override MCRegister GetExceptionPointer(BeefLLVM.IR.IRFunction func) => (.)((mWidth == .LP64) ? X86.RAX : X86.EAX);
	public override MCRegister GetExceptionSelector(BeefLLVM.IR.IRFunction func) => (.)((mWidth == .LP64) ? X86.RDX : X86.EDX);

	public override uint8* NoPreservedMask => FindMask("CSR_NoRegs");

	public override bool IsArgumentRegister(MachineFunction func, MCRegister register)
	{
		let convention = func.mSource.mCallingConv;
		bool IsAny(params Span<MCRegister> registers)
		{
			for (let candidate in registers)
			{
				if (IsSuperOrSubRegisterEq(candidate, register))
					return true;
			}
			return false;
		}
		if (!mIs64Bit)
			return IsAny(X86.EAX, X86.ECX, X86.EDX) || (Subtarget(func).HasMMX && GetRegClass(X86RegClass.VR64).Contains(register));
		if ((convention == CallingConv.cX86_64SysV) && IsAny(X86.RAX))
			return true;
		if (IsAny(X86.RDX, X86.RCX, X86.R8, X86.R9) || ((convention != CallingConv.cWin64) && IsAny(X86.RDI, X86.RSI)))
			return true;
		return Subtarget(func).HasSSE1 && IsAny(X86.XMM0, X86.XMM1, X86.XMM2, X86.XMM3, X86.XMM4, X86.XMM5, X86.XMM6, X86.XMM7);
	}

	public override bool IsFixedRegister(MachineFunction func, MCRegister register) =>
		IsSuperOrSubRegisterEq(X86.RSP, register) || (func.mFrameLowering.HasFP(func) && IsSuperOrSubRegisterEq(X86.RBP, register));

	// Reserved registers

	public override void GetReservedRegs(MachineFunction func, BitVector reserved)
	{
		let subtarget = Subtarget(func);
		reserved.Resize(NumRegisters);
		reserved.Clear();
		void Reserve(MCRegister register)
		{
			reserved.Add(register);
			for (let part in SubRegs(register))
				reserved.Add(part);
		}
		void ReserveAliases(MCRegister register)
		{
			reserved.Add(register);
			for (let alias in Aliases(register))
				reserved.Add(alias);
		}
		for (let register in MCRegister[?](X86.FPCW, X86.FPSW, X86.MXCSR, X86.SSP, X86.CS, X86.SS, X86.DS, X86.ES, X86.FS, X86.GS))
			reserved.Add(register);
		Reserve(X86.RSP);
		Reserve(X86.RIP);
		if (func.mFrameLowering.HasFP(func) || X86FrameLowering.IsFramePointerReserved(func))
		{
			if (Info(func).mIsFPClobberedByInvoke)
				func.mContext.ReportError("Frame pointer clobbered by function invoke is not supported.");
			Reserve(X86.RBP);
		}
		if (HasBasePointer(func))
		{
			if (Info(func).mIsBPClobberedByInvoke)
				func.mContext.ReportError("Stack realignment in presence of dynamic allocas is not supported with this calling convention.");
			Reserve(X86Operand.GetSubSuperRegister(mBasePointer, 64));
		}
		for (int i < 8)
			reserved.Add(X86.ST0 + i);
		if (!mIs64Bit)
		{
			for (let register in MCRegister[?](X86.SIL, X86.DIL, X86.BPL, X86.SPL, X86.SIH, X86.DIH, X86.BPH, X86.SPH))
				reserved.Add(register);
			for (let register in MCRegister[?](X86.R8, X86.R9, X86.R10, X86.R11, X86.R12, X86.R13, X86.R14, X86.R15))
				ReserveAliases(register);
			for (int i < 8)
				ReserveAliases((.)(X86.XMM8 + i));
		}
		if (!mIs64Bit || !subtarget.HasAVX512)
		{
			for (int i < 16)
				ReserveAliases((.)(X86.XMM16 + i));
		}
		if (!mIs64Bit || !subtarget.HasEGPR)
		{
			for (int register = X86.R16; register <= X86.R31WH; register++)
				reserved.Add(register);
		}
		// graalcc keeps values of its own there.
		if (func.mSource.mCallingConv == 107)
		{
			ReserveAliases(X86.R14);
			ReserveAliases(X86.R15);
		}
	}

	public override int GetNumSupportedRegs(MachineFunction func)
	{
		let subtarget = Subtarget(func);
		return subtarget.HasEGPR ? NumRegisters : subtarget.HasAMXTILE ? X86.TMM7 + 1 : subtarget.HasAVX512 ? X86.K6_K7 + 1 :
			subtarget.HasAVX ? X86.YMM15 + 1 : X86.R15WH + 1;
	}

	// Frame

	static bool CannotUseSP(MachineFunction func) => func.mFrame.mHasVariableSizedObjects || func.mFrame.mHasOpaqueSPAdjustment;

	/// Whether rbx addresses the frame.
	public override bool HasBasePointer(MachineFunction func)
	{
		let info = Info(func);
		if ((info.mStackPointerSave != null) || !CodeGenTuning.sUseBasePointer)
			return false;
		// The frame pointer cannot be used if the frame is aligned more than the arguments, and the stack pointer moves.
		return info.mHasPreallocatedCall || (HasStackRealignment(func) && CannotUseSP(func));
	}

	public override bool CanRealignStack(MachineFunction func)
	{
		if (!base.CanRealignStack(func) || !func.mRegInfo.CanReserve(mFramePointer))
			return false;
		return !CannotUseSP(func) || func.mRegInfo.CanReserve(mBasePointer);
	}

	/// Interrupts can come with any stack pointer, which the processor only aligns in 64-bit mode.
	public override bool ShouldRealignStack(MachineFunction func) => base.ShouldRealignStack(func) || (!mIs64Bit && (func.mSource.mCallingConv == 83));

	public override MCRegister GetFrameRegister(MachineFunction func) => func.mFrameLowering.HasFP(func) ? mFramePointer : mStackPointer;

	public override bool IsGeneralPurposeRegister(MachineFunction func, MCRegister register) => GetRegClass(X86RegClass.GR64).Contains(register) ||
		GetRegClass(X86RegClass.GR32).Contains(register) || GetRegClass(X86RegClass.GR16).Contains(register) || GetRegClass(X86RegClass.GR8).Contains(register);

	/// lea x, [y] can be a copy.
	static bool OptimizeLEAToCopy(MachineInstr inst)
	{
		if (((inst.Opcode != X86.LEA64r) && (inst.Opcode != X86.LEA32r) && (inst.Opcode != X86.LEA64_32r)) || (inst[2].Imm != 1) || (inst[3].Reg != .None) || (inst[4].Imm != 0) ||
			(inst[5].Reg != .None))
			return false;
		var source = inst[1].Reg.Physical;
		if (inst.Opcode == X86.LEA64_32r)
			source = X86Operand.GetSubSuperRegister(source, 32);
		inst.Func.mInstrInfo.CopyPhysReg(inst.mParent, inst, inst.mDebugLoc, inst[0].Reg.Physical, source, inst[1].IsKill, false, false);
		inst.Erase();
		return true;
	}

	public override void EliminateFrameIndex(MachineInstr inst, int64 adjustment, int index)
	{
		let func = inst.Func;
		let lowering = (X86FrameLowering)func.mFrameLowering;
		let frameIndex = inst[index].Index;
		var register = mStackPointer;
		// A return comes after the epilogue, so that the stack pointer is where it was on entry.
		// Funclets save vector registers in frames of their own.
		let block = inst.mParent;
		let terminator = block.FirstTerminator;
		let isFuncletEpilogue = X86FrameLowering.IsFuncletReturn(terminator);
		var offset = inst.IsReturn ? lowering.GetFrameIndexReferenceSP(func, frameIndex, 0) :
			(mIs64Bit && (block.mIsEHFuncletEntry || isFuncletEpilogue)) ? lowering.GetWin64EHFrameIndexReference(func, frameIndex, out register) :
			lowering.GetFrameIndexReference(func, frameIndex, out register);
		if (inst.Opcode == TargetOpcode.LOCAL_ESCAPE)
		{
			inst[index].ChangeToImmediate(offset);
			return;
		}
		// Addresses with the other registers for 32-bit pointers would need another prefix.
		inst[index].ChangeToRegister(((inst.Opcode == X86.LEA64_32r) && GetRegClass(X86RegClass.GR32).Contains(register)) ?
			X86Operand.GetSubSuperRegister(register, 64) : register, .None);
		// The stack pointer moves for calls.
		if (register == mStackPointer)
			offset += adjustment;
		if ((inst.Opcode == TargetOpcode.STACKMAP) || (inst.Opcode == TargetOpcode.PATCHPOINT))
		{
			inst[index + 1].ChangeToImmediate(inst[index + 1].Imm + offset);
			return;
		}
		var displacement = ref inst[index + 3];
		if (!displacement.IsImm)
		{
			displacement.Offset += offset;
			return;
		}
		offset += displacement.Imm;
		if (mIs64Bit && (offset != (int32)offset))
		{
			let scavenger = scope RegScavenger(inst.mParent);
			scavenger.Backward(inst.NextBundle);
			let scratch = scavenger.ScavengeRegisterBackwards(GetRegClass(X86RegClass.GR64), inst, false, 0);
			func.Build(inst.mParent, inst, X86.MOV64ri, inst.mDebugLoc).Def(scratch).Imm(offset);
			displacement.Imm = 0;
			inst[index + 2].ChangeToRegister(scratch, .None);
			return;
		}
		if ((offset != 0) || !OptimizeLEAToCopy(inst))
			displacement.ChangeToImmediate(offset);
	}

	public override void AdjustStackMapLiveOutMask(uint8* mask)
	{
		// The flags can show up after branch folding.
		for (let register in MCRegister[?](X86.EFLAGS, X86.RIP, X86.EIP, X86.IP))
			mask[register >> 3] &= (uint8)~(1 << (register & 7));
	}

	/// Replaces a frame index by a register that holds the address of the arguments. (eliminateFrameIndex with a base register)
	public void ReplaceFrameIndex(MachineInstr inst, int index, Register register, int64 offset)
	{
		if ((inst.Opcode == TargetOpcode.LOCAL_ESCAPE) || (inst.Opcode == TargetOpcode.STACKMAP) || (inst.Opcode == TargetOpcode.PATCHPOINT))
			CodeGenError.Fatal("arguments on the stack for localescape, stack maps and patch points where the base pointer is overwritten are not supported yet");
		inst[index].ChangeToRegister(register, .None);
		var displacement = ref inst[index + 3];
		if (displacement.IsImm)
			displacement.ChangeToImmediate((int32)offset + (int32)displacement.Imm);
		else
			displacement.Offset += offset;
	}

	/// A register that an epilogue can overwrite before the return in front of which it is, or 0.
	public MCRegister FindDeadCallerSavedReg(MachineBasicBlock block, MachineInstr place)
	{
		if (block.mFunc.mCallsEHReturn || (place == null))
			return 0;
		switch (place.Opcode)
		{
		case TargetOpcode.PATCHABLE_RET, X86.RET, X86.RET32, X86.RET64, X86.RETI32, X86.RETI64, X86.TCRETURNdi, X86.TCRETURNri, X86.TCRETURN_WIN64ri,
			X86.TCRETURN_HIPE32ri, X86.TCRETURNmi, X86.TCRETURNdi64, X86.TCRETURNri64, X86.TCRETURNri64_ImpCall, X86.TCRETURNmi64,
			X86.TCRETURN_WINmi64, X86.EH_RETURN, X86.EH_RETURN64:
		default: return 0;
		}
		let live = scope LiveRegUnits(this);
		live.AddLiveOuts(block);
		live.StepBackward(place);
		for (let register in GetRegClass(mIs64Bit ? X86RegClass.GR64_NOSP : X86RegClass.GR32_NOSP).mRegisters)
		{
			if (live.IsAvailable(register) && !block.mFunc.mRegInfo.IsReserved(register))
				return register;
		}
		return 0;
	}
}
