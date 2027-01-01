// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86InstrInfo.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// Target flags of operands: how the assembler gets the address of a symbol.
extension X86II
{
	public const uint16 MO_NO_FLAG = 0;
	public const uint16 MO_GOT_ABSOLUTE_ADDRESS = 1;
	public const uint16 MO_PIC_BASE_OFFSET = 2;
	public const uint16 MO_GOT = 3;
	public const uint16 MO_GOTOFF = 4;
	public const uint16 MO_GOTPCREL = 5;
	public const uint16 MO_GOTPCREL_NORELAX = 6;
	public const uint16 MO_PLT = 7;
	public const uint16 MO_TLSGD = 8;
	public const uint16 MO_TLSLD = 9;
	public const uint16 MO_TLSLDM = 10;
	public const uint16 MO_GOTTPOFF = 11;
	public const uint16 MO_INDNTPOFF = 12;
	public const uint16 MO_TPOFF = 13;
	public const uint16 MO_DTPOFF = 14;
	public const uint16 MO_NTPOFF = 15;
	public const uint16 MO_GOTNTPOFF = 16;
	public const uint16 MO_DLLIMPORT = 17;
	public const uint16 MO_DARWIN_NONLAZY = 18;
	public const uint16 MO_DARWIN_NONLAZY_PIC_BASE = 19;
	public const uint16 MO_TLVP = 20;
	public const uint16 MO_TLVP_PIC_BASE = 21;
	public const uint16 MO_SECREL = 22;
	public const uint16 MO_ABS8 = 23;
	public const uint16 MO_COFFSTUB = 24;
}

/// The instructions of x86.
class X86InstrInfo : TargetInstrInfo
{
	public readonly X86Subtarget mSubtarget;
	public X86RegisterInfo Registers => (X86RegisterInfo)mRegisterInfo;

	public this(X86Subtarget subtarget) : base(X86MCTargetDesc.InstrInfo, X86MCTargetDesc.GetRegisterInfo(subtarget.Width),
		subtarget.IsTarget64BitLP64 ? X86.ADJCALLSTACKDOWN64 : X86.ADJCALLSTACKDOWN32, subtarget.IsTarget64BitLP64 ? X86.ADJCALLSTACKUP64 : X86.ADJCALLSTACKUP32,
		X86.CATCHRET, subtarget.Is64Bit ? X86.RET64 : X86.RET32)
	{
		mSubtarget = subtarget;
	}

	public override MCRegister StackPointer => Registers.mStackPointer;

	TargetRegisterClass Class(int id) => mRegisterInfo.GetRegClass(id);
	bool IsIn(int id, MCRegister register) => Class(id).Contains(register);
	bool AreIn(int id, MCRegister a, MCRegister b) => Class(id).Contains(a) && Class(id).Contains(b);

	/// The classes that depend on the size of pointers, with the numbers that scripts/gen/x86.py gives them.
	TargetRegisterClass GetPointerOperandClass(int number)
	{
		let width = Registers.mWidth;
		switch (number)
		{
		case -2: return Class((width == .LP64) ? X86RegClass.GR64 : (width == .I386) ? X86RegClass.GR32 : X86RegClass.LOW32_ADDR_ACCESS);
		case -3: return Class((width == .LP64) ? X86RegClass.GR64_NOSP : X86RegClass.GR32_NOSP);
		case -4: return Class((width == .LP64) ? X86RegClass.GR64_NOREX : X86RegClass.GR32_NOREX);
		case -5: return Class((width == .LP64) ? X86RegClass.GR64_NOREX_NOSP : X86RegClass.GR32_NOREX_NOSP);
		default: return Class((width == .I386) ? X86RegClass.GR32_TC : X86RegClass.GR64_TC);
		}
	}

	public override TargetRegisterClass GetRegClass(MCInstrDesc desc, int operand)
	{
		var regClass = base.GetRegClass(desc, operand);
		if ((operand < desc.mOperands.Length) && (desc.mOperands[operand].mRegClass < -1))
			regClass = GetPointerOperandClass(desc.mOperands[operand].mRegClass);
		// Not every instruction can have the registers from r16 on as operands.
		if ((regClass == null) || !mSubtarget.HasEGPR || X86II.CanUseApxExtendedReg(desc))
			return regClass;
		return Registers.ConstrainRegClassToNonRex2(regClass);
	}

	public override bool IsCoalescableExtInstr(MachineInstr inst, out Register source, out Register dest, out int subIndex)
	{
		source = dest = .None;
		switch (inst.Opcode)
		{
		case X86.MOVSX16rr8, X86.MOVZX16rr8, X86.MOVSX32rr8, X86.MOVZX32rr8, X86.MOVSX64rr8:
			subIndex = X86.sub_8bit;
			// Not all registers have a low byte in 32-bit mode.
			if (!mSubtarget.Is64Bit)
				return false;
		case X86.MOVSX32rr16, X86.MOVZX32rr16, X86.MOVSX64rr16: subIndex = X86.sub_16bit;
		case X86.MOVSX64rr32: subIndex = X86.sub_32bit;
		default:
			subIndex = 0;
			return false;
		}
		if ((inst[0].SubReg != 0) || (inst[1].SubReg != 0))
			return false;
		source = inst[1].Reg;
		dest = inst[0].Reg;
		return true;
	}

	public override int64 GetSPAdjust(MachineInstr inst)
	{
		if (IsFrameInstr(inst))
		{
			// The second operand of a setup counts bytes that pushes store, that of a destroy those that the callee gives back.
			let size = (int64)MathExtras.AlignTo((.)GetFrameSize(inst), inst.Func.mFrameLowering.mStackAlign) - GetFrameAdjustment(inst);
			return IsFrameSetup(inst) ? size : -size;
		}
		if (inst.IsCall)
		{
			// What the callee pops is in the frame destroy behind the call.
			var next = inst.NextBundle;
			while ((next != null) && (next.Opcode != mCallFrameDestroyOpcode) && !next.IsCall)
				next = next.NextBundle;
			if ((next == null) || (next.Opcode != mCallFrameDestroyOpcode))
				return 0;
			return -next[1].Imm;
		}
		switch (inst.Opcode)
		{
		case X86.PUSH64r, X86.PUSH64rmm, X86.PUSH64rmr, X86.PUSH64i32: return 8;
		case X86.PUSH32r, X86.PUSH32rmm, X86.PUSH32rmr, X86.PUSH32i: return 4;
		default: return 0;
		}
	}

	// Stack slots

	/// Whether the five operands from op on are just the address of a stack slot.
	static bool IsFrameOperand(MachineInstr inst, int op, out int slot)
	{
		slot = 0;
		if (!inst[op + X86.AddrBaseReg].IsFrameIndex || !inst[op + X86.AddrScaleAmt].IsImm || !inst[op + X86.AddrIndexReg].IsReg ||
			!inst[op + X86.AddrDisp].IsImm || (inst[op + X86.AddrScaleAmt].Imm != 1) || inst[op + X86.AddrIndexReg].Reg.IsValid ||
			(inst[op + X86.AddrDisp].Imm != 0))
			return false;
		slot = inst[op + X86.AddrBaseReg].Index;
		return true;
	}

	/// How many bytes a load without any other effect reads, or 0 for other instructions.
	static int GetFrameLoadBytes(int opcode)
	{
		switch (opcode)
		{
		case X86.MOV8rm, X86.KMOVBkm, X86.KMOVBkm_EVEX: return 1;
		case X86.MOV16rm, X86.KMOVWkm, X86.KMOVWkm_EVEX, X86.VMOVSHZrm, X86.VMOVSHZrm_alt: return 2;
		case X86.MOV32rm, X86.MOVSSrm, X86.MOVSSrm_alt, X86.VMOVSSrm, X86.VMOVSSrm_alt, X86.VMOVSSZrm, X86.VMOVSSZrm_alt, X86.KMOVDkm, X86.KMOVDkm_EVEX: return 4;
		case X86.MOV64rm, X86.LD_Fp64m, X86.MOVSDrm, X86.MOVSDrm_alt, X86.VMOVSDrm, X86.VMOVSDrm_alt, X86.VMOVSDZrm, X86.VMOVSDZrm_alt, X86.MMX_MOVD64rm,
			X86.MMX_MOVQ64rm, X86.KMOVQkm, X86.KMOVQkm_EVEX: return 8;
		case X86.MOVAPSrm, X86.MOVUPSrm, X86.MOVAPDrm, X86.MOVUPDrm, X86.MOVDQArm, X86.MOVDQUrm, X86.VMOVAPSrm, X86.VMOVUPSrm, X86.VMOVAPDrm, X86.VMOVUPDrm,
			X86.VMOVDQArm, X86.VMOVDQUrm, X86.VMOVAPSZ128rm, X86.VMOVUPSZ128rm, X86.VMOVAPSZ128rm_NOVLX, X86.VMOVUPSZ128rm_NOVLX, X86.VMOVAPDZ128rm,
			X86.VMOVUPDZ128rm, X86.VMOVDQU8Z128rm, X86.VMOVDQU16Z128rm, X86.VMOVDQA32Z128rm, X86.VMOVDQU32Z128rm, X86.VMOVDQA64Z128rm, X86.VMOVDQU64Z128rm: return 16;
		case X86.VMOVAPSYrm, X86.VMOVUPSYrm, X86.VMOVAPDYrm, X86.VMOVUPDYrm, X86.VMOVDQAYrm, X86.VMOVDQUYrm, X86.VMOVAPSZ256rm, X86.VMOVUPSZ256rm,
			X86.VMOVAPSZ256rm_NOVLX, X86.VMOVUPSZ256rm_NOVLX, X86.VMOVAPDZ256rm, X86.VMOVUPDZ256rm, X86.VMOVDQU8Z256rm, X86.VMOVDQU16Z256rm, X86.VMOVDQA32Z256rm,
			X86.VMOVDQU32Z256rm, X86.VMOVDQA64Z256rm, X86.VMOVDQU64Z256rm: return 32;
		case X86.VMOVAPSZrm, X86.VMOVUPSZrm, X86.VMOVAPDZrm, X86.VMOVUPDZrm, X86.VMOVDQU8Zrm, X86.VMOVDQU16Zrm, X86.VMOVDQA32Zrm, X86.VMOVDQU32Zrm,
			X86.VMOVDQA64Zrm, X86.VMOVDQU64Zrm: return 64;
		default: return 0;
		}
	}
	static int GetFrameStoreBytes(int opcode)
	{
		switch (opcode)
		{
		case X86.MOV8mr, X86.KMOVBmk, X86.KMOVBmk_EVEX: return 1;
		case X86.MOV16mr, X86.KMOVWmk, X86.KMOVWmk_EVEX, X86.VMOVSHZmr: return 2;
		case X86.MOV32mr, X86.MOVSSmr, X86.VMOVSSmr, X86.VMOVSSZmr, X86.KMOVDmk, X86.KMOVDmk_EVEX: return 4;
		case X86.MOV64mr, X86.ST_FpP64m, X86.MOVSDmr, X86.VMOVSDmr, X86.VMOVSDZmr, X86.MMX_MOVD64mr, X86.MMX_MOVQ64mr, X86.MMX_MOVNTQmr, X86.KMOVQmk,
			X86.KMOVQmk_EVEX: return 8;
		case X86.MOVAPSmr, X86.MOVUPSmr, X86.MOVAPDmr, X86.MOVUPDmr, X86.MOVDQAmr, X86.MOVDQUmr, X86.VMOVAPSmr, X86.VMOVUPSmr, X86.VMOVAPDmr, X86.VMOVUPDmr,
			X86.VMOVDQAmr, X86.VMOVDQUmr, X86.VMOVUPSZ128mr, X86.VMOVAPSZ128mr, X86.VMOVUPSZ128mr_NOVLX, X86.VMOVAPSZ128mr_NOVLX, X86.VMOVUPDZ128mr,
			X86.VMOVAPDZ128mr, X86.VMOVDQA32Z128mr, X86.VMOVDQU32Z128mr, X86.VMOVDQA64Z128mr, X86.VMOVDQU64Z128mr, X86.VMOVDQU8Z128mr, X86.VMOVDQU16Z128mr: return 16;
		case X86.VMOVUPSYmr, X86.VMOVAPSYmr, X86.VMOVUPDYmr, X86.VMOVAPDYmr, X86.VMOVDQUYmr, X86.VMOVDQAYmr, X86.VMOVUPSZ256mr, X86.VMOVAPSZ256mr,
			X86.VMOVUPSZ256mr_NOVLX, X86.VMOVAPSZ256mr_NOVLX, X86.VMOVUPDZ256mr, X86.VMOVAPDZ256mr, X86.VMOVDQU8Z256mr, X86.VMOVDQU16Z256mr, X86.VMOVDQA32Z256mr,
			X86.VMOVDQU32Z256mr, X86.VMOVDQA64Z256mr, X86.VMOVDQU64Z256mr: return 32;
		case X86.VMOVUPSZmr, X86.VMOVAPSZmr, X86.VMOVUPDZmr, X86.VMOVAPDZmr, X86.VMOVDQU8Zmr, X86.VMOVDQU16Zmr, X86.VMOVDQA32Zmr, X86.VMOVDQU32Zmr,
			X86.VMOVDQA64Zmr, X86.VMOVDQU64Zmr: return 64;
		default: return 0;
		}
	}

	public override Register IsLoadFromStackSlot(MachineInstr inst, out int slot, out int bytes)
	{
		slot = 0;
		bytes = GetFrameLoadBytes(inst.Opcode);
		return ((bytes != 0) && (inst[0].SubReg == 0) && IsFrameOperand(inst, 1, out slot)) ? inst[0].Reg : .None;
	}
	public override Register IsStoreToStackSlot(MachineInstr inst, out int slot, out int bytes)
	{
		slot = 0;
		bytes = GetFrameStoreBytes(inst.Opcode);
		return ((bytes != 0) && (inst[X86.AddrNumOperands].SubReg == 0) && IsFrameOperand(inst, 0, out slot)) ? inst[X86.AddrNumOperands].Reg : .None;
	}
	public override Register IsLoadFromStackSlotPostFE(MachineInstr inst, out int slot)
	{
		let register = IsLoadFromStackSlot(inst, out slot);
		if (register.IsValid || (GetFrameLoadBytes(inst.Opcode) == 0))
			return register;
		let memory = FindLoadFromStackSlot(inst);
		if (memory == null)
			return .None;
		slot = memory.mPointer.mPseudo.mFrameIndex;
		return inst[0].Reg;
	}
	public override Register IsStoreToStackSlotPostFE(MachineInstr inst, out int slot)
	{
		let register = IsStoreToStackSlot(inst, out slot);
		if (register.IsValid || (GetFrameStoreBytes(inst.Opcode) == 0))
			return register;
		let memory = FindStoreToStackSlot(inst);
		if (memory == null)
			return .None;
		slot = memory.mPointer.mPseudo.mFrameIndex;
		return inst[X86.AddrNumOperands].Reg;
	}

	/// Whether the opcode moves a register of a class to or from memory. isAligned is about the address.
	int GetLoadStoreOpcode(Register register, TargetRegisterClass regClass, bool isAligned, bool isLoad)
	{
		let hasAVX = mSubtarget.HasAVX;
		let hasAVX512 = mSubtarget.HasAVX512;
		let hasVLX = mSubtarget.HasVLX;
		let hasEGPR = mSubtarget.HasEGPR;
		bool Is(int id) => Class(id).HasSubClassEq(regClass);
		int Pick(int load, int store) => isLoad ? load : store;
		switch (regClass.mSpillSize)
		{
		case 8:
			if (mSubtarget.Is64Bit && ((register.IsPhysical && IsHReg(register.Physical)) || Is(X86RegClass.GR8_ABCD_H)))
				return Pick(X86.MOV8rm_NOREX, X86.MOV8mr_NOREX);
			return Pick(X86.MOV8rm, X86.MOV8mr);
		case 16:
			if (Is(X86RegClass.VK16))
				return hasEGPR ? Pick(X86.KMOVWkm_EVEX, X86.KMOVWmk_EVEX) : Pick(X86.KMOVWkm, X86.KMOVWmk);
			return Pick(X86.MOV16rm, X86.MOV16mr);
		case 32:
			if (Is(X86RegClass.GR32))
				return Pick(X86.MOV32rm, X86.MOV32mr);
			if (Is(X86RegClass.FR32X))
				return hasAVX512 ? Pick(X86.VMOVSSZrm_alt, X86.VMOVSSZmr) : hasAVX ? Pick(X86.VMOVSSrm_alt, X86.VMOVSSmr) : Pick(X86.MOVSSrm_alt, X86.MOVSSmr);
			if (Is(X86RegClass.RFP32))
				return Pick(X86.LD_Fp32m, X86.ST_Fp32m);
			if (Is(X86RegClass.VK32))
				return hasEGPR ? Pick(X86.KMOVDkm_EVEX, X86.KMOVDmk_EVEX) : Pick(X86.KMOVDkm, X86.KMOVDmk);
			// All pairs of mask registers share the instructions for the widest one.
			if (Is(X86RegClass.VK1PAIR) || Is(X86RegClass.VK2PAIR) || Is(X86RegClass.VK4PAIR) || Is(X86RegClass.VK8PAIR) || Is(X86RegClass.VK16PAIR))
				return Pick(X86.MASKPAIR16LOAD, X86.MASKPAIR16STORE);
			if (Is(X86RegClass.FR16) || Is(X86RegClass.FR16X))
				return mSubtarget.HasFP16 ? Pick(X86.VMOVSHZrm_alt, X86.VMOVSHZmr) : Pick(X86.MOVSHPrm, X86.MOVSHPmr);
		case 64:
			if (Is(X86RegClass.GR64))
				return Pick(X86.MOV64rm, X86.MOV64mr);
			if (Is(X86RegClass.FR64X))
				return hasAVX512 ? Pick(X86.VMOVSDZrm_alt, X86.VMOVSDZmr) : hasAVX ? Pick(X86.VMOVSDrm_alt, X86.VMOVSDmr) : Pick(X86.MOVSDrm_alt, X86.MOVSDmr);
			if (Is(X86RegClass.VR64))
				return Pick(X86.MMX_MOVQ64rm, X86.MMX_MOVQ64mr);
			if (Is(X86RegClass.RFP64))
				return Pick(X86.LD_Fp64m, X86.ST_Fp64m);
			if (Is(X86RegClass.VK64))
				return hasEGPR ? Pick(X86.KMOVQkm_EVEX, X86.KMOVQmk_EVEX) : Pick(X86.KMOVQkm, X86.KMOVQmk);
		case 80: return Pick(X86.LD_Fp80m, X86.ST_FpP80m);
		case 128:
			if (Is(X86RegClass.VR128X))
			{
				if (isAligned)
					return hasVLX ? Pick(X86.VMOVAPSZ128rm, X86.VMOVAPSZ128mr) : hasAVX512 ? Pick(X86.VMOVAPSZ128rm_NOVLX, X86.VMOVAPSZ128mr_NOVLX) :
						hasAVX ? Pick(X86.VMOVAPSrm, X86.VMOVAPSmr) : Pick(X86.MOVAPSrm, X86.MOVAPSmr);
				return hasVLX ? Pick(X86.VMOVUPSZ128rm, X86.VMOVUPSZ128mr) : hasAVX512 ? Pick(X86.VMOVUPSZ128rm_NOVLX, X86.VMOVUPSZ128mr_NOVLX) :
					hasAVX ? Pick(X86.VMOVUPSrm, X86.VMOVUPSmr) : Pick(X86.MOVUPSrm, X86.MOVUPSmr);
			}
		case 256:
			if (isAligned)
				return hasVLX ? Pick(X86.VMOVAPSZ256rm, X86.VMOVAPSZ256mr) : hasAVX512 ? Pick(X86.VMOVAPSZ256rm_NOVLX, X86.VMOVAPSZ256mr_NOVLX) :
					Pick(X86.VMOVAPSYrm, X86.VMOVAPSYmr);
			return hasVLX ? Pick(X86.VMOVUPSZ256rm, X86.VMOVUPSZ256mr) : hasAVX512 ? Pick(X86.VMOVUPSZ256rm_NOVLX, X86.VMOVUPSZ256mr_NOVLX) :
				Pick(X86.VMOVUPSYrm, X86.VMOVUPSYmr);
		case 512: return isAligned ? Pick(X86.VMOVAPSZrm, X86.VMOVAPSZmr) : Pick(X86.VMOVUPSZrm, X86.VMOVUPSZmr);
		case 8192: return hasEGPR ? Pick(X86.TILELOADD_EVEX, X86.TILESTORED_EVEX) : Pick(X86.TILELOADD, X86.TILESTORED);
		}
		Runtime.FatalError(scope $"cannot spill registers of class {regClass.mName}");
	}

	/// Whether the address of a slot is aligned well enough for a class.
	bool IsSlotAligned(MachineFunction func, int slot, TargetRegisterClass regClass) =>
		(func.mFrameLowering.mStackAlign >= (uint64)Math.Max(regClass.mSpillSize / 8, 16)) ||
			(mRegisterInfo.CanRealignStack(func) && !MachineFrameInfo.IsFixedIndex(slot));

	/// Adds the operands of the address of a stack slot, and the memory operand for it.
	public static MachineInstr AddFrameReference(MachineInstr inst, MachineFunction func, int slot, int64 offset = 0)
	{
		inst.Frame(slot).Imm(1).Use(.None).Imm(offset).Use(.None);
		let object = ref func.mFrame[slot];
		MachineMemOperand.Flags flags = .None;
		if (inst.mDesc.Has(.MayLoad))
			flags |= .Load;
		if (inst.mDesc.Has(.MayStore))
			flags |= .Store;
		let pointer = MachinePointerInfo(func.mPseudoSourceValues.GetFixedStack(slot), offset);
		inst.AddMemOperand(func.CreateMemOperand(pointer, flags, .Scalar(object.mSize * 8), object.mAlign), func);
		return inst;
	}

	/// The stride of a tile, which is the index register of the address.
	void SetTileStride(MachineBasicBlock block, MachineInstr inst, int index)
	{
		let stride = block.mFunc.mRegInfo.CreateVirtual(Class(X86RegClass.GR64_NOSP));
		block.mFunc.Build(block, inst, X86.MOV64ri).Def(stride).Imm(64);
		inst[index].Reg = stride;
		inst[index].IsKill = true;
	}

	public override void StoreRegToStackSlot(MachineBasicBlock block, MachineInstr before, Register source, bool isKill, int slot, TargetRegisterClass regClass,
		Register original, MachineInstr.Flags flags)
	{
		let func = block.mFunc;
		let opcode = GetLoadStoreOpcode(source, regClass, IsSlotAligned(func, slot, regClass), false);
		let inst = AddFrameReference(func.Build(block, before, opcode), func, slot).Use(source, isKill ? RegState.Kill : .None);
		if ((opcode == X86.TILESTORED) || (opcode == X86.TILESTORED_EVEX))
			SetTileStride(block, inst, X86.AddrIndexReg);
		else
			inst.With(flags);
	}

	public override void LoadRegFromStackSlot(MachineBasicBlock block, MachineInstr before, Register dest, int slot, TargetRegisterClass regClass,
		Register original, int subReg, MachineInstr.Flags flags)
	{
		Runtime.Assert(subReg == 0, "x86 cannot load parts of registers from stack slots");
		let func = block.mFunc;
		let opcode = GetLoadStoreOpcode(dest, regClass, IsSlotAligned(func, slot, regClass), true);
		let inst = AddFrameReference(func.Build(block, before, opcode).Def(dest), func, slot);
		if ((opcode == X86.TILELOADD) || (opcode == X86.TILELOADD_EVEX))
			SetTileStride(block, inst, 1 + X86.AddrIndexReg);
		else
			inst.With(flags);
	}

	// Rematerialization

	/// Whether the register holds the address of the code itself, as 32-bit code uses it.
	static bool IsPICBase(Register register, MachineRegisterInfo regInfo)
	{
		if (!register.IsVirtual)
			return false;
		bool found = false;
		for (let inst in regInfo.DefInstructions(register))
		{
			if (inst.Opcode != X86.MOVPC32r)
				return false;
			found = true;
		}
		return found;
	}

	protected override bool IsReMaterializableImpl(MachineInstr inst)
	{
		bool HasNoIndex() => inst[1 + X86.AddrScaleAmt].IsImm && inst[1 + X86.AddrIndexReg].IsReg && !inst[1 + X86.AddrIndexReg].Reg.IsValid;
		switch (inst.Opcode)
		{
		case X86.LOAD_STACK_GUARD, X86.LD_Fp032, X86.LD_Fp064, X86.LD_Fp080, X86.LD_Fp132, X86.LD_Fp164, X86.LD_Fp180, X86.AVX1_SETALLONES, X86.AVX2_SETALLONES,
			X86.AVX512_128_SET0, X86.AVX512_256_SET0, X86.AVX512_512_SET0, X86.AVX512_128_SETALLONES, X86.AVX512_256_SETALLONES, X86.AVX512_512_SETALLONES,
			X86.AVX512_FsFLD0SD, X86.AVX512_FsFLD0SH, X86.AVX512_FsFLD0SS, X86.AVX512_FsFLD0F128, X86.AVX_SET0, X86.FsFLD0SD, X86.FsFLD0SS, X86.FsFLD0SH,
			X86.FsFLD0F128, X86.KSET0B, X86.KSET0D, X86.KSET0Q, X86.KSET0W, X86.KSET1B, X86.KSET1D, X86.KSET1Q, X86.KSET1W, X86.MMX_SET0, X86.MOV32ImmSExti8,
			X86.MOV32r0, X86.MOV32r1, X86.MOV32r_1, X86.MOV32ri64, X86.MOV64ImmSExti8, X86.V_SET0, X86.V_SETALLONES, X86.MOV16ri, X86.MOV32ri, X86.MOV64ri,
			X86.MOV64ri32, X86.MOV8ri, X86.PTILEZEROV:
			return true;
		case X86.MOV8rm, X86.MOV8rm_NOREX, X86.MOV16rm, X86.MOV32rm, X86.MOV64rm, X86.MOVSSrm, X86.MOVSSrm_alt, X86.MOVSDrm, X86.MOVSDrm_alt, X86.MOVAPSrm,
			X86.MOVUPSrm, X86.MOVAPDrm, X86.MOVUPDrm, X86.MOVDQArm, X86.MOVDQUrm, X86.VMOVSSrm, X86.VMOVSSrm_alt, X86.VMOVSDrm, X86.VMOVSDrm_alt, X86.VMOVAPSrm,
			X86.VMOVUPSrm, X86.VMOVAPDrm, X86.VMOVUPDrm, X86.VMOVDQArm, X86.VMOVDQUrm, X86.VMOVAPSYrm, X86.VMOVUPSYrm, X86.VMOVAPDYrm, X86.VMOVUPDYrm,
			X86.VMOVDQAYrm, X86.VMOVDQUYrm, X86.MMX_MOVD64rm, X86.MMX_MOVQ64rm, X86.VBROADCASTSSrm, X86.VBROADCASTSSYrm, X86.VBROADCASTSDYrm,
			X86.VPBROADCASTBZ128rm, X86.VPBROADCASTBZ256rm, X86.VPBROADCASTBZrm, X86.VBROADCASTF32X2Z256rm, X86.VBROADCASTF32X2Zrm, X86.VBROADCASTI32X2Z128rm,
			X86.VBROADCASTI32X2Z256rm, X86.VBROADCASTI32X2Zrm, X86.VPBROADCASTWZ128rm, X86.VPBROADCASTWZ256rm, X86.VPBROADCASTWZrm, X86.VPBROADCASTDZ128rm,
			X86.VPBROADCASTDZ256rm, X86.VPBROADCASTDZrm, X86.VBROADCASTSSZ128rm, X86.VBROADCASTSSZ256rm, X86.VBROADCASTSSZrm, X86.VPBROADCASTQZ128rm,
			X86.VPBROADCASTQZ256rm, X86.VPBROADCASTQZrm, X86.VBROADCASTSDZ256rm, X86.VBROADCASTSDZrm, X86.VMOVSSZrm, X86.VMOVSSZrm_alt, X86.VMOVSDZrm,
			X86.VMOVSDZrm_alt, X86.VMOVSHZrm, X86.VMOVSHZrm_alt, X86.VMOVAPDZ128rm, X86.VMOVAPDZ256rm, X86.VMOVAPDZrm, X86.VMOVAPSZ128rm, X86.VMOVAPSZ256rm,
			X86.VMOVAPSZ128rm_NOVLX, X86.VMOVAPSZ256rm_NOVLX, X86.VMOVAPSZrm, X86.VMOVDQA32Z128rm, X86.VMOVDQA32Z256rm, X86.VMOVDQA32Zrm, X86.VMOVDQA64Z128rm,
			X86.VMOVDQA64Z256rm, X86.VMOVDQA64Zrm, X86.VMOVDQU16Z128rm, X86.VMOVDQU16Z256rm, X86.VMOVDQU16Zrm, X86.VMOVDQU32Z128rm, X86.VMOVDQU32Z256rm,
			X86.VMOVDQU32Zrm, X86.VMOVDQU64Z128rm, X86.VMOVDQU64Z256rm, X86.VMOVDQU64Zrm, X86.VMOVDQU8Z128rm, X86.VMOVDQU8Z256rm, X86.VMOVDQU8Zrm,
			X86.VMOVUPDZ128rm, X86.VMOVUPDZ256rm, X86.VMOVUPDZrm, X86.VMOVUPSZ128rm, X86.VMOVUPSZ256rm, X86.VMOVUPSZ128rm_NOVLX, X86.VMOVUPSZ256rm_NOVLX,
			X86.VMOVUPSZrm:
			// Loads from a constant pool or the global offset table.
			if (!inst[1 + X86.AddrBaseReg].IsReg || !HasNoIndex() || !inst.IsDereferenceableInvariantLoad)
				break;
			let register = inst[1 + X86.AddrBaseReg].Reg;
			if (!register.IsValid || (register == X86.RIP))
				return true;
			// A load through the base for position independent code would make that live longer.
			if (!inst[1 + X86.AddrDisp].IsGlobal && IsPICBase(register, inst.Func.mRegInfo))
				return true;
		case X86.LEA32r, X86.LEA64r:
			if (!HasNoIndex() || inst[1 + X86.AddrDisp].IsReg)
				break;
			// lea of a frame index, or of something without a register
			if (!inst[1 + X86.AddrBaseReg].IsReg || !inst[1 + X86.AddrBaseReg].Reg.IsValid || IsPICBase(inst[1 + X86.AddrBaseReg].Reg, inst.Func.mRegInfo))
				return true;
		}
		return base.IsReMaterializableImpl(inst);
	}

	public override void ReMaterialize(MachineBasicBlock block, MachineInstr before, Register dest, int subIndex, MachineInstr original)
	{
		// MOV32r0 and the like change the flags.
		if (!original.ModifiesRegister((MCRegister)X86.EFLAGS, mRegisterInfo) ||
			(block.ComputeRegisterLiveness(mRegisterInfo, X86.EFLAGS, before) == .Dead))
		{
			base.ReMaterialize(block, before, dest, subIndex, original);
			return;
		}
		int64 value;
		switch (original.Opcode)
		{
		case X86.MOV32r0: value = 0;
		case X86.MOV32r1: value = 1;
		case X86.MOV32r_1: value = -1;
		default: Runtime.FatalError("cannot rematerialize an instruction that changes the flags");
		}
		let inst = block.mFunc.Build(block, before, X86.MOV32ri, original.mDebugLoc).Add(original[0]).Imm(value);
		inst.SubstituteRegister(original[0].Reg, dest, subIndex, mRegisterInfo);
	}

	// Conditions

	/// Index of the operand with the condition, or -1.
	public static int GetConditionOperand(MCInstrDesc desc)
	{
		switch (desc.mOpcode)
		{
		case X86.JCC_1, X86.JCC_2, X86.JCC_4, X86.SETCCm, X86.SETCCm_EVEX, X86.SETCCr, X86.SETCCr_EVEX, X86.SETZUCCm, X86.SETZUCCr:
		case X86.CMOV16rm, X86.CMOV16rm_ND, X86.CMOV16rr, X86.CMOV16rr_ND, X86.CMOV32rm, X86.CMOV32rm_ND, X86.CMOV32rr, X86.CMOV32rr_ND, X86.CMOV64rm,
			X86.CMOV64rm_ND, X86.CMOV64rr, X86.CMOV64rr_ND:
		default:
			if (((desc.mOpcode < X86.CFCMOV16mr) || (desc.mOpcode > X86.CFCMOV64rr_REV)) && ((desc.mOpcode < X86.CCMP16mi) || (desc.mOpcode > X86.CCMP8rr_REV)) &&
				((desc.mOpcode < X86.CTEST16mi) || (desc.mOpcode > X86.CTEST8rr)))
				return -1;
		}
		return desc.mOperands.Length - 1;
	}
	public static int GetCondition(MachineInstr inst)
	{
		let operand = GetConditionOperand(inst.mDesc);
		return (operand < 0) ? X86.COND_INVALID : (int)inst[operand].Imm;
	}
	public static bool IsJCC(int opcode) => (opcode == X86.JCC_1) || (opcode == X86.JCC_2) || (opcode == X86.JCC_4);
	public static int GetBranchCondition(MachineInstr inst) => IsJCC(inst.Opcode) ? GetCondition(inst) : X86.COND_INVALID;

	/// The flags that a conditional compare sets when its condition is false, so that the given condition does not hold then.
	public static int GetCCMPCondFlagsFromCondCode(int condition)
	{
		const int cCF = 1;
		const int cZF = 2;
		const int cSF = 4;
		const int cOF = 8;
		const int cPF = cCF;
		switch (condition)
		{
		case X86.COND_NO, X86.COND_NE, X86.COND_GE, X86.COND_G, X86.COND_AE, X86.COND_A, X86.COND_NS, X86.COND_NP: return 0;
		case X86.COND_O: return cOF;
		case X86.COND_B, X86.COND_BE: return cCF;
		case X86.COND_E, X86.COND_LE: return cZF;
		case X86.COND_S, X86.COND_L: return cSF;
		case X86.COND_P: return cPF;
		default: Runtime.FatalError("Illegal condition code!");
		}
	}

	public static bool HasLockPrefix(MachineInstr inst) => (inst.mDesc.mTSFlags & X86II.LOCK) != 0;

	/// Whether an address computation adds up a base, an index and an offset.
	public static bool IsThreeOperandsLEA(MachineInstr inst)
	{
		switch (inst.Opcode)
		{
		case X86.LEA32r, X86.LEA64r, X86.LEA64_32r, X86.LEA16r:
		default: return false;
		}
		let displacement = ref inst.mOperands[1 + X86.AddrDisp];
		return inst.mOperands[1 + X86.AddrBaseReg].IsReg && inst.mOperands[1 + X86.AddrBaseReg].Reg.IsValid && inst.mOperands[1 + X86.AddrIndexReg].IsReg &&
			inst.mOperands[1 + X86.AddrIndexReg].Reg.IsValid && ((displacement.IsImm && (displacement.Imm != 0)) || displacement.IsGlobal);
	}

	public static int GetOppositeCondition(int condition)
	{
		if (condition < 16)
			return condition ^ 1;
		return (condition == X86.COND_NE_OR_P) ? X86.COND_E_AND_NP : X86.COND_NE_OR_P;
	}

	/// The condition after the operands of the comparison changed places.
	public static int GetSwappedCondition(int condition)
	{
		switch (condition)
		{
		case X86.COND_E, X86.COND_NE: return condition;
		case X86.COND_L: return X86.COND_G;
		case X86.COND_LE: return X86.COND_GE;
		case X86.COND_G: return X86.COND_L;
		case X86.COND_GE: return X86.COND_LE;
		case X86.COND_B: return X86.COND_A;
		case X86.COND_BE: return X86.COND_AE;
		case X86.COND_A: return X86.COND_B;
		case X86.COND_AE: return X86.COND_BE;
		default: return X86.COND_INVALID;
		}
	}

	// Branches

	/// Where a block goes if it does not take the branch to target. Null if that is not clear.
	static MachineBasicBlock GetFallThroughBlock(MachineBasicBlock block, MachineBasicBlock target)
	{
		MachineBasicBlock result = null;
		for (let successor in block.mSuccessors)
		{
			if (successor.mIsEHPad || ((successor == target) && (result != null)))
				continue;
			// Two others are too many.
			if ((result != null) && (result != target))
				return null;
			result = successor;
		}
		return result;
	}

	public override bool AnalyzeBranch(MachineBasicBlock block, out MachineBasicBlock target, out MachineBasicBlock otherwise, List<MachineOperand> condition,
		bool allowModify)
	{
		target = otherwise = null;
		var inst = block.LastBundle;
		while (inst != null)
		{
			let previous = inst.PrevBundle;
			defer { inst = previous; }
			if (inst.IsDebugInstr)
				continue;
			// Behind the last instruction that is no terminator, all is known.
			if (!IsUnpredicatedTerminator(inst))
				break;
			if (!inst.IsBranch)
				return true;
			if (inst.Opcode == X86.JMP_1)
			{
				if (!allowModify)
				{
					target = inst[0].Block;
					continue;
				}
				// Nothing behind an unconditional branch is executed.
				block.Erase(inst.NextBundle, null);
				condition.Clear();
				otherwise = null;
				if (block.IsLayoutSuccessor(inst[0].Block))
				{
					target = null;
					inst.Erase();
				}
				else
					target = inst[0].Block;
				continue;
			}
			var code = GetBranchCondition(inst);
			if (code == X86.COND_INVALID)
				return true;
			// A branch on undefined flags may go anywhere.
			let flags = inst.FindUse((MCRegister)X86.EFLAGS, null);
			if (inst[flags].IsUndef)
				return true;
			let dest = inst[0].Block;
			if (condition.IsEmpty)
			{
				otherwise = target;
				target = dest;
				condition.Add(.Imm(code));
				continue;
			}
			// Two branches to the same block, or one of the pairs that compare floating point numbers for equality.
			let old = (int)condition[0].Imm;
			if ((old == code) && (target == dest))
				continue;
			if ((target == dest) && (((old == X86.COND_P) && (code == X86.COND_NE)) || ((old == X86.COND_NE) && (code == X86.COND_P))))
				code = X86.COND_NE_OR_P;
			else if (((old == X86.COND_NP) && (code == X86.COND_NE)) || ((old == X86.COND_E) && (code == X86.COND_P)))
			{
				if (dest != (otherwise ?? GetFallThroughBlock(block, target)))
					return true;
				code = X86.COND_E_AND_NP;
			}
			else
				return true;
			condition[0].Imm = code;
		}
		return false;
	}

	public override bool AnalyzeBranchPredicate(MachineBasicBlock block, out MachineBranchPredicate predicate, bool allowModify)
	{
		predicate = .();
		let condition = scope List<MachineOperand>();
		if (AnalyzeBranch(block, out predicate.mTrue, out predicate.mFalse, condition, allowModify) || (condition.Count != 1))
			return true;
		if (predicate.mFalse == null)
			predicate.mFalse = block.mNext;
		// The instruction that sets the flags.
		MachineInstr definition = null;
		bool isSingleUse = true;
		for (var inst = block.LastBundle?.PrevBundle; inst != null; inst = inst.PrevBundle)
		{
			if (inst.ModifiesRegister((MCRegister)X86.EFLAGS, mRegisterInfo))
			{
				definition = inst;
				break;
			}
			if (inst.ReadsRegister((MCRegister)X86.EFLAGS, mRegisterInfo))
				isSingleUse = false;
		}
		if (definition == null)
			return true;
		for (let successor in block.mSuccessors)
			isSingleUse &= !successor.IsLiveIn(X86.EFLAGS);
		predicate.mConditionDef = definition;
		predicate.mIsSingleUse = isSingleUse;
		let code = condition[0].Imm;
		// The only comparison that is understood is that with zero.
		if ((definition.Opcode != (mSubtarget.Is64Bit ? X86.TEST64rr : X86.TEST32rr)) || (definition.NumOperands != 3) || !definition[0].IsIdenticalTo(definition[1]) ||
			((code != X86.COND_NE) && (code != X86.COND_E)))
			return true;
		predicate.mLeft = definition[0];
		predicate.mRight = .Imm(0);
		predicate.mPredicate = (code == X86.COND_NE) ? .NotEqual : .Equal;
		return false;
	}

	public override bool GetAddressOfMemoryOp(MachineInstr inst, out Register baseReg, out Register scaled, out int64 scale, out int64 displacement)
	{
		baseReg = scaled = .None;
		scale = displacement = 0;
		var start = X86II.GetMemoryOperandNo(inst.mDesc.mTSFlags);
		if (start < 0)
			return false;
		start += X86II.GetOperandBias(inst.mDesc);
		// The base can be a stack slot, and the displacement can be symbolic.
		if (!inst[start + X86.AddrBaseReg].IsReg || !inst[start + X86.AddrDisp].IsImm)
			return false;
		baseReg = inst[start + X86.AddrBaseReg].Reg;
		scaled = inst[start + X86.AddrIndexReg].Reg;
		scale = inst[start + X86.AddrScaleAmt].Imm;
		displacement = inst[start + X86.AddrDisp].Imm;
		return true;
	}

	public override bool GetConstantDefinedInRegister(MachineInstr inst, Register register, out int64 value)
	{
		value = 0;
		var move = inst;
		var target = register;
		// Follow use-def for SUBREG_TO_REG to find the real move immediate instruction. It is quite common for x86-64.
		if (inst.Opcode == X86.SUBREG_TO_REG)
		{
			if (!inst[1].IsImm || (inst[1].Imm != 0) || (inst[3].Imm != X86.sub_32bit))
				return false;
			target = inst[2].Reg;
			move = inst.mParent.mFunc.mRegInfo.GetUniqueDef(target);
			if (move == null)
				return false;
		}
		switch (move.Opcode)
		{
		case X86.MOV32r0: return move[0].Reg == target;
		case X86.MOV32ri, X86.MOV64ri, X86.MOV32ri64, X86.MOV8ri:
			// The source can be a global address.
			if (!move[1].IsImm || (move[0].Reg != target))
				return false;
			value = move[1].Imm;
			return true;
		default: return false;
		}
	}

	public override bool PreservesZeroValueInRegister(MachineInstr inst, Register register, TargetRegisterInfo registerInfo)
	{
		if (!inst.ModifiesRegister(register, registerInfo))
			return true;
		switch (inst.Opcode)
		{
		// Shift right/left of a null unto itself is still a null, i.e. rax = shl rax X.
		case X86.SHR64ri, X86.SHR32ri, X86.SHL64ri, X86.SHL32ri: return (inst[0].Reg == register) && (inst[1].Reg == register);
		// Zero extend of a sub-reg into itself does not change the null value.
		case X86.MOV32rr:
			for (let operand in ref inst.mOperands)
			{
				if (!registerInfo.IsSubRegisterEq(register.Physical, operand.Reg.Physical))
					return false;
			}
			return true;
		default: return false;
		}
	}

	public override int RemoveBranch(MachineBasicBlock block)
	{
		int count = 0;
		var inst = block.LastBundle;
		while (inst != null)
		{
			let previous = inst.PrevBundle;
			if (!inst.IsDebugInstr)
			{
				if ((inst.Opcode != X86.JMP_1) && (GetBranchCondition(inst) == X86.COND_INVALID))
					break;
				inst.Erase();
				count++;
			}
			inst = previous;
		}
		return count;
	}

	public override bool CanInsertSelect(MachineBasicBlock block, Span<MachineOperand> condition, Register dest, Register ifTrue, Register ifFalse, out int32 conditionCycles,
		out int32 trueCycles, out int32 falseCycles)
	{
		// As for processors from Merom to Sandy Bridge.
		conditionCycles = trueCycles = falseCycles = 2;
		// Conditions of two flags need two instructions.
		if (!mSubtarget.CanUseCMOV || (condition.Length != 1) || (condition[0].Imm > X86.COND_G))
			return false;
		let regInfo = block.mFunc.mRegInfo;
		let registerInfo = block.mFunc.mRegisterInfo;
		let regClass = registerInfo.GetCommonSubClass(regInfo.GetClass(ifTrue), regInfo.GetClass(ifFalse));
		return (regClass != null) && (registerInfo.GetRegClass(X86RegClass.GR16).HasSubClassEq(regClass) || registerInfo.GetRegClass(X86RegClass.GR32).HasSubClassEq(regClass) ||
			registerInfo.GetRegClass(X86RegClass.GR64).HasSubClassEq(regClass));
	}

	public override void InsertSelect(MachineBasicBlock block, MachineInstr before, MDNode debugLoc, Register dest, Span<MachineOperand> condition, Register ifTrue, Register ifFalse)
	{
		int opcode;
		switch (block.mFunc.mRegInfo.GetClass(dest).mRegSize)
		{
		case 16: opcode = mSubtarget.HasNDD ? X86.CMOV16rr_ND : X86.CMOV16rr;
		case 32: opcode = mSubtarget.HasNDD ? X86.CMOV32rr_ND : X86.CMOV32rr;
		default: opcode = mSubtarget.HasNDD ? X86.CMOV64rr_ND : X86.CMOV64rr;
		}
		block.mFunc.Build(block, before, opcode, debugLoc).Def(dest).Reg(ifFalse).Reg(ifTrue).Imm(condition[0].Imm);
	}

	public override int InsertBranch(MachineBasicBlock block, MachineBasicBlock target, MachineBasicBlock otherwise, Span<MachineOperand> condition, MDNode debugLoc)
	{
		int count = 0;
		void Jump(MachineBasicBlock dest)
		{
			block.mFunc.Build(block, null, X86.JMP_1, debugLoc).Block(dest);
			count++;
		}
		void JumpIf(MachineBasicBlock dest, int code)
		{
			block.mFunc.Build(block, null, X86.JCC_1, debugLoc).Block(dest).Imm(code);
			count++;
		}
		if (condition.IsEmpty)
		{
			Jump(target);
			return count;
		}
		let code = (int)condition[0].Imm;
		switch (code)
		{
		case X86.COND_NE_OR_P:
			JumpIf(target, X86.COND_NE);
			JumpIf(target, X86.COND_P);
		case X86.COND_E_AND_NP:
			JumpIf(otherwise ?? GetFallThroughBlock(block, target), X86.COND_NE);
			JumpIf(target, X86.COND_NP);
		default: JumpIf(target, code);
		}
		if (otherwise != null)
			Jump(otherwise);
		return count;
	}

	public override bool ReverseBranchCondition(List<MachineOperand> condition)
	{
		condition[0].Imm = GetOppositeCondition((int)condition[0].Imm);
		return false;
	}

	public override bool IsUnconditionalTailCall(MachineInstr inst)
	{
		switch (inst.Opcode)
		{
		case X86.TCRETURNdi, X86.TCRETURNri, X86.TCRETURNmi, X86.TCRETURNdi64, X86.TCRETURNri64, X86.TCRETURNri64_ImpCall, X86.TCRETURNmi64: return true;
		default: return false;
		}
	}

	public override bool CanMakeTailCallConditional(List<MachineOperand> condition, MachineInstr tailCall)
	{
		let func = tailCall.mParent.mFunc;
		// The kernel patches calls of thunks, which must not be conditional.
		if ((func.TargetMachine?.mCodeModel == .Kernel) && tailCall[0].IsExternalSymbol && (tailCall[0].SymbolName == "__x86_indirect_thunk_r11"))
			return false;
		// Only direct calls that leave the stack as it is.
		return ((tailCall.Opcode == X86.TCRETURNdi) || (tailCall.Opcode == X86.TCRETURNdi64)) && (condition[0].Imm < X86.COND_NE_OR_P) &&
			(((X86MachineFunctionInfo)func.mInfo).mTailCallReturnAddressDelta == 0) && (tailCall[1].Imm == 0);
	}

	public override void ReplaceBranchWithTailCall(MachineBasicBlock block, List<MachineOperand> condition, MachineInstr tailCall)
	{
		var branch = block.LastBundle;
		while (branch.IsDebugInstr || (GetBranchCondition(branch) != condition[0].Imm))
			branch = branch.PrevBundle;
		let opcode = (tailCall.Opcode == X86.TCRETURNdi) ? X86.TCRETURNdicc : X86.TCRETURNdi64cc;
		let call = block.mFunc.Build(block, branch, opcode, MachineBasicBlock.FindDebugLoc(branch));
		call.Add(tailCall[0]);
		call.Imm(0);
		call.Add(condition[0]);
		for (int i = tailCall.mDesc.NumOperands; i < tailCall.NumOperands; i++)
		{
			if (tailCall[i].IsRegMask || (tailCall[i].IsReg && tailCall[i].IsImplicit))
				call.Add(tailCall[i]);
		}
		// Whatever the call may clobber is still live if the branch is not taken.
		let live = scope LivePhysRegs(mRegisterInfo);
		live.AddLiveOuts(block);
		let clobbers = scope List<(MCRegister register, MachineOperand* operand)>();
		live.StepForward(call, clobbers);
		for (let clobber in clobbers)
		{
			call.ImplicitUse(clobber.register);
			call.ImplicitDef(clobber.register);
		}
		branch.Erase();
	}

	static int GetJumpTable(MachineInstr inst)
	{
		let operand = ref inst[X86II.GetMemoryOperandNo(inst.mDesc.mTSFlags) + X86II.GetOperandBias(inst.mDesc) + X86.AddrDisp];
		return operand.IsJumpTable ? operand.Index : -1;
	}

	public override int GetJumpTableIndex(MachineInstr inst)
	{
		if (inst.Opcode == X86.JMP64m)
			return GetJumpTable(inst);
		if ((inst.Opcode != X86.JMP64r) || !inst[0].Reg.IsVirtual)
			return -1;
		// In position independent code the entry is added to the address of the table.
		let regInfo = inst.Func.mRegInfo;
		let add = regInfo.GetUniqueDef(inst[0].Reg);
		if ((add == null) || (add.Opcode != X86.ADD64rr))
			return -1;
		for (int i = 1; i <= 2; i++)
		{
			let address = add[i].Reg.IsVirtual ? regInfo.GetUniqueDef(add[i].Reg) : null;
			if ((address == null) || (address.Opcode != X86.LEA64r))
				continue;
			let table = GetJumpTable(address);
			if (table >= 0)
				return table;
		}
		return -1;
	}

	// Copies

	bool IsHReg(MCRegister register) => IsIn(X86RegClass.GR8_ABCD_H, register);

	protected override bool IsCopyInstrImpl(MachineInstr inst) =>
		// A definition of a part of a register that is not live is no copy.
		inst.IsMoveReg && !(inst[0].IsUndef && (inst[0].SubReg != 0));

	/// Moves between registers of different kinds, or 0.
	int GetAsymmetricCopyOpcode(MCRegister dest, MCRegister source)
	{
		let hasAVX = mSubtarget.HasAVX;
		let hasAVX512 = mSubtarget.HasAVX512;
		let hasEGPR = mSubtarget.HasEGPR;
		if (IsIn(X86RegClass.VK16, source))
		{
			if (IsIn(X86RegClass.GR64, dest))
				return hasEGPR ? X86.KMOVQrk_EVEX : X86.KMOVQrk;
			if (IsIn(X86RegClass.GR32, dest))
				return mSubtarget.HasBWI ? (hasEGPR ? X86.KMOVDrk_EVEX : X86.KMOVDrk) : (hasEGPR ? X86.KMOVWrk_EVEX : X86.KMOVWrk);
		}
		if (IsIn(X86RegClass.VK16, dest))
		{
			if (IsIn(X86RegClass.GR64, source))
				return hasEGPR ? X86.KMOVQkr_EVEX : X86.KMOVQkr;
			if (IsIn(X86RegClass.GR32, source))
				return mSubtarget.HasBWI ? (hasEGPR ? X86.KMOVDkr_EVEX : X86.KMOVDkr) : (hasEGPR ? X86.KMOVWkr_EVEX : X86.KMOVWkr);
		}
		if (IsIn(X86RegClass.GR64, dest))
		{
			if (IsIn(X86RegClass.VR128X, source))
				return hasAVX512 ? X86.VMOVPQIto64Zrr : hasAVX ? X86.VMOVPQIto64rr : X86.MOVPQIto64rr;
			if (IsIn(X86RegClass.VR64, source))
				return X86.MMX_MOVD64from64rr;
		}
		else if (IsIn(X86RegClass.GR64, source))
		{
			if (IsIn(X86RegClass.VR128X, dest))
				return hasAVX512 ? X86.VMOV64toPQIZrr : hasAVX ? X86.VMOV64toPQIrr : X86.MOV64toPQIrr;
			if (IsIn(X86RegClass.VR64, dest))
				return X86.MMX_MOVD64to64rr;
		}
		if (IsIn(X86RegClass.GR32, dest) && IsIn(X86RegClass.VR128X, source))
			return hasAVX512 ? X86.VMOVPDI2DIZrr : hasAVX ? X86.VMOVPDI2DIrr : X86.MOVPDI2DIrr;
		if (IsIn(X86RegClass.VR128X, dest) && IsIn(X86RegClass.GR32, source))
			return hasAVX512 ? X86.VMOVDI2PDIZrr : hasAVX ? X86.VMOVDI2PDIrr : X86.MOVDI2PDIrr;
		return 0;
	}

	public override void CopyPhysReg(MachineBasicBlock block, MachineInstr before, MDNode debugLoc, MCRegister dest, MCRegister source, bool isKill,
		bool isDestRenamable, bool isSourceRenamable)
	{
		var dest, source;
		let hasAVX = mSubtarget.HasAVX;
		let hasVLX = mSubtarget.HasVLX;
		int opcode = 0;
		// Without VLX, xmm16 and the like can only be copied as a part of the whole register.
		void CopyWide(int subIndex)
		{
			opcode = X86.VMOVAPSZrr;
			dest = mRegisterInfo.GetMatchingSuperReg(dest, subIndex, Class(X86RegClass.VR512));
			source = mRegisterInfo.GetMatchingSuperReg(source, subIndex, Class(X86RegClass.VR512));
		}
		if (AreIn(X86RegClass.GR64, dest, source))
			opcode = X86.MOV64rr;
		else if (AreIn(X86RegClass.GR32, dest, source))
			opcode = X86.MOV32rr;
		else if (AreIn(X86RegClass.GR16, dest, source))
			opcode = X86.MOV16rr;
		else if (AreIn(X86RegClass.GR8, dest, source))
			// ah cannot be in an instruction with a REX prefix.
			opcode = (mSubtarget.Is64Bit && (IsHReg(dest) || IsHReg(source))) ? X86.MOV8rr_NOREX : X86.MOV8rr;
		else if (AreIn(X86RegClass.VR64, dest, source))
			opcode = X86.MMX_MOVQ64rr;
		else if (AreIn(X86RegClass.VR128X, dest, source))
		{
			if (hasVLX)
				opcode = X86.VMOVAPSZ128rr;
			else if (AreIn(X86RegClass.VR128, dest, source))
				opcode = hasAVX ? X86.VMOVAPSrr : X86.MOVAPSrr;
			else
				CopyWide(X86.sub_xmm);
		}
		else if (AreIn(X86RegClass.VR256X, dest, source))
		{
			if (hasVLX)
				opcode = X86.VMOVAPSZ256rr;
			else if (AreIn(X86RegClass.VR256, dest, source))
				opcode = X86.VMOVAPSYrr;
			else
				CopyWide(X86.sub_ymm);
		}
		else if (AreIn(X86RegClass.VR512, dest, source))
			opcode = X86.VMOVAPSZrr;
		else if (AreIn(X86RegClass.VK16, dest, source))
			opcode = mSubtarget.HasEGPR ? X86.KMOVQkk_EVEX : mSubtarget.HasBWI ? X86.KMOVQkk : X86.KMOVWkk;
		if (opcode == 0)
			opcode = GetAsymmetricCopyOpcode(dest, source);
		if (opcode == 0)
			Runtime.FatalError(scope $"cannot copy {mRegisterInfo.GetName(source)} to {mRegisterInfo.GetName(dest)}");
		block.mFunc.Build(block, before, opcode, debugLoc).Def(dest).Use(source, isKill ? RegState.Kill : .None);
	}

	// Properties

	public override bool IsSafeToMoveRegClassDefs(TargetRegisterClass regClass)
	{
		switch (regClass.mID)
		{
		case X86RegClass.CCR, X86RegClass.DFCCR, X86RegClass.RFP32, X86RegClass.RFP64, X86RegClass.RFP80: return false;
		default: return true;
		}
	}

	public override bool IsSchedulingBoundary(MachineInstr inst, MachineBasicBlock block)
	{
		switch (inst.Opcode)
		{
		case X86.ENDBR64, X86.ENDBR32, X86.PLDTILECFGV: return true;
		}
		// Unwind information depends on the order of the prologue.
		return inst.HasFlag(.FrameSetup | .FrameDestroy) || base.IsSchedulingBoundary(inst, block);
	}

	/// The address that an instruction accesses, unless it has a symbol or a frame index.
	public bool GetAddrMode(MachineInstr inst, out ExtAddrMode mode)
	{
		mode = .();
		var start = X86II.GetMemoryOperandNo(inst.mDesc.mTSFlags);
		if (start < 0)
			return false;
		start += X86II.GetOperandBias(inst.mDesc);
		if (!inst[start + X86.AddrBaseReg].IsReg || !inst[start + X86.AddrDisp].IsImm)
			return false;
		mode.mBase = inst[start + X86.AddrBaseReg].Reg;
		mode.mScaled = inst[start + X86.AddrIndexReg].Reg;
		mode.mScale = inst[start + X86.AddrScaleAmt].Imm;
		mode.mDisplacement = inst[start + X86.AddrDisp].Imm;
		return true;
	}

	public override bool VerifyInstruction(MachineInstr inst, String error)
	{
		if (!GetAddrMode(inst, let mode))
			return true;
		if (mode.mScaled.IsValid && (mode.mScale != 1) && (mode.mScale != 2) && (mode.mScale != 4) && (mode.mScale != 8))
		{
			error.Append("Scale factor in address must be 1, 2, 4 or 8");
			return false;
		}
		if (!MathExtras.IsIntN(32, mode.mDisplacement))
		{
			error.Append("Displacement in address must fit into 32-bit signed integer");
			return false;
		}
		return true;
	}

	public override void InsertNoop(MachineBasicBlock block, MachineInstr before) => block.mFunc.Build(block, before, X86.NOOP);

	static (uint16 mFlag, StringView mName)[?] sTargetFlags = .(
		(X86II.MO_GOT_ABSOLUTE_ADDRESS, "x86-got-absolute-address"),
		(X86II.MO_PIC_BASE_OFFSET, "x86-pic-base-offset"),
		(X86II.MO_GOT, "x86-got"),
		(X86II.MO_GOTOFF, "x86-gotoff"),
		(X86II.MO_GOTPCREL, "x86-gotpcrel"),
		(X86II.MO_GOTPCREL_NORELAX, "x86-gotpcrel-norelax"),
		(X86II.MO_PLT, "x86-plt"),
		(X86II.MO_TLSGD, "x86-tlsgd"),
		(X86II.MO_TLSLD, "x86-tlsld"),
		(X86II.MO_TLSLDM, "x86-tlsldm"),
		(X86II.MO_GOTTPOFF, "x86-gottpoff"),
		(X86II.MO_INDNTPOFF, "x86-indntpoff"),
		(X86II.MO_TPOFF, "x86-tpoff"),
		(X86II.MO_DTPOFF, "x86-dtpoff"),
		(X86II.MO_NTPOFF, "x86-ntpoff"),
		(X86II.MO_GOTNTPOFF, "x86-gotntpoff"),
		(X86II.MO_DLLIMPORT, "x86-dllimport"),
		(X86II.MO_DARWIN_NONLAZY, "x86-darwin-nonlazy"),
		(X86II.MO_DARWIN_NONLAZY_PIC_BASE, "x86-darwin-nonlazy-pic-base"),
		(X86II.MO_TLVP, "x86-tlvp"),
		(X86II.MO_TLVP_PIC_BASE, "x86-tlvp-pic-base"),
		(X86II.MO_SECREL, "x86-secrel"),
		(X86II.MO_COFFSTUB, "x86-coffstub"));

	public override Span<(uint16 mFlag, StringView mName)> DirectTargetFlags => .(&sTargetFlags, sTargetFlags.Count);
	public override uint16 DirectTargetFlagMask => uint16.MaxValue;

	// For the scheduler of selected nodes

	static bool IsPlainLoad(int opcode)
	{
		switch (opcode)
		{
		case X86.MOV8rm, X86.MOV16rm, X86.MOV32rm, X86.MOV64rm, X86.LD_Fp32m, X86.LD_Fp64m, X86.LD_Fp80m, X86.MOVSSrm, X86.MOVSSrm_alt,
			X86.MOVSDrm, X86.MOVSDrm_alt, X86.MMX_MOVD64rm, X86.MMX_MOVQ64rm, X86.MOVAPSrm, X86.MOVUPSrm, X86.MOVAPDrm, X86.MOVUPDrm, X86.MOVDQArm,
			X86.MOVDQUrm, X86.VMOVSSrm, X86.VMOVSSrm_alt, X86.VMOVSDrm, X86.VMOVSDrm_alt, X86.VMOVAPSrm, X86.VMOVUPSrm, X86.VMOVAPDrm, X86.VMOVUPDrm,
			X86.VMOVDQArm, X86.VMOVDQUrm, X86.VMOVAPSYrm, X86.VMOVUPSYrm, X86.VMOVAPDYrm, X86.VMOVUPDYrm, X86.VMOVDQAYrm, X86.VMOVDQUYrm,
			X86.VMOVSSZrm, X86.VMOVSSZrm_alt, X86.VMOVSDZrm, X86.VMOVSDZrm_alt, X86.VMOVAPSZ128rm, X86.VMOVUPSZ128rm, X86.VMOVAPSZ128rm_NOVLX,
			X86.VMOVUPSZ128rm_NOVLX, X86.VMOVAPDZ128rm, X86.VMOVUPDZ128rm, X86.VMOVDQU8Z128rm, X86.VMOVDQU16Z128rm, X86.VMOVDQA32Z128rm,
			X86.VMOVDQU32Z128rm, X86.VMOVDQA64Z128rm, X86.VMOVDQU64Z128rm, X86.VMOVAPSZ256rm, X86.VMOVUPSZ256rm, X86.VMOVAPSZ256rm_NOVLX,
			X86.VMOVUPSZ256rm_NOVLX, X86.VMOVAPDZ256rm, X86.VMOVUPDZ256rm, X86.VMOVDQU8Z256rm, X86.VMOVDQU16Z256rm, X86.VMOVDQA32Z256rm,
			X86.VMOVDQU32Z256rm, X86.VMOVDQA64Z256rm, X86.VMOVDQU64Z256rm, X86.VMOVAPSZrm, X86.VMOVUPSZrm, X86.VMOVAPDZrm, X86.VMOVUPDZrm,
			X86.VMOVDQU8Zrm, X86.VMOVDQU16Zrm, X86.VMOVDQA32Zrm, X86.VMOVDQU32Zrm, X86.VMOVDQA64Zrm, X86.VMOVDQU64Zrm, X86.KMOVBkm, X86.KMOVBkm_EVEX,
			X86.KMOVWkm, X86.KMOVWkm_EVEX, X86.KMOVDkm, X86.KMOVDkm_EVEX, X86.KMOVQkm, X86.KMOVQkm_EVEX:
			return true;
		default:
			return false;
		}
	}

	public override bool AreLoadsFromSameBasePtr(SDNode load1, SDNode load2, out int64 offset1, out int64 offset2)
	{
		offset1 = 0;
		offset2 = 0;
		if (!load1.IsMachineOpcode || !load2.IsMachineOpcode || !IsPlainLoad(load1.MachineOpcode) || !IsPlainLoad(load2.MachineOpcode))
			return false;
		// All operands except the displacement should match, the chain among them.
		for (int i < 6)
		{
			if ((i != X86.AddrDisp) && (load1[i] != load2[i]))
				return false;
		}
		let displacement1 = load1[X86.AddrDisp].mNode as ConstantSDNode;
		let displacement2 = load2[X86.AddrDisp].mNode as ConstantSDNode;
		if ((displacement1 == null) || (displacement2 == null))
			return false;
		offset1 = displacement1.SExtValue;
		offset2 = displacement2.SExtValue;
		return true;
	}

	public override bool ShouldScheduleLoadsNear(SDNode load1, SDNode load2, int64 offset1, int64 offset2, int count)
	{
		if ((offset2 - offset1) / 8 > 64)
			return false;
		let opcode = load1.MachineOpcode;
		// FIXME: overly conservative?
		if (opcode != load2.MachineOpcode)
			return false;
		switch (opcode)
		{
		case X86.LD_Fp32m, X86.LD_Fp64m, X86.LD_Fp80m, X86.MMX_MOVD64rm, X86.MMX_MOVQ64rm:
			return false;
		default:
		}
		switch (load1.GetSimpleType(0))
		{
		case .i8, .i16, .i32, .i64, .f32, .f64:
			return count == 0;
		default:
			// XMM registers. In 64-bit mode we can be a bit more aggressive since we
			// have 16 of them to play with.
			return mSubtarget.Is64Bit ? (count < 3) : (count == 0);
		}
	}

	public override bool GetMemOperandsWithOffsetWidth(MachineInstr inst, List<MachineOperand> bases, out int64 offset, out bool isScalable, out LocationSize width)
	{
		offset = 0;
		isScalable = false;
		width = .Precise(0);
		var first = X86II.GetMemoryOperandNo(inst.mDesc.mTSFlags);
		if (first < 0)
			return false;
		first += X86II.GetOperandBias(inst.mDesc);
		if (!inst[first + X86.AddrBaseReg].IsReg || (inst[first + X86.AddrScaleAmt].Imm != 1) || inst[first + X86.AddrIndexReg].Reg.IsValid ||
			!inst[first + X86.AddrDisp].IsImm)
			return false;
		offset = inst[first + X86.AddrDisp].Imm;
		if (!inst.MemOperands.IsEmpty)
			width = inst.MemOperands[0].Size;
		bases.Add(inst[first + X86.AddrBaseReg]);
		return true;
	}

	public override bool IsHighLatencyDef(int opcode)
	{
		switch (opcode)
		{
		case X86.DIVPDrm, X86.DIVPDrr, X86.DIVPSrm, X86.DIVPSrr, X86.DIVSDrm, X86.DIVSDrm_Int, X86.DIVSDrr, X86.DIVSDrr_Int, X86.DIVSSrm,
			X86.DIVSSrm_Int, X86.DIVSSrr, X86.DIVSSrr_Int, X86.SQRTPDm, X86.SQRTPDr, X86.SQRTPSm, X86.SQRTPSr, X86.SQRTSDm, X86.SQRTSDm_Int,
			X86.SQRTSDr, X86.SQRTSDr_Int, X86.SQRTSSm, X86.SQRTSSm_Int, X86.SQRTSSr, X86.SQRTSSr_Int, X86.VDIVPDrm, X86.VDIVPDrr, X86.VDIVPDYrm,
			X86.VDIVPDYrr, X86.VDIVPSrm, X86.VDIVPSrr, X86.VDIVPSYrm, X86.VDIVPSYrr, X86.VDIVSDrm, X86.VDIVSDrm_Int, X86.VDIVSDrr, X86.VDIVSDrr_Int,
			X86.VDIVSSrm, X86.VDIVSSrm_Int, X86.VDIVSSrr, X86.VDIVSSrr_Int, X86.VSQRTPDm, X86.VSQRTPDr, X86.VSQRTPDYm, X86.VSQRTPDYr, X86.VSQRTPSm,
			X86.VSQRTPSr, X86.VSQRTPSYm, X86.VSQRTPSYr, X86.VSQRTSDm, X86.VSQRTSDm_Int, X86.VSQRTSDr, X86.VSQRTSDr_Int, X86.VSQRTSSm,
			X86.VSQRTSSm_Int, X86.VSQRTSSr, X86.VSQRTSSr_Int, X86.VDIVPDZ128rm, X86.VDIVPDZ128rmb, X86.VDIVPDZ128rmbk, X86.VDIVPDZ128rmbkz,
			X86.VDIVPDZ128rmk, X86.VDIVPDZ128rmkz, X86.VDIVPDZ128rr, X86.VDIVPDZ128rrk, X86.VDIVPDZ128rrkz, X86.VDIVPDZ256rm, X86.VDIVPDZ256rmb,
			X86.VDIVPDZ256rmbk, X86.VDIVPDZ256rmbkz, X86.VDIVPDZ256rmk, X86.VDIVPDZ256rmkz, X86.VDIVPDZ256rr, X86.VDIVPDZ256rrk, X86.VDIVPDZ256rrkz,
			X86.VDIVPDZrrb, X86.VDIVPDZrrbk, X86.VDIVPDZrrbkz, X86.VDIVPDZrm, X86.VDIVPDZrmb, X86.VDIVPDZrmbk, X86.VDIVPDZrmbkz, X86.VDIVPDZrmk,
			X86.VDIVPDZrmkz, X86.VDIVPDZrr, X86.VDIVPDZrrk, X86.VDIVPDZrrkz, X86.VDIVPSZ128rm, X86.VDIVPSZ128rmb, X86.VDIVPSZ128rmbk,
			X86.VDIVPSZ128rmbkz, X86.VDIVPSZ128rmk, X86.VDIVPSZ128rmkz, X86.VDIVPSZ128rr, X86.VDIVPSZ128rrk, X86.VDIVPSZ128rrkz, X86.VDIVPSZ256rm,
			X86.VDIVPSZ256rmb, X86.VDIVPSZ256rmbk, X86.VDIVPSZ256rmbkz, X86.VDIVPSZ256rmk, X86.VDIVPSZ256rmkz, X86.VDIVPSZ256rr, X86.VDIVPSZ256rrk,
			X86.VDIVPSZ256rrkz, X86.VDIVPSZrrb, X86.VDIVPSZrrbk, X86.VDIVPSZrrbkz, X86.VDIVPSZrm, X86.VDIVPSZrmb, X86.VDIVPSZrmbk, X86.VDIVPSZrmbkz,
			X86.VDIVPSZrmk, X86.VDIVPSZrmkz, X86.VDIVPSZrr, X86.VDIVPSZrrk, X86.VDIVPSZrrkz, X86.VDIVSDZrm, X86.VDIVSDZrr, X86.VDIVSDZrm_Int,
			X86.VDIVSDZrmk_Int, X86.VDIVSDZrmkz_Int, X86.VDIVSDZrr_Int, X86.VDIVSDZrrk_Int, X86.VDIVSDZrrkz_Int, X86.VDIVSDZrrb_Int,
			X86.VDIVSDZrrbk_Int, X86.VDIVSDZrrbkz_Int, X86.VDIVSSZrm, X86.VDIVSSZrr, X86.VDIVSSZrm_Int, X86.VDIVSSZrmk_Int, X86.VDIVSSZrmkz_Int,
			X86.VDIVSSZrr_Int, X86.VDIVSSZrrk_Int, X86.VDIVSSZrrkz_Int, X86.VDIVSSZrrb_Int, X86.VDIVSSZrrbk_Int, X86.VDIVSSZrrbkz_Int,
			X86.VSQRTPDZ128m, X86.VSQRTPDZ128mb, X86.VSQRTPDZ128mbk, X86.VSQRTPDZ128mbkz, X86.VSQRTPDZ128mk, X86.VSQRTPDZ128mkz, X86.VSQRTPDZ128r,
			X86.VSQRTPDZ128rk, X86.VSQRTPDZ128rkz, X86.VSQRTPDZ256m, X86.VSQRTPDZ256mb, X86.VSQRTPDZ256mbk, X86.VSQRTPDZ256mbkz, X86.VSQRTPDZ256mk,
			X86.VSQRTPDZ256mkz, X86.VSQRTPDZ256r, X86.VSQRTPDZ256rk, X86.VSQRTPDZ256rkz, X86.VSQRTPDZm, X86.VSQRTPDZmb, X86.VSQRTPDZmbk,
			X86.VSQRTPDZmbkz, X86.VSQRTPDZmk, X86.VSQRTPDZmkz, X86.VSQRTPDZr, X86.VSQRTPDZrb, X86.VSQRTPDZrbk, X86.VSQRTPDZrbkz, X86.VSQRTPDZrk,
			X86.VSQRTPDZrkz, X86.VSQRTPSZ128m, X86.VSQRTPSZ128mb, X86.VSQRTPSZ128mbk, X86.VSQRTPSZ128mbkz, X86.VSQRTPSZ128mk, X86.VSQRTPSZ128mkz,
			X86.VSQRTPSZ128r, X86.VSQRTPSZ128rk, X86.VSQRTPSZ128rkz, X86.VSQRTPSZ256m, X86.VSQRTPSZ256mb, X86.VSQRTPSZ256mbk, X86.VSQRTPSZ256mbkz,
			X86.VSQRTPSZ256mk, X86.VSQRTPSZ256mkz, X86.VSQRTPSZ256r, X86.VSQRTPSZ256rk, X86.VSQRTPSZ256rkz, X86.VSQRTPSZm, X86.VSQRTPSZmb,
			X86.VSQRTPSZmbk, X86.VSQRTPSZmbkz, X86.VSQRTPSZmk, X86.VSQRTPSZmkz, X86.VSQRTPSZr, X86.VSQRTPSZrb, X86.VSQRTPSZrbk, X86.VSQRTPSZrbkz,
			X86.VSQRTPSZrk, X86.VSQRTPSZrkz, X86.VSQRTSDZm, X86.VSQRTSDZm_Int, X86.VSQRTSDZmk_Int, X86.VSQRTSDZmkz_Int, X86.VSQRTSDZr,
			X86.VSQRTSDZr_Int, X86.VSQRTSDZrk_Int, X86.VSQRTSDZrkz_Int, X86.VSQRTSDZrb_Int, X86.VSQRTSDZrbk_Int, X86.VSQRTSDZrbkz_Int, X86.VSQRTSSZm,
			X86.VSQRTSSZm_Int, X86.VSQRTSSZmk_Int, X86.VSQRTSSZmkz_Int, X86.VSQRTSSZr, X86.VSQRTSSZr_Int, X86.VSQRTSSZrk_Int, X86.VSQRTSSZrkz_Int,
			X86.VSQRTSSZrb_Int, X86.VSQRTSSZrbk_Int, X86.VSQRTSSZrbkz_Int, X86.VGATHERDPDYrm, X86.VGATHERDPDZ128rm, X86.VGATHERDPDZ256rm,
			X86.VGATHERDPDZrm, X86.VGATHERDPDrm, X86.VGATHERDPSYrm, X86.VGATHERDPSZ128rm, X86.VGATHERDPSZ256rm, X86.VGATHERDPSZrm, X86.VGATHERDPSrm,
			X86.VGATHERPF0DPDm, X86.VGATHERPF0DPSm, X86.VGATHERPF0QPDm, X86.VGATHERPF0QPSm, X86.VGATHERPF1DPDm, X86.VGATHERPF1DPSm,
			X86.VGATHERPF1QPDm, X86.VGATHERPF1QPSm, X86.VGATHERQPDYrm, X86.VGATHERQPDZ128rm, X86.VGATHERQPDZ256rm, X86.VGATHERQPDZrm,
			X86.VGATHERQPDrm, X86.VGATHERQPSYrm, X86.VGATHERQPSZ128rm, X86.VGATHERQPSZ256rm, X86.VGATHERQPSZrm, X86.VGATHERQPSrm, X86.VPGATHERDDYrm,
			X86.VPGATHERDDZ128rm, X86.VPGATHERDDZ256rm, X86.VPGATHERDDZrm, X86.VPGATHERDDrm, X86.VPGATHERDQYrm, X86.VPGATHERDQZ128rm,
			X86.VPGATHERDQZ256rm, X86.VPGATHERDQZrm, X86.VPGATHERDQrm, X86.VPGATHERQDYrm, X86.VPGATHERQDZ128rm, X86.VPGATHERQDZ256rm,
			X86.VPGATHERQDZrm, X86.VPGATHERQDrm, X86.VPGATHERQQYrm, X86.VPGATHERQQZ128rm, X86.VPGATHERQQZ256rm, X86.VPGATHERQQZrm, X86.VPGATHERQQrm,
			X86.VSCATTERDPDZ128mr, X86.VSCATTERDPDZ256mr, X86.VSCATTERDPDZmr, X86.VSCATTERDPSZ128mr, X86.VSCATTERDPSZ256mr, X86.VSCATTERDPSZmr,
			X86.VSCATTERPF0DPDm, X86.VSCATTERPF0DPSm, X86.VSCATTERPF0QPDm, X86.VSCATTERPF0QPSm, X86.VSCATTERPF1DPDm, X86.VSCATTERPF1DPSm,
			X86.VSCATTERPF1QPDm, X86.VSCATTERPF1QPSm, X86.VSCATTERQPDZ128mr, X86.VSCATTERQPDZ256mr, X86.VSCATTERQPDZmr, X86.VSCATTERQPSZ128mr,
			X86.VSCATTERQPSZ256mr, X86.VSCATTERQPSZmr, X86.VPSCATTERDDZ128mr, X86.VPSCATTERDDZ256mr, X86.VPSCATTERDDZmr, X86.VPSCATTERDQZ128mr,
			X86.VPSCATTERDQZ256mr, X86.VPSCATTERDQZmr, X86.VPSCATTERQDZ128mr, X86.VPSCATTERQDZ256mr, X86.VPSCATTERQDZmr, X86.VPSCATTERQQZ128mr,
			X86.VPSCATTERQQZ256mr, X86.VPSCATTERQQZmr:
			return true;
		default:
			return false;
		}
	}
}
