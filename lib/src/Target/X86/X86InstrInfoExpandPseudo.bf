// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the expansion of pseudo instructions after register allocation in llvm/lib/Target/X86/X86InstrInfo.cpp
using System;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

extension X86InstrInfo
{
	/// Turns something that only defines a register into an instruction that reads another one twice, whatever it holds.
	bool ExpandWithUndef(MachineInstr inst, int opcode, Register source)
	{
		inst.mDesc = Get(opcode);
		inst.Use(source, .Undef).Use(source, .Undef);
		return true;
	}
	/// The register is the defined one: xmm4 = V_SET0 becomes xmm4 = PXORrr undef xmm4, undef xmm4.
	bool ExpandWithUndef(MachineInstr inst, int opcode) => ExpandWithUndef(inst, opcode, inst[0].Reg);

	bool ExpandOne(MachineInstr inst, bool isMinusOne)
	{
		let register = inst[0].Reg;
		inst.Func.Build(inst.mParent, inst, X86.XOR32rr, inst.mDebugLoc).Def(register).Use(register, .Undef).Use(register, .Undef);
		inst.mDesc = Get(isMinusOne ? X86.DEC32r : X86.INC32r);
		inst.Use(register);
		return true;
	}

	/// Pushes and pops a small constant, which is shorter than a move.
	bool ExpandMoveOfSmallImmediate(MachineInstr inst)
	{
		let func = inst.Func;
		if (!mSubtarget.Is64Bit)
			Runtime.FatalError("push and pop of constants in 32-bit code is not supported yet");
		// The push would overwrite the red zone.
		if (((X86MachineFunctionInfo)func.mInfo).mUsesRedZone)
		{
			inst.mDesc = Get((inst.Opcode == X86.MOV32ImmSExti8) ? X86.MOV32ri : X86.MOV64ri);
			return true;
		}
		const int cPushed = 8;
		let block = inst.mParent;
		let lowering = (X86FrameLowering)func.mFrameLowering;
		let needsCFI = !lowering.HasFP(func) && X86FrameLowering.NeedsFrameMoves(func);
		func.Build(block, inst, X86.PUSH64i32, inst.mDebugLoc).Imm(inst[1].Imm);
		inst.mDesc = Get(X86.POP64r);
		inst[0].Reg = X86Operand.GetSubSuperRegister(inst[0].Reg.Physical, 64);
		inst.RemoveOperand(1);
		inst.AddImplicitOperands();
		if (needsCFI)
		{
			X86FrameBuilder(lowering, block, inst, inst.mDebugLoc).CFIOffset(.AdjustCfaOffset, cPushed, .None);
			X86FrameBuilder(lowering, block, inst.NextBundle, inst.mDebugLoc).CFIOffset(.AdjustCfaOffset, -cPushed, .None);
		}
		return true;
	}

	bool ExpandLoadStackGuard(MachineInstr inst)
	{
		let func = inst.Func;
		let register = inst[0].Reg;
		let guard = inst.MemOperands[0].Value as GlobalValue;
		let memory = func.CreateMemOperand(.GOT(func), .Load | .Dereferenceable | .Invariant, .Scalar(64), 8);
		func.Build(inst.mParent, inst, X86.MOV64rm, inst.mDebugLoc).Def(register).Use(X86.RIP).Imm(1).Use(.None)
			.Add(.Global(guard, 0, X86II.MO_GOTPCREL)).Use(.None).With(memory, func);
		inst.mDesc = Get(X86.MOV64rm);
		inst.Use(register, .Kill).Imm(1).Use(.None).Imm(0).Use(.None);
		return true;
	}

	/// The 512 bit register that a register is the lower part of.
	MCRegister Get512BitRegister(Register register, int subIndex) =>
		mRegisterInfo.GetMatchingSuperReg(register.Physical, subIndex, mRegisterInfo.GetRegClass(X86RegClass.VR512));

	bool NeedsEvex(Register register) => mRegisterInfo.GetEncodingValue(register.Physical) >= 16;

	/// Reloads with AVX512F but without VLX: the upper 16 registers can only be loaded with a broadcast of the part.
	bool ExpandLoadWithoutVLX(MachineInstr inst, int load, int broadcast, int subIndex)
	{
		let isUpper = NeedsEvex(inst[0].Reg);
		inst.mDesc = Get(isUpper ? broadcast : load);
		if (isUpper)
			inst[0].Reg = Get512BitRegister(inst[0].Reg, subIndex);
		return true;
	}

	/// The same for spills, which extract the part.
	bool ExpandStoreWithoutVLX(MachineInstr inst, int store, int extract, int subIndex)
	{
		let source = inst[X86.AddrNumOperands].Reg;
		let isUpper = NeedsEvex(source);
		inst.mDesc = Get(isUpper ? extract : store);
		if (isUpper)
		{
			inst[X86.AddrNumOperands].Reg = Get512BitRegister(source, subIndex);
			inst.Imm(0);
		}
		return true;
	}

	/// A rotation as a double shift with the same register twice.
	bool ExpandDoubleShiftRotation(MachineInstr inst, int opcode)
	{
		inst.mDesc = Get(opcode);
		let amount = inst[2].Imm;
		inst.RemoveOperand(2);
		inst.Use(inst[1].Reg, inst[1].IsUndef ? RegState.Undef : RegState.None).Imm(amount);
		return true;
	}

	/// All bits of the register, which may be part of a wider one that becomes zero as well.
	bool ExpandZero(MachineInstr inst)
	{
		let register = inst[0].Reg;
		let hasVLX = mSubtarget.HasVLX;
		let opcode = inst.Opcode;
		let isXMM = (opcode != X86.AVX_SET0) && (opcode != X86.AVX512_256_SET0) && (opcode != X86.AVX512_512_SET0);
		if (!hasVLX && (opcode != X86.AVX_SET0) && NeedsEvex(register))
		{
			if (opcode != X86.AVX512_512_SET0)
				inst[0].Reg = Get512BitRegister(register, isXMM ? X86.sub_xmm : X86.sub_ymm);
			return ExpandWithUndef(inst, X86.VPXORDZrr);
		}
		if (!isXMM)
			inst[0].Reg = mRegisterInfo.GetSubReg(register.Physical, X86.sub_xmm);
		ExpandWithUndef(inst, (hasVLX && (opcode != X86.AVX_SET0)) ? X86.VPXORDZ128rr : X86.VXORPSrr);
		if (!isXMM)
			inst.ImplicitDef(register);
		return true;
	}

	/// A ternary logic operation that gives ones for any input.
	bool ExpandAllOnes(MachineInstr inst, int opcode)
	{
		let register = inst[0].Reg;
		inst.mDesc = Get(opcode);
		inst.Use(register, .Undef).Use(register, .Undef).Use(register, .Undef).Imm(0xFF);
		return true;
	}

	bool ExpandMaskToAllOnes(MachineInstr inst, int opcode)
	{
		let register = inst[0].Reg;
		let mask = inst[1];
		inst.RemoveOperand(1);
		inst.mDesc = Get(opcode);
		inst.Use(register, .Undef).Use(mask.Reg, mask.State).Use(register, .Undef).Use(register, .Undef).Imm(0xFF);
		return true;
	}

	bool ExpandFlags(MachineInstr inst)
	{
		let func = inst.Func;
		let block = inst.mParent;
		switch (inst.Opcode)
		{
		case X86.RDFLAGS32, X86.RDFLAGS64:
			let is64Bit = inst.Opcode == X86.RDFLAGS64;
			let push = func.Build(block, inst, is64Bit ? X86.PUSHF64 : X86.PUSHF32, inst.mDebugLoc);
			// This reads state of the processor that nothing here has to define.
			Runtime.Assert((push[2].Reg == X86.EFLAGS) && (push[3].Reg == X86.DF), "unexpected operands of pushf");
			push[2].IsUndef = true;
			push[3].IsUndef = true;
			inst.mDesc = Get(is64Bit ? X86.POP64r : X86.POP32r);
		default:
			let is64Bit = inst.Opcode == X86.WRFLAGS64;
			func.Build(block, inst, is64Bit ? X86.PUSH64r : X86.PUSH32r, inst.mDebugLoc).Use(inst[0].Reg);
			func.Build(block, inst, is64Bit ? X86.POPF64 : X86.POPF32, inst.mDebugLoc);
			inst.Erase();
		}
		return true;
	}

	bool Become(MachineInstr inst, int opcode)
	{
		inst.mDesc = Get(opcode);
		return true;
	}

	public override bool ExpandPostRAPseudo(MachineInstr inst)
	{
		let hasAVX = mSubtarget.HasAVX;
		switch (inst.Opcode)
		{
		case X86.MOV32r0: return ExpandWithUndef(inst, X86.XOR32rr);
		case X86.MOV32r1: return ExpandOne(inst, false);
		case X86.MOV32r_1: return ExpandOne(inst, true);
		case X86.MOV32ImmSExti8, X86.MOV64ImmSExti8: return ExpandMoveOfSmallImmediate(inst);
		case X86.SETB_C32r: return ExpandWithUndef(inst, X86.SBB32rr);
		case X86.SETB_C64r: return ExpandWithUndef(inst, X86.SBB64rr);
		case X86.MMX_SET0: return ExpandWithUndef(inst, X86.MMX_PXORrr);
		case X86.V_SET0, X86.FsFLD0SS, X86.FsFLD0SD, X86.FsFLD0SH, X86.FsFLD0F128: return ExpandWithUndef(inst, hasAVX ? X86.VXORPSrr : X86.XORPSrr);
		case X86.AVX_SET0, X86.AVX512_128_SET0, X86.AVX512_FsFLD0SH, X86.AVX512_FsFLD0SS, X86.AVX512_FsFLD0SD, X86.AVX512_FsFLD0F128, X86.AVX512_256_SET0,
			X86.AVX512_512_SET0:
			return ExpandZero(inst);
		case X86.MOVSHPmr: return Become(inst, NeedsEvex(inst[X86.AddrNumOperands].Reg) ? X86.VMOVSSZmr : hasAVX ? X86.VMOVSSmr : X86.MOVSSmr);
		case X86.MOVSHPrm: return Become(inst, NeedsEvex(inst[0].Reg) ? X86.VMOVSSZrm : hasAVX ? X86.VMOVSSrm : X86.MOVSSrm);
		case X86.V_SETALLONES: return ExpandWithUndef(inst, hasAVX ? X86.VPCMPEQDrr : X86.PCMPEQDrr);
		case X86.AVX2_SETALLONES: return ExpandWithUndef(inst, X86.VPCMPEQDYrr);
		case X86.AVX1_SETALLONES:
			// VCMPTRUEPS
			ExpandWithUndef(inst, X86.VCMPPSYrri);
			inst.Imm(0xF);
			return true;
		case X86.AVX512_128_SETALLONES: return NeedsEvex(inst[0].Reg) ? ExpandAllOnes(inst, X86.VPTERNLOGDZ128rri) : ExpandWithUndef(inst, X86.VPCMPEQDrr);
		case X86.AVX512_256_SETALLONES: return NeedsEvex(inst[0].Reg) ? ExpandAllOnes(inst, X86.VPTERNLOGDZ256rri) : ExpandWithUndef(inst, X86.VPCMPEQDYrr);
		case X86.AVX512_512_SETALLONES: return ExpandAllOnes(inst, X86.VPTERNLOGDZrri);
		case X86.AVX512_512_SEXT_MASK_32: return ExpandMaskToAllOnes(inst, X86.VPTERNLOGDZrrikz);
		case X86.AVX512_512_SEXT_MASK_64: return ExpandMaskToAllOnes(inst, X86.VPTERNLOGQZrrikz);
		case X86.VMOVAPSZ128rm_NOVLX: return ExpandLoadWithoutVLX(inst, X86.VMOVAPSrm, X86.VBROADCASTF32X4Zrm, X86.sub_xmm);
		case X86.VMOVUPSZ128rm_NOVLX: return ExpandLoadWithoutVLX(inst, X86.VMOVUPSrm, X86.VBROADCASTF32X4Zrm, X86.sub_xmm);
		case X86.VMOVAPSZ256rm_NOVLX: return ExpandLoadWithoutVLX(inst, X86.VMOVAPSYrm, X86.VBROADCASTF64X4Zrm, X86.sub_ymm);
		case X86.VMOVUPSZ256rm_NOVLX: return ExpandLoadWithoutVLX(inst, X86.VMOVUPSYrm, X86.VBROADCASTF64X4Zrm, X86.sub_ymm);
		case X86.VMOVAPSZ128mr_NOVLX: return ExpandStoreWithoutVLX(inst, X86.VMOVAPSmr, X86.VEXTRACTF32X4Zmri, X86.sub_xmm);
		case X86.VMOVUPSZ128mr_NOVLX: return ExpandStoreWithoutVLX(inst, X86.VMOVUPSmr, X86.VEXTRACTF32X4Zmri, X86.sub_xmm);
		case X86.VMOVAPSZ256mr_NOVLX: return ExpandStoreWithoutVLX(inst, X86.VMOVAPSYmr, X86.VEXTRACTF64X4Zmri, X86.sub_ymm);
		case X86.VMOVUPSZ256mr_NOVLX: return ExpandStoreWithoutVLX(inst, X86.VMOVUPSYmr, X86.VEXTRACTF64X4Zmri, X86.sub_ymm);
		case X86.MOV32ri64:
			let whole = inst[0].Reg;
			inst.mDesc = Get(X86.MOV32ri);
			inst[0].Reg = mRegisterInfo.GetSubReg(whole.Physical, X86.sub_32bit);
			inst.ImplicitDef(whole);
			return true;
		case X86.RDFLAGS32, X86.RDFLAGS64, X86.WRFLAGS32, X86.WRFLAGS64: return ExpandFlags(inst);
		// Knights Landing does not see that kxnor k1, k1 does not depend on k1. k0 cannot be a write mask, so it is probably used less than others.
		case X86.KSET0B: return ExpandWithUndef(inst, X86.KXORBkk, X86.K0);
		case X86.KSET0W: return ExpandWithUndef(inst, X86.KXORWkk, X86.K0);
		case X86.KSET0D: return ExpandWithUndef(inst, X86.KXORDkk, X86.K0);
		case X86.KSET0Q: return ExpandWithUndef(inst, X86.KXORQkk, X86.K0);
		case X86.KSET1B: return ExpandWithUndef(inst, X86.KXNORBkk, X86.K0);
		case X86.KSET1W: return ExpandWithUndef(inst, X86.KXNORWkk, X86.K0);
		case X86.KSET1D: return ExpandWithUndef(inst, X86.KXNORDkk, X86.K0);
		case X86.KSET1Q: return ExpandWithUndef(inst, X86.KXNORQkk, X86.K0);
		case TargetOpcode.LOAD_STACK_GUARD: return ExpandLoadStackGuard(inst);
		case X86.XOR64_FP, X86.XOR32_FP:
			inst.mDesc = Get((inst.Opcode == X86.XOR64_FP) ? X86.XOR64rr : X86.XOR32rr);
			inst.Use(mRegisterInfo.GetFrameRegister(inst.Func), .Undef);
			return true;
		case X86.SHLDROT32ri: return ExpandDoubleShiftRotation(inst, X86.SHLD32rri8);
		case X86.SHLDROT64ri: return ExpandDoubleShiftRotation(inst, X86.SHLD64rri8);
		case X86.SHRDROT32ri: return ExpandDoubleShiftRotation(inst, X86.SHRD32rri8);
		case X86.SHRDROT64ri: return ExpandDoubleShiftRotation(inst, X86.SHRD64rri8);
		// Additions of disjoint bits.
		case X86.ADD8rr_DB: return Become(inst, X86.OR8rr);
		case X86.ADD16rr_DB: return Become(inst, X86.OR16rr);
		case X86.ADD32rr_DB: return Become(inst, X86.OR32rr);
		case X86.ADD64rr_DB: return Become(inst, X86.OR64rr);
		case X86.ADD8ri_DB: return Become(inst, X86.OR8ri);
		case X86.ADD16ri_DB: return Become(inst, X86.OR16ri);
		case X86.ADD32ri_DB: return Become(inst, X86.OR32ri);
		case X86.ADD64ri32_DB: return Become(inst, X86.OR64ri32);
		default: return false;
		}
	}
}
