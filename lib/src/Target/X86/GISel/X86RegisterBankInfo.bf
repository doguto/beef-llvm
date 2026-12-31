// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/GISel/X86RegisterBankInfo.cpp and llvm/lib/Target/X86/X86GenRegisterBankInfo.def
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.MC;
using BeefLLVM.ADT;

namespace BeefLLVM.Target;

/// The banks of x86: general purpose registers, the x87 stack, and vector registers.
class X86RegisterBankInfo : RegisterBankInfo
{
	/// Maximum recursion depth for hasFPConstraints.
	const int cMaxFPRSearchDepth = 2;

	readonly X86Subtarget mFeatures;
	/// Shared, as registers keep their banks when another function gets another subtarget.
	static RegisterBank[cBankCount] sBanks ~ { for (let bank in _) delete bank; };

	public this(X86Subtarget features)
	{
		mFeatures = features;
		if (sBanks[0] != null)
			return;
		for (int i < cBankCount)
			sBanks[i] = new .(i, sBankNames[i], (bank, regClass) => BankOf(regClass) == bank);
	}

	public override Span<RegisterBank> Banks => .(&sBanks, cBankCount);

	public override RegisterBank GetRegBankFromRegClass(TargetRegisterClass regClass)
	{
		let bank = BankOf(regClass.mID);
		if (bank < 0)
			CodeGenError.Fatal(scope $"Target needs to handle register class ID 0x{regClass.mID:X}");
		return sBanks[bank];
	}

	/// Whether an intrinsic only uses and defines FPRs.
	static bool IsFPIntrinsic(MachineInstr mi)
	{
		switch (mi.Intrinsic.mName)
		{
		case "llvm.x86.sse.rcp.ss", "llvm.x86.sse.rcp.ps", "llvm.x86.sse.rsqrt.ss", "llvm.x86.sse.rsqrt.ps", "llvm.x86.sse.min.ss", "llvm.x86.sse.min.ps",
			"llvm.x86.sse.max.ss", "llvm.x86.sse.max.ps":
			return true;
		default:
			return false;
		}
	}

	bool HasFPConstraints(MachineInstr mi, MachineRegisterInfo mri, TargetRegisterInfo tri, int depth = 0)
	{
		let op = mi.Opcode;
		if ((op == TargetOpcode.G_INTRINSIC) && IsFPIntrinsic(mi))
			return true;
		// Do we have an explicit floating point instruction?
		if (GISel.IsPreISelGenericFloatingPointOpcode(op))
			return true;
		// No. Check if we have a copy-like instruction. If we do, then we could
		// still be fed by floating point instructions.
		if ((op != TargetOpcode.COPY) && !mi.IsPHI && ((op < TargetOpcode.PRE_ISEL_GENERIC_OPTIMIZATION_HINT_START) || (op > TargetOpcode.PRE_ISEL_GENERIC_OPTIMIZATION_HINT_END)))
			return false;
		// Check if we already know the register bank.
		let rb = GetRegBank(mi[0].Reg, mri, tri);
		if (rb == sBanks[cPSR])
			return true;
		if (rb == sBanks[cGPR])
			return false;
		// We don't know anything.
		// If we have a phi, we may be able to infer that it will be assigned a fp
		// type based off of its inputs.
		if (!mi.IsPHI || (depth > cMaxFPRSearchDepth))
			return false;
		for (let use in mi.ExplicitUses)
		{
			if (use.IsReg && OnlyDefinesFP(mri.GetVirtualDef(use.Reg), mri, tri, depth + 1))
				return true;
		}
		return false;
	}

	bool OnlyUsesFP(MachineInstr mi, MachineRegisterInfo mri, TargetRegisterInfo tri, int depth = 0)
	{
		switch (mi.Opcode)
		{
		case TargetOpcode.G_FPTOSI, TargetOpcode.G_FPTOUI, TargetOpcode.G_FCMP, X86.G_FIST, TargetOpcode.G_LROUND, TargetOpcode.G_LLROUND,
			TargetOpcode.G_INTRINSIC_TRUNC, TargetOpcode.G_INTRINSIC_ROUND:
			return true;
		default:
			break;
		}
		return HasFPConstraints(mi, mri, tri, depth);
	}

	bool OnlyDefinesFP(MachineInstr mi, MachineRegisterInfo mri, TargetRegisterInfo tri, int depth = 0)
	{
		switch (mi.Opcode)
		{
		case TargetOpcode.G_SITOFP, TargetOpcode.G_UITOFP, X86.G_FILD:
			return true;
		default:
			break;
		}
		return HasFPConstraints(mi, mri, tri, depth);
	}

	/// The bank for a value. Not valid if there is none.
	ValueMapping GetMapping(LLT type, bool isFP)
	{
		int bank = -1;
		int bits = type.Bits;
		if (type.IsPointer || (type.IsScalar && !isFP && (bits != 80)))
		{
			switch (bits)
			{
			case 1, 8:
				bank = cGPR;
				bits = 8;
			case 16, 32, 64: bank = cGPR;
			case 128: bank = cVECR;
			}
		}
		else if (type.IsScalar)
		{
			switch (bits)
			{
			case 32: bank = mFeatures.HasSSE1 ? cVECR : cPSR;
			case 64: bank = mFeatures.HasSSE2 ? cVECR : cPSR;
			case 80: bank = cPSR;
			case 128: bank = cVECR;
			}
		}
		else if ((bits == 128) || (bits == 256) || (bits == 512))
			bank = cVECR;
		return (bank < 0) ? default : .() { mRegBank = sBanks[bank], mBits = bits };
	}

	/// The same choice for all operands.
	bool MapOperands(MachineInstr mi, bool isFP, InstructionMapping mapping)
	{
		let mri = mi.Func.mRegInfo;
		for (let operand in mi.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsValid)
			{
				mapping.mOperands.Add(default);
				continue;
			}
			let value = GetMapping(mri.GetType(operand.Reg), isFP);
			if (!value.IsValid)
				return false;
			mapping.mOperands.Add(value);
		}
		return Complete(mapping);
	}

	static bool Complete(InstructionMapping mapping)
	{
		mapping.mCost = 1;
		mapping.mIsValid = true;
		return true;
	}

	public override void GetInstrMapping(MachineInstr mi, InstructionMapping mapping)
	{
		let tri = mi.Func.mRegisterInfo;
		let mri = mi.Func.mRegInfo;
		let opc = mi.Opcode;
		// Try the default logic for non-generic instructions that are either copies or already have some operands assigned to banks.
		if ((opc < TargetOpcode.PRE_ISEL_GENERIC_OPCODE_START) || (opc > TargetOpcode.PRE_ISEL_GENERIC_OPCODE_END) || (opc == TargetOpcode.G_PHI))
		{
			GetInstrMappingImpl(mi, mapping);
			if (mapping.mIsValid)
				return;
		}
		mapping.Clear();
		LLT TypeOf(int operand) => mri.GetType(mi[operand].Reg);
		void Mixed(bool first, bool second)
		{
			let a = GetMapping(TypeOf(0), first), b = GetMapping(TypeOf(1), second);
			if (!a.IsValid || !b.IsValid)
				return;
			mapping.mOperands.Add(a);
			mapping.mOperands.Add(b);
			Complete(mapping);
		}
		switch (opc)
		{
		case TargetOpcode.G_FADD, TargetOpcode.G_FSUB, TargetOpcode.G_FMUL, TargetOpcode.G_FDIV, TargetOpcode.G_FSQRT, TargetOpcode.G_FPEXT,
			TargetOpcode.G_FPTRUNC, TargetOpcode.G_FCONSTANT:
			MapOperands(mi, true, mapping);
		case TargetOpcode.G_SHL, TargetOpcode.G_LSHR, TargetOpcode.G_ASHR:
			// The amount gets the mapping of the value.
			let value = GetMapping(TypeOf(0), false);
			if (!value.IsValid)
				return;
			for (int i < 3)
				mapping.mOperands.Add(value);
			Complete(mapping);
		case X86.G_FIST, X86.G_FILD:
			Mixed(true, false);
			// The memory operand of G_FILD and G_FIST is not a register of another bank.
			while (mapping.mIsValid && (mapping.mOperands.Count < mi.NumOperands))
				mapping.mOperands.Add(default);
		case TargetOpcode.G_SITOFP, TargetOpcode.G_UITOFP: Mixed(true, false);
		case TargetOpcode.G_FPTOSI, TargetOpcode.G_FPTOUI: Mixed(false, true);
		case TargetOpcode.G_FCMP:
			let source = GetMapping(TypeOf(2), true);
			if (!source.IsValid)
				return;
			mapping.mOperands.Add(.() { mRegBank = sBanks[cGPR], mBits = 8 });
			mapping.mOperands.Add(default);
			mapping.mOperands.Add(source);
			mapping.mOperands.Add(source);
			Complete(mapping);
		case TargetOpcode.G_FABS, TargetOpcode.G_TRUNC, TargetOpcode.G_ANYEXT:
			let to = TypeOf(0).Bits, from = TypeOf(1).Bits;
			let isFPTrunc = ((to == 32) || (to == 64)) && (from == 128) && (opc == TargetOpcode.G_TRUNC);
			let isFPAnyExt = (to == 128) && ((from == 32) || (from == 64)) && (opc == TargetOpcode.G_ANYEXT);
			MapOperands(mi, isFPTrunc || isFPAnyExt || (opc == TargetOpcode.G_FABS), mapping);
		case TargetOpcode.G_LOAD:
			// Check if that load feeds fp instructions. In that case, we want the default mapping to be on FPR instead of blind map every scalar to GPR.
			bool isFP = false;
			for (let user in mri.UseInstructionsNoDebug(mi[0].Reg))
			{
				if (OnlyUsesFP(user, mri, tri))
				{
					isFP = true;
					break;
				}
			}
			MapOperands(mi, isFP, mapping);
		case TargetOpcode.G_STORE:
			// Check if that store is fed by fp instructions.
			MapOperands(mi, OnlyDefinesFP(mri.GetVirtualDef(mi[0].Reg), mri, tri), mapping);
		default:
			MapOperands(mi, false, mapping);
		}
	}

	public override bool GetInstrAlternativeMapping(MachineInstr mi, InstructionMapping mapping)
	{
		switch (mi.Opcode)
		{
		case TargetOpcode.G_LOAD, TargetOpcode.G_STORE, TargetOpcode.G_IMPLICIT_DEF:
			// Try the registers for floating point.
			let size = GetSizeInBits(mi[0].Reg, mi.Func.mRegInfo, mi.Func.mRegisterInfo);
			if ((size != 32) && (size != 64) && (size != 80))
				return false;
			mapping.Clear();
			mapping.mID = 1;
			return MapOperands(mi, true, mapping);
		default:
			return false;
		}
	}
}
