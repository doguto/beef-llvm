// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of what the peephole optimizer needs in llvm/lib/Target/X86/X86InstrInfo.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86InstrInfo
{
	// Constants

	public override bool GetConstantInRegister(MachineInstr inst, Register register, out int64 value)
	{
		value = 0;
		var source = register;
		var move = inst;
		if (inst.IsSubregToReg)
		{
			// The upper half must be zero.
			if (!inst[1].IsImm || (inst[1].Imm != 0) || (inst[3].Imm != X86.sub_32bit))
				return false;
			source = inst[2].Reg;
			move = inst.Func.mRegInfo.GetUniqueDef(source);
			if (move == null)
				return false;
		}
		switch (move.Opcode)
		{
		case X86.MOV32r0:
			return move[0].Reg == source;
		case X86.MOV32ri, X86.MOV64ri, X86.MOV32ri64, X86.MOV8ri:
			if (!move[1].IsImm || (move[0].Reg != source))
				return false;
			value = move[1].Imm;
			return true;
		default:
			return false;
		}
	}

	/// The form with an immediate as the last operand, or 0.
	static int GetImmediateForm(int opcode)
	{
		switch (opcode)
		{
		case X86.ADD64rr: return X86.ADD64ri32;
		case X86.ADD64rr_ND: return X86.ADD64ri32_ND;
		case X86.ADC64rr: return X86.ADC64ri32;
		case X86.ADC64rr_ND: return X86.ADC64ri32_ND;
		case X86.SUB64rr: return X86.SUB64ri32;
		case X86.SUB64rr_ND: return X86.SUB64ri32_ND;
		case X86.SBB64rr: return X86.SBB64ri32;
		case X86.SBB64rr_ND: return X86.SBB64ri32_ND;
		case X86.AND64rr: return X86.AND64ri32;
		case X86.AND64rr_ND: return X86.AND64ri32_ND;
		case X86.OR64rr: return X86.OR64ri32;
		case X86.OR64rr_ND: return X86.OR64ri32_ND;
		case X86.XOR64rr: return X86.XOR64ri32;
		case X86.XOR64rr_ND: return X86.XOR64ri32_ND;
		case X86.SHR64rCL: return X86.SHR64ri;
		case X86.SHR64rCL_ND: return X86.SHR64ri_ND;
		case X86.SHL64rCL: return X86.SHL64ri;
		case X86.SHL64rCL_ND: return X86.SHL64ri_ND;
		case X86.SAR64rCL: return X86.SAR64ri;
		case X86.SAR64rCL_ND: return X86.SAR64ri_ND;
		case X86.ROL64rCL: return X86.ROL64ri;
		case X86.ROL64rCL_ND: return X86.ROL64ri_ND;
		case X86.ROR64rCL: return X86.ROR64ri;
		case X86.ROR64rCL_ND: return X86.ROR64ri_ND;
		case X86.RCL64rCL: return X86.RCL64ri;
		case X86.RCL64rCL_ND: return X86.RCL64ri_ND;
		case X86.RCR64rCL: return X86.RCR64ri;
		case X86.RCR64rCL_ND: return X86.RCR64ri_ND;
		case X86.ADD32rr: return X86.ADD32ri;
		case X86.ADD32rr_ND: return X86.ADD32ri_ND;
		case X86.ADC32rr: return X86.ADC32ri;
		case X86.ADC32rr_ND: return X86.ADC32ri_ND;
		case X86.SUB32rr: return X86.SUB32ri;
		case X86.SUB32rr_ND: return X86.SUB32ri_ND;
		case X86.SBB32rr: return X86.SBB32ri;
		case X86.SBB32rr_ND: return X86.SBB32ri_ND;
		case X86.AND32rr: return X86.AND32ri;
		case X86.AND32rr_ND: return X86.AND32ri_ND;
		case X86.OR32rr: return X86.OR32ri;
		case X86.OR32rr_ND: return X86.OR32ri_ND;
		case X86.XOR32rr: return X86.XOR32ri;
		case X86.XOR32rr_ND: return X86.XOR32ri_ND;
		case X86.SHR32rCL: return X86.SHR32ri;
		case X86.SHR32rCL_ND: return X86.SHR32ri_ND;
		case X86.SHL32rCL: return X86.SHL32ri;
		case X86.SHL32rCL_ND: return X86.SHL32ri_ND;
		case X86.SAR32rCL: return X86.SAR32ri;
		case X86.SAR32rCL_ND: return X86.SAR32ri_ND;
		case X86.ROL32rCL: return X86.ROL32ri;
		case X86.ROL32rCL_ND: return X86.ROL32ri_ND;
		case X86.ROR32rCL: return X86.ROR32ri;
		case X86.ROR32rCL_ND: return X86.ROR32ri_ND;
		case X86.RCL32rCL: return X86.RCL32ri;
		case X86.RCL32rCL_ND: return X86.RCL32ri_ND;
		case X86.RCR32rCL: return X86.RCR32ri;
		case X86.RCR32rCL_ND: return X86.RCR32ri_ND;
		case X86.TEST64rr: return X86.TEST64ri32;
		case X86.CTEST64rr: return X86.CTEST64ri32;
		case X86.CMP64rr: return X86.CMP64ri32;
		case X86.CCMP64rr: return X86.CCMP64ri32;
		case X86.TEST32rr: return X86.TEST32ri;
		case X86.CTEST32rr: return X86.CTEST32ri;
		case X86.CMP32rr: return X86.CMP32ri;
		case X86.CCMP32rr: return X86.CCMP32ri;
		default: return 0;
		}
	}

	static bool IsNoopWithZero(int opcode)
	{
		switch (opcode)
		{
		case X86.ADD64ri32, X86.ADD64ri32_ND, X86.SUB64ri32, X86.SUB64ri32_ND, X86.OR64ri32, X86.OR64ri32_ND, X86.XOR64ri32, X86.XOR64ri32_ND,
			X86.ADD32ri, X86.ADD32ri_ND, X86.SUB32ri, X86.SUB32ri_ND, X86.OR32ri, X86.OR32ri_ND, X86.XOR32ri, X86.XOR32ri_ND:
			return true;
		default:
			return false;
		}
	}

	bool IsInClass(int id, Register register, MachineRegisterInfo regInfo) =>
		register.IsVirtual ? Class(id).HasSubClassEq(regInfo.GetClass(register)) : Class(id).Contains(register.Physical);

	public override bool FoldImmediate(MachineInstr user, MachineInstr def, Register register, MachineRegisterInfo regInfo)
	{
		if (!GetConstantInRegister(def, register, let value))
			return false;
		// Only moves have immediates of 64 bits.
		if (IsInClass(X86RegClass.GR64, register, regInfo) && !MathExtras.IsIntN(32, value))
			return false;
		let use = user.FindUse(register, null, false);
		if (user[use].SubReg != 0)
			return false;
		// Several immediates are longer than one move and the registers.
		if (user.Func.mSource.HasOptSize && register.IsVirtual && !regInfo.HasOneUseNoDebug(register))
			return false;
		let opcode = user.Opcode;
		int newOpcode;
		if (opcode == TargetOpcode.COPY)
		{
			let dest = user[0].Reg;
			let is32 = IsInClass(X86RegClass.GR32, dest, regInfo);
			if ((value == 0) && !is32)
				return false;
			if (IsInClass(X86RegClass.GR64, dest, regInfo))
				newOpcode = MathExtras.IsUIntN(32, (.)value) ? X86.MOV32ri64 : X86.MOV64ri;
			else if (is32)
			{
				if (value == 0)
				{
					// This changes the flags.
					if (user.mParent.ComputeRegisterLiveness(mRegisterInfo, X86.EFLAGS, user) != .Dead)
						return false;
					user.mDesc = Get(X86.MOV32r0);
					user.RemoveOperand(use);
					user.Reg(X86.EFLAGS, .ImplicitDefine | .Dead);
					EraseIfUnused(def, register, regInfo);
					return true;
				}
				newOpcode = X86.MOV32ri;
			}
			else if (IsInClass(X86RegClass.GR8, dest, regInfo))
				newOpcode = X86.MOV8ri;
			else
				return false;
		}
		else
			newOpcode = GetImmediateForm(opcode);
		switch (newOpcode)
		{
		case 0:
			return false;
		case X86.SUB64ri32, X86.SUB32ri, X86.SBB64ri32, X86.SBB32ri, X86.SUB64ri32_ND, X86.SUB32ri_ND, X86.SBB64ri32_ND, X86.SBB32ri_ND:
			// The operands have an order.
			if (use != 2)
				return false;
		case X86.CMP64ri32, X86.CMP32ri, X86.CCMP64ri32, X86.CCMP32ri:
			if (use != 1)
				return false;
		case X86.SHR64ri, X86.SHL64ri, X86.SAR64ri, X86.ROL64ri, X86.ROR64ri, X86.RCL64ri, X86.RCR64ri,
			X86.SHR32ri, X86.SHL32ri, X86.SAR32ri, X86.ROL32ri, X86.ROR32ri, X86.RCL32ri, X86.RCR32ri,
			X86.SHR64ri_ND, X86.SHL64ri_ND, X86.SAR64ri_ND, X86.ROL64ri_ND, X86.ROR64ri_ND, X86.RCL64ri_ND, X86.RCR64ri_ND,
			X86.SHR32ri_ND, X86.SHL32ri_ND, X86.SAR32ri_ND, X86.ROL32ri_ND, X86.ROR32ri_ND, X86.RCL32ri_ND, X86.RCR32ri_ND:
			// Only the count can be an immediate.
			if ((use < 2) || !MathExtras.IsIntN(8, value))
				return false;
			user.mDesc = Get(newOpcode);
			user.RemoveOperand(use);
			user.Imm(value);
			return true;
		}
		let flags = user.FindDef(X86.EFLAGS, null, true);
		if ((value == 0) && IsNoopWithZero(newOpcode) && (flags >= 0))
		{
			user.mDesc = Get(TargetOpcode.COPY);
			user.RemoveOperand(use);
			user.RemoveOperand(user.FindDef(X86.EFLAGS, null));
			user.UntieOperand(0);
			user.mFlags &= ~(.NoSWrap | .NoUWrap);
		}
		else
		{
			int first = user[0].IsDef ? 1 : 0, second = cAnyOperand;
			let position = (opcode == TargetOpcode.COPY) ? 1 : first + 1;
			if (FindCommutedOperands(user, ref first, ref second) && (user[first].Reg == register))
				Commute(user);
			user.mDesc = Get(newOpcode);
			user[position].ChangeToImmediate(value);
		}
		EraseIfUnused(def, register, regInfo);
		return true;
	}

	static void EraseIfUnused(MachineInstr def, Register register, MachineRegisterInfo regInfo)
	{
		if (register.IsVirtual && regInfo.HasNoUsesNoDebug(register))
			def.Erase();
	}

	// Comparisons

	public override bool AnalyzeCompare(MachineInstr inst, out Register left, out Register right, out int64 mask, out int64 value)
	{
		left = right = .None;
		mask = value = 0;
		void SetImmediate(MachineOperand operand, ref int64 mask, ref int64 value)
		{
			if (!operand.IsImm)
				return;
			mask = -1;
			value = operand.Imm;
		}
		switch (inst.Opcode)
		{
		case X86.CMP64ri32, X86.CMP32ri, X86.CMP16ri, X86.CMP8ri:
			left = inst[0].Reg;
			SetImmediate(inst[1], ref mask, ref value);
		case X86.SUB64rm, X86.SUB64rm_ND, X86.SUB32rm, X86.SUB32rm_ND, X86.SUB16rm, X86.SUB16rm_ND, X86.SUB8rm, X86.SUB8rm_ND:
			left = inst[1].Reg;
		case X86.SUB64rr, X86.SUB64rr_ND, X86.SUB32rr, X86.SUB32rr_ND, X86.SUB16rr, X86.SUB16rr_ND, X86.SUB8rr, X86.SUB8rr_ND:
			left = inst[1].Reg;
			right = inst[2].Reg;
		case X86.SUB64ri32, X86.SUB64ri32_ND, X86.SUB32ri, X86.SUB32ri_ND, X86.SUB16ri, X86.SUB16ri_ND, X86.SUB8ri, X86.SUB8ri_ND:
			left = inst[1].Reg;
			SetImmediate(inst[2], ref mask, ref value);
		case X86.CMP64rr, X86.CMP32rr, X86.CMP16rr, X86.CMP8rr:
			left = inst[0].Reg;
			right = inst[1].Reg;
		case X86.TEST64rr, X86.TEST32rr, X86.TEST16rr, X86.TEST8rr:
			left = inst[0].Reg;
			if (inst[1].Reg != left)
				return false;
			mask = -1;
		case X86.TEST64ri32, X86.TEST32ri, X86.TEST16ri, X86.TEST8ri:
			left = inst[0].Reg;
		default:
			return false;
		}
		return true;
	}

	/// The comparison that does the same as a subtraction whose result nothing uses, or 0.
	static int GetCompareForSubtraction(int opcode)
	{
		switch (opcode)
		{
		case X86.SUB64rm, X86.SUB64rm_ND: return X86.CMP64rm;
		case X86.SUB32rm, X86.SUB32rm_ND: return X86.CMP32rm;
		case X86.SUB16rm, X86.SUB16rm_ND: return X86.CMP16rm;
		case X86.SUB8rm, X86.SUB8rm_ND: return X86.CMP8rm;
		case X86.SUB64rr, X86.SUB64rr_ND: return X86.CMP64rr;
		case X86.SUB32rr, X86.SUB32rr_ND: return X86.CMP32rr;
		case X86.SUB16rr, X86.SUB16rr_ND: return X86.CMP16rr;
		case X86.SUB8rr, X86.SUB8rr_ND: return X86.CMP8rr;
		case X86.SUB64ri32, X86.SUB64ri32_ND: return X86.CMP64ri32;
		case X86.SUB32ri, X86.SUB32ri_ND: return X86.CMP32ri;
		case X86.SUB16ri, X86.SUB16ri_ND: return X86.CMP16ri;
		case X86.SUB8ri, X86.SUB8ri_ND: return X86.CMP8ri;
		default: return 0;
		}
	}

	/// Whether an earlier instruction sets the same flags as a comparison. isSwapped is set if its operands have the other order, and delta
	/// if its immediate is one more (-1) or less (1).
	bool IsRedundantCompare(MachineInstr compare, Register left, Register right, int64 mask, int64 value, MachineInstr other, ref bool isSwapped, ref int64 delta)
	{
		switch (other.Opcode)
		{
		case X86.CMP64rr, X86.CMP32rr, X86.CMP16rr, X86.CMP8rr, X86.SUB64rr, X86.SUB64rr_ND, X86.SUB32rr, X86.SUB32rr_ND, X86.SUB16rr, X86.SUB16rr_ND,
			X86.SUB8rr, X86.SUB8rr_ND:
			if (!AnalyzeCompare(other, let otherLeft, let otherRight, let otherMask, let otherValue) || (otherMask != mask) || (otherValue != value))
				return false;
			isSwapped = (left != otherLeft) || (right != otherRight);
			return !isSwapped || ((left == otherRight) && (right == otherLeft));
		case X86.CMP64ri32, X86.CMP32ri, X86.CMP16ri, X86.CMP8ri, X86.TEST64ri32, X86.TEST32ri, X86.TEST16ri, X86.TEST8ri, X86.SUB64ri32,
			X86.SUB64ri32_ND, X86.SUB32ri, X86.SUB32ri_ND, X86.SUB16ri, X86.SUB16ri_ND, X86.SUB8ri, X86.SUB8ri_ND, X86.TEST64rr, X86.TEST32rr,
			X86.TEST16rr, X86.TEST8rr:
			if ((mask != 0) && AnalyzeCompare(other, let otherLeft, ?, let otherMask, let otherValue) && (left == otherLeft) && (mask == otherMask))
			{
				if (value == otherValue)
					delta = 0;
				else if (value == otherValue &- 1)
					delta = -1;
				else if (value == otherValue &+ 1)
					delta = 1;
				else
					return false;
				return true;
			}
			return compare.IsIdenticalTo(other);
		default:
			return false;
		}
	}

	static int GetShiftCount(MachineInstr inst, int operand) => (int)inst[operand].Imm & (((inst.mDesc.mTSFlags & X86II.REX_W) != 0) ? 63 : 31);

	/// Whether an instruction leaves the flags of a comparison of its result with zero. Some do not set the sign flag, and only some clear the
	/// overflow flag.
	static bool SetsFlagsOfResult(MachineInstr inst, out bool noSign, out bool clearsOverflow)
	{
		noSign = clearsOverflow = false;
		// The linker may make another instruction of these.
		if ((inst.Opcode == X86.ADD64rm) || (inst.Opcode == X86.ADD32rm))
		{
			switch (inst[5].TargetFlags)
			{
			case X86II.MO_GOTTPOFF, X86II.MO_INDNTPOFF, X86II.MO_GOTNTPOFF: return false;
			}
		}
		switch (inst.Opcode)
		{
		case X86.SAR8ri, X86.SAR8ri_ND, X86.SAR16ri, X86.SAR16ri_ND, X86.SAR32ri, X86.SAR32ri_ND, X86.SAR64ri, X86.SAR64ri_ND, X86.SHR8ri,
			X86.SHR8ri_ND, X86.SHR16ri, X86.SHR16ri_ND, X86.SHR32ri, X86.SHR32ri_ND, X86.SHR64ri, X86.SHR64ri_ND:
			return GetShiftCount(inst, 2) != 0;
		case X86.SHL8ri, X86.SHL8ri_ND, X86.SHL16ri, X86.SHL16ri_ND, X86.SHL32ri, X86.SHL32ri_ND, X86.SHL64ri, X86.SHL64ri_ND:
			// Small ones can become part of an address, which has no flags.
			return GetShiftCount(inst, 2) > 3;
		case X86.SHRD16rri8, X86.SHRD16rri8_ND, X86.SHRD32rri8, X86.SHRD32rri8_ND, X86.SHRD64rri8, X86.SHRD64rri8_ND, X86.SHLD16rri8,
			X86.SHLD16rri8_ND, X86.SHLD32rri8, X86.SHLD32rri8_ND, X86.SHLD64rri8, X86.SHLD64rri8_ND:
			return GetShiftCount(inst, 3) != 0;
		case X86.SUB64ri32, X86.SUB64ri32_ND, X86.SUB32ri, X86.SUB32ri_ND, X86.SUB16ri, X86.SUB16ri_ND, X86.SUB8ri, X86.SUB8ri_ND, X86.SUB64rr,
			X86.SUB64rr_ND, X86.SUB32rr, X86.SUB32rr_ND, X86.SUB16rr, X86.SUB16rr_ND, X86.SUB8rr, X86.SUB8rr_ND, X86.SUB64rm, X86.SUB64rm_ND,
			X86.SUB32rm, X86.SUB32rm_ND, X86.SUB16rm, X86.SUB16rm_ND, X86.SUB8rm, X86.SUB8rm_ND, X86.DEC64r, X86.DEC64r_ND, X86.DEC32r, X86.DEC32r_ND,
			X86.DEC16r, X86.DEC16r_ND, X86.DEC8r, X86.DEC8r_ND, X86.ADD64ri32, X86.ADD64ri32_ND, X86.ADD32ri, X86.ADD32ri_ND, X86.ADD16ri,
			X86.ADD16ri_ND, X86.ADD8ri, X86.ADD8ri_ND, X86.ADD64rr, X86.ADD64rr_ND, X86.ADD32rr, X86.ADD32rr_ND, X86.ADD16rr, X86.ADD16rr_ND,
			X86.ADD8rr, X86.ADD8rr_ND, X86.ADD64rm, X86.ADD64rm_ND, X86.ADD32rm, X86.ADD32rm_ND, X86.ADD16rm, X86.ADD16rm_ND, X86.ADD8rm,
			X86.ADD8rm_ND, X86.INC64r, X86.INC64r_ND, X86.INC32r, X86.INC32r_ND, X86.INC16r, X86.INC16r_ND, X86.INC8r, X86.INC8r_ND, X86.ADC64ri32,
			X86.ADC64ri32_ND, X86.ADC32ri, X86.ADC32ri_ND, X86.ADC16ri, X86.ADC16ri_ND, X86.ADC8ri, X86.ADC8ri_ND, X86.ADC64rr, X86.ADC64rr_ND,
			X86.ADC32rr, X86.ADC32rr_ND, X86.ADC16rr, X86.ADC16rr_ND, X86.ADC8rr, X86.ADC8rr_ND, X86.ADC64rm, X86.ADC64rm_ND, X86.ADC32rm,
			X86.ADC32rm_ND, X86.ADC16rm, X86.ADC16rm_ND, X86.ADC8rm, X86.ADC8rm_ND, X86.SBB64ri32, X86.SBB64ri32_ND, X86.SBB32ri, X86.SBB32ri_ND,
			X86.SBB16ri, X86.SBB16ri_ND, X86.SBB8ri, X86.SBB8ri_ND, X86.SBB64rr, X86.SBB64rr_ND, X86.SBB32rr, X86.SBB32rr_ND, X86.SBB16rr,
			X86.SBB16rr_ND, X86.SBB8rr, X86.SBB8rr_ND, X86.SBB64rm, X86.SBB64rm_ND, X86.SBB32rm, X86.SBB32rm_ND, X86.SBB16rm, X86.SBB16rm_ND,
			X86.SBB8rm, X86.SBB8rm_ND, X86.NEG8r, X86.NEG8r_ND, X86.NEG16r, X86.NEG16r_ND, X86.NEG32r, X86.NEG32r_ND, X86.NEG64r, X86.NEG64r_ND,
			X86.LZCNT16rr, X86.LZCNT16rm, X86.LZCNT32rr, X86.LZCNT32rm, X86.LZCNT64rr, X86.LZCNT64rm, X86.POPCNT16rr, X86.POPCNT16rm, X86.POPCNT32rr,
			X86.POPCNT32rm, X86.POPCNT64rr, X86.POPCNT64rm, X86.TZCNT16rr, X86.TZCNT16rm, X86.TZCNT32rr, X86.TZCNT32rm, X86.TZCNT64rr, X86.TZCNT64rm:
			return true;
		case X86.AND64ri32, X86.AND64ri32_ND, X86.AND32ri, X86.AND32ri_ND, X86.AND16ri, X86.AND16ri_ND, X86.AND8ri, X86.AND8ri_ND, X86.AND64rr,
			X86.AND64rr_ND, X86.AND32rr, X86.AND32rr_ND, X86.AND16rr, X86.AND16rr_ND, X86.AND8rr, X86.AND8rr_ND, X86.AND64rm, X86.AND64rm_ND,
			X86.AND32rm, X86.AND32rm_ND, X86.AND16rm, X86.AND16rm_ND, X86.AND8rm, X86.AND8rm_ND, X86.XOR64ri32, X86.XOR64ri32_ND, X86.XOR32ri,
			X86.XOR32ri_ND, X86.XOR16ri, X86.XOR16ri_ND, X86.XOR8ri, X86.XOR8ri_ND, X86.XOR64rr, X86.XOR64rr_ND, X86.XOR32rr, X86.XOR32rr_ND,
			X86.XOR16rr, X86.XOR16rr_ND, X86.XOR8rr, X86.XOR8rr_ND, X86.XOR64rm, X86.XOR64rm_ND, X86.XOR32rm, X86.XOR32rm_ND, X86.XOR16rm,
			X86.XOR16rm_ND, X86.XOR8rm, X86.XOR8rm_ND, X86.OR64ri32, X86.OR64ri32_ND, X86.OR32ri, X86.OR32ri_ND, X86.OR16ri, X86.OR16ri_ND, X86.OR8ri,
			X86.OR8ri_ND, X86.OR64rr, X86.OR64rr_ND, X86.OR32rr, X86.OR32rr_ND, X86.OR16rr, X86.OR16rr_ND, X86.OR8rr, X86.OR8rr_ND, X86.OR64rm,
			X86.OR64rm_ND, X86.OR32rm, X86.OR32rm_ND, X86.OR16rm, X86.OR16rm_ND, X86.OR8rm, X86.OR8rm_ND, X86.ANDN32rr, X86.ANDN32rm, X86.ANDN64rr,
			X86.ANDN64rm, X86.BLSI32rr, X86.BLSI32rm, X86.BLSI64rr, X86.BLSI64rm, X86.BLSMSK32rr, X86.BLSMSK32rm, X86.BLSMSK64rr, X86.BLSMSK64rm,
			X86.BLSR32rr, X86.BLSR32rm, X86.BLSR64rr, X86.BLSR64rm, X86.BLCFILL32rr, X86.BLCFILL32rm, X86.BLCFILL64rr, X86.BLCFILL64rm, X86.BLCI32rr,
			X86.BLCI32rm, X86.BLCI64rr, X86.BLCI64rm, X86.BLCIC32rr, X86.BLCIC32rm, X86.BLCIC64rr, X86.BLCIC64rm, X86.BLCMSK32rr, X86.BLCMSK32rm,
			X86.BLCMSK64rr, X86.BLCMSK64rm, X86.BLCS32rr, X86.BLCS32rm, X86.BLCS64rr, X86.BLCS64rm, X86.BLSFILL32rr, X86.BLSFILL32rm, X86.BLSFILL64rr,
			X86.BLSFILL64rm, X86.BLSIC32rr, X86.BLSIC32rm, X86.BLSIC64rr, X86.BLSIC64rm, X86.BZHI32rr, X86.BZHI32rm, X86.BZHI64rr, X86.BZHI64rm,
			X86.T1MSKC32rr, X86.T1MSKC32rm, X86.T1MSKC64rr, X86.T1MSKC64rm, X86.TZMSK32rr, X86.TZMSK32rm, X86.TZMSK64rr, X86.TZMSK64rm:
			clearsOverflow = true;
			return true;
		case X86.BEXTR32rr, X86.BEXTR64rr, X86.BEXTR32rm, X86.BEXTR64rm, X86.BEXTRI32ri, X86.BEXTRI32mi, X86.BEXTRI64ri, X86.BEXTRI64mi:
			noSign = true;
			return true;
		default:
			return false;
		}
	}

	/// For instructions whose flags tell whether an operand is zero: the condition for that, and the operand.
	static (int condition, int operand) GetZeroTest(MachineInstr inst)
	{
		switch (inst.Opcode)
		{
		case X86.NEG8r, X86.NEG8r_ND, X86.NEG16r, X86.NEG16r_ND, X86.NEG32r, X86.NEG32r_ND, X86.NEG64r, X86.NEG64r_ND:
			return (X86.COND_AE, 1);
		case X86.LZCNT16rr, X86.LZCNT32rr, X86.LZCNT64rr:
			return (X86.COND_B, 1);
		case X86.POPCNT16rr, X86.POPCNT32rr, X86.POPCNT64rr:
			return (X86.COND_E, 1);
		case X86.TZCNT16rr, X86.TZCNT32rr, X86.TZCNT64rr:
			return (X86.COND_B, 1);
		case X86.BSF16rr, X86.BSF32rr, X86.BSF64rr, X86.BSR16rr, X86.BSR32rr, X86.BSR64rr:
			return (X86.COND_E, 2);
		case X86.BLSI32rr, X86.BLSI64rr:
			return (X86.COND_AE, 1);
		case X86.BLSR32rr, X86.BLSR64rr, X86.BLSMSK32rr, X86.BLSMSK64rr:
			return (X86.COND_B, 1);
		default:
			return (X86.COND_INVALID, 0);
		}
	}

	/// If the compared value is a wider or narrower copy of the result of an AND that sets the same flags, returns that.
	MachineInstr FindAndBehindCopy(MachineInstr compare, MachineInstr copy, MachineRegisterInfo regInfo)
	{
		MachineInstr result;
		if ((compare.Opcode == X86.TEST16rr) && copy.IsCopy)
		{
			if (!copy[1].Reg.IsVirtual)
				return null;
			result = regInfo.GetVirtualDef(copy[1].Reg);
			// The upper bits must be zero.
			if ((result == null) || ((result.Opcode != X86.AND32ri) && (result.Opcode != X86.AND64ri32)) || !MathExtras.IsUIntN(16, (.)result[2].Imm))
				return null;
		}
		else if ((compare.Opcode == X86.TEST64rr) && copy.IsSubregToReg)
		{
			if ((copy[1].Imm != 0) || (copy[3].Imm != X86.sub_32bit))
				return null;
			result = regInfo.GetVirtualDef(copy[2].Reg);
		}
		else
			return null;
		if (result.mParent != copy.mParent)
			return null;
		let name = GetName(result.Opcode);
		if (!name.StartsWith("AND32") && !name.StartsWith("AND64") && !name.StartsWith("AND16") && !name.StartsWith("AND8"))
			return null;
		if (mSubtarget.HasNF && !result.ModifiesRegister(X86.EFLAGS, mRegisterInfo))
			return null;
		for (var inst = result.NextBundle; inst != copy; inst = inst.NextBundle)
		{
			if (inst.ModifiesRegister(X86.EFLAGS, mRegisterInfo))
				return null;
		}
		return result;
	}

	/// The condition for a comparison with an immediate that is one more (delta 1) or less than that of the comparison that stays.
	static int GetConditionForNeighbor(int condition, int64 delta, int64 value, int bits)
	{
		// Like upstream this does not extend the sign of the limits.
		let signedMin = (int64)((uint64)1 << (bits - 1));
		let unsignedMax = (int64)(uint64.MaxValue >> (64 - bits));
		let signedMax = (int64)((uint64)unsignedMax >> 1);
		if (delta == 1)
		{
			switch (condition)
			{
			case X86.COND_L: return (value == signedMin) ? X86.COND_INVALID : X86.COND_LE;
			case X86.COND_B: return (value == 0) ? X86.COND_INVALID : X86.COND_BE;
			case X86.COND_GE: return (value == signedMin) ? X86.COND_INVALID : X86.COND_G;
			case X86.COND_AE: return (value == 0) ? X86.COND_INVALID : X86.COND_A;
			default: return X86.COND_INVALID;
			}
		}
		switch (condition)
		{
		case X86.COND_G: return (value == signedMax) ? X86.COND_INVALID : X86.COND_GE;
		case X86.COND_A: return (value == unsignedMax) ? X86.COND_INVALID : X86.COND_AE;
		case X86.COND_LE: return (value == signedMax) ? X86.COND_INVALID : X86.COND_L;
		case X86.COND_BE: return (value == unsignedMax) ? X86.COND_INVALID : X86.COND_B;
		default: return X86.COND_INVALID;
		}
	}

	public override bool OptimizeCompare(MachineInstr compare, Register left, Register right, int64 mask, int64 value, MachineRegisterInfo regInfo)
	{
		let compareOpcode = GetCompareForSubtraction(compare.Opcode);
		if (compareOpcode != 0)
		{
			if (!regInfo.HasNoUsesNoDebug(compare[0].Reg))
				return false;
			compare.mDesc = Get(compareOpcode);
			compare.RemoveOperand(0);
			compare.mDebugInstrNum = 0;
			// Memory is not tracked here.
			if (compare.MayLoad)
				return false;
		}
		if (right.IsPhysical)
			return false;
		let isZeroTest = (mask != 0) && (value == 0);
		let def = regInfo.GetVirtualDef(left);
		// Look for an instruction that sets the flags of its result or an operand, or for the same comparison.
		MachineInstr result = null, same = null, zero = null;
		bool noSign = false, clearsOverflow = false, isSwapped = false;
		int zeroCondition = X86.COND_INVALID;
		int64 delta = 0;
		let block = compare.mParent;
		var current = block;
		var inst = compare.PrevBundle;
		let conversions = scope List<(MachineInstr inst, int opcode)>();
		search: while (true)
		{
			for (; inst != null; inst = inst.PrevBundle)
			{
				if (inst == def)
				{
					if (!isZeroTest)
						return false;
					if (SetsFlagsOfResult(inst, out noSign, out clearsOverflow))
					{
						result = inst;
						break search;
					}
					result = FindAndBehindCopy(compare, inst, regInfo);
					if (result == null)
						return false;
					noSign = clearsOverflow = true;
					break search;
				}
				if (!inst.ModifiesRegister(X86.EFLAGS, mRegisterInfo))
					continue;
				if (isZeroTest)
				{
					let (condition, operand) = GetZeroTest(inst);
					if ((condition != X86.COND_INVALID) && inst[operand].IsReg && (inst[operand].Reg == left))
					{
						zeroCondition = condition;
						result = inst;
						break search;
					}
				}
				if (IsRedundantCompare(compare, left, right, mask, value, inst, ref isSwapped, ref delta))
				{
					same = inst;
					break search;
				}
				// A zero can be made earlier.
				if ((zero == null) && (inst.Opcode == X86.MOV32r0) && (inst.FindDef(X86.EFLAGS, mRegisterInfo, true) >= 0))
				{
					zero = inst;
					continue;
				}
				// Try to replace it with one that does not change the flags, but not if the linker would not know it.
				if (!mSubtarget.HasNF || !inst.RegisterDefIsDead(X86.EFLAGS, mRegisterInfo) ||
					(!CodeGenTuning.sEnableAPXForRelocation && IsAddMemInstrWithRelocation(inst)))
					return false;
				let withoutFlags = X86InstrMapping.GetWithoutFlags(inst.Opcode);
				if (withoutFlags == 0)
					return false;
				conversions.Add((inst, withoutFlags));
			}
			if (current.mPredecessors.Count != 1)
				return false;
			current = current.mPredecessors[0];
			inst = current.LastBundle;
		}

		// The users have to work with these flags.
		bool mayLiveOut = true, changesConditions = zeroCondition != X86.COND_INVALID;
		let updates = scope List<(MachineInstr inst, int condition)>();
		for (var user = compare.NextBundle; user != null; user = user.NextBundle)
		{
			let modifies = user.ModifiesRegister(X86.EFLAGS, mRegisterInfo), reads = user.ReadsRegister(X86.EFLAGS, mRegisterInfo);
			if (!reads)
			{
				if (!modifies)
					continue;
				mayLiveOut = false;
				break;
			}
			let old = GetCondition(user);
			if (((result != null) || isSwapped || (delta != 0)) && (old == X86.COND_INVALID))
				return false;
			int condition = X86.COND_INVALID;
			if (result != null)
			{
				switch (old)
				{
				case X86.COND_A, X86.COND_AE, X86.COND_B, X86.COND_BE:
					return false;
				case X86.COND_G, X86.COND_GE, X86.COND_L, X86.COND_LE:
					if (noSign || !clearsOverflow)
						return false;
				case X86.COND_O, X86.COND_NO:
					if (!clearsOverflow)
						return false;
				case X86.COND_S, X86.COND_NS:
					if (noSign)
						return false;
				}
				if (zeroCondition != X86.COND_INVALID)
				{
					if (old == X86.COND_E)
						condition = zeroCondition;
					else if (old == X86.COND_NE)
						condition = GetOppositeCondition(zeroCondition);
					else
						return false;
				}
			}
			else if (isSwapped || (delta != 0))
			{
				condition = isSwapped ? GetSwappedCondition(old) :
					GetConditionForNeighbor(old, delta, value, regInfo.GetClass(left).mRegSize);
				if (condition == X86.COND_INVALID)
					return false;
				changesConditions = true;
			}
			if (changesConditions && (condition != old))
				updates.Add((user, condition));
			if (modifies || user.KillsRegister(X86.EFLAGS, mRegisterInfo))
			{
				mayLiveOut = false;
				break;
			}
		}
		if (((result != null) || changesConditions) && mayLiveOut)
		{
			for (let successor in block.mSuccessors)
			{
				if (successor.IsLiveIn(X86.EFLAGS))
					return false;
			}
		}

		let source = result ?? same;
		if (zero != null)
		{
			// It has to be before the flags are set, and not between the last definition and a use of them.
			if (current != block)
				return false;
			var place = source;
			while ((place != null) && (place.ReadsRegister(X86.EFLAGS, mRegisterInfo) || !place.ModifiesRegister(X86.EFLAGS, mRegisterInfo)))
				place = place.PrevBundle;
			if (place == null)
				return false;
			block.Splice(place, block, zero, zero.NextBundle);
		}
		for (let (converted, opcode) in conversions)
		{
			converted.mDesc = Get(opcode);
			converted.RemoveOperand(converted.FindDef(X86.EFLAGS, null));
		}
		source[source.FindDef(X86.EFLAGS, null)].IsDead = false;
		compare.Erase();
		for (let (user, condition) in updates)
			user[user.mDesc.NumOperands - 1].Imm = condition;
		for (var other = block; other != current; other = other.mPredecessors[0])
		{
			if (!other.IsLiveIn(X86.EFLAGS))
				other.AddLiveIn(X86.EFLAGS);
		}
		return true;
	}
}
