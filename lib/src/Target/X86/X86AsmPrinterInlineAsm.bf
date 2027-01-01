// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/lib/Target/X86/X86AsmPrinter.cpp for inline assembly
using System;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

extension X86AsmPrinter
{
	protected override void ParseAssembly(StringView source, bool isIntel) => X86MCTargetDesc.ParseInlineAssembly(source, mStreamer, isIntel);

	void PrintRegister(MCRegister register, bool hasPercent, String text)
	{
		if (hasPercent)
			text.Append('%');
		text.Append(mContext.mRegisterInfo.GetAsmName(register));
	}

	/// A symbol with an offset, or an address in the global offset table.
	void PrintSymbolOperand(in MachineOperand operand, String text)
	{
		if (!operand.IsConstantPool && !operand.IsGlobal)
			CodeGenError.Fatal("unknown symbol type in inline assembly");
		let symbol = GetOperandSymbol(operand);
		// If the name begins with a dollar-sign, enclose it in parens. We do this to avoid having it look like an integer immediate to the assembler.
		if (symbol.mName.StartsWith('$'))
		{
			text.Append('(');
			PrintSymbol(symbol, text);
			text.Append(')');
		}
		else
			PrintSymbol(symbol, text);
		PrintOffset(operand.Offset, text);
		switch (operand.TargetFlags)
		{
		case X86II.MO_GOT_ABSOLUTE_ADDRESS:
			text.Append(" + [.-");
			PrintSymbol(mFunc.PICBaseSymbol, text);
			text.Append(']');
		case X86II.MO_PIC_BASE_OFFSET:
			text.Append('-');
			PrintSymbol(mFunc.PICBaseSymbol, text);
		default:
			let specifier = GetSpecifier(operand.TargetFlags);
			if (specifier != X86.S_None)
				text.Append("@", mContext.mAsmInfo.GetSpecifierName(specifier));
		}
	}

	void PrintOperand(MachineInstr inst, int index, String text)
	{
		let operand = ref inst[index];
		let isATT = !IsIntelAsm(inst);
		if (operand.IsReg)
			PrintRegister(operand.Reg.Physical, isATT, text);
		else if (operand.IsImm)
		{
			if (isATT)
				text.Append('$');
			operand.Imm.ToString(text);
		}
		else if (operand.IsBlockAddress)
			PrintSymbol(GetOperandSymbol(operand), text);
		else
		{
			text.Append(isATT ? "$" : "offset ");
			PrintSymbolOperand(operand, text);
		}
	}

	protected override Result<void> PrintAsmOperand(MachineInstr inst, int index, char8 modifier, String text)
	{
		let operand = ref inst[index];
		switch (modifier)
		{
		case 0:
		// This is an address. Currently only 'i' and 'r' are expected.
		case 'a':
			if (operand.IsImm)
				operand.Imm.ToString(text);
			else if (operand.IsGlobal)
			{
				PrintSymbolOperand(operand, text);
				if (X86RegisterInfo.Of(mFunc).mIs64Bit)
					text.Append("(%rip)");
			}
			else if (operand.IsReg)
			{
				text.Append('(');
				PrintOperand(inst, index, text);
				text.Append(')');
			}
			else
				return .Err;
			return .Ok;
		// Don't print "$" before a global var name or constant.
		case 'c':
			if (operand.IsImm)
				operand.Imm.ToString(text);
			else if (operand.IsGlobal)
				PrintSymbolOperand(operand, text);
			else
				PrintOperand(inst, index, text);
			return .Ok;
		// Print '*' before a register (it must be a register).
		case 'A':
			if (!operand.IsReg)
				return .Err;
			text.Append('*');
		case 'b', 'h', 'w', 'k', 'q', 'V':
			if (operand.IsReg)
				return PrintGeneralRegister(inst, operand.Reg.Physical, modifier, text);
		case 'x', 't', 'g':
			if (operand.IsReg)
				return PrintVectorRegister(inst, operand.Reg.Physical, modifier, text);
		case 'p':
			if (!operand.IsGlobal)
				return .Err;
			PrintSymbolOperand(operand, text);
			return .Ok;
		// This is the operand of a call, treat specially.
		case 'P':
			if (operand.IsReg)
				PrintOperand(inst, index, text);
			else if (operand.IsImm)
				operand.Imm.ToString(text);
			else
				PrintSymbolOperand(operand, text);
			return .Ok;
		// Negate the immediate or print a '-' before the operand.
		case 'n':
			if (operand.IsImm)
			{
				(-operand.Imm).ToString(text);
				return .Ok;
			}
			text.Append('-');
		default: return PrintGenericAsmOperand(inst, index, modifier, text);
		}
		PrintOperand(inst, index, text);
		return .Ok;
	}

	static bool IsInClass(int regClass, MCRegister register) => X86MCTargetDesc.RegisterInfo.GetRegClass(regClass).Contains(register);

	/// Prints a part of a general purpose register.
	Result<void> PrintGeneralRegister(MachineInstr inst, MCRegister register, char8 modifier, String text)
	{
		if (!IsInClass(X86RegClass.GR8, register) && !IsInClass(X86RegClass.GR16, register) && !IsInClass(X86RegClass.GR32, register) &&
			!IsInClass(X86RegClass.GR64, register))
			return .Err;
		int size = X86RegisterInfo.Of(mFunc).mIs64Bit ? 64 : 32;
		switch (modifier)
		{
		case 'b', 'h': size = 8;
		case 'w': size = 16;
		case 'k': size = 32;
		}
		var part = X86Operand.GetSubSuperRegister(register, size);
		if (modifier == 'h')
		{
			switch (part)
			{
			case X86.AL: part = X86.AH;
			case X86.BL: part = X86.BH;
			case X86.CL: part = X86.CH;
			case X86.DL: part = X86.DH;
			default: part = 0;
			}
		}
		if (part == 0)
			return .Err;
		PrintRegister(part, !IsIntelAsm(inst) && (modifier != 'V'), text);
		return .Ok;
	}

	Result<void> PrintVectorRegister(MachineInstr inst, MCRegister register, char8 modifier, String text)
	{
		int number;
		if (IsInClass(X86RegClass.VR128X, register))
			number = register - X86.XMM0;
		else if (IsInClass(X86RegClass.VR256X, register))
			number = register - X86.YMM0;
		else if (IsInClass(X86RegClass.VR512, register))
			number = register - X86.ZMM0;
		else
			return .Err;
		let first = (modifier == 'x') ? X86.XMM0 : ((modifier == 't') ? X86.YMM0 : X86.ZMM0);
		PrintRegister((.)(first + number), !IsIntelAsm(inst), text);
		return .Ok;
	}

	protected override Result<void> PrintAsmMemoryOperand(MachineInstr inst, int index, char8 modifier, String text)
	{
		let isIntel = IsIntelAsm(inst);
		switch (modifier)
		{
		// The ones for registers only apply to registers, ignore on mem.
		case 0, 'b', 'h', 'w', 'k', 'q', 'P':
		case 'H':
			// Unsupported modifier in Intel inline assembly.
			if (isIntel)
				return .Err;
		default: return .Err;
		}
		if (isIntel)
		{
			PrintIntelMemReference(inst, index, modifier == 'P', text);
			return .Ok;
		}
		let baseReg = inst[index + X86.AddrBaseReg].Reg, indexReg = inst[index + X86.AddrIndexReg].Reg;
		let displacement = ref inst[index + X86.AddrDisp];
		if (inst[index + X86.AddrSegmentReg].Reg.IsValid)
		{
			PrintOperand(inst, index + X86.AddrSegmentReg, text);
			text.Append(':');
		}
		let hasRegisters = baseReg.IsValid || indexReg.IsValid;
		if (!displacement.IsImm)
			PrintSymbolOperand(displacement, text);
		else if ((displacement.Imm != 0) || !hasRegisters)
			((int32)displacement.Imm).ToString(text);
		if (modifier == 'H')
			text.Append("+8");
		if (!hasRegisters)
			return .Ok;
		text.Append('(');
		if (baseReg.IsValid)
			PrintOperand(inst, index + X86.AddrBaseReg, text);
		if (indexReg.IsValid)
		{
			text.Append(',');
			PrintOperand(inst, index + X86.AddrIndexReg, text);
			let scale = inst[index + X86.AddrScaleAmt].Imm;
			if (scale != 1)
				text.AppendF($",{scale}");
		}
		text.Append(')');
		return .Ok;
	}

	void PrintIntelMemReference(MachineInstr inst, int index, bool isDisplacementOnly, String text)
	{
		let displacement = ref inst[index + X86.AddrDisp];
		let indexReg = inst[index + X86.AddrIndexReg].Reg;
		// If we really just want to print out displacement.
		let hasBase = inst[index + X86.AddrBaseReg].Reg.IsValid && !(isDisplacementOnly && (displacement.IsGlobal || displacement.IsExternalSymbol));
		// If this has a segment register, print it.
		if (inst[index + X86.AddrSegmentReg].Reg.IsValid)
		{
			PrintOperand(inst, index + X86.AddrSegmentReg, text);
			text.Append(':');
		}
		text.Append('[');
		if (hasBase)
			PrintOperand(inst, index + X86.AddrBaseReg, text);
		if (indexReg.IsValid)
		{
			if (hasBase)
				text.Append(" + ");
			let scale = inst[index + X86.AddrScaleAmt].Imm;
			if (scale != 1)
				text.AppendF($"{scale}*");
			PrintOperand(inst, index + X86.AddrIndexReg, text);
		}
		let needsPlus = hasBase || indexReg.IsValid;
		if (!displacement.IsImm)
		{
			if (needsPlus)
				text.Append(" + ");
			// Do not add `offset` operator. Matches the behaviour of X86IntelInstPrinter::printMemReference.
			PrintSymbolOperand(displacement, text);
		}
		else
		{
			var value = displacement.Imm;
			if ((value != 0) || !needsPlus)
			{
				if (needsPlus)
				{
					text.Append((value > 0) ? " + " : " - ");
					value = Math.Abs(value);
				}
				value.ToString(text);
			}
		}
		text.Append(']');
	}
}
