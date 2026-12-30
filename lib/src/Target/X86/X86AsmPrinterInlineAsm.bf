// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/lib/Target/X86/X86AsmPrinter.cpp for inline assembly, with AT&T syntax
using System;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

extension X86AsmPrinter
{
	protected override void EmitAssembly(StringView source) => X86MCTargetDesc.ParseAssembly("<inline asm>", source, mStreamer, true);

	void PrintRegister(MCRegister register, String text) => text.Append("%", mContext.mRegisterInfo.GetAsmName(register));

	/// A symbol with an offset, or an address in the global offset table.
	void PrintSymbolOperand(in MachineOperand operand, String text)
	{
		MCSymbol symbol = operand.mObject as MCSymbol;
		if (operand.mKind == .Global)
			symbol = GetSymbol((BeefLLVM.IR.GlobalValue)operand.mObject);
		else if (operand.mKind == .ExternalSymbol)
			symbol = mContext.GetOrCreateSymbol((String)operand.mObject);
		LowerSymbol(symbol, operand).Print(text, mContext.mAsmInfo);
	}

	static bool IsSymbol(in MachineOperand operand) => (operand.mKind == .Global) || (operand.mKind == .ExternalSymbol) || (operand.mKind == .Symbol);

	void PrintOperand(in MachineOperand operand, String text)
	{
		switch (operand.mKind)
		{
		case .Register: PrintRegister(operand.mReg.Physical, text);
		case .Immediate: text.AppendF($"${operand.mImm}");
		default:
			text.Append('$');
			PrintSymbolOperand(operand, text);
		}
	}

	protected override Result<void> PrintAsmOperand(MachineInstr inst, int index, char8 modifier, String text)
	{
		let operand = ref inst[index];
		// Modifiers do not matter for blocks.
		if (operand.mKind == .Symbol)
		{
			PrintSymbolOperand(operand, text);
			return .Ok;
		}
		let register = operand.IsReg ? operand.mReg.Physical : 0;
		switch (modifier)
		{
		case 0:
		case 'a':
			if (operand.IsImm)
				operand.mImm.ToString(text);
			else if (operand.IsReg)
			{
				text.Append('(');
				PrintRegister(register, text);
				text.Append(')');
			}
			else
			{
				PrintSymbolOperand(operand, text);
				text.Append("(%rip)");
			}
			return .Ok;
		case 'c', 'P':
			if (operand.IsImm)
				operand.mImm.ToString(text);
			else if (operand.IsReg)
				PrintRegister(register, text);
			else
				PrintSymbolOperand(operand, text);
			return .Ok;
		case 'A':
			if (!operand.IsReg)
				return .Err;
			text.Append('*');
		case 'b', 'h', 'w', 'k', 'q', 'V':
			if (!operand.IsReg)
				break;
			let part = GetPart(register, modifier);
			if (part == 0)
				return .Err;
			if (modifier != 'V')
				text.Append('%');
			text.Append(mContext.mRegisterInfo.GetAsmName(part));
			return .Ok;
		case 'x', 't', 'g':
			if (!operand.IsReg)
				break;
			let number = X86InstrInfo.GetVectorIndex(register);
			if (number < 0)
				return .Err;
			PrintRegister(X86InstrInfo.GetVectorRegister(number, (modifier == 'x') ? 128 : ((modifier == 't') ? 256 : 512)), text);
			return .Ok;
		case 'p':
			if (!IsSymbol(operand))
				return .Err;
			PrintSymbolOperand(operand, text);
			return .Ok;
		case 'n':
			if (operand.IsImm)
			{
				(-operand.mImm).ToString(text);
				return .Ok;
			}
			text.Append('-');
		case 's':
			if (!operand.IsImm)
				return .Err;
			((32 - operand.mImm) & 31).ToString(text);
			return .Ok;
		default: return .Err;
		}
		PrintOperand(operand, text);
		return .Ok;
	}

	/// The part of a general purpose register that a modifier stands for, or 0.
	MCRegister GetPart(MCRegister register, char8 modifier)
	{
		let whole = X86InstrInfo.GetGR64(register);
		if (whole == 0)
			return 0;
		switch (modifier)
		{
		case 'b': return mContext.mRegisterInfo.GetSubReg(whole, X86.sub_8bit);
		case 'h': return mContext.mRegisterInfo.GetSubReg(whole, X86.sub_8bit_hi);
		case 'w': return mContext.mRegisterInfo.GetSubReg(whole, X86.sub_16bit);
		case 'k': return mContext.mRegisterInfo.GetSubReg(whole, X86.sub_32bit);
		default: return whole;
		}
	}

	protected override Result<void> PrintAsmMemoryOperand(MachineInstr inst, int index, char8 modifier, String text)
	{
		switch (modifier)
		{
		case 0, 'b', 'h', 'w', 'k', 'q', 'H', 'P':
		default: return .Err;
		}
		let baseReg = inst[index + X86.AddrBaseReg].mReg, indexReg = inst[index + X86.AddrIndexReg].mReg;
		let segment = inst[index + X86.AddrSegmentReg].mReg;
		let displacement = ref inst[index + X86.AddrDisp];
		if (segment.IsValid)
		{
			PrintRegister(segment.Physical, text);
			text.Append(':');
		}
		let hasRegisters = baseReg.IsValid || indexReg.IsValid;
		if (!displacement.IsImm)
			PrintSymbolOperand(displacement, text);
		else if ((displacement.mImm != 0) || !hasRegisters)
			displacement.mImm.ToString(text);
		if (modifier == 'H')
			text.Append("+8");
		if (!hasRegisters)
			return .Ok;
		text.Append('(');
		if (baseReg.IsValid)
			PrintRegister(baseReg.Physical, text);
		if (indexReg.IsValid)
		{
			text.Append(',');
			PrintRegister(indexReg.Physical, text);
			text.AppendF($",{inst[index + X86.AddrScaleAmt].mImm}");
		}
		text.Append(')');
		return .Ok;
	}
}
