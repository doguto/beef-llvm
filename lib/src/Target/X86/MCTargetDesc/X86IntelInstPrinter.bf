// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/MCTargetDesc/X86IntelInstPrinter.cpp
using System;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Prints instructions of 64-bit code in Intel syntax.
class X86IntelInstPrinter : X86ATTInstPrinter
{
	public this(MCAsmInfo asmInfo, MCInstrInfo instrInfo, MCRegisterInfo registerInfo) : base(asmInfo, instrInfo, registerInfo)
	{
	}

	protected override int Variant => 1;

	public override void PrintRegName(String strBuffer, MCRegister register) => strBuffer.Append(mRegisterInfo.GetAsmName(register));

	protected override void PrintExprOperand(String strBuffer, MCExpr expr) => expr.Print(strBuffer, mAsmInfo);

	protected override void PrintOperand(MCOperand operand, String strBuffer)
	{
		if (operand.IsReg)
			PrintRegName(strBuffer, operand.Reg);
		else if (operand.IsImm)
			operand.Imm.ToString(strBuffer);
		else
		{
			strBuffer.Append("offset ");
			PrintExprOperand(strBuffer, operand.Expr);
		}
	}

	/// The size in front of the operands of these print methods, whose letters data/x86-operands.txt lists.
	static StringView GetSizeName(char8 method)
	{
		switch (method)
		{
		case 'j', 'n', 'o', '{': return "byte";
		case 'i', 't', 'u', 'x': return "word";
		case 'e', 'p', 'q', 'y': return "dword";
		case 'b', 'r', 's', 'z': return "qword";
		case 'w': return "tbyte";
		case 'd': return "xmmword";
		case 'h': return "ymmword";
		case 'v': return "zmmword";
		default: return default;
		}
	}

	protected override void PrintOperandWith(char8 method, MCInst inst, int op, MCInstrDesc desc, String strBuffer)
	{
		let size = GetSizeName(method);
		if (!size.IsEmpty)
			strBuffer.Append(size, " ptr ");
		switch (method)
		{
		case 'g':
			if (inst[op].IsImm)
				(inst[op].Imm & 0xFF).ToString(strBuffer);
			else
				PrintExprOperand(strBuffer, inst[op].Expr);
		case 'k':
			if (inst[op].Reg == X86.ST0)
				strBuffer.Append("st(0)");
			else
				PrintRegName(strBuffer, inst[op].Reg);
		case 'n', 'p', 'r', 't':
			// DI accesses are always ES-based.
			strBuffer.Append("es:[");
			PrintOperand(inst[op], strBuffer);
			strBuffer.Append(']');
		case 'o', 'q', 's', 'u':
			PrintOptionalSegReg(inst[op + 1], strBuffer);
			strBuffer.Append('[');
			PrintOperand(inst[op], strBuffer);
			strBuffer.Append(']');
		case 'x', 'y', 'z', '{':
			PrintOptionalSegReg(inst[op + 1], strBuffer);
			strBuffer.Append('[');
			if (inst[op].IsImm)
				inst[op].Imm.ToString(strBuffer);
			else
				PrintExprOperand(strBuffer, inst[op].Expr);
			strBuffer.Append(']');
		default:
			base.PrintOperandWith(method, inst, op, desc, strBuffer);
		}
	}

	protected override void PrintMemReference(MCInst inst, int op, String strBuffer)
	{
		let baseReg = inst[op + X86.AddrBaseReg].Reg;
		let indexReg = inst[op + X86.AddrIndexReg].Reg;
		let scale = inst[op + X86.AddrScaleAmt].Imm;
		let disp = inst[op + X86.AddrDisp];
		PrintOptionalSegReg(inst[op + X86.AddrSegmentReg], strBuffer);
		strBuffer.Append('[');
		var needPlus = false;
		if (baseReg != 0)
		{
			PrintRegName(strBuffer, baseReg);
			needPlus = true;
		}
		if (indexReg != 0)
		{
			if (needPlus)
				strBuffer.Append(" + ");
			if ((scale != 1) || (baseReg == 0))
				strBuffer.AppendF("{}*", scale);
			PrintRegName(strBuffer, indexReg);
			needPlus = true;
		}
		if (!disp.IsImm)
		{
			if (needPlus)
				strBuffer.Append(" + ");
			PrintExprOperand(strBuffer, disp.Expr);
		}
		else if ((disp.Imm != 0) || !needPlus)
		{
			var value = disp.Imm;
			if (needPlus)
			{
				strBuffer.Append((value > 0) ? " + " : " - ");
				if (value < 0)
					value = 0 &- value;
			}
			value.ToString(strBuffer);
		}
		strBuffer.Append(']');
	}

	protected override bool PrintVecCompare(MCInst inst, MCInstrDesc desc, String strBuffer)
	{
		let numOps = inst.NumOperands;
		if ((numOps == 0) || !inst[numOps - 1].IsImm)
			return false;
		let (kind, suffix) = GetVecCompare(inst.mOpcode);
		if (!PrintVecCompareMnemonic(kind, suffix, inst[numOps - 1].Imm, strBuffer))
			return false;

		let flags = desc.mTSFlags;
		var op = 0;
		PrintOperand(inst[op++], strBuffer);
		if ((flags & X86II.EVEX_K) != 0)
		{
			// Print mask operand.
			strBuffer.Append(" {");
			PrintOperand(inst[op++], strBuffer);
			strBuffer.Append('}');
		}
		strBuffer.Append(", ");
		if (kind == .CMP)
			// Skip operand 1 as its tied to the dest.
			op = 2;
		else
		{
			PrintOperand(inst[op++], strBuffer);
			strBuffer.Append(", ");
		}

		let hasB = (flags & X86II.EVEX_B) != 0;
		if ((flags & X86II.FormMask) != X86II.MRMSrcMem)
		{
			PrintOperand(inst[op], strBuffer);
			if (hasB)
				strBuffer.Append(", {sae}");
			return true;
		}
		let isWide = (flags & X86II.REX_W) != 0;
		// The half precision comparisons are in this map.
		let isHalf = (kind == .VCMP) && ((flags & X86II.OpMapMask) == X86II.TA);
		let prefix = flags & X86II.OpPrefixMask;
		StringView size;
		if (hasB)
			size = isHalf ? "word" : (isWide ? "qword" : "dword");
		else if (((kind == .CMP) || (kind == .VCMP)) && (prefix == X86II.XS))
			size = isHalf ? "word" : "dword";
		else if (((kind == .CMP) || (kind == .VCMP)) && (prefix == X86II.XD) && !isHalf)
			size = "qword";
		else
			size = ((flags & X86II.EVEX_L2) != 0) ? "zmmword" : (((flags & X86II.VEX_L) != 0) ? "ymmword" : "xmmword");
		strBuffer.Append(size, " ptr ");
		PrintMemReference(inst, op, strBuffer);
		if (hasB)
			PrintBroadcast(kind, flags, strBuffer);
		return true;
	}
}
