// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/AsmPrinterInlineAsm.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

extension AsmPrinter
{
	/// Number of the inline assembly instruction, for ${:uid}.
	int mAsmCounter = -1;
	MachineInstr mLastAsm;
	int mLastAsmFunction = -1;

	protected static bool IsIntelAsm(MachineInstr inst) => (inst[InlineAsmFlag.cExtraInfo].Imm & InlineAsmFlag.cExtraIntelDialect) != 0;

	protected void EmitInlineAsm(MachineInstr inst)
	{
		// Disassemble the AsmStr, printing out the literal pieces, the operands, etc.
		let source = inst[InlineAsmFlag.cAsmString].SymbolName;
		// Emit the #APP start marker. This has to happen even if verbose-asm isn't enabled, so we use EmitRawComment.
		mStreamer.EmitRawComment("APP");
		// If this asmstr is empty, just print the #APP/#NOAPP markers. These are useful to see where empty asm's wound up.
		if (!source.IsEmpty)
		{
			let isIntel = IsIntelAsm(inst);
			let text = scope String();
			text.Append(isIntel ? "\t.intel_syntax\n\t" : "\t");
			ExpandAsmString(inst, source, isIntel, text);
			if (isIntel)
				text.Append("\n\t.att_syntax");
			text.Append('\n');
			EmitAssembly(text, isIntel);
			EmitInlineAsmEnd(inst);
		}
		// Emit the #NOAPP end marker. This has to happen even if verbose-asm isn't enabled, so we use EmitRawComment.
		mStreamer.EmitRawComment("NO_APP");
	}

	/// Replaces the references to operands, and chooses the variant for this syntax.
	void ExpandAsmString(MachineInstr inst, StringView source, bool isIntel, String text)
	{
		void Fail(StringView message) => CodeGenError.Fatal(scope $"{message} in inline asm string: '{source}'");
		let wantedVariant = isIntel ? 1 : 0;
		// Number of the variant in $( ... $| ... $), or -1.
		int variant = -1;
		int position = 0;
		while (position < source.Length)
		{
			let isUsed = (variant == -1) || (variant == wantedVariant);
			if (source[position] != '$')
			{
				// Line ends stay in all variants.
				if (isUsed || (source[position] == '\n'))
					text.Append(source[position]);
				position++;
				continue;
			}
			position++;
			let next = (position < source.Length) ? source[position] : '\0';
			switch (next)
			{
			case '$':
				if (isUsed && !isIntel)
					text.Append('$');
				position++;
				continue;
			case '(':
				if (variant != -1)
					Fail("Nested variants found");
				variant = 0;
				position++;
				continue;
			case '|':
				if (variant == -1)
					text.Append('|');
				else
					variant++;
				position++;
				continue;
			case ')':
				if (variant == -1)
					text.Append('}');
				variant = -1;
				position++;
				continue;
			}
			let hasBraces = next == '{';
			if (hasBraces)
				position++;
			if (hasBraces && (position < source.Length) && (source[position] == ':'))
			{
				let end = source.IndexOf('}', position);
				if (end < 0)
					Fail("Unterminated ${:foo} operand");
				let name = source.Substring(position + 1, end - position - 1);
				position = end + 1;
				if (!isUsed)
					continue;
				switch (name)
				{
				case "private": text.Append(mContext.mAsmInfo.mPrivateGlobalPrefix);
				case "comment": text.Append('#');
				case "uid":
					// Comparing the address of MI isn't sufficient, because machineinstrs may be allocated to the same address across functions.
					if ((mLastAsm != inst) || (mLastAsmFunction != mFunc.mNumber))
					{
						mAsmCounter++;
						mLastAsm = inst;
						mLastAsmFunction = mFunc.mNumber;
					}
					mAsmCounter.ToString(text);
				default: Fail(scope $"Unknown special formatter '{name}'");
				}
				continue;
			}
			let start = position;
			while ((position < source.Length) && source[position].IsDigit)
				position++;
			let parsed = int.Parse(source.Substring(start, position - start));
			if (parsed case .Err)
				Fail("Bad $ operand number");
			let number = parsed.GetValueOrDefault();
			if (number >= inst.NumOperands - 1)
				Fail("Invalid $ operand number");
			char8 modifier = 0;
			if (hasBraces)
			{
				if ((position + 1 < source.Length) && (source[position] == ':'))
				{
					modifier = source[position + 1];
					position += 2;
				}
				if ((position >= source.Length) || (source[position] != '}'))
					Fail("Bad ${} expression");
				position++;
			}
			if (!isUsed)
				continue;
			// Skip the operands in front.
			int index = InlineAsmFlag.cFirstOperand;
			for (int i < number)
			{
				if (index < inst.NumOperands)
					index += InlineAsmFlag(inst[index].Imm).mCount + 1;
			}
			Result<void> result = .Err;
			// We may have a location metadata attached to the end of the instruction, and at no point should see metadata at any other point while processing.
			if ((index < inst.NumOperands) && inst[index].IsImm)
			{
				let info = InlineAsmFlag(inst[index].Imm);
				index++;
				// FIXME: Shouldn't arch-independent output template handling go into PrintAsmOperand?
				// Labels are target independent.
				if (inst[index].IsBlockAddress)
				{
					let label = GetBlockAddressSymbol(inst[index].BlockAddress.Block);
					mContext.RegisterInlineAsmLabel(label);
					PrintSymbol(label, text);
					result = .Ok;
				}
				else if (inst[index].IsBlock)
				{
					PrintSymbol(inst[index].Block.Symbol, text);
					result = .Ok;
				}
				else if (info.IsMem)
					result = PrintAsmMemoryOperand(inst, index, modifier, text);
				else
					result = PrintAsmOperand(inst, index, modifier, text);
			}
			if (result case .Err)
				ReportError(scope $"invalid operand in inline asm: '{source}'");
		}
	}

	protected void PrintSymbol(MCSymbol symbol, String text) => mContext.mAsmInfo.PrintName(text, symbol.mName);

	/// Prints an operand the way that all targets have in common.
	protected Result<void> PrintGenericAsmOperand(MachineInstr inst, int index, char8 modifier, String text)
	{
		let operand = ref inst[index];
		switch (modifier)
		{
		// Print as memory address, or like 'c' with immediates.
		case 'a', 'c':
			if ((modifier == 'a') && operand.IsReg)
				return PrintAsmMemoryOperand(inst, index, 0, text);
			if (operand.IsImm)
				operand.Imm.ToString(text);
			else if (operand.IsGlobal)
			{
				PrintSymbol(GetSymbolPreferLocal(operand.Global), text);
				PrintOffset(operand.Offset, text);
			}
			else
				return .Err;
			return .Ok;
		// Negate the immediate constant.
		case 'n':
			if (!operand.IsImm)
				return .Err;
			(-operand.Imm).ToString(text);
			return .Ok;
		// The GCC deprecated s modifier.
		case 's':
			if (!operand.IsImm)
				return .Err;
			((32 - operand.Imm) & 31).ToString(text);
			return .Ok;
		default: return .Err;
		}
	}

	protected static void PrintOffset(int64 offset, String text)
	{
		if (offset > 0)
			text.Append('+');
		if (offset != 0)
			offset.ToString(text);
	}
}
