// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/AsmPrinterInlineAsm.cpp
using System;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Stands in front of the machine operands of each operand of an inline assembly instruction.
struct AsmOperandInfo
{
	public enum Kind
	{
		/// Registers.
		Register,
		/// An immediate, a symbol or a block.
		Immediate,
		/// The parts of an address.
		Memory
	}

	public Kind mKind;
	public int mCount;

	public this(Kind kind, int count)
	{
		mKind = kind;
		mCount = count;
	}

	public this(int64 encoded)
	{
		mKind = (.)(encoded & 7);
		mCount = (.)(encoded >> 3);
	}

	public int64 Encoded => (int64)mKind | (mCount << 3);
}

extension AsmPrinter
{
	/// Number of the inline assembly instruction, for ${:uid}.
	int mAsmCounter = -1;

	void EmitModuleAssembly()
	{
		if (!mModule.mInlineAsm.IsEmpty)
			EmitAssembly(scope $"{mModule.mInlineAsm}\n");
	}

	protected void EmitInlineAsm(MachineInstr inst)
	{
		let source = (InlineAsm)inst[0].mObject;
		mAsmCounter++;
		if (source.mAsm.IsEmpty)
			return;
		let text = scope String("\t");
		if (ExpandAsmString(inst, source.mAsm, text) case .Ok)
			EmitAssembly(text..Append('\n'));
	}

	/// Replaces the references to operands, and chooses the variant for this syntax.
	Result<void> ExpandAsmString(MachineInstr inst, StringView source, String text)
	{
		Result<void> Fail(StringView message)
		{
			ReportError(scope $"{message} in inline asm string: '{source}'");
			return .Err;
		}

		// Number of the variant in $( ... $| ... $), or -1.
		int variant = -1;
		int position = 0;
		while (position < source.Length)
		{
			let isUsed = variant <= 0;
			if (source[position] != '$')
			{
				if (isUsed)
					text.Append(source[position]);
				position++;
				continue;
			}
			position++;
			let next = (position < source.Length) ? source[position] : '\0';
			switch (next)
			{
			case '$':
				if (isUsed)
					text.Append('$');
				position++;
				continue;
			case '(':
				if (variant != -1)
					return Fail("Nested variants found");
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
					return Fail("Unterminated ${:foo} operand");
				let name = source.Substring(position + 1, end - position - 1);
				position = end + 1;
				if (!isUsed)
					continue;
				switch (name)
				{
				case "private": text.Append(mContext.mAsmInfo.mPrivateGlobalPrefix);
				case "comment": text.Append('#');
				case "uid": mAsmCounter.ToString(text);
				default: return Fail(scope $"Unknown special formatter '{name}'");
				}
				continue;
			}
			let start = position;
			while ((position < source.Length) && source[position].IsDigit)
				position++;
			if (!(int.Parse(source.Substring(start, position - start)) case .Ok(let number)))
				return Fail("Bad $ operand number");
			char8 modifier = 0;
			if (hasBraces)
			{
				if ((position + 1 < source.Length) && (source[position] == ':'))
				{
					modifier = source[position + 1];
					position += 2;
				}
				if ((position >= source.Length) || (source[position] != '}'))
					return Fail("Bad ${} expression");
				position++;
			}
			// Skip the operands in front.
			int index = 1;
			for (int i < number)
			{
				if (index < inst.NumOperands)
					index += AsmOperandInfo(inst[index].mImm).mCount + 1;
			}
			if ((index >= inst.NumOperands) || !inst[index].IsImm)
				return Fail("Invalid $ operand number");
			if (!isUsed)
				continue;
			let info = AsmOperandInfo(inst[index].mImm);
			index++;
			Result<void> result = .Ok;
			if (inst[index].mKind == .Block)
			{
				let label = GetBlockLabel(inst[index].Block);
				mContext.RegisterInlineAsmLabel(label);
				mContext.mAsmInfo.PrintName(text, label.mName);
			}
			else if (info.mKind == .Memory)
				result = PrintAsmMemoryOperand(inst, index, modifier, text);
			else
				result = PrintAsmOperand(inst, index, modifier, text);
			if (result case .Err)
			{
				ReportError(scope $"invalid operand in inline asm: '{source}'");
				return .Err;
			}
		}
		return .Ok;
	}
}
