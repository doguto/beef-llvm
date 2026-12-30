// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/AsmWriterInst.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// A step in printing an instruction.
class AsmWriterOperand
{
	public enum Kind
	{
		case Text;
		/// A call of a method for an operand.
		case Operand;
		case Statement;
	}

	public Kind mKind;
	/// The text, the name of the method, or the statement.
	public String mText = new .() ~ delete _;
	/// The operand of the machine instruction, or -1.
	public int mMIOperand;
	/// The modifier in ${operand:modifier}.
	public StringView mModifier;
	public bool mIsPCRel;

	public this(Kind kind, StringView text)
	{
		mKind = kind;
		mText.Set(text);
	}

	public bool IsSame(AsmWriterOperand other)
	{
		return (mKind == other.mKind) && (mText == other.mText) &&
			((mKind != .Operand) || ((mMIOperand == other.mMIOperand) && (mModifier == other.mModifier) && (mIsPCRel == other.mIsPCRel)));
	}

	/// Appends the C++ code for the step.
	public void AppendCode(String strBuffer, bool passSubtarget)
	{
		switch (mKind)
		{
		case .Text:
			let quote = (mText.Length == 1) ? "'" : "\"";
			strBuffer.AppendF($"O << {quote}{mText}{quote};");
		case .Statement: strBuffer.Append(mText);
		case .Operand:
			strBuffer.AppendF($"{mText}(MI{mIsPCRel ? ", Address" : ""}");
			if (mMIOperand != -1)
				strBuffer.AppendF($", {mMIOperand}");
			strBuffer.AppendF($"{passSubtarget ? ", STI" : ""}, O");
			if (!mModifier.IsEmpty)
				strBuffer.AppendF($", \"{mModifier}\"");
			strBuffer.Append(");");
		}
	}
}

/// How to print an instruction.
class AsmWriterInst
{
	public CodeGenInstruction mInstruction;
	/// The assembly string. Modifiers are parts of it.
	String mAsmString = new .() ~ delete _;
	List<AsmWriterOperand> mAllSteps = new .() ~ DeleteContainerAndItems!(_);
	int mFirst;

	/// The steps that are left to do.
	public Span<AsmWriterOperand> Steps => .(mAllSteps.Ptr + mFirst, mAllSteps.Count - mFirst);

	/// Drops steps at the start.
	public void Remove(int count) => mFirst += count;

	void AddText(StringView text)
	{
		if (!mAllSteps.IsEmpty && (mAllSteps.Back.mKind == .Text))
			mAllSteps.Back.mText.Append(text);
		else
			mAllSteps.Add(new .(.Text, text));
	}

	static bool IsIdentifier(char8 c) => c.IsLetterOrDigit || (c == '_');

	public this(CodeGenInstruction instruction, int variant)
	{
		mInstruction = instruction;
		let str = mAsmString;
		CodeGenInstruction.FlattenAsmStringVariants(instruction.mAsmString, variant, str);
		[NoReturn]
		void Fail(StringView message) => instruction.mDef.mRecords.mDiag.Fatal(instruction.mDef, message);
		int position = 0;
		/// The end of the identifier at the position.
		void SkipIdentifier()
		{
			while ((position < str.Length) && IsIdentifier(str[position]))
				position++;
		}
		while (position != str.Length)
		{
			let c = str[position];
			let next = (position + 1 < str.Length) ? str[position + 1] : '\0';
			if ((c != '$') && (c != '\\'))
			{
				switch (c)
				{
				case '\n': AddText("\\n");
				case '\t': AddText("\\t");
				case '"': AddText("\\\"");
				default: AddText(.(&str[position], 1));
				}
				position++;
				continue;
			}
			if (c == '\\')
			{
				switch (next)
				{
				case 'n': AddText("\\n");
				case 't': AddText("\\t");
				case '$', '{', '|', '}', '\\': AddText(.(&str[position + 1], 1));
				default: Fail(scope $"Non-supported escaped character found in instruction '{instruction.Name}'!");
				}
				position += 2;
				continue;
			}
			if (next == '$')
			{
				AddText("$");
				position += 2;
				continue;
			}

			// $name, ${name} or ${name:modifier}.
			position++;
			let hasBraces = next == '{';
			if (hasBraces)
				position++;
			let nameStart = position;
			SkipIdentifier();
			let name = StringView(str, nameStart, position - nameStart);
			StringView modifier = "";
			if (hasBraces)
			{
				void CheckEnd()
				{
					if (position >= str.Length)
						Fail(scope $"Reached end of string before terminating curly brace in '{instruction.Name}'");
				}
				CheckEnd();
				if (str[position] == ':')
				{
					position++;
					CheckEnd();
					let start = position;
					SkipIdentifier();
					modifier = .(str, start, position - start);
					if (modifier.IsEmpty)
						Fail(scope $"Bad operand modifier name in '{instruction.Name}'");
				}
				if ((position >= str.Length) || (str[position] != '}'))
					Fail(scope $"Variable name beginning with '{{' did not end with '}}' in '{instruction.Name}'");
				position++;
			}
			if (name.IsEmpty && modifier.IsEmpty)
				Fail(scope $"Stray '$' in '{instruction.Name}' asm string, maybe you want $$?");
			AsmWriterOperand step;
			if (name.IsEmpty)
			{
				step = new .(.Operand, "PrintSpecial");
				step.mMIOperand = -1;
			}
			else
			{
				let operand = instruction.mOperands[instruction.mOperands.Get(name)];
				step = new .(.Operand, operand.mPrinterMethod);
				step.mMIOperand = operand.mFirstMIOperand;
				step.mIsPCRel = operand.mOperandType == "MCOI::OPERAND_PCREL";
			}
			step.mModifier = modifier;
			mAllSteps.Add(step);
		}
		mAllSteps.Add(new .(.Statement, "return;"));
	}

	public const int cIdentical = -1;
	public const int cDifferent = -2;

	/// The only step that differs from another instruction, or cIdentical, or cDifferent if there are several.
	public int FindDifference(AsmWriterInst other)
	{
		let a = Steps, b = other.Steps;
		if (a.Length != b.Length)
			return cDifferent;
		int found = cIdentical;
		for (int i < a.Length)
		{
			if (a[i].IsSame(b[i]))
				continue;
			if (found != cIdentical)
				return cDifferent;
			found = i;
		}
		return found;
	}
}
