// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the matcher in X86GenAsmMatcher.inc, which llvm-tblgen generates from llvm/lib/Target/X86
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Finds the instruction for a mnemonic and operands in the table that scripts/gen/x86.py wrote, which describes the format.
class X86AsmMatcher
{
	public enum Result
	{
		case Success, InvalidOperand, InvalidImmUnsignedi4, InvalidImmUnsignedi6, InvalidTiedOperand, MissingFeature, MnemonicFail, Unsupported;
	}

	enum OperandClass
	{
		case Token(StringView text);
		case Registers(int firstRegister, int count);
		case Predicate(X86Operand.Predicate predicate);
	}

	const String cTable = Compiler.ReadText("data/x86-asm-matcher.txt");
	const int cMaxOperands = 10;

	static X86AsmMatcher sInstance ~ delete _;
	public static X86AsmMatcher Instance => sInstance ?? (sInstance = new .());

	Dictionary<StringView, MCRegister> mRegisters = new .() ~ delete _;
	Dictionary<StringView, StringView> mAliases = new .() ~ delete _;
	Dictionary<StringView, StringView> mIntelAliases = new .() ~ delete _;
	/// The instructions of every mnemonic.
	Dictionary<StringView, StringView> mMnemonics = new .() ~ delete _;
	Dictionary<StringView, StringView> mIntelMnemonics = new .() ~ delete _;
	List<OperandClass> mClasses = new .() ~ delete _;
	/// The registers of all classes one after the other.
	List<MCRegister> mClassRegisters = new .() ~ delete _;
	List<StringView> mConversions = new .() ~ delete _;
	List<StringView> mFeatures = new .() ~ delete _;

	this()
	{
		static mixin Parse<T>(StringView text) where T : var
		{
			T.Parse(text).Value
		}

		for (let line in cTable.Split('\n', .RemoveEmptyEntries))
		{
			let rest = line.Substring(Math.Min(2, line.Length));
			switch (line[0])
			{
			case 'R':
				let space = rest.LastIndexOf(' ');
				mRegisters.Add(rest.Substring(0, space), (.)Parse!<int32>(rest.Substring(space + 1)));
			case 'A', 'B':
				let space = rest.IndexOf(' ');
				((line[0] == 'A') ? mAliases : mIntelAliases).Add(rest.Substring(0, space), rest.Substring(space + 1));
			case 'T':
				mClasses.Add(.Token(rest));
			case 'G':
				let first = mClassRegisters.Count;
				for (let register in rest.Split(','))
					mClassRegisters.Add((.)Parse!<int32>(register));
				mClasses.Add(.Registers(first, mClassRegisters.Count - first));
			case 'P':
				mClasses.Add(.Predicate(Enum.Parse<X86Operand.Predicate>(rest).Value));
			case 'V':
				mConversions.Add(rest);
			case 'F':
				mFeatures.Add(rest);
			case 'M', 'N':
				let space = rest.IndexOf(' ');
				((line[0] == 'M') ? mMnemonics : mIntelMnemonics).Add(rest.Substring(0, space), rest.Substring(space + 1));
			default:
				Runtime.FatalError(scope $"unexpected line in the matcher table: {line}");
			}
		}
	}

	/// The register with that name in lower case, 0 if there is none.
	public MCRegister FindRegister(StringView name) => mRegisters.TryGetValue(name, let register) ? register : 0;

	Result Validate(X86Operand operand, int classNumber)
	{
		switch (mClasses[classNumber - 1])
		{
		case .Token(let text):
			return ((operand.mKind == .Token) && (operand.mToken == text)) ? .Success : .InvalidOperand;
		case .Registers(let first, let count):
			if (operand.IsReg)
			{
				for (int i < count)
				{
					if (mClassRegisters[first + i] == operand.mRegister)
						return .Success;
				}
			}
			return .InvalidOperand;
		case .Predicate(let predicate):
			if (operand.Is(predicate))
				return .Success;
			if (predicate == .ImmUnsignedi4)
				return .InvalidImmUnsignedi4;
			return (predicate == .ImmUnsignedi6) ? .InvalidImmUnsignedi6 : .InvalidOperand;
		}
	}

	/// Appends the operands to inst. Returns the number of an operand that has to be the same as another one and is not, or -1.
	int Convert(StringView conversion, Span<X86Operand> operands, MCInst inst)
	{
		int mismatch = -1;
		if (conversion.IsEmpty)
			return mismatch;
		for (let step in conversion.Split(' '))
		{
			let colon = step.IndexOf(':');
			let method = step.Substring(0, colon);
			let argument = step.Substring(colon + 1);
			switch (method)
			{
			case "reg": inst.AddReg((.)int32.Parse(argument).Value);
			case "imm": inst.AddImm(int64.Parse(argument).Value);
			case "tied":
				int[3] numbers = ?;
				int count = 0;
				for (let part in argument.Split(','))
					numbers[count++] = int32.Parse(part).Value;
				let copy = inst[numbers[0]];
				inst.Add(copy);
				let a = operands[numbers[1]];
				let b = operands[numbers[2]];
				if ((numbers[1] != numbers[2]) && (!a.IsReg || !b.IsReg || (a.mRegister != b.mRegister)) && (mismatch < 0))
					mismatch = numbers[2];
			default:
				var operand = operands[int32.Parse(argument).Value];
				operand.AddTo(inst, method);
			}
		}
		return mismatch;
	}

	/// The first operand is the mnemonic. isSupported gets a found instruction and can reject it.
	/// errorInfo is the number of the operand no instruction accepts, or -1; missingFeature describes the mode that is needed.
	/// inst only changes its opcode and operands, and is not useful unless the result is Success.
	public Result Match(Span<X86Operand> operands, MCInst inst, delegate bool(MCInst inst) isSupported, out int errorInfo, out StringView missingFeature,
		bool isIntel = false)
	{
		errorInfo = -1;
		missingFeature = default;
		if (operands.Length > cMaxOperands)
		{
			errorInfo = cMaxOperands;
			return .InvalidOperand;
		}
		var mnemonic = operands[0].mToken;
		if ((isIntel ? mIntelAliases : mAliases).TryGetValue(mnemonic, let alias))
			mnemonic = alias;
		if (!(isIntel ? mIntelMnemonics : mMnemonics).TryGetValue(mnemonic, let entries))
			return .MnemonicFail;

		var hadOnlyMissingFeatures = false;
		var hadUnsupported = false;
		Result result = .InvalidOperand;
		var isFirst = true;
		for (let entry in entries.Split(' '))
		{
			defer { isFirst = false; }
			StringView[4] fields = .();
			int numFields = 0;
			for (let field in entry.Split(':'))
				fields[numFields++] = field;
			let feature = int32.Parse(fields[2]).Value;

			int index = 1;
			var isValid = true;
			if (!fields[3].IsEmpty)
			{
				for (let classText in fields[3].Split(','))
				{
					if (index >= operands.Length)
					{
						isValid = false;
						errorInfo = index;
						break;
					}
					var diagnostic = Validate(operands[index], int32.Parse(classText).Value);
					if (diagnostic == .Success)
					{
						index++;
						continue;
					}
					if (feature != 0)
						diagnostic = .InvalidOperand;
					// Remembers the operand that is wrong for all instructions.
					if (!hadUnsupported && (isFirst || ((errorInfo >= 0) && (errorInfo <= index))))
					{
						if ((feature == 0) && ((errorInfo != index) || (diagnostic != .InvalidOperand)))
							result = diagnostic;
						errorInfo = index;
					}
					isValid = false;
					break;
				}
			}
			if (isValid && (index < operands.Length))
			{
				// There are more operands than the instruction has.
				if (!hadUnsupported && (isFirst || ((errorInfo >= 0) && (errorInfo <= index))))
				{
					if ((feature == 0) && (errorInfo != index))
						result = .InvalidOperand;
					errorInfo = index;
				}
				isValid = false;
			}
			if (!isValid)
				continue;
			if (feature != 0)
			{
				hadOnlyMissingFeatures = true;
				missingFeature = mFeatures[feature - 1];
				continue;
			}

			inst.Clear();
			inst.mOpcode = (.)int32.Parse(fields[0]).Value;
			let mismatch = Convert(mConversions[int32.Parse(fields[1]).Value], operands, inst);
			if (!isSupported(inst))
			{
				result = .Unsupported;
				hadUnsupported = true;
				continue;
			}
			if (mismatch >= 0)
			{
				errorInfo = mismatch;
				return .InvalidTiedOperand;
			}
			return .Success;
		}
		if (hadUnsupported || !hadOnlyMissingFeatures)
			return result;
		return .MissingFeature;
	}
}
