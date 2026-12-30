// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/AsmMatcherEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// One of the ways to write assembly.
struct AsmVariantInfo
{
	public StringView mRegisterPrefix;
	public StringView mTokenizing;
	public StringView mSeparators;
	public StringView mBreaks;
	public StringView mComment;
	public StringView mName;
	public int mNumber;

	public this(Record def)
	{
		mRegisterPrefix = def.GetString("RegisterPrefix");
		mTokenizing = def.GetString("TokenizingCharacters");
		mSeparators = def.GetString("SeparatorCharacters");
		mBreaks = def.GetString("BreakCharacters");
		mComment = def.GetString("CommentDelimiter");
		mName = def.GetString("Name");
		mNumber = (.)def.GetInt("Variant");
	}
}

/// A token of an assembly string.
struct AsmOperand
{
	public StringView mToken;
	public ClassInfo mClass;
	/// The operand of the instruction, or empty.
	public StringView mSource;
	/// The same before tied operands were replaced.
	public StringView mOriginalSource;
	/// The part of the operand, or -1 for the whole.
	public int mPart = -1;
	/// Whether separators stand on both sides.
	public bool mIsIsolated;
	/// The register, if the token is one.
	public Record mRegister;

	public this(StringView token, bool isIsolated)
	{
		this = default;
		mToken = token;
		mIsIsolated = isIsolated;
		mPart = -1;
	}
}

/// How to get operands of the resulting instruction.
enum ResultSource
{
	/// From an operand that was parsed. It gives a number of operands.
	case Render(int asmOperand, int count);
	/// A copy of an earlier operand, or of none if it is -1. The two sources have to be the same.
	case Tied(int result, int source1, int source2);
	case Immediate(int64 value);
	/// A fixed register, or null for none.
	case Register(Record reg);
}

/// An instruction or an alias that can be matched.
class MatchableInfo
{
	public int mVariant;
	public String mAsmString = new .() ~ delete _;
	public Record mDef;
	/// The size of the resulting instruction.
	public int64 mSize;
	/// The alias, or null.
	public CodeGenInstAlias mAlias;
	public CodeGenInstruction mInstruction;
	public List<ResultSource> mResults = new .() ~ delete _;
	/// The first token.
	public StringView mMnemonic;
	/// The tokens, usually without the mnemonic.
	public List<AsmOperand> mOperands = new .() ~ delete _;
	public List<SubtargetFeature> mFeatures = new .() ~ delete _;
	/// The value of InstructionConversionKind.
	public String mConversion = new .() ~ delete _;
	public bool mHasDeprecation;
	/// Whether the method that the instruction names for the conversion is used.
	public bool mUsesInstructionConverter = true;
	/// Whether the instruction asks for the order of definitions.
	bool mHasPositionOrder;

	public this(CodeGenInstruction instruction, CodeGenInstAlias alias = null)
	{
		mInstruction = instruction;
		mAlias = alias;
		mDef = (alias != null) ? alias.mDef : instruction.mDef;
		mSize = instruction.mDef.GetInt("Size");
		if (alias != null)
			mUsesInstructionConverter = mDef.GetBit("UseInstAsmMatchConverter");
		mHasPositionOrder = instruction.mDef.GetBit("HasPositionOrder");
	}

	/// Makes a copy for an alias with two operands.
	public this(MatchableInfo other)
	{
		mVariant = other.mVariant;
		mAsmString.Set(other.mAsmString);
		mDef = other.mDef;
		mSize = other.mSize;
		mInstruction = other.mInstruction;
		mResults.AddRange(other.mResults);
		mMnemonic = other.mMnemonic;
		mOperands.AddRange(other.mOperands);
		mFeatures.AddRange(other.mFeatures);
		mHasDeprecation = other.mHasDeprecation;
		mUsesInstructionConverter = other.mUsesInstructionConverter;
		mHasPositionOrder = other.mHasPositionOrder;
	}

	[NoReturn]
	void Fail(StringView message) => mDef.mRecords.mDiag.Fatal(mDef, message);

	/// Finds the operand for a part.
	int FindOperand(StringView name, int part) =>
		mOperands.FindIndex(scope (op) => (op.mSource == name) && (op.mPart == part));

	/// Finds the next operand with a name.
	int FindOperandNamed(StringView name, int last = -1)
	{
		for (int i = last + 1; i < mOperands.Count; i++)
		{
			if (mOperands[i].mSource == name)
				return i;
		}
		return -1;
	}

	/// Merges the two operands that a constraint such as "$src = $dst" names.
	public void FormTwoOperandAlias(StringView constraint)
	{
		StringView GetName(StringView text)
		{
			var name = text;
			name.Trim();
			if (!name.StartsWith('$'))
				Fail("expected '$' prefix on asm operand name");
			return name.Substring(1);
		}
		let equals = constraint.IndexOf('=');
		if ((equals < 0) || (equals == constraint.Length - 1))
			Fail("missing '=' in two-operand alias constraint");
		let sourceName = GetName(constraint.Substring(0, equals));
		let destName = GetName(constraint.Substring(equals + 1));
		let source = FindOperandNamed(sourceName);
		let dest = FindOperandNamed(destName);
		if (source == -1)
			Fail(scope $"unknown source two-operand alias operand '{sourceName}'.");
		if (dest == -1)
			Fail(scope $"unknown destination two-operand alias operand '{destName}'.");

		bool isMerged = false;
		for (var result in ref mResults)
		{
			if (!(result case .Render(var asmOperand, let count)))
				continue;
			if (!isMerged && (asmOperand == source))
			{
				asmOperand = dest;
				isMerged = true;
			}
			result = .Render((asmOperand > source) ? asmOperand - 1 : asmOperand, count);
		}
		mOperands.RemoveAt(source);
	}

	/// Splits the assembly string and finds the registers in it.
	public void Initialize(AsmMatcherInfo info, AsmVariantInfo variant, HashSet<Record> singletonRegisters)
	{
		mVariant = variant.mNumber;
		CodeGenInstruction.FlattenAsmStringVariants((mAlias != null) ? mAlias.mAsmString : mInstruction.mAsmString, variant.mNumber, mAsmString);
		Tokenize(variant);
		if (mOperands.IsEmpty)
			Fail(scope $"Instruction '{mDef.Name}' has no tokens");
		let first = mOperands[0].mToken;
		if (info.mHasMnemonicFirst)
		{
			mMnemonic = first;
			if (first[0] == '$')
				Fail(scope $"Invalid instruction mnemonic '{first}'!");
			mOperands.RemoveAt(0);
		}
		else if (first[0] != '$')
			mMnemonic = first;

		for (let predicate in mDef.GetListOfDefs("Predicates", .. scope .()))
		{
			if (info.mFeatureOfDef.TryGetValue(predicate, let feature))
				mFeatures.Add(feature);
		}

		for (var operand in ref mOperands)
		{
			// Tokens that touch others are not registers.
			if (!operand.mIsIsolated)
				continue;
			var name = operand.mToken;
			if (variant.mRegisterPrefix.IsEmpty)
				name = scope:: String(name)..ToLower();
			else if (name.StartsWith(variant.mRegisterPrefix))
				name = name.Substring(variant.mRegisterPrefix.Length);
			else
				continue;
			if (info.mTarget.RegBank.mRegistersByName.TryGetValue(name, let reg))
			{
				operand.mRegister = reg.mDef;
				singletonRegisters.Add(reg.mDef);
			}
		}

		var mask = mDef.GetValue("DeprecatedFeatureMask");
		if (mask == null)
			mask = mDef.GetValue("ComplexDeprecationPredicate");
		mHasDeprecation = (mask != null) && !mask.mValue.AppendUnquoted(.. scope .()).IsEmpty;
	}

	void Tokenize(AsmVariantInfo variant)
	{
		StringView text = mAsmString;
		int previous = 0;
		bool isInToken = false, isIsolated = true;
		void Add(int start, int end, bool isolated) => mOperands.Add(.(text.Substring(start, end - start), isolated));
		for (int i = 0; i < text.Length; i++)
		{
			let c = text[i];
			if (variant.mBreaks.Contains(c))
			{
				if (isInToken)
				{
					Add(previous, i, false);
					previous = i;
					isIsolated = false;
				}
				isInToken = true;
				continue;
			}
			if (variant.mTokenizing.Contains(c))
			{
				if (isInToken)
				{
					Add(previous, i, isIsolated);
					isInToken = false;
					isIsolated = false;
				}
				Add(i, i + 1, isIsolated);
				previous = i + 1;
				isIsolated = true;
				continue;
			}
			if (variant.mSeparators.Contains(c))
			{
				if (isInToken)
				{
					Add(previous, i, isIsolated);
					isInToken = false;
				}
				previous = i + 1;
				isIsolated = true;
				continue;
			}
			switch (c)
			{
			case '\\':
				if (isInToken)
				{
					Add(previous, i, false);
					isInToken = false;
					isIsolated = false;
				}
				if (++i == text.Length)
					Fail("the asm string ends with '\\'");
				Add(i, i + 1, isIsolated);
				previous = i + 1;
				isIsolated = false;
			case '$':
				if (isInToken)
				{
					Add(previous, i, isIsolated);
					isInToken = false;
					isIsolated = false;
				}
				// Without a brace, a new token begins.
				if ((i + 1 == text.Length) || (text[i + 1] != '{'))
				{
					previous = i;
					break;
				}
				let end = text.IndexOf('}', i);
				if (end < 0)
					Fail("Missing brace in operand reference!");
				Add(i, end + 1, isIsolated);
				previous = end + 1;
				i = end;
				isIsolated = false;
			default:
				isInToken = true;
			}
		}
		if (isInToken && (previous != text.Length))
			Add(previous, text.Length, isIsolated);
	}

	/// Fails if the assembly string can't be matched. Returns false if the instruction has to be left out.
	public bool Validate(StringView comment)
	{
		if (mAsmString.IsEmpty)
			Fail("instruction with empty asm string");
		if (mAsmString.Contains('\n'))
			Fail("multiline instruction is not valid for the asmparser, mark it isCodeGenOnly");
		if (!comment.IsEmpty && mAsmString.Contains(comment))
			Fail("asmstring for instruction has comment character in it, mark it isCodeGenOnly");
		let names = scope HashSet<StringView>();
		for (let operand in mOperands)
		{
			let token = operand.mToken;
			if (token[0] != '$')
				continue;
			if (token.Contains(':'))
				Fail(scope $"matchable with operand modifier '{token}' not supported by asm matcher.  Mark isCodeGenOnly!");
			// The generated code doesn't check that operands which are written twice are the same.
			if ((mAlias == null) && mDef.GetString("AsmMatchConverter").IsEmpty && !names.Add(token))
				return false;
		}
		return true;
	}

	/// Finds out where the operands of an instruction come from.
	public void BuildInstructionResults()
	{
		for (let operand in mInstruction.mOperands.mItems)
		{
			let tied = (operand.mMIOperandCount == 1) ? operand.TiedOperand : -1;
			if (tied != -1)
			{
				let source = mOperands.FindIndex(scope (op) => op.mOriginalSource == operand.mName);
				if ((source != -1) && (mResults[tied] case .Render(let asmOperand, ?)))
					mResults.Add(.Tied(tied, asmOperand, source));
				else
					mResults.Add(.Tied(tied, 0, 0));
				continue;
			}
			let source = FindOperandNamed(operand.mName);
			if (operand.mName.IsEmpty || (source == -1))
			{
				// Operands that are tied to a part of another one get a value that nobody uses.
				mResults.Add(.Immediate(0));
				continue;
			}
			if (mOperands[source].mPart == -1)
			{
				mResults.Add(.Render(source, operand.mMIOperandCount));
				continue;
			}
			for (int part < operand.mMIOperandCount)
				mResults.Add(.Render(source + part, 1));
		}
	}

	/// Finds out where the operands of the instruction for an alias come from.
	public void BuildAliasResults(bool areConstraintsChecked)
	{
		/// The last operand that was used for each name, or -1.
		let lastOperands = scope Dictionary<StringView, int>();
		int position = 0;
		for (let operand in mInstruction.mOperands.mItems)
		{
			let index = @operand.Index;
			let tied = (operand.mMIOperandCount == 1) ? operand.TiedOperand : -1;
			if (tied != -1)
			{
				int source1 = 0, source2 = 0;
				if (mResults[tied] case .Render(out source1, ?))
				{
					// An operand that is written twice has to be the same both times.
					let name = mOperands[source1].mSource;
					if (lastOperands.TryAdd(name, ?, let last))
						*last = source1;
					source2 = FindOperandNamed(name, *last);
					if (areConstraintsChecked)
						*last = source2;
					if (source2 == -1)
						source2 = source1;
				}
				if (operand.mDef.Name == mInstruction.mOperands[tied].mDef.Name)
				{
					mResults.Add(.Tied(tied, source1, source2));
					continue;
				}
				// Operands of different classes are only compared.
				if ((mAlias.mOperands[position] case .Named(let name, ?)))
					mResults.Add(.Tied(-1, source1, FindOperand(name, mAlias.mPositions[position].mPart)));
				else
					Fail(scope $"a fixed value for the tied operand '{operand.mName}' of another class is not supported");
			}

			for (; (position < mAlias.mPositions.Count) && (mAlias.mPositions[position].mOperand == index); position++)
			{
				switch (mAlias.mOperands[position])
				{
				case .Named(let name, ?):
					let part = mAlias.mPositions[position].mPart;
					let source = FindOperand(name, part);
					if (source == -1)
						Fail(scope $"Instruction '{mDef.Name}' has operand '{operand.mName}' that doesn't appear in asm string!");
					lastOperands.TryAdd(name, source);
					mResults.Add(.Render(source, (part == -1) ? operand.mMIOperandCount : 1));
				case .Immediate(let value): mResults.Add(.Immediate(value));
				case .Register(let reg): mResults.Add(.Register(reg));
				}
			}
		}
		for (let (name, last) in lastOperands)
		{
			if ((last != -1) && (FindOperandNamed(name, last) != -1))
				Fail(scope $"Operand '{name}' can never be matched");
		}
	}

	/// Compares strings as if all letters were small. StringView.Compare takes capital ones, which stand before '_'.
	static int CompareLower(StringView a, StringView b)
	{
		for (int i < Math.Min(a.Length, b.Length))
		{
			let order = (uint8)a[i].ToLower <=> (uint8)b[i].ToLower;
			if (order != 0)
				return order;
		}
		return a.Length <=> b.Length;
	}

	/// Orders matchables so that the better one of two comes first.
	public static int Compare(MatchableInfo a, MatchableInfo b, bool prefersSmaller)
	{
		var order = CompareLower(a.mMnemonic, b.mMnemonic);
		if (order != 0)
			return order;
		if (prefersSmaller && (a.mSize != b.mSize))
			return a.mSize <=> b.mSize;
		if (a.mOperands.Count != b.mOperands.Count)
			return a.mOperands.Count <=> b.mOperands.Count;
		for (int i < a.mOperands.Count)
		{
			order = a.mOperands[i].mClass.mRank <=> b.mOperands[i].mClass.mRank;
			if (order != 0)
				return order;
		}
		// On x86, instructions with a VEX prefix are defined first and are shorter than those with an EVEX prefix.
		if (a.mHasPositionOrder && b.mHasPositionOrder)
			return a.mInstruction.mDef.mId <=> b.mInstruction.mDef.mId;
		// Predicates can't be negated, so that more of them are the closer match.
		return b.mFeatures.Count <=> a.mFeatures.Count;
	}

	/// Appends the name of the set of features.
	public void AppendFeaturesName(String strBuffer)
	{
		strBuffer.Append(mFeatures.IsEmpty ? "AMFBS_None" : "AMFBS");
		for (let feature in mFeatures)
			strBuffer.AppendF($"_{feature.mDef.Name}");
	}

	/// Appends the mnemonic after a byte with its length.
	public void AppendCountedMnemonic(String strBuffer)
	{
		strBuffer.Append((char8)(uint8)mMnemonic.Length);
		strBuffer.Append(scope String(mMnemonic)..ToLower());
	}
}
