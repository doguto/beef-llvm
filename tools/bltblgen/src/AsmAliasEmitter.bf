// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of AsmWriterEmitter::EmitPrintAliasInstruction in llvm/utils/TableGen/AsmWriterEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// An alias that can be printed in place of an instruction if some conditions hold.
class AliasPattern
{
	public CodeGenInstAlias mAlias;
	public String mAsmString = new .() ~ delete _;
	public int mMIOperandCount;
	/// The conditions, each for an AliasPatternCond.
	public List<String> mConditions = new .() ~ DeleteContainerAndItems!(_);
	/// The operands of the alias, their positions in the machine instruction and their print methods, or -1 for the default one.
	public Dictionary<StringView, (int operand, int printMethod)> mOperands = new .() ~ delete _;

	public void Add(StringView condition) => mConditions.Add(new .(condition));

	/// Whether two aliases have the same conditions. Then there is no telling which one to print.
	public bool HasSameConditions(AliasPattern other)
	{
		if ((mMIOperandCount != other.mMIOperandCount) || (mConditions.Count != other.mConditions.Count))
			return false;
		for (int i < mConditions.Count)
		{
			if (mConditions[i] != other.mConditions[i])
				return false;
		}
		return true;
	}

	/// Appends the assembly string with numbers in place of the names of operands, escaped as in C++. Returns the length without escapes.
	public int AppendEncoded(String strBuffer)
	{
		int length = 0;
		let str = mAsmString;
		for (int i = 0; i < str.Length;)
		{
			strBuffer.Append(str[i]);
			length++;
			if (str[i++] != '$')
				continue;
			StringView name;
			if ((i < str.Length) && (str[i] == '{'))
			{
				let start = ++i;
				while ((i < str.Length) && (str[i] != '}'))
					i++;
				name = .(str, start, i - start);
				if (i < str.Length)
					i++;
			}
			else
			{
				let start = i;
				while ((i < str.Length) && (str[i].IsLetterOrDigit || (str[i] == '_')))
					i++;
				name = .(str, start, i - start);
			}
			// Zero ends the string, so all numbers count from 1.
			mOperands.TryGetValue(name, let operand);
			if (operand.printMethod == -1)
			{
				strBuffer.AppendF($"\\x{(uint8)(operand.operand + 1):X2}");
				length++;
			}
			else
			{
				strBuffer.AppendF($"\\xFF\\x{operand.operand + 1:X2}\\x{operand.printMethod + 1:X2}");
				length += 3;
			}
		}
		return length;
	}
}

/// Writes the function that prints aliases of instructions.
class AsmAliasEmitter
{
	RecordKeeper mRecords;
	CodeGenTarget mTarget;
	StringView mClassName;
	int mVariant;
	bool mPassSubtarget;

	List<CodeGenInstAlias> mAliases = new .() ~ DeleteContainerAndItems!(_);
	/// The patterns for each instruction, the ones to try first at the start.
	Dictionary<CodeGenInstruction, List<AliasPattern>> mPatterns = new .() ~
	{
		for (let patterns in _.Values)
			DeleteContainerAndItems!(patterns);
		delete _;
	};
	List<(StringView name, bool isPCRel)> mPrintMethods = new .() ~ delete _;
	/// The operands with a predicate, which are referred to by their position plus one.
	List<Record> mPredicates = new .() ~ delete _;

	public this(RecordKeeper records, CodeGenTarget target, StringView className, int variant, bool passSubtarget)
	{
		mRecords = records;
		mTarget = target;
		mClassName = className;
		mVariant = variant;
		mPassSubtarget = passSubtarget;
	}

	static int CountOperands(StringView str)
	{
		int count = 0;
		for (let c in str.RawChars)
			count += ((c == ' ') || (c == '\t')) ? 1 : 0;
		return count;
	}

	/// Replaces \{ and \}, which are not the start and end of variants.
	static void UnescapeBraces(String str)
	{
		for (int i = 0; i + 1 < str.Length; i++)
		{
			if ((str[i] == '\\') && ((str[i + 1] == '{') || (str[i + 1] == '}')))
				str.Remove(i, 1);
		}
	}

	void ReadAliases()
	{
		let order = scope List<(String name, int priority, CodeGenInstAlias alias)>();
		defer
		{
			for (let entry in order)
				delete entry.name;
		}
		for (let def in mRecords.GetAllDerivedDefinitions("InstAlias"))
		{
			// The others are only for the parser.
			let priority = def.GetInt("EmitPriority");
			if (priority < 1)
				continue;
			let name = CodeGenTarget.AppendQualifiedName(.. new .(), def.GetDag("ResultInst").GetOperatorDef(def.mLocs));
			let alias = new CodeGenInstAlias(def, mTarget);
			mAliases.Add(alias);
			order.Add((name, priority, alias));
		}
		StableSort.Sort(order, scope (a, b) =>
			{
				let result = String.Compare(a.name, b.name, false);
				if (result != 0)
					return result;
				return (a.priority != b.priority) ? (b.priority <=> a.priority) : (a.alias.mDef.mId <=> b.alias.mDef.mId);
			});

		for (let entry in order)
		{
			let alias = entry.alias;
			let asmString = CodeGenInstruction.FlattenAsmStringVariants(alias.mInstruction.mAsmString, mVariant, .. scope .());
			let pattern = new AliasPattern();
			CodeGenInstruction.FlattenAsmStringVariants(alias.mAsmString, mVariant, pattern.mAsmString);
			UnescapeBraces(pattern.mAsmString);
			// An alias should not be longer than what it stands for.
			if (CountOperands(asmString) < CountOperands(pattern.mAsmString))
			{
				delete pattern;
				continue;
			}
			pattern.mAlias = alias;
			for (let operand in alias.mInstruction.mOperands.mItems)
				pattern.mMIOperandCount += operand.mMIOperandCount;
			if (mPatterns.TryAdd(alias.mInstruction, ?, let patterns))
				*patterns = new .();
			(*patterns).Add(pattern);
			AddOperandConditions(pattern);
			AddFeatureConditions(pattern);
		}
	}

	void AddOperandConditions(AliasPattern pattern)
	{
		let nameSpace = mTarget.Name;
		let operands = pattern.mAlias.mInstruction.mOperands;
		int number = 0;
		for (let result in pattern.mAlias.mOperands)
		{
			// Tied operands are not written unless they differ in their class.
			while (true)
			{
				let operand = operands[operands.Unflatten(number).mOperand];
				let tied = operand.TiedOperand;
				if ((operand.mMIOperandCount != 1) || (tied == -1) || (operand.mDef.Name != operands[tied].mDef.Name))
					break;
				number++;
			}
			while (pattern.mConditions.Count < number)
				pattern.Add("AliasPatternCond::K_Ignore, 0");

			switch (result)
			{
			case .Named(let name, let def):
				int printMethod = -1;
				if (def.IsSubClassOf("RegisterOperand") || def.IsSubClassOf("Operand"))
				{
					let method = def.GetString("PrintMethod");
					let isPCRel = def.GetString("OperandType") == "OPERAND_PCREL";
					if (!method.IsEmpty && (method != "printOperand"))
					{
						printMethod = 0;
						while ((printMethod < mPrintMethods.Count) && (mPrintMethods[printMethod].name != method))
							printMethod++;
						if (printMethod == mPrintMethods.Count)
							mPrintMethods.Add((method, isPCRel));
					}
				}
				let cls = CodeGenTarget.AsRegClassLike(def);
				if (cls != null)
				{
					if (pattern.mOperands.TryGetValue(name, let known))
					{
						pattern.Add(scope $"AliasPatternCond::K_TiedReg, {known.operand}");
						break;
					}
					pattern.mOperands[name] = (number, printMethod);
					if (cls.IsSubClassOf("RegClassByHwMode"))
						pattern.Add(scope $"AliasPatternCond::K_RegClassByHwMode, {nameSpace}::{cls.Name}");
					else
						pattern.Add(scope $"AliasPatternCond::K_RegClass, {nameSpace}::{cls.Name}RegClassID");
					break;
				}
				pattern.mOperands[name] = (number, printMethod);
				if (def.IsUnset("MCOperandPredicate"))
					break;
				if (!mPredicates.Contains(def))
					mPredicates.Add(def);
				pattern.Add(scope $"AliasPatternCond::K_Custom, {mPredicates.IndexOf(def) + 1}");
			case .Immediate(let value):
				if ((value < int32.MinValue) || (value > int32.MaxValue))
					mRecords.mDiag.Fatal("Matching an alias with an immediate out of the range of int32_t is not supported");
				pattern.Add(scope $"AliasPatternCond::K_Imm, uint32_t({value})");
			case .Register(let reg):
				pattern.Add(scope $"AliasPatternCond::K_Reg, {nameSpace}::{(reg == null) ? "NoRegister" : reg.Name}");
			}
			number += result.MIOperandCount;
		}
	}

	void AddFeatureConditions(AliasPattern pattern)
	{
		if (!mPassSubtarget)
			return;
		for (let def in pattern.mAlias.mDef.GetListOfDefs("Predicates", .. scope .()))
		{
			if (!def.GetBit("AssemblerMatcherPredicate"))
				continue;
			[NoReturn]
			void Fail() => mRecords.mDiag.Fatal(def, "Invalid AssemblerCondDag!");
			var dag = def.GetDag("AssemblerCondDag");
			let op = (dag.Operator as DefInit)?.mDef;
			if ((op == null) || ((op.Name != "any_of") && (op.Name != "all_of")) || (dag.Count == 0))
				Fail();
			let isOr = op.Name == "any_of";
			let args = scope List<Init>();
			args.AddRange(dag.Args);
			// (any_of a, (any_of b, c)) is (any_of a, b, c).
			if (isOr && (args.Count == 2))
			{
				if (let inner = args[1] as DagInit)
				{
					args.PopBack();
					args.AddRange(inner.Args);
				}
			}
			for (var arg in args)
			{
				bool isNegated = false;
				if (let not = arg as DagInit)
				{
					if ((not.Operator.ToString(.. scope .()) != "not") || (not.Count != 1))
						Fail();
					arg = not.Args[0];
					isNegated = true;
				}
				let feature = (arg as DefInit)?.mDef;
				if ((feature == null) || !feature.IsSubClassOf("SubtargetFeature"))
					Fail();
				pattern.Add(scope $"AliasPatternCond::K_{isOr ? "Or" : ""}{isNegated ? "Neg" : ""}Feature, {mTarget.Name}::{feature.Name}");
			}
			if (isOr)
				pattern.Add("AliasPatternCond::K_EndOrFeatures, 0");
		}
	}

	public void Run(String os)
	{
		ReadAliases();
		os.Append("\n#ifdef PRINT_ALIAS_INSTR\n#undef PRINT_ALIAS_INSTR\n\n");
		let header = scope String();
		header.AppendF($"bool {mClassName}::printAliasInstr(const MCInst *MI, uint64_t Address, {mPassSubtarget ? "const MCSubtargetInfo &STI, " : ""}raw_ostream &OS) {{\n");

		// Tables for the instructions, for their patterns, for the conditions of these, and for the strings to print.
		let opcodes = scope String(), patterns = scope String(), conditions = scope String(), strings = scope String();
		let offsetOfString = scope Dictionary<String, int>();
		defer
		{
			for (let key in offsetOfString.Keys)
				delete key;
		}
		int patternCount = 0, conditionCount = 0, stringSize = 0;
		for (let instruction in mTarget.Instructions)
		{
			if (!mPatterns.TryGetValue(instruction, let all))
				continue;
			let unique = scope List<AliasPattern>();
			for (let pattern in all)
			{
				bool isUnique = true;
				for (let other in all)
					isUnique &= (other == pattern) || !other.HasSameConditions(pattern);
				if (isUnique)
					unique.Add(pattern);
			}
			if (unique.IsEmpty)
				continue;
			let name = CodeGenTarget.AppendQualifiedName(.. scope .(), instruction.mDef);
			opcodes.AppendF($"    {{{name}, {patternCount}, {unique.Count} }},\n");
			patterns.AppendF($"    // {name} - {patternCount}\n");
			patternCount += unique.Count;
			for (let pattern in unique)
			{
				conditions.AppendF($"    // {pattern.mAlias.mResult} - {conditionCount}\n");
				for (let condition in pattern.mConditions)
					conditions.AppendF($"    {{{condition}}},\n");
				let encoded = new String();
				let length = pattern.AppendEncoded(encoded);
				if (offsetOfString.TryAdd(encoded, stringSize))
				{
					strings.AppendF($"    /* {stringSize} */ \"{encoded}\\0\"\n");
					stringSize += length + 1;
					patterns.AppendF($"    {{{offsetOfString[encoded]}, {conditionCount}, {pattern.mMIOperandCount}, {pattern.mConditions.Count} }},\n");
				}
				else
				{
					patterns.AppendF($"    {{{offsetOfString[encoded]}, {conditionCount}, {pattern.mMIOperandCount}, {pattern.mConditions.Count} }},\n");
					delete encoded;
				}
				conditionCount += pattern.mConditions.Count;
			}
		}
		if (opcodes.IsEmpty)
		{
			os.AppendF($"{header}  return false;\n}}\n\n#endif // PRINT_ALIAS_INSTR\n");
			return;
		}

		let validator = scope $"static bool {mClassName}ValidateMCOperand(const MCOperand &MCOp,\n                  const MCSubtargetInfo &STI,\n                  unsigned PredicateIndex)";
		if (!mPredicates.IsEmpty)
			os.AppendF($"{validator};\n");
		os.AppendF($"{header}  static const PatternsForOpcode OpToPatterns[] = {{\n");
		os.Append(opcodes);
		os.Append("  };\n\n  static const AliasPattern Patterns[] = {\n");
		os.Append(patterns);
		os.Append("  };\n\n  static const AliasPatternCond Conds[] = {\n");
		os.Append(conditions);
		os.Append("  };\n\n  static const char AsmStrings[] =\n");
		os.Append(strings);
		os.Append("""
			  ;

			#ifndef NDEBUG
			  static struct SortCheck {
			    SortCheck(ArrayRef<PatternsForOpcode> OpToPatterns) {
			      assert(std::is_sorted(
			                 OpToPatterns.begin(), OpToPatterns.end(),
			                 [](const PatternsForOpcode &L, const PatternsForOpcode &R) {
			                   return L.Opcode < R.Opcode;
			                 }) &&
			             "tablegen failed to sort opcode patterns");
			    }
			  } sortCheckVar(OpToPatterns);
			#endif

			  AliasMatchingData M {
			    ArrayRef(OpToPatterns),
			    ArrayRef(Patterns),
			    ArrayRef(Conds),
			    StringRef(AsmStrings, std::size(AsmStrings)),

			""");
		if (mPredicates.IsEmpty)
			os.Append("    nullptr,\n");
		else
			os.AppendF($"    &{mClassName}ValidateMCOperand,\n");
		os.AppendF($"  }};\n  const char *AsmString = matchAliasPatterns(MI, {mPassSubtarget ? "&STI" : "nullptr"}, M);\n  if (!AsmString) return false;\n\n");
		let subtarget = mPassSubtarget ? "STI, " : "";
		os.Append("""
			  unsigned I = 0;
			  while (AsmString[I] != ' ' && AsmString[I] != '\\t' &&
			         AsmString[I] != '$' && AsmString[I] != '\\0')
			    ++I;
			  OS << '\\t' << StringRef(AsmString, I);
			  if (AsmString[I] != '\\0') {
			    if (AsmString[I] == ' ' || AsmString[I] == '\\t') {
			      OS << '\\t';
			      ++I;
			    }
			    do {
			      if (AsmString[I] == '$') {
			        ++I;
			        if (AsmString[I] == (char)0xff) {
			          ++I;
			          int OpIdx = AsmString[I++] - 1;
			          int PrintMethodIdx = AsmString[I++] - 1;

			""");
		os.AppendF($"          printCustomAliasOperand(MI, Address, OpIdx, PrintMethodIdx, {subtarget}OS);\n");
		os.AppendF($"        }} else\n          printOperand(MI, unsigned(AsmString[I++]) - 1, {subtarget}OS);\n");
		os.Append("""
			      } else {
			        OS << AsmString[I++];
			      }
			    } while (AsmString[I] != '\\0');
			  }

			  return true;
			}


			""");

		os.AppendF($"void {mClassName}::printCustomAliasOperand(\n         const MCInst *MI, uint64_t Address, unsigned OpIdx,\n         unsigned PrintMethodIdx,\n");
		os.AppendF($"{mPassSubtarget ? "         const MCSubtargetInfo &STI,\n" : ""}         raw_ostream &OS) {{\n");
		if (mPrintMethods.IsEmpty)
			os.Append("  llvm_unreachable(\"Unknown PrintMethod kind\");\n");
		else
		{
			os.Append("  switch (PrintMethodIdx) {\n  default:\n    llvm_unreachable(\"Unknown PrintMethod kind\");\n    break;\n");
			for (let method in mPrintMethods)
				os.AppendF($"  case {@method.Index}:\n    {method.name}(MI, {method.isPCRel ? "Address, " : ""}OpIdx, {subtarget}OS);\n    break;\n");
			os.Append("  }\n");
		}
		os.Append("}\n\n");

		if (!mPredicates.IsEmpty)
		{
			os.AppendF($"{validator} {{\n  switch (PredicateIndex) {{\n  default:\n    llvm_unreachable(\"Unknown MCOperandPredicate kind\");\n    break;\n");
			for (let def in mPredicates)
				os.AppendF($"  case {@def.Index + 1}: {{\n{def.GetString("MCOperandPredicate")}\n    }}\n");
			os.Append("  }\n}\n\n");
		}
		os.Append("#endif // PRINT_ALIAS_INSTR\n");
	}
}
