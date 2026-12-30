// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/AsmMatcherEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Generates the tables and functions that turn parsed assembly into instructions.
class AsmMatcherEmitter
{
	CodeGenTarget mTarget ~ delete _;
	AsmMatcherInfo mInfo ~ delete _;
	StringView mName;
	StringView mParser;
	Diagnostics mDiag;
	CodeTemplate mTemplate = new .() ~ delete _;

	public this(RecordKeeper records)
	{
		mTarget = new .(records);
		mInfo = new .(mTarget);
		mName = mTarget.Name;
		mParser = mInfo.mAsmParser.GetString("AsmParserClassName");
		mDiag = records.mDiag;
	}

	List<ClassInfo> Classes => mInfo.mClasses;

	public void Run(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "Assembly Matcher Source Fragment", mTarget.mRecords);
		mInfo.Build();
		let parser = mInfo.mAsmParser;
		let variantCases = scope String();
		for (let variant in mInfo.mVariants)
		{
			let index = @variant.Index;
			variantCases.AppendF($"  case {variant.mNumber}: Start = std::begin(MatchTable{index}); End = std::end(MatchTable{index}); break;\n");
		}
		let cleanup = parser.GetString("AsmParserInstCleanup");
		let hasNearMisses = parser.GetBit("ReportMultipleNearMisses");
		mTemplate.Set("Target", mName);
		mTemplate.Set("Parser", mParser);
		mTemplate.Set("Operand", scope $"{mName}Operand");
		mTemplate.Set("VariantCases", variantCases);
		mTemplate.Set("Cleanup", cleanup);
		mTemplate.SetCondition("Cleanup", !cleanup.IsEmpty);
		mTemplate.SetCondition("NearMisses", hasNearMisses);
		mTemplate.SetCondition("OptionalOperands", mInfo.HasOptionalOperands);
		mTemplate.SetCondition("MnemonicFirst", mInfo.mHasMnemonicFirst);
		mTemplate.SetCondition("CustomParsers", !mInfo.mOperandMatches.IsEmpty);
		mTemplate.SetCondition("Variants", !mInfo.mVariants.IsEmpty);

		mTemplate.Append(os, AsmMatcherTemplates.cHeader);
		os.Append("\n#ifdef GET_OPERAND_DIAGNOSTIC_TYPES\n#undef GET_OPERAND_DIAGNOSTIC_TYPES\n\n");
		EmitDiagnosticTypes(os);
		os.Append("#endif // GET_OPERAND_DIAGNOSTIC_TYPES\n\n");

		os.Append("\n#ifdef GET_REGISTER_MATCHER\n#undef GET_REGISTER_MATCHER\n\n");
		SubtargetFeatureInfo.EmitBits(os, mInfo.mFeatures);
		if (parser.GetBit("ShouldEmitMatchRegisterName"))
			EmitMatchRegister(os, "MatchRegisterName", false);
		if (parser.GetBit("ShouldEmitMatchRegisterAltName"))
			EmitMatchRegister(os, "MatchRegisterAltName", true);
		os.Append("#endif // GET_REGISTER_MATCHER\n\n");

		os.Append("\n#ifdef GET_SUBTARGET_FEATURE_NAME\n#undef GET_SUBTARGET_FEATURE_NAME\n\n");
		EmitFeatureNames(os);
		os.Append("#endif // GET_SUBTARGET_FEATURE_NAME\n\n");

		os.Append("\n#ifdef GET_MATCHER_IMPLEMENTATION\n#undef GET_MATCHER_IMPLEMENTATION\n\n");
		mTemplate.SetCondition("Aliases", EmitMnemonicAliases(os));
		let converterCount = scope AsmConverterEmitter(mInfo, mTemplate).Emit(os);
		EmitClasses(os);
		EmitDiagnosticStrings(os);
		EmitRegisterDiagnostics(os);
		EmitMatchToken(os);
		EmitIsSubclass(os);
		EmitValidateOperand(os);
		EmitClassNames(os);
		SubtargetFeatureInfo.EmitComputeAssemblerFeatures(os, mName, mParser, "ComputeAvailableFeatures", mInfo.mFeatures);
		if (!hasNearMisses)
			mTemplate.Append(os, AsmMatcherTemplates.cCheckTiedOperands);
		EmitMatchTables(os, converterCount);
		os.Append("#endif // GET_MATCHER_IMPLEMENTATION\n\n");

		os.Append("\n#ifdef GET_MNEMONIC_SPELL_CHECKER\n#undef GET_MNEMONIC_SPELL_CHECKER\n\n");
		mTemplate.Append(os, AsmMatcherTemplates.cSpellCheck);
		os.Append("#endif // GET_MNEMONIC_SPELL_CHECKER\n\n");
		os.Append("\n#ifdef GET_MNEMONIC_CHECKER\n#undef GET_MNEMONIC_CHECKER\n\n");
		mTemplate.Append(os, AsmMatcherTemplates.cCheckMnemonic);
		os.Append("#endif // GET_MNEMONIC_CHECKER\n\n");
	}

	static int CompareStrings(StringView a, StringView b) => StringView.Compare(a, b, false);

	/// Appends the kinds of errors for operands that don't match.
	void EmitDiagnosticTypes(String os)
	{
		let types = scope List<StringView>();
		for (let cls in Classes)
		{
			if (!cls.mDiagnosticType.IsEmpty && !types.Contains(cls.mDiagnosticType))
				types.Add(cls.mDiagnosticType);
		}
		if (types.IsEmpty)
			return;
		types.Sort(scope => CompareStrings);
		for (let type in types)
			os.AppendF($"  Match_{type},\n");
		os.Append("  END_OPERAND_DIAGNOSTIC_TYPES\n");
	}

	StringView RegisterNamespace => mTarget.RegBank.mRegisters[0].mDef.GetString("Namespace");

	/// Appends the function that finds a register by one of its names.
	void EmitMatchRegister(String os, StringView functionName, bool usesAltNames)
	{
		let matcher = scope StringMatcher("Name");
		let nameSpace = RegisterNamespace;
		let names = scope List<StringView>();
		for (let reg in mTarget.RegBank.mRegisters)
		{
			names.Clear();
			if (usesAltNames)
				reg.mDef.GetListOfStrings("AltNames", names);
			else
				names.Add(reg.mDef.GetString("AsmName"));
			for (var name in names)
			{
				if (usesAltNames)
					name.Trim();
				if (!name.IsEmpty)
					matcher.Add(name, scope $"return {nameSpace}::{reg.Name};");
			}
		}
		os.AppendF($"static MCRegister {functionName}(StringRef Name) {{\n");
		matcher.Emit(os, mDiag, 0, mInfo.mAsmParser.GetBit("AllowDuplicateRegisterNames"));
		os.AppendF($"  return {nameSpace}::NoRegister;\n}}\n\n");
	}

	void EmitFeatureNames(String os)
	{
		os.Append("""
			// User-level names for subtarget features that participate in
			// instruction matching.
			static const char *getSubtargetFeatureName(uint64_t Val) {

			""");
		if (mInfo.mFeatures.IsEmpty)
			os.Append("  return \"(unknown)\";\n");
		else
		{
			os.Append("  switch(Val) {\n");
			for (let feature in mInfo.mFeatures)
				os.AppendF($"  case {feature.mBitName}: return \"{feature.mDef.GetString("PredicateName")}\";\n");
			os.Append("  default: return \"(unknown)\";\n  }\n");
		}
		os.Append("}\n\n");
	}

	/// Appends the function that replaces mnemonics by others. Returns false if there are none.
	bool EmitMnemonicAliases(String os)
	{
		if (!AsmMatcherInfo.sPrefix.IsEmpty)
			return false;
		let aliases = mTarget.mRecords.GetAllDerivedDefinitions("MnemonicAlias");
		if (aliases.IsEmpty)
			return false;
		os.Append("static void applyMnemonicAliases(StringRef &Mnemonic, const FeatureBitset &Features, unsigned VariantID) {\n");
		for (let variant in mInfo.mVariants)
		{
			// Without a name, there are only aliases for all variants.
			if (variant.mName.IsEmpty)
				continue;
			if (@variant.Index == 0)
				os.Append("  switch (VariantID) {\n");
			os.AppendF($"  case {variant.mNumber}:\n");
			EmitAliasesOfVariant(os, aliases, 2, variant.mName);
			os.Append("    break;\n");
			if (@variant.Index == mInfo.mVariants.Count - 1)
				os.Append("  }\n");
		}
		EmitAliasesOfVariant(os, aliases, 0, "");
		os.Append("}\n\n");
		return true;
	}

	void EmitAliasesOfVariant(String os, Span<Record> aliases, int indent, StringView variant)
	{
		let byMnemonic = scope Dictionary<String, List<Record>>();
		defer { DeleteDictionaryKeysAndValues(byMnemonic); }
		let mnemonics = scope List<String>();
		for (let def in aliases)
		{
			if (def.GetString("AsmVariantName") != variant)
				continue;
			let mnemonic = scope String(def.GetString("FromMnemonic"))..ToLower();
			if (!byMnemonic.TryGetValue(mnemonic, var defs))
			{
				let key = new String(mnemonic);
				defs = new .();
				byMnemonic.Add(key, defs);
				mnemonics.Add(key);
			}
			defs.Add(def);
		}
		mnemonics.Sort(scope (a, b) => CompareStrings(a, b));

		let matcher = scope StringMatcher("Mnemonic");
		let code = scope String();
		let condition = scope String();
		for (let mnemonic in mnemonics)
		{
			code.Clear();
			Record always = null;
			for (let def in byMnemonic[mnemonic])
			{
				let target = def.GetString("ToMnemonic");
				condition.Clear();
				AppendAliasCondition(condition, def);
				if (condition.IsEmpty)
				{
					if ((always != null) && (target != always.GetString("ToMnemonic")))
					{
						mDiag.Error(always.mLocs, "two different MnemonicAliases with the same 'from' mnemonic!");
						mDiag.Fatal(def, "this is the other MnemonicAlias.");
					}
					always = def;
					continue;
				}
				if (target == mnemonic)
					mDiag.Fatal(def, "MnemonicAlias to the same string");
				if (!code.IsEmpty)
					code.Append("else ");
				code.AppendF($"if ({condition})\n  Mnemonic = \"{scope String(target)..ToLower()}\";\n");
			}
			// The one without a condition comes last.
			if (always != null)
			{
				if (!code.IsEmpty)
					code.Append("else\n  ");
				code.AppendF($"Mnemonic = \"{scope String(always.GetString("ToMnemonic"))..ToLower()}\";\n");
			}
			code.Append("return;");
			matcher.Add(mnemonic, code);
		}
		matcher.Emit(os, mDiag, indent);
	}

	static void DeleteDictionaryKeysAndValues(Dictionary<String, List<Record>> dictionary)
	{
		for (let (key, value) in dictionary)
		{
			delete key;
			delete value;
		}
	}

	void AppendAliasCondition(String strBuffer, Record alias)
	{
		for (let predicate in alias.GetListOfDefs("Predicates", .. scope .()))
		{
			if (!mInfo.mFeatureOfDef.TryGetValue(predicate, let feature))
				mDiag.Fatal(alias, scope $"Predicate '{predicate.Name}' is not marked as an AssemblerPredicate!");
			strBuffer.AppendF($"{strBuffer.IsEmpty ? "" : " && "}Features.test({feature.mBitName})");
		}
	}

	/// Appends the enumeration of the classes.
	void EmitClasses(String os)
	{
		os.Append("""
			namespace {

			/// MatchClassKind - The kinds of classes which participate in
			/// instruction matching.
			enum MatchClassKind {
			  InvalidMatchClass = 0,
			  OptionalMatchClass = 1,

			""");
		ClassKind lastKind = .Token;
		StringView lastName = "OptionalMatchClass";
		for (let cls in Classes)
		{
			// Only the first of the kinds that end here is marked.
			if ((lastKind == .Token) && (cls.mKind != .Token))
				os.AppendF($"  MCK_LAST_TOKEN = {lastName},\n");
			else if ((lastKind < .RegisterClassByHwMode) && (cls.mKind >= .RegisterClassByHwMode))
				os.AppendF($"  MCK_LAST_REGISTER = {lastName},\n");
			else if ((lastKind < .User) && (cls.mKind == .User))
				os.AppendF($"  MCK_LAST_REGCLASS_BY_HWMODE = {lastName},\n");
			lastKind = cls.mKind;
			lastName = cls.mName;

			os.AppendF($"  {cls.mName}, // ");
			switch (cls.mKind)
			{
			case .Token: os.AppendF($"'{cls.mValueName}'\n");
			case .RegisterClass:
				if (cls.mValueName.IsEmpty)
					os.Append("derived register class\n");
				else
					os.AppendF($"register class '{cls.mValueName}'\n");
			case .RegisterClassByHwMode: os.Append("register class by hwmode\n");
			case .User: os.AppendF($"user defined class '{cls.mValueName}'\n");
			}
		}
		os.Append("  NumMatchClassKinds\n};\n\n} // end anonymous namespace\n\n");
	}

	/// Appends the function that gives the text of an error.
	void EmitDiagnosticStrings(String os)
	{
		bool isEmpty = true;
		for (let cls in Classes)
		{
			if (cls.mDiagnosticString.IsEmpty)
				continue;
			if (isEmpty)
				os.AppendF($"static const char *getMatchKindDiag({mName}AsmParser::{mName}MatchResultTy MatchResult) {{\n  switch (MatchResult) {{\n");
			isEmpty = false;
			os.AppendF($"  case {mName}AsmParser::Match_{cls.mDiagnosticType}:\n    return \"{cls.mDiagnosticString}\";\n");
		}
		if (!isEmpty)
			os.Append("  default:\n    return nullptr;\n  }\n}\n\n");
	}

	/// Appends the function that gives the error for a register class.
	void EmitRegisterDiagnostics(String os)
	{
		os.Append("static unsigned getDiagKindFromRegisterClass(MatchClassKind RegisterClass) {\n");
		bool isEmpty = true;
		for (let cls in Classes)
		{
			if (!cls.IsRegisterClass || cls.mDiagnosticType.IsEmpty)
				continue;
			if (isEmpty)
				os.Append("  switch (RegisterClass) {\n");
			isEmpty = false;
			os.AppendF($"  case {cls.mName}:\n    return {mName}AsmParser::Match_{cls.mDiagnosticType};\n");
		}
		if (isEmpty)
			os.Append("  return MCTargetAsmParser::Match_InvalidOperand;\n");
		else
			os.Append("  default:\n    return MCTargetAsmParser::Match_InvalidOperand;\n  }\n");
		os.Append("}\n\n");
	}

	void EmitMatchToken(String os)
	{
		let matcher = scope StringMatcher("Name");
		for (let cls in Classes)
		{
			if (cls.mKind == .Token)
				matcher.Add(cls.mValueName, scope $"return {cls.mName};");
		}
		os.Append("static MatchClassKind matchTokenString(StringRef Name) {\n");
		matcher.Emit(os, mDiag);
		os.Append("  return InvalidMatchClass;\n}\n\n");
	}

	/// Appends the function that tells whether a class contains another. Its table has one bit for each class
	/// from the first to the last that contains the class.
	void EmitIsSubclass(String os)
	{
		os.Append("""
			/// isSubclass - Compute whether \\p A is a subclass of \\p B.
			static bool isSubclass(MatchClassKind A, MatchClassKind B) {
			  if (A == B)
			    return true;

			  [[maybe_unused]] static constexpr struct {
			    uint32_t Offset;
			    uint16_t Start;
			    uint16_t Length;
			  } Table[] = {
			    {0, 0, 0},
			    {0, 0, 0},

			""");
		let bits = scope BitVector();
		let superClasses = scope HashSet<ClassInfo>();
		for (let cls in Classes)
		{
			superClasses.Clear();
			cls.GetAllSuperClasses(superClasses);
			// Classes can contain each other.
			superClasses.Remove(cls);
			int first = -1, last = -1;
			let offset = bits.Count;
			void Add(int number)
			{
				if (first < 0)
					first = number;
				last = number;
				bits.Resize(offset + number - first + 1);
				bits.Add(offset + number - first);
			}
			if (cls.mIsOptional)
				Add(1);
			if (!superClasses.IsEmpty)
			{
				for (let other in Classes)
				{
					if (superClasses.Contains(other))
						Add(@other.Index + 2);
				}
			}
			if (first < 0)
				os.AppendF($"    {{{offset}, 0, 0}},\n");
			else
				os.AppendF($"    {{{offset}, {first}, {last - first + 1}}},\n");
		}
		os.Append("  };\n\n");
		if (bits.Count == 0)
			os.Append("  return false;\n");
		else
		{
			os.Append("  static constexpr uint8_t Data[] = {\n");
			for (int i = 0; i < bits.Count; i += 8)
			{
				int byte = 0;
				for (int bit < Math.Min(bits.Count - i, 8))
					byte |= bits[i + bit] ? (1 << bit) : 0;
				os.AppendF($"    0x{byte:X2},\n");
			}
			os.Append("""
				  };

				  auto &Entry = Table[A];
				  unsigned Idx = B - Entry.Start;
				  if (Idx >= Entry.Length)
				    return false;
				  Idx += Entry.Offset;
				  return (Data[Idx / 8] >> (Idx % 8)) & 1;

				""");
		}
		os.Append("}\n\n");
	}

	/// Appends the function that tells whether an operand is in a class.
	void EmitValidateOperand(String os)
	{
		os.AppendF($"static unsigned validateOperandClass(MCParsedAsmOperand &GOp, MatchClassKind Kind, const MCSubtargetInfo &STI) {{\n  {mName}Operand &Operand = ({mName}Operand &)GOp;\n");
		os.Append("""
			  if (Kind == InvalidMatchClass)
			    return MCTargetAsmParser::Match_InvalidOperand;

			  if (Operand.isToken() && Kind <= MCK_LAST_TOKEN)
			    return isSubclass(matchTokenString(Operand.getToken()), Kind) ?
			             MCTargetAsmParser::Match_Success :
			             MCTargetAsmParser::Match_InvalidOperand;

			  switch (Kind) {
			  default: break;

			""");
		for (let cls in Classes)
		{
			if (!cls.IsUserClass)
				continue;
			os.AppendF($"  case {cls.mName}: {{\n    DiagnosticPredicate DP(Operand.{cls.mPredicateMethod}());\n");
			os.Append("    if (DP.isMatch())\n      return MCTargetAsmParser::Match_Success;\n");
			if (!cls.mDiagnosticType.IsEmpty)
				os.AppendF($"    if (DP.isNearMatch())\n      return {mName}AsmParser::Match_{cls.mDiagnosticType};\n");
			os.Append("    break;\n  }\n");
		}
		os.Append("  } // end switch (Kind)\n\n");
		EmitClassesByHwMode(os);

		let bank = mTarget.RegBank;
		let table = scope List<StringView>();
		for (int i < bank.mRegisters.Count + 1)
			table.Add("InvalidMatchClass");
		for (let (reg, cls) in mInfo.mClassOfRegister)
			table[bank.GetReg(reg).mEnumValue] = cls.mName;
		os.AppendF($"  if (Operand.isReg()) {{\n    static constexpr uint16_t Table[{RegisterNamespace}::NUM_TARGET_REGS] = {{\n");
		for (let name in table)
			os.AppendF($"      {name},\n");
		os.Append("""
			    };

			    MCRegister Reg = Operand.getReg();
			    MatchClassKind OpKind = Reg.isPhysical() ? (MatchClassKind)Table[Reg.id()] : InvalidMatchClass;
			    return isSubclass(OpKind, Kind) ? (unsigned)MCTargetAsmParser::Match_Success :
			                                      getDiagKindFromRegisterClass(Kind);
			  }

			  if (Kind > MCK_LAST_TOKEN && Kind <= MCK_LAST_REGISTER)
			    return getDiagKindFromRegisterClass(Kind);

			  return MCTargetAsmParser::Match_InvalidOperand;
			}


			""");
	}

	/// Appends the code that replaces classes which depend on the hardware mode.
	void EmitClassesByHwMode(String os)
	{
		let defs = mTarget.RegClassesByHwMode;
		if (defs.IsEmpty)
			return;
		os.Append("  if (Operand.isReg() && Kind > MCK_LAST_REGISTER && Kind <= MCK_LAST_REGCLASS_BY_HWMODE) {\n");
		os.AppendF($"    static constexpr MatchClassKind RegClassByHwModeMatchTable[{mTarget.mModes.Count}][{defs.Length}] = {{\n");
		for (int mode < mTarget.mModes.Count)
		{
			os.AppendF($"      {{ // {mTarget.mModes.GetName(mode)}\n");
			for (let def in defs)
			{
				Record found = null;
				for (let item in mTarget.mModes.GetSelect(def))
				{
					if (item.mode == mode)
					{
						found = item.object;
						break;
					}
				}
				if (found == null)
					os.AppendF($"        InvalidMatchClass, // Missing mode entry for {def.Name}\n");
				else
					os.AppendF($"        {mInfo.mClassOfRegisterClass[found].mName}, // {def.Name}\n");
			}
			os.Append("      },\n");
		}
		os.AppendF($"    }};\n\n    static_assert(MCK_LAST_REGCLASS_BY_HWMODE - MCK_LAST_REGISTER == {defs.Length});\n");
		os.Append("""
			    const unsigned HwMode = STI.getHwMode(MCSubtargetInfo::HwMode_RegInfo);
			Kind = RegClassByHwModeMatchTable[HwMode][Kind - (MCK_LAST_REGISTER + 1)];
			  }


			""");
	}

	void EmitClassNames(String os)
	{
		os.Append("""
			#ifndef NDEBUG
			const char *getMatchClassName(MatchClassKind Kind) {
			  switch (Kind) {
			  case InvalidMatchClass: return "InvalidMatchClass";
			  case OptionalMatchClass: return "OptionalMatchClass";

			""");
		for (let cls in Classes)
			os.AppendF($"  case {cls.mName}: return \"{cls.mName}\";\n");
		os.Append("""
			  case NumMatchClassKinds: return "NumMatchClassKinds";
			  }
			  llvm_unreachable("unhandled MatchClassKind!");
			}

			#endif // NDEBUG

			""");
	}

	/// Appends the sets of features that instructions need. Returns their number.
	int EmitFeatureSets(String os)
	{
		let known = scope HashSet<String>();
		defer { ClearAndDeleteItems!(known); }
		let sets = scope List<List<SubtargetFeature>>();
		for (let matchable in mInfo.mMatchables)
		{
			if (matchable.mFeatures.IsEmpty)
				continue;
			let name = matchable.AppendFeaturesName(.. scope .());
			if (known.ContainsAlt<StringView>(name))
				continue;
			known.Add(new .(name));
			sets.Add(matchable.mFeatures);
		}
		sets.Sort(scope (a, b) =>
			{
				if (a.Count != b.Count)
					return a.Count <=> b.Count;
				for (int i < a.Count)
				{
					let order = CompareStrings(a[i].mDef.Name, b[i].mDef.Name);
					if (order != 0)
						return order;
				}
				return 0;
			});
		os.AppendF($"// Feature bitsets.\nenum : {CodeGenTypes.GetMinimalType((uint64)sets.Count)} {{\n  AMFBS_None,\n");
		for (let set in sets)
		{
			os.Append("  AMFBS");
			for (let feature in set)
				os.AppendF($"_{feature.mDef.Name}");
			os.Append(",\n");
		}
		os.Append("};\n\nstatic constexpr FeatureBitset FeatureBitsets[] = {\n  {}, // AMFBS_None\n");
		for (let set in sets)
		{
			os.Append("  {");
			for (let feature in set)
				os.AppendF($"{feature.mBitName}, ");
			os.Append("},\n");
		}
		os.Append("};\n\n");
		return sets.Count;
	}

	/// Appends the tables of mnemonics, instructions and operands, and the functions that search them.
	void EmitMatchTables(String os, int converterCount)
	{
		let mnemonics = scope StringToOffsetTable(false);
		int maxOperands = 0, maxMnemonic = 0;
		bool hasDeprecation = false;
		for (let matchable in mInfo.mMatchables)
		{
			maxOperands = Math.Max(maxOperands, matchable.mOperands.Count);
			hasDeprecation |= matchable.mHasDeprecation;
			maxMnemonic = Math.Max(maxMnemonic, mnemonics.Add(matchable.AppendCountedMnemonic(.. scope .())));
		}
		os.Append("static const char MnemonicTable[] =\n");
		mnemonics.EmitString(os);
		os.Append(";\n\n");
		let featureSetCount = EmitFeatureSets(os);

		uint32 maxMask = 0;
		for (let match in mInfo.mOperandMatches)
			maxMask |= match.mMask;
		mTemplate.Set("MnemonicType", CodeGenTypes.GetMinimalType((uint64)maxMnemonic));
		mTemplate.Set("ConverterType", CodeGenTypes.GetMinimalType((uint64)converterCount));
		mTemplate.Set("FeaturesType", CodeGenTypes.GetMinimalType((uint64)featureSetCount));
		mTemplate.Set("ClassType", CodeGenTypes.GetMinimalType((uint64)Classes.Count + 2));
		mTemplate.Set("MaskType", CodeGenTypes.GetMinimalType(maxMask));
		mTemplate.Set("MaxFormals", maxOperands);
		mTemplate.Set("MaxOperands", maxOperands + (mInfo.mHasMnemonicFirst ? 1 : 0));
		mTemplate.Set("OffsetCount", maxOperands + 1);
		mTemplate.Set("FirstFormal", mInfo.mHasMnemonicFirst ? "0" : "SIndex");
		mTemplate.Set("FirstActual", mInfo.mHasMnemonicFirst ? "1" : "SIndex");
		mTemplate.SetCondition("Deprecation", hasDeprecation);
		mTemplate.Append(os, AsmMatcherTemplates.cMatchEntry);

		for (let variant in mInfo.mVariants)
		{
			os.AppendF($"static const MatchEntry MatchTable{@variant.Index}[] = {{\n");
			for (let matchable in mInfo.mMatchables)
			{
				if (matchable.mVariant != variant.mNumber)
					continue;
				let mnemonic = mnemonics.Add(matchable.AppendCountedMnemonic(.. scope .()));
				os.AppendF($"  {{ {mnemonic} /* {matchable.mMnemonic} */, {mTarget.InstructionNamespace}::{matchable.mInstruction.Name}, {matchable.mConversion}, ");
				matchable.AppendFeaturesName(os);
				os.Append(", { ");
				for (let operand in matchable.mOperands)
					os.AppendF($"{(@operand.Index > 0) ? ", " : ""}{operand.mClass.mName}");
				os.Append(" }, },\n");
			}
			os.Append("};\n\n");
		}
		mTemplate.Append(os, AsmMatcherTemplates.cMatchInstruction);
		if (!mInfo.mOperandMatches.IsEmpty)
			EmitOperandParsing(os, mnemonics);
	}

	/// Appends the table and the functions for operands with their own parsers.
	void EmitOperandParsing(String os, StringToOffsetTable mnemonics)
	{
		mTemplate.Append(os, AsmMatcherTemplates.cOperandMatchEntry);
		os.AppendF($"static const OperandMatchEntry OperandMatchTable[{mInfo.mOperandMatches.Count}] = {{\n");
		os.Append("  /* Operand List Mnemonic, Mask, Operand Class, Features */\n");
		for (let match in mInfo.mOperandMatches)
		{
			let matchable = match.mMatchable;
			let mnemonic = mnemonics.Add(matchable.AppendCountedMnemonic(.. scope .()));
			os.AppendF($"  {{ {mnemonic} /* {matchable.mMnemonic} */, {match.mMask} /* ");
			bool isFirst = true;
			for (int i < 31)
			{
				if (((match.mMask >> i) & 1) == 0)
					continue;
				os.AppendF($"{isFirst ? "" : ", "}{i}");
				isFirst = false;
			}
			os.AppendF($" */, {match.mClass.mName}, ");
			matchable.AppendFeaturesName(os);
			os.Append(" },\n");
		}
		os.Append("};\n\n");

		os.AppendF($"ParseStatus {mName}{mParser}::\ntryCustomParseOperand(OperandVector &Operands,\n                      unsigned MCK) {{\n\n  switch(MCK) {{\n");
		for (let cls in Classes)
		{
			if (!cls.mParserMethod.IsEmpty)
				os.AppendF($"  case {cls.mName}:\n    return {cls.mParserMethod}(Operands);\n");
		}
		os.Append("  default:\n    return ParseStatus::NoMatch;\n  }\n  return ParseStatus::NoMatch;\n}\n\n");

		let method = mInfo.mAsmParser.GetString("OperandParserMethod");
		mTemplate.Set("OperandParser", method.IsEmpty ? "tryCustomParseOperand" : method);
		mTemplate.Set("SkippedMnemonic", mInfo.mHasMnemonicFirst ? " - 1" : "");
		mTemplate.Append(os, AsmMatcherTemplates.cMatchOperandParser);
	}
}
