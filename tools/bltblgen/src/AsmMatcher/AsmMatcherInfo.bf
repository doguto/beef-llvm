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

/// The operands of an instruction with a class that has its own parser.
struct OperandMatch : this(MatchableInfo mMatchable, ClassInfo mClass, uint32 mMask);

/// The instructions that the assembler matches and the classes of their operands.
class AsmMatcherInfo
{
	/// Only instructions whose names begin like this are matched. Set by -match-prefix.
	public static String sPrefix = new .() ~ delete _;

	public Record mAsmParser;
	public CodeGenTarget mTarget;
	Diagnostics mDiag;
	/// In their order once Build is done.
	public List<ClassInfo> mClasses = new .() ~ DeleteContainerAndItems!(_);
	public List<MatchableInfo> mMatchables = new .() ~ DeleteContainerAndItems!(_);
	List<CodeGenInstAlias> mAliases = new .() ~ DeleteContainerAndItems!(_);
	public List<OperandMatch> mOperandMatches = new .() ~ delete _;
	public List<SubtargetFeature> mFeatures = new .() ~ DeleteContainerAndItems!(_);
	public Dictionary<Record, SubtargetFeature> mFeatureOfDef = new .() ~ delete _;
	public List<AsmVariantInfo> mVariants = new .() ~ delete _;
	public bool mHasMnemonicFirst;

	/// The smallest class with each register.
	public Dictionary<Record, ClassInfo> mClassOfRegister = new .() ~ delete _;
	public Dictionary<Record, ClassInfo> mClassOfRegisterClass = new .() ~ delete _;
	public Dictionary<Record, ClassInfo> mClassOfOperandClass = new .() ~ delete _;
	Dictionary<StringView, ClassInfo> mClassOfToken = new .() ~ delete _;
	List<BitVector> mRegisterSets = new .() ~ DeleteContainerAndItems!(_);

	public this(CodeGenTarget target)
	{
		mTarget = target;
		mDiag = target.mRecords.mDiag;
		mAsmParser = target.AsmParser;
		mHasMnemonicFirst = mAsmParser.GetBit("HasMnemonicFirst");
		SubtargetFeatureInfo.GetAll(target.mRecords, mFeatures);
		for (let feature in mFeatures)
			mFeatureOfDef.Add(feature.mDef, feature);
		for (let def in target.GetAsmParserVariants(.. scope .()))
			mVariants.Add(.(def));
	}

	ClassInfo NewClass(ClassKind kind, int index)
	{
		let cls = new ClassInfo();
		cls.mKind = kind;
		cls.mIndex = index;
		mClasses.Add(cls);
		return cls;
	}

	/// Appends a string with only the characters that names can have.
	public static void AppendEnumName(String strBuffer, StringView str)
	{
		for (let c in str.RawChars)
		{
			switch (c)
			{
			case '*': strBuffer.Append("_STAR_");
			case '%': strBuffer.Append("_PCT_");
			case ':': strBuffer.Append("_COLON_");
			case '!': strBuffer.Append("_EXCLAIM_");
			case '.': strBuffer.Append("_DOT_");
			case '<': strBuffer.Append("_LT_");
			case '>': strBuffer.Append("_GT_");
			case '-': strBuffer.Append("_MINUS_");
			case '#': strBuffer.Append("_HASH_");
			default:
				if (c.IsLetterOrDigit)
					strBuffer.Append(c);
				else
					strBuffer.AppendF($"_{(uint32)(int32)(int8)c}_");
			}
		}
	}

	ClassInfo GetTokenClass(StringView token)
	{
		if (mClassOfToken.TryGetValue(token, let known))
			return known;
		let cls = NewClass(.Token, 0);
		cls.mClassName.Set("Token");
		cls.mName.Set("MCK_");
		AppendEnumName(cls.mName, token);
		cls.mValueName.Set(token);
		mClassOfToken.Add(cls.mValueName, cls);
		return cls;
	}

	ClassInfo GetOperandClass(Record def)
	{
		if (def.IsSubClassOf("RegisterOperand"))
		{
			let matchClass = def.GetValue("ParserMatchClass");
			if (matchClass == null)
				mDiag.Fatal(def, scope $"Record `{def.Name}' does not have a ParserMatchClass!\n");
			if (let matchDef = (matchClass.mValue as DefInit)?.mDef)
			{
				if (mClassOfOperandClass.TryGetValue(matchDef, let cls))
					return cls;
			}
			let registerClass = def.GetDef("RegClass");
			if (registerClass.IsSubClassOf("RegisterClassLike"))
				return GetRegisterClass(registerClass, def);
		}
		if (def.IsSubClassOf("RegisterClass"))
			return GetRegisterClass(def, def);
		if (def.IsSubClassOf("Operand"))
		{
			if (mClassOfOperandClass.TryGetValue(def.GetDef("ParserMatchClass"), let cls))
				return cls;
		}
		else if (def.IsSubClassOf("RegisterClassLike"))
			return GetRegisterClass(def, def);
		else
			mDiag.Fatal(def, scope $"Operand `{def.Name}' does not derive from class Operand!\n");
		mDiag.Fatal(def, "operand has no match class!");
	}

	ClassInfo GetRegisterClass(Record registerClass, Record def)
	{
		if (!mClassOfRegisterClass.TryGetValue(registerClass, let cls))
			mDiag.Fatal(def, "register class has no class info!");
		return cls;
	}

	/// Compares sets like the sorted lists of their members.
	static int CompareSets(BitVector a, BitVector b)
	{
		int position = 0;
		while (true)
		{
			let nextA = a.Next(position);
			let nextB = b.Next(position);
			if (nextA != nextB)
				return ((uint)nextA + 1) <=> ((uint)nextB + 1);
			if (nextA < 0)
				return 0;
			position = nextA + 1;
		}
	}

	/// Makes the classes for all sets of registers that are needed.
	void BuildRegisterClasses(HashSet<Record> singletonRegisters)
	{
		let bank = mTarget.RegBank;
		let registers = scope List<Record>();
		for (let reg in bank.mRegisters)
			registers.Add(reg.mDef);
		registers.Sort(scope (a, b) => a.mId <=> b.mId);
		let positions = scope Dictionary<Record, int>();
		for (let reg in registers)
			positions.Add(reg, @reg.Index);

		/// The sets by the hashes of their bits.
		let known = scope Dictionary<int, List<BitVector>>();
		defer { for (let sets in known.Values) delete sets; }
		/// Returns the same set for the same members.
		BitVector AddSet(BitVector set)
		{
			if (known.TryAdd(set.BitsHash, ?, let sets))
				*sets = new .();
			for (let other in *sets)
			{
				if (other.HasSameBits(set))
					return other;
			}
			let copy = new BitVector(registers.Count);
			copy.Add(set);
			(*sets).Add(copy);
			mRegisterSets.Add(copy);
			return copy;
		}

		let setOfClass = scope Dictionary<CodeGenRegisterClass, BitVector>();
		for (let registerClass in bank.mRegClasses)
		{
			let set = scope BitVector(registers.Count);
			for (let reg in registerClass.mOrders[0])
				set.Add(positions[reg]);
			setOfClass.Add(registerClass, AddSet(set));
		}
		for (let reg in singletonRegisters)
			AddSet(scope BitVector(registers.Count)..Add(positions[reg]));

		// Each register belongs to the intersection of the sets with it.
		let setOfRegister = scope Dictionary<Record, BitVector>();
		for (let reg in bank.mRegisters)
		{
			let position = positions[reg.mDef];
			let common = scope BitVector(registers.Count);
			for (let set in mRegisterSets)
			{
				if (!set[position])
					continue;
				if (common.IsEmpty)
					common.Add(set);
				else
					common.Intersect(set);
			}
			if (!common.IsEmpty)
				setOfRegister.Add(reg.mDef, AddSet(common));
		}

		mRegisterSets.Sort(scope => CompareSets);
		let classOfSet = scope Dictionary<BitVector, ClassInfo>();
		for (let set in mRegisterSets)
		{
			let cls = NewClass(.RegisterClass, @set.Index);
			cls.SetName(scope $"Reg{@set.Index}");
			cls.mRenderMethod.Set("addRegOperands");
			cls.mRegisters = set;
			classOfSet.Add(set, cls);
		}
		for (let set in mRegisterSets)
		{
			let cls = classOfSet[set];
			for (let other in mRegisterSets)
			{
				if ((other !== set) && other.Contains(set))
					cls.mSuperClasses.Add(classOfSet[other]);
			}
		}

		void AddName(ClassInfo cls, StringView name)
		{
			if (cls.mValueName.IsEmpty)
				cls.SetName(name);
			else
				cls.mValueName.Append(',');
			cls.mValueName.Append(name);
		}
		for (let registerClass in bank.mRegClasses)
		{
			let def = registerClass.mDef;
			if (def == null)
				continue;
			let cls = classOfSet[setOfClass[registerClass]];
			AddName(cls, registerClass.mName);
			ReadDiagnostic(cls, def, registerClass.mName);
			mClassOfRegisterClass.TryAdd(def, cls);
		}
		for (let def in mTarget.RegClassesByHwMode)
		{
			let cls = NewClass(.RegisterClassByHwMode, @def.Index);
			cls.SetName(scope $"RegByHwMode_{def.Name}");
			cls.mValueName.Set(def.Name);
			cls.mRenderMethod.Set("addRegOperands");
			mClassOfRegisterClass.TryAdd(def, cls);
		}
		for (let (reg, set) in setOfRegister)
			mClassOfRegister.Add(reg, classOfSet[set]);
		for (let reg in singletonRegisters)
			AddName(mClassOfRegister[reg], reg.Name);
	}

	/// Reads the message for operands that don't match. One without a type gets the name of the class.
	static void ReadDiagnostic(ClassInfo cls, Record def, StringView name)
	{
		if (let type = def.GetValueInit("DiagnosticType") as StringInit)
			cls.mDiagnosticType = type.mValue;
		if (let text = def.GetValueInit("DiagnosticString") as StringInit)
			cls.mDiagnosticString = text.mValue;
		if (!cls.mDiagnosticString.IsEmpty && cls.mDiagnosticType.IsEmpty)
			cls.mDiagnosticType = name;
	}

	/// Makes the classes that the target defines.
	void BuildOperandClasses()
	{
		let defs = mTarget.mRecords.GetAllDerivedDefinitions("AsmOperandClass");
		for (let def in defs)
			mClassOfOperandClass.Add(def, NewClass(.User, @def.Index));
		for (let def in defs)
		{
			let cls = mClassOfOperandClass[def];
			for (let element in def.GetList("SuperClasses").Elements)
			{
				let superDef = (element as DefInit)?.mDef;
				if ((superDef != null) && mClassOfOperandClass.TryGetValue(superDef, let superClass))
					cls.mSuperClasses.Add(superClass);
				else
					mDiag.Error(def.mLocs, "Invalid super class reference!");
			}
			let name = def.GetString("Name");
			cls.SetName(name);
			cls.mValueName.Set(def.Name);

			void ReadMethod(StringView field, String method, StringView defaultValue)
			{
				let value = def.GetValueInit(field) as StringInit;
				method.Set((value != null) ? value.mValue : defaultValue);
			}
			ReadMethod("PredicateMethod", cls.mPredicateMethod, scope $"is{name}");
			ReadMethod("RenderMethod", cls.mRenderMethod, scope $"add{name}Operands");
			ReadMethod("DefaultMethod", cls.mDefaultMethod, scope $"default{name}Operands");
			if (let method = def.GetValueInit("ParserMethod") as StringInit)
				cls.mParserMethod = method.mValue;
			ReadDiagnostic(cls, def, cls.mClassName);
			if (let value = def.GetValueInit("IsOptional") as BitInit)
				cls.mIsOptional = value.mValue;
		}
	}

	/// Sorts the classes and ranks them.
	void SortClasses()
	{
		// Of classes that no order separates, the newest comes first.
		let reversed = scope List<ClassInfo>(mClasses.Count);
		for (int i = mClasses.Count - 1; i >= 0; i--)
			reversed.Add(mClasses[i]);
		StableSort.Sort(reversed, scope => ClassInfo.Compare);
		mClasses.Clear();
		mClasses.AddRange(reversed);
		for (int i = 1; i < mClasses.Count; i++)
			mClasses[i].mRank = mClasses[i - 1].mRank + ((ClassInfo.Compare(mClasses[i - 1], mClasses[i]) == 0) ? 0 : 1);
	}

	public void Build()
	{
		// The registers in assembly strings need classes, so that those are read first.
		let singletonRegisters = scope HashSet<Record>();
		for (let variant in mVariants)
		{
			bool IsInVariant(Record def)
			{
				let name = def.GetString("AsmVariantName");
				return name.IsEmpty || (name == variant.mName);
			}
			for (let instruction in mTarget.Instructions)
			{
				if (!instruction.Name.StartsWith(sPrefix) || instruction.mDef.GetBit("isCodeGenOnly") || !IsInVariant(instruction.mDef))
					continue;
				let matchable = new MatchableInfo(instruction);
				matchable.Initialize(this, variant, singletonRegisters);
				if (matchable.Validate(variant.mComment))
					mMatchables.Add(matchable);
				else
					delete matchable;
			}
			for (let def in mTarget.mRecords.GetAllDerivedDefinitions("InstAlias"))
			{
				let alias = new CodeGenInstAlias(def, mTarget);
				mAliases.Add(alias);
				if (!alias.mInstruction.Name.StartsWith(sPrefix) || !IsInVariant(def))
					continue;
				let matchable = new MatchableInfo(alias.mInstruction, alias);
				mMatchables.Add(matchable);
				matchable.Initialize(this, variant, singletonRegisters);
				matchable.Validate(variant.mComment);
			}
		}
		BuildRegisterClasses(singletonRegisters);
		BuildOperandClasses();

		// The generated code doesn't report near misses of tied operands.
		let areConstraintsChecked = !mAsmParser.GetBit("ReportMultipleNearMisses");
		let count = mMatchables.Count;
		for (int i < count)
		{
			let matchable = mMatchables[i];
			// Operands with several parts add more.
			for (int position = 0; position < matchable.mOperands.Count; position++)
				ClassifyOperand(matchable, position);
			if (matchable.mAlias != null)
			{
				matchable.BuildAliasResults(areConstraintsChecked);
				continue;
			}
			matchable.BuildInstructionResults();
			let constraint = matchable.mDef.GetString("TwoOperandAliasConstraint");
			if (!constraint.IsEmpty)
				mMatchables.Add(new MatchableInfo(matchable)..FormTwoOperandAlias(constraint));
		}

		for (let def in mTarget.mRecords.GetAllDerivedDefinitions("TokenAlias"))
		{
			let from = GetTokenClass(def.GetString("FromToken"));
			let to = GetTokenClass(def.GetString("ToToken"));
			if (from == to)
				mDiag.Fatal(def, "error: Destination value identical to source value.");
			from.mSuperClasses.Add(to);
		}
		SortClasses();
		let prefersSmaller = mAsmParser.GetBit("PreferSmallerInstructions");
		StableSort.Sort(mMatchables, scope (a, b) => MatchableInfo.Compare(a, b, prefersSmaller));
		BuildOperandMatches();
	}

	void ClassifyOperand(MatchableInfo matchable, int position)
	{
		var operand = ref matchable.mOperands[position];
		let token = operand.mToken;
		if (operand.mRegister != null)
		{
			operand.mClass = mClassOfRegister[operand.mRegister];
			return;
		}
		if ((token[0] != '$') || ((token.Length > 1) && token[1].IsDigit))
		{
			operand.mClass = GetTokenClass(token);
			return;
		}
		let name = token.StartsWith("${") ? token.Substring(2, token.Length - 3) : token.Substring(1);
		if (matchable.mAlias != null)
			ClassifyAliasOperand(matchable, name, ref operand);
		else
			ClassifyInstructionOperand(matchable, name, position);
	}

	void ClassifyInstructionOperand(MatchableInfo matchable, StringView name, int position)
	{
		let operands = matchable.mInstruction.mOperands;
		let index = operands.Find(name);
		if (index < 0)
			mDiag.Fatal(matchable.mDef, scope $"error: unable to find operand: '{name}'");
		let info = operands[index];
		var operand = matchable.mOperands[position];
		if ((operand.mPart == -1) && (info.mMIOperandCount > 1))
		{
			// Without a class of its own, each part is matched separately.
			let matchClass = info.mDef.GetDef("ParserMatchClass");
			if (matchClass.GetString("Name") == "Imm")
			{
				for (int part = 1; part < info.mMIOperandCount; part++)
				{
					var partOperand = AsmOperand(operand.mToken, true);
					partOperand.mPart = part;
					matchable.mOperands.Insert(position + part, partOperand);
				}
				operand.mPart = 0;
			}
		}
		operand.mClass = GetOperandClass((operand.mPart == -1) ? info.mDef : ((DefInit)info.mMIOperandInfo.Args[operand.mPart]).mDef);
		operand.mOriginalSource = name;
		operand.mSource = name;

		// Tied operands stand for the ones that they are tied to.
		let tied = (info.mMIOperandCount == 1) ? info.TiedOperand : -1;
		if (tied != -1)
		{
			let place = operands.Unflatten(tied);
			operand.mSource = operands[place.mOperand].mName;
			operand.mPart = place.mPart;
		}
		matchable.mOperands[position] = operand;
	}

	void ClassifyAliasOperand(MatchableInfo matchable, StringView name, ref AsmOperand operand)
	{
		let alias = matchable.mAlias;
		for (let result in alias.mOperands)
		{
			if (!(result case .Named(let resultName, let def)) || (resultName != name))
				continue;
			// The alias can have another class than its instruction.
			operand.mPart = alias.mPositions[@result.Index].mPart;
			operand.mClass = GetOperandClass(def);
			operand.mSource = name;
			operand.mOriginalSource = name;
			return;
		}
		mDiag.Fatal(matchable.mDef, scope $"error: unable to find operand: '{name}'");
	}

	/// Finds the operands with their own parsers.
	void BuildOperandMatches()
	{
		let allHaveParsers = mAsmParser.GetBit("CallCustomParserForAllOperands");
		let matches = scope List<OperandMatch>();
		for (let matchable in mMatchables)
		{
			matches.Clear();
			int optionalCount = 0;
			for (let operand in matchable.mOperands)
			{
				let cls = operand.mClass;
				if (allHaveParsers || !cls.mParserMethod.IsEmpty)
				{
					// Each optional operand before this one can be missing.
					let mask = (uint32)((((uint64)1 << (optionalCount + 1)) - 1) << (@operand.Index - optionalCount));
					let known = matches.FindIndex(scope (match) => match.mClass.mRank == cls.mRank);
					if (known < 0)
						matches.Add(.(matchable, cls, mask));
					else
						matches[known].mMask |= mask;
				}
				if (cls.mIsOptional)
					optionalCount++;
			}
			matches.Sort(scope (a, b) => a.mClass.mRank <=> b.mClass.mRank);
			mOperandMatches.AddRange(matches);
		}
	}

	public bool HasOptionalOperands
	{
		get
		{
			for (let cls in mClasses)
			{
				if (cls.mIsOptional)
					return true;
			}
			return false;
		}
	}
}
