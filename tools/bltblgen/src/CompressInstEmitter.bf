// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/CompressInstEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes functions that turn instructions into shorter ones and back, from the CompressPat records.
class CompressInstEmitter
{
	enum Direction
	{
		Compress,
		Uncompress,
		/// Only tells whether a machine instruction can be compressed.
		Check
	}

	enum OperandKind
	{
		Operand,
		Immediate,
		Register
	}

	/// What a pattern says about an operand of a machine instruction.
	struct OperandData
	{
		public OperandKind mKind;
		/// The class or type of an operand, or a register.
		public Record mDef;
		/// The number of the operand in the other instruction.
		public int mIndex;
		/// An earlier operand with the same name in the pattern, or -1.
		public int mSameAs;
		public int64 mValue;
	}

	struct Argument : this(int mPosition, int mNumber);

	class Pattern
	{
		public CodeGenInstruction mLong ~ delete _;
		public CodeGenInstruction mShort ~ delete _;
		public List<OperandData> mLongOperands = new .() ~ delete _;
		public List<OperandData> mShortOperands = new .() ~ delete _;
		public List<Record> mFeatures = new .() ~ delete _;
		public bool mIsCompressOnly;
	}

	/// A feature that a subtarget has to have or not to have.
	struct Feature : this(bool mIsNot, StringView mName)
	{
		public static int operator<=>(Self a, Self b) => (a.mIsNot != b.mIsNot) ? (a.mIsNot ? 1 : -1) : StringView.Compare(a.mName, b.mName, false);
	}

	/// The features that instructions need.
	class Features
	{
		public List<Feature> mAll = new .() ~ delete _;
		/// Sets of which one feature is needed.
		public List<List<Feature>> mAnyOf = new .() ~ DeleteContainerAndItems!(_);

		static void Add(List<Feature> features, Feature feature)
		{
			int position = 0;
			while ((position < features.Count) && ((features[position] <=> feature) < 0))
				position++;
			if ((position == features.Count) || ((features[position] <=> feature) != 0))
				features.Insert(position, feature);
		}

		static int Compare(List<Feature> a, List<Feature> b)
		{
			for (int i < Math.Min(a.Count, b.Count))
			{
				let order = a[i] <=> b[i];
				if (order != 0)
					return order;
			}
			return a.Count <=> b.Count;
		}

		public void Add(Record predicate)
		{
			[NoReturn]
			void Fail() => predicate.mRecords.mDiag.Fatal(predicate.mLocs, "Invalid AssemblerCondDag!");
			let dag = predicate.GetDag("AssemblerCondDag");
			let combination = dag.Operator.ToString(.. scope .());
			if (((combination != "any_of") && (combination != "all_of")) || (dag.Count == 0))
				Fail();
			let isAnyOf = combination == "any_of";
			let anyOf = scope List<Feature>();
			for (var arg in dag.Args)
			{
				bool isNot = false;
				if (let negated = arg as DagInit)
				{
					if ((negated.Operator.ToString(.. scope .()) != "not") || (negated.Count != 1))
						Fail();
					arg = negated.Args[0];
					isNot = true;
				}
				let init = arg as DefInit;
				if ((init == null) || !init.mDef.IsSubClassOf("SubtargetFeature"))
					Fail();
				Add(isAnyOf ? anyOf : mAll, .(isNot, init.mDef.Name));
			}
			if (!isAnyOf)
				return;
			int position = 0;
			while ((position < mAnyOf.Count) && (Compare(mAnyOf[position], anyOf) < 0))
				position++;
			if ((position < mAnyOf.Count) && (Compare(mAnyOf[position], anyOf) == 0))
				return;
			mAnyOf.Insert(position, new .(anyOf.GetEnumerator()));
		}
	}

	/// Operands with code that checks an immediate, numbered from one on.
	class PredicateList
	{
		public StringView mField;
		public List<Record> mOperands = new .() ~ delete _;

		public this(StringView field)
		{
			mField = field;
		}

		public int GetNumber(Record operand)
		{
			let index = mOperands.IndexOf(operand);
			if (index >= 0)
				return index + 1;
			if (operand.IsUnset(mField))
				operand.mRecords.mDiag.Fatal(operand.mLocs, scope $"No {mField} predicate on this operand at all: '{operand.Name}'");
			mOperands.Add(operand);
			return mOperands.Count;
		}

		public void Emit(String os)
		{
			for (let operand in mOperands)
			{
				var code = operand.GetString(mField);
				code.Trim();
				os.AppendF($"  case {@operand.Index + 1}: {{\n    // {operand.Name}\n    {code}\n  }}\n");
			}
			os.Append("  }\n}\n\n");
		}
	}

	RecordKeeper mRecords;
	CodeGenTarget mTarget ~ delete _;
	List<Pattern> mPatterns = new .() ~ DeleteContainerAndItems!(_);

	public this(RecordKeeper records)
	{
		mRecords = records;
		mTarget = new .(records);
		for (let def in records.GetAllDerivedDefinitions("CompressPat"))
			ReadPattern(def);
	}

	/// Whether an operand of a pattern can stand for one of the instruction.
	bool AreCompatible(Record patternType, Record type)
	{
		if (patternType == type)
			return true;
		let isRegister = type.IsSubClassOf("RegisterClass"), isPatternRegister = patternType.IsSubClassOf("RegisterClass");
		if (isRegister && isPatternRegister)
			return mTarget.RegBank.GetRegClass(type).HasSubClass(mTarget.RegBank.GetRegClass(patternType));
		// Types of immediates are checked by the generated functions.
		return !isRegister && !isPatternRegister;
	}

	/// The definition of a part of an operand.
	static Record GetPartDef(OperandInfo operand, int part) =>
		(operand.mMIOperandCount > 1) ? ((DefInit)operand.mMIOperandInfo.Args[part]).mDef : operand.mDef;

	/// Reads one side of a pattern.
	void ReadOperands(Record def, DagInit dag, CodeGenInstruction instruction, List<OperandData> operands, Dictionary<StringView, Argument> arguments, bool isInput)
	{
		[NoReturn]
		void Fail(StringView message) => mRecords.mDiag.Fatal(def.mLocs, message);

		int position = 0;
		for (let operand in instruction.mOperands.mItems)
		{
			// The pattern has no arguments for tied operands.
			if (operand.TiedOperand != -1)
			{
				operands.Add(operands[operand.TiedOperand]);
				if (isInput && (operands.Count - position > 1))
					Fail(scope $"Input operands for Inst '{instruction.Name}' and input Dag operand count mismatch");
				continue;
			}
			for (int part < operand.mMIOperandCount)
			{
				let type = GetPartDef(operand, part);
				if (position >= dag.Count)
					Fail(scope $"Inst '{instruction.Name}' and Dag operand count mismatch");
				var data = OperandData();
				let arg = dag.Args[position];
				if (let number = arg as IntInit)
				{
					if (!type.IsSubClassOf("Operand"))
						Fail(scope $"Error in Dag '{dag}' Found immediate: '{number}' but corresponding instruction operand expected a register!");
					data.mKind = .Immediate;
					data.mValue = number.mValue;
				}
				else if (let init = arg as DefInit)
				{
					data.mDef = init.mDef;
					if (init.mDef.IsSubClassOf("Register"))
					{
						if (!mTarget.RegBank.GetRegClass(type, def.mLocs).Contains(mTarget.RegBank.GetReg(init.mDef)))
							Fail(scope $"Error in Dag '{dag}'Register: '{init.mDef.Name}' is not in register class '{type.Name}'");
						data.mKind = .Register;
					}
					else
					{
						let name = OperandList.NameOf(dag, position);
						if (!AreCompatible(init.mDef, type))
							Fail(scope $"Error in Dag '{dag}'. Operand '{name}' has type '{init.mDef.Name}' which does not match the type '{type.Name}' in the corresponding instruction operand!");
						data.mSameAs = -1;
						if (!name.IsEmpty)
						{
							if (isInput && arguments.TryGetValue(name, let other))
							{
								data.mSameAs = other.mNumber;
								if (operands[other.mNumber].mDef != init.mDef)
									Fail(scope $"Input Operand '{name}' has a mismatched tied operand!");
							}
							arguments[name] = .(position, operands.Count);
						}
					}
				}
				else
					Fail(scope $"the argument '{arg}' in '{dag}' is not supported");
				operands.Add(data);
				position++;
			}
		}
		if (position != dag.Count)
			Fail(scope $"Inst '{instruction.Name}' and Dag operand count mismatch");
	}

	/// Connects the operands of both instructions.
	void MatchOperands(Record def, Pattern pattern, DagInit output, Dictionary<StringView, Argument> arguments)
	{
		int tiedCount = 0, number = 0;
		for (let operand in pattern.mShort.mOperands.mItems)
		{
			if (operand.TiedOperand != -1)
			{
				tiedCount++;
				pattern.mShortOperands[number++] = pattern.mShortOperands[operand.TiedOperand];
				continue;
			}
			for (int part < operand.mMIOperandCount)
			{
				if (pattern.mShortOperands[number].mKind == .Operand)
				{
					let name = OperandList.NameOf(output, number - tiedCount);
					if (!arguments.TryGetValue(name, let argument))
						mRecords.mDiag.Fatal(def.mLocs, scope $"Output Dag operand '{name}' has no matching input Dag operand.");
					pattern.mShortOperands[number].mIndex = argument.mNumber;
					pattern.mLongOperands[argument.mNumber].mIndex = number;
				}
				number++;
			}
		}
	}

	static void GetAssemblerPredicates(Record def, List<Record> predicates)
	{
		for (let predicate in def.GetListOfDefs("Predicates", .. scope .()))
		{
			if (predicate.GetBit("AssemblerMatcherPredicate"))
				predicates.Add(predicate);
		}
	}

	void ReadPattern(Record def)
	{
		let diag = mRecords.mDiag;
		Record GetOperator(DagInit dag)
		{
			let op = dag.Operator as DefInit;
			if (op == null)
				diag.Fatal(def.mLocs, "Expected record as operator");
			return op.mDef;
		}
		let input = def.GetDag("Input");
		let longDef = GetOperator(input);
		let pattern = new Pattern();
		mPatterns.Add(pattern);
		pattern.mLong = new .(longDef);
		let output = def.GetDag("Output");
		let shortDef = GetOperator(output);
		pattern.mShort = new .(shortDef);
		if (longDef.GetInt("Size") <= shortDef.GetInt("Size"))
			diag.Fatal(def.mLocs, scope $"Compressed instruction '{shortDef.Name}'is not strictly smaller than the uncompressed instruction '{longDef.Name}' !");

		let inputArguments = scope Dictionary<StringView, Argument>(), outputArguments = scope Dictionary<StringView, Argument>();
		ReadOperands(def, input, pattern.mLong, pattern.mLongOperands, inputArguments, true);
		ReadOperands(def, output, pattern.mShort, pattern.mShortOperands, outputArguments, false);
		for (int i < input.Count)
		{
			let name = OperandList.NameOf(input, i);
			if (name.IsEmpty)
				continue;
			if (!outputArguments.TryGetValue(name, let argument))
				diag.Fatal(def.mLocs, scope $"Operand {name} defined in Input Dag but not used in Output Dag!");
			let a = output.Args[argument.mPosition] as DefInit, b = input.Args[i] as DefInit;
			if ((a == null) || (b == null) || (a.mDef != b.mDef))
				diag.Fatal(def.mLocs, scope $"Type mismatch between Input and Output Dag operand '{name}'!");
		}
		MatchOperands(def, pattern, output, inputArguments);
		GetAssemblerPredicates(def, pattern.mFeatures);
		pattern.mIsCompressOnly = def.GetBit("isCompressOnly");
	}

	/// Appends the condition for a pattern and the code that makes the new instruction.
	void EmitPattern(Pattern pattern, Direction direction, PredicateList predicates, String condition, String code)
	{
		let target = mTarget.Name;
		let isUncompress = direction == .Uncompress, isCheck = direction == .Check;
		let source = isUncompress ? pattern.mShort : pattern.mLong, dest = isUncompress ? pattern.mLong : pattern.mShort;
		let sourceData = isUncompress ? pattern.mShortOperands : pattern.mLongOperands;
		let destData = isUncompress ? pattern.mLongOperands : pattern.mShortOperands;

		void AddCondition(StringView text)
		{
			if (!condition.IsEmpty)
				condition.Append(" &&\n        ");
			condition.Append(text);
		}
		/// Checks an immediate with the predicate of an operand.
		void CheckImmediate(StringView value, Record operand)
		{
			let number = predicates.GetNumber(operand);
			if (isCheck)
				AddCondition(scope $"{target}ValidateMachineOperand({value}, &STI, {number} /* {operand.Name} */)");
			else
				AddCondition(scope $"{target}ValidateMCOperandFor{direction}({value}, STI, {number} /* {operand.Name} */)");
		}

		let features = scope Features();
		for (let predicate in pattern.mFeatures)
			features.Add(predicate);
		for (let predicate in GetAssemblerPredicates(dest.mDef, .. scope .()))
			features.Add(predicate);
		void AppendFeature(String strBuffer, Feature feature) =>
			strBuffer.AppendF($"{feature.mIsNot ? "!" : ""}STI.getFeatureBits()[{target}::{feature.mName}]");
		for (let feature in features.mAll)
			AddCondition(AppendFeature(.. scope .(), feature));
		for (let set in features.mAnyOf)
		{
			let text = scope String("(");
			for (let feature in set)
			{
				if (@feature.Index > 0)
					text.Append(" || ");
				AppendFeature(text, feature);
			}
			AddCondition(text..Append(')'));
		}

		for (let data in sourceData)
		{
			let number = @data.Index;
			let operand = scope $"MI.getOperand({number})";
			switch (data.mKind)
			{
			case .Operand:
				if (data.mSameAs == -1)
					break;
				let operands = source.mOperands.mItems;
				if ((number >= operands.Count) || !operands[number].mDef.IsSubClassOf("RegisterClassLike"))
					mRecords.mDiag.Fatal("Unexpected tied operand types!");
				AddCondition(scope $"{operand}.isReg() && MI.getOperand({data.mSameAs}).isReg()");
				AddCondition(scope $"({operand}.getReg() == MI.getOperand({data.mSameAs}).getReg())");
			case .Immediate:
				AddCondition(scope $"{operand}.isImm()");
				AddCondition(scope $"({operand}.getImm() == {data.mValue})");
			case .Register:
				AddCondition(scope $"{operand}.isReg()");
				AddCondition(scope $"({operand}.getReg() == {target}::{data.mDef.Name})");
			}
		}

		code.AppendF($"      // {dest.mAsmString}\n");
		if (!isCheck)
			code.AppendF($"      OutInst.setOpcode({target}::{dest.Name});\n");
		int number = 0;
		for (let destOperand in dest.mOperands.mItems)
		{
			code.AppendF($"      // Operand: {destOperand.mName}\n");
			for (int part < destOperand.mMIOperandCount)
			{
				let data = destData[number++];
				let type = GetPartDef(destOperand, part);
				let operand = scope $"MI.getOperand({data.mIndex})";
				let newOperand = scope String();
				switch (data.mKind)
				{
				case .Operand:
					let cls = CodeGenTarget.AsRegClassLike(data.mDef);
					if (cls == null)
					{
						for (let checkedType in Record[2](data.mDef, type))
						{
							if ((@checkedType == 1) && (type == data.mDef))
								break;
							if (isCheck)
								AddCondition(scope $"{operand}.isImm()");
							CheckImmediate(operand, checkedType);
						}
					}
					else if (destOperand.TiedOperand == -1)
					{
						let test = scope $"{operand}.isReg()";
						if (isCheck)
							test.AppendF($" && {operand}.getReg().isPhysical()");
						AddCondition(test);
						let classNumber = scope String();
						if (cls.IsSubClassOf("RegClassByHwMode"))
							classNumber.AppendF($"{target}RegClassByHwModeTables[HwModeId][{target}::{cls.Name}]");
						else
							classNumber.AppendF($"{target}::{cls.Name}RegClassID");
						AddCondition(scope $"{target}MCRegisterClasses[{classNumber}].contains({operand}.getReg())");
					}
					newOperand.Append(operand);
				case .Immediate:
					CheckImmediate(scope $"{isCheck ? "MachineOperand::CreateImm" : "MCOperand::createImm"}({data.mValue})", type);
					newOperand.AppendF($"MCOperand::createImm({data.mValue})");
				case .Register:
					newOperand.AppendF($"MCOperand::createReg({target}::{data.mDef.Name})");
				}
				if (!isCheck)
					code.AppendF($"      OutInst.addOperand({newOperand});\n");
			}
		}
		if (!isCheck)
			code.Append("      OutInst.setLoc(MI.getLoc());\n");
	}

	void EmitFunction(String os, Direction direction)
	{
		let writer = mTarget.AsmWriter;
		if (writer.GetInt("PassSubtarget") == 0)
			mRecords.mDiag.Fatal(writer.mLocs, "'PassSubtarget' is false. SubTargetInfo object is needed for target features.");
		let target = mTarget.Name;
		let isUncompress = direction == .Uncompress;
		StableSort.Sort(mPatterns, scope (a, b) => isUncompress ? StringView.Compare(a.mShort.Name, b.mShort.Name, false) :
			StringView.Compare(a.mLong.Name, b.mLong.Name, false));

		StringView macro, header;
		switch (direction)
		{
		case .Compress:
			macro = "GEN_COMPRESS_INSTR";
			header = "static bool compressInst(MCInst &OutInst,\n                         const MCInst &MI,\n                         const MCSubtargetInfo &STI) {\n";
		case .Uncompress:
			macro = "GEN_UNCOMPRESS_INSTR";
			header = "static bool uncompressInst(MCInst &OutInst,\n                           const MCInst &MI,\n                           const MCSubtargetInfo &STI) {\n";
		case .Check:
			macro = "GEN_CHECK_COMPRESS_INSTR";
			header = scope:: $"static bool isCompressibleInst(const MachineInstr &MI,\n                               const {target}Subtarget &STI) {{\n";
		}
		os.AppendF($"\n#ifdef {macro}\n#undef {macro}\n\n");
		let predicates = scope PredicateList((direction == .Check) ? "ImmediateCode" : "MCOperandPredicate");

		let func = scope String(header);
		if (!mTarget.RegClassesByHwMode.IsEmpty)
			func.Append("  [[maybe_unused]] unsigned HwModeId = STI.getHwMode(MCSubtargetInfo::HwMode_RegInfo);\n");
		if (!mPatterns.IsEmpty)
		{
			func.Append("  switch (MI.getOpcode()) {\n  default: return false;\n");
			StringView opcode = "";
			let condition = scope String(), code = scope String();
			for (let pattern in mPatterns)
			{
				if (isUncompress && pattern.mIsCompressOnly)
					continue;
				let name = (isUncompress ? pattern.mShort : pattern.mLong).Name;
				if (name != opcode)
				{
					if (!opcode.IsEmpty)
						func.AppendF($"    break;\n  }} // case {opcode}\n");
					func.AppendF($"  case {target}::{name}: {{\n");
					opcode = name;
				}
				condition.Clear();
				code.Clear();
				EmitPattern(pattern, direction, predicates, condition, code);
				func.AppendF($"    if ({condition}) {{\n{code}      return true;\n    }} // if\n");
			}
			func.AppendF($"    break;\n  }} // case {opcode}\n  }} // switch\n");
		}
		func.Append("  return false;\n}\n");

		if (!predicates.mOperands.IsEmpty)
		{
			if (direction == .Check)
			{
				os.AppendF($"static bool {target}ValidateMachineOperand(const MachineOperand &MO,\n");
				os.Append(' ', target.Length + 35);
				os.AppendF($"const {target}Subtarget *Subtarget,\n");
				os.Append(' ', target.Length + 35);
				os.Append("unsigned PredicateIndex) {\n  int64_t Imm = MO.getImm();\n  switch (PredicateIndex) {\n");
				os.Append("  default:\n    llvm_unreachable(\"Unknown ImmLeaf Predicate kind\");\n    break;\n");
			}
			else
			{
				let name = scope $"{target}ValidateMCOperandFor{direction}";
				os.AppendF($"static bool {name}(const MCOperand &MCOp,\n");
				os.Append(' ', name.Length + 13);
				os.Append("const MCSubtargetInfo &STI,\n");
				os.Append(' ', name.Length + 13);
				os.Append("unsigned PredicateIndex) {\n  switch (PredicateIndex) {\n");
				os.Append("  default:\n    llvm_unreachable(\"Unknown MCOperandPredicate kind\");\n    break;\n");
			}
			predicates.Emit(os);
		}
		os.AppendF($"{func}\n#endif //{macro}\n{(direction == .Compress) ? "" : "\n"}");
	}

	public void Run(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "Compress instruction Source Fragment", mRecords);
		EmitFunction(os, .Compress);
		EmitFunction(os, .Uncompress);
		EmitFunction(os, .Check);
	}
}
