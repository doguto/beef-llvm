// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/InstrInfoEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the enumeration of the instructions, their descriptors and functions about them.
class InstrInfoEmitter
{
	/// The bits of a record that become a flag of the descriptor with the given name.
	struct Flag : this(StringView mField, StringView mName);
	const Flag[?] cFlags = .(.("isPreISelOpcode", "PreISelOpcode"), .("isPseudo", "Pseudo"), .("isMeta", "Meta"), .("isReturn", "Return"),
		.("isEHScopeReturn", "EHScopeReturn"), .("isBranch", "Branch"), .("isIndirectBranch", "IndirectBranch"), .("isCompare", "Compare"),
		.("isMoveImm", "MoveImm"), .("isMoveReg", "MoveReg"), .("isBitcast", "Bitcast"), .("isAdd", "Add"), .("isTrap", "Trap"), .("isSelect", "Select"),
		.("isBarrier", "Barrier"), .("hasDelaySlot", "DelaySlot"), .("isCall", "Call"), .("canFoldAsLoad", "FoldableAsLoad"), .("mayLoad", "MayLoad"),
		.("mayStore", "MayStore"), .("mayRaiseFPException", "MayRaiseFPException"), .("isPredicable", "Predicable"),
		.("isConvertibleToThreeAddress", "ConvertibleTo3Addr"), .("isCommutable", "Commutable"), .("isTerminator", "Terminator"),
		.("isReMaterializable", "Rematerializable"), .("isNotDuplicable", "NotDuplicable"), .("hasOptionalDef", "HasOptionalDef"),
		.("usesCustomInserter", "UsesCustomInserter"), .("hasPostISelHook", "HasPostISelHook"), .("isVariadic", "Variadic"),
		.("hasSideEffects", "UnmodeledSideEffects"), .("isAsCheapAsAMove", "CheapAsAMove"), .("hasExtraSrcRegAllocReq", "ExtraSrcRegAllocReq"),
		.("hasExtraDefRegAllocReq", "ExtraDefRegAllocReq"), .("isRegSequence", "RegSequence"), .("isExtractSubreg", "ExtractSubreg"),
		.("isInsertSubreg", "InsertSubreg"), .("isConvergent", "Convergent"), .("variadicOpsAreDefs", "VariadicOpsAreDefs"),
		.("isAuthenticated", "Authenticated"));

	/// Lists that are written once each into one table. They are told apart by their text.
	class ListTable
	{
		Dictionary<String, int> mOffsets = new .() ~ DeleteDictionaryAndKeys!(_);
		List<(String text, int offset)> mLists = new .() ~ delete _;
		/// The number of items in the table.
		public int mCount;

		public int Add(String text, int count)
		{
			if (mOffsets.TryGetValue(text, let known))
				return known;
			let copy = new String(text), offset = mCount;
			mOffsets.Add(copy, offset);
			mLists.Add((copy, offset));
			mCount += count;
			return offset;
		}

		public void Emit(String os)
		{
			for (let list in mLists)
				os.AppendF($"    /* {list.offset} */{list.text}\n");
		}
	}

	RecordKeeper mRecords;
	CodeGenTarget mTarget;
	/// The namespace of the instructions.
	StringView mNamespace;
	List<Record> mClassesByHwMode = new .() ~ delete _;
	/// The instructions of the target that replace those of all targets.
	Dictionary<CodeGenInstruction, CodeGenInstruction> mReplacements = new .() ~ delete _;
	ListTable mOperandLists = new .() ~ delete _;
	ListTable mImplicitLists = new .() ~ delete _;
	/// Set by -instr-info-expand-mi-operand-info.
	public static bool sExpandOperands = true;

	public this(RecordKeeper records)
	{
		mRecords = records;
	}

	/// The instruction that describes another one.
	CodeGenInstruction Resolve(CodeGenInstruction instruction) => mReplacements.TryGetValue(instruction, let replacement) ? replacement : instruction;

	public void Run(String os)
	{
		mTarget = scope CodeGenTarget(mRecords);
		// The patterns give the instructions the flags that are not in their records.
		let patterns = scope CodeGenDAGPatterns(mTarget);
		TableGenBackend.AppendSourceFileHeader(os, "Target Instruction Enum Values and Descriptors");
		let instructions = mTarget.Instructions;
		mNamespace = mTarget.InstructionNamespace;
		mClassesByHwMode.AddRange(mRecords.GetAllDerivedDefinitions("RegClassByHwMode"));
		EmitEnums(os);
		for (let def in mRecords.GetAllDerivedDefinitions("TargetSpecializedStandardPseudoInstruction"))
		{
			let replaced = mTarget.GetInstruction(def.GetDef("Instruction"));
			if (!mReplacements.TryAdd(replaced, mTarget.GetInstruction(def)))
				mRecords.mDiag.Fatal(def, scope $"multiple overrides of '{replaced.Name}' defined");
		}
		bool hasNamedOperands = false, hasLogicalOperands = false;
		for (let instruction in instructions)
		{
			let text = scope String();
			let count = AppendOperands(text, Resolve(instruction));
			mOperandLists.Add(text, count);
			AddImplicitOperands(instruction);
			hasNamedOperands |= instruction.mDef.GetBit("UseNamedOperandTable");
			hasLogicalOperands |= instruction.mDef.GetBit("UseLogicalOperandMappings");
		}
		EmitTables(os);
		if (hasNamedOperands)
			scope OperandNameEmitter(mTarget).Run(os);
		EmitOperandTypes(os);
		if (hasLogicalOperands)
			EmitLogicalOperandSizes(os);
		EmitMCHelpers(os);
		scope FeatureVerifierEmitter(mTarget).Run(os);
		scope CodeGenMapTable(mTarget).Run(os);
	}

	void EmitEnums(String os)
	{
		if (mNamespace.IsEmpty)
			mRecords.mDiag.Fatal("No instructions defined!");
		let instructions = mTarget.Instructions;
		{
			let ifDef = CodeScope.IfDef(os, "GET_INSTRINFO_ENUM");
			defer delete ifDef;
			let nameSpace = CodeScope.Namespace(os, scope $"llvm::{mNamespace}");
			defer delete nameSpace;
			int width = 0;
			for (let instruction in instructions)
				width = Math.Max(width, instruction.Name.Length);
			os.Append("  enum {\n");
			for (let instruction in instructions)
			{
				os.AppendF($"    {instruction.Name}");
				os.Append(' ', width - instruction.Name.Length);
				os.AppendF($" = {instruction.mEnumValue}, // ");
				mRecords.mDiag.mSourceMgr.AppendLocation(os, instruction.mDef.mLocs[0]);
				os.Append('\n');
			}
			os.AppendF($"    INSTRUCTION_LIST_END = {instructions.Count}\n  }};\n");
			if (!mClassesByHwMode.IsEmpty)
			{
				os.Append("  enum RegClassByHwModeUses : uint16_t {\n");
				for (let cls in mClassesByHwMode)
					os.AppendF($"    {cls.Name},\n");
				os.Append("  };\n");
			}
		}

		let ifDef = CodeScope.IfDef(os, "GET_INSTRINFO_SCHED_ENUM");
		defer delete ifDef;
		let nameSpace = CodeScope.Namespace(os, scope $"llvm::{mNamespace}::Sched");
		defer delete nameSpace;
		let models = mTarget.SchedModels;
		os.Append("  enum {\n");
		for (int i < models.mInstructionClassCount)
			os.AppendF($"    {models.mClasses[i].mName}\t= {i},\n");
		os.AppendF($"    SCHED_LIST_END = {models.mInstructionClassCount}\n  }};\n");
	}

	/// Appends the MCOperandInfo of each operand and returns their number.
	/// Like upstream, this runs twice per instruction, so its errors appear twice.
	int AppendOperands(String os, CodeGenInstruction instruction)
	{
		int count = 0;
		for (let operand in instruction.mOperands.mItems)
		{
			for (let constraint in operand.mConstraints)
			{
				count++;
				let parts = operand.mMIOperandInfo;
				var def = ((parts != null) && (parts.Count > 0)) ? ((DefInit)parts.Args[@constraint.Index]).mDef : operand.mDef;
				if (def.IsSubClassOf("RegisterOperand"))
					def = def.GetDef("RegClass");
				os.Append(" { ");
				let isByHwMode = def.IsSubClassOf("RegClassByHwMode");
				if (isByHwMode)
					os.AppendF($"{mNamespace}::{def.Name}, ");
				else if (def.IsSubClassOf("RegisterClass"))
				{
					CodeGenTarget.AppendQualifiedName(os, def);
					os.Append("RegClassID, ");
				}
				else if (!def.IsSubClassOf("PointerLikeRegClass"))
					os.Append("-1, ");
				else
				{
					let diag = mRecords.mDiag;
					diag.Error(instruction.mDef.mLocs, instruction.mIsPseudo ? "missing target override for pseudoinstruction using PointerLikeRegClass" :
						"non-pseudoinstruction user of PointerLikeRegClass");
					if (instruction.mIsPseudo)
						diag.Note(def.mLocs, "target should define equivalent instruction with RegisterClassLike replacement; (use RemapAllTargetPseudoPointerOperands?)");
				}
				os.Append('0');
				if (isByHwMode)
					os.Append("|(1<<MCOI::LookupRegClassByHwMode)");
				if (operand.mDef.IsSubClassOf("PredicateOp"))
					os.Append("|(1<<MCOI::Predicate)");
				if (operand.mDef.IsSubClassOf("OptionalDefOperand"))
					os.Append("|(1<<MCOI::OptionalDef)");
				if (operand.mDef.IsSubClassOf("BranchTargetOperand"))
					os.Append("|(1<<MCOI::BranchTarget)");
				os.AppendF($", {operand.mOperandType}, ");
				switch (constraint)
				{
				case .None: os.Append('0');
				case .EarlyClobber: os.Append("MCOI_EARLY_CLOBBER");
				case .Tied(let other): os.AppendF($"MCOI_TIED_TO({other})");
				}
				os.Append(" },");
			}
		}
		return count;
	}

	/// The place of the list of the implicit uses and results of an instruction.
	int AddImplicitOperands(CodeGenInstruction instruction)
	{
		let text = scope String();
		void Add(List<Record> registers)
		{
			for (let reg in registers)
			{
				text.Append(' ');
				CodeGenTarget.AppendQualifiedName(text, reg);
				text.Append(',');
			}
		}
		Add(instruction.mImplicitUses);
		Add(instruction.mImplicitDefs);
		return mImplicitLists.Add(text, instruction.mImplicitUses.Count + instruction.mImplicitDefs.Count);
	}

	static bool HasFlag(CodeGenInstruction instruction, StringView field)
	{
		switch (field)
		{
		case "isBitcast": return instruction.mIsBitcast || instruction.mDef.GetBit(field);
		case "mayLoad": return instruction.mMayLoad ?? false;
		case "mayStore": return instruction.mMayStore ?? false;
		case "hasSideEffects": return instruction.mHasSideEffects ?? false;
		case "isPredicable": return instruction.mIsPredicable;
		case "hasOptionalDef": return instruction.mOperands.mHasOptionalDef;
		case "isVariadic": return instruction.mOperands.mIsVariadic;
		default: return instruction.mDef.GetBit(field);
		}
	}

	void EmitDescriptor(String os, CodeGenInstruction instruction, int number)
	{
		int OperandsUpTo(int count)
		{
			if (count == 0)
				return 0;
			let last = instruction.mOperands[count - 1];
			return last.mFirstMIOperand + last.mMIOperandCount;
		}
		let operands = scope String();
		let operandCount = AppendOperands(operands, instruction);
		os.AppendF($"    {{ {number},\t{OperandsUpTo(instruction.mOperands.Count)},\t{OperandsUpTo(instruction.mOperands.mDefCount)},\t{instruction.mDef.GetInt("Size")},\t");
		os.AppendF($"{mTarget.SchedModels.GetClassOf(instruction)},\t{instruction.mImplicitUses.Count},\t{instruction.mImplicitDefs.Count},\t");
		os.AppendF($"{mTarget.Name}OpInfoBase + {mOperandLists.Add(operands, operandCount)},\t{AddImplicitOperands(instruction)},\t0");
		let canRename = mTarget.mDef.GetInt("AllowRegisterRenaming") != 0;
		for (let flag in cFlags)
		{
			let isRenaming = (flag.mField == "hasExtraSrcRegAllocReq") || (flag.mField == "hasExtraDefRegAllocReq");
			if ((isRenaming && !canRename) || HasFlag(instruction, flag.mField))
				os.AppendF($"|(1ULL<<MCID::{flag.mName})");
		}
		let def = instruction.mDef;
		if (!(def.GetValueInit("TSFlags") is BitsInit))
			mRecords.mDiag.Fatal(def, "no TSFlags?");
		let flags = def.GetValueInit("TSFlags").ToIntInit();
		if (flags == null)
			mRecords.mDiag.Fatal(def, scope $"Invalid TSFlags bit in {def.Name}");
		os.AppendF($", 0x{(uint64)flags.mValue:x}ULL }},  // {def.Name}\n");
	}

	/// Appends one entry for each instruction, eight in a row.
	void EmitTable(String os, StringView declaration, delegate void(CodeGenInstruction instruction) appendEntry)
	{
		os.AppendF($"extern const {declaration}[] = {{");
		for (let instruction in mTarget.Instructions)
		{
			if (@instruction.Index % 8 == 0)
				os.Append("\n    ");
			appendEntry(instruction);
		}
		os.Append("\n};\n\n");
	}

	void EmitTables(String os)
	{
		let instructions = mTarget.Instructions;
		let name = mTarget.Name;
		let modes = mTarget.mModes;
		os.Append("#if defined(GET_INSTRINFO_MC_DESC) || defined(GET_INSTRINFO_CTOR_DTOR)\n\n");
		{
			let nameSpace = CodeScope.Namespace(os, "llvm");
			defer delete nameSpace;
			os.AppendF($$"""
				struct {{name}}InstrTable {
				  MCInstrDesc Insts[{{instructions.Count}}];
				  static_assert(alignof(MCInstrDesc) >= alignof(MCPhysReg), "Unwanted padding between Insts and ImplicitOps");
				  MCPhysReg ImplicitOps[{{Math.Max(mImplicitLists.mCount, 1)}}];
				  char Padding[sizeof(MCOperandInfo) - sizeof ImplicitOps % sizeof(MCOperandInfo)];
				  static_assert(alignof(MCInstrDesc) >= alignof(MCOperandInfo), "Unwanted padding between Insts and OperandInfo");
				  MCOperandInfo OperandInfo[{{mOperandLists.mCount}}];
				};
				""");
		}
		os.Append("\n#endif // defined(GET_INSTRINFO_MC_DESC) || defined(GET_INSTRINFO_CTOR_DTOR)\n\n");

		bool hasDeprecationFeatures = false, hasDeprecationInfos = false;
		for (let instruction in instructions)
		{
			hasDeprecationInfos |= instruction.mHasComplexDeprecationPredicate;
			hasDeprecationFeatures |= !instruction.mHasComplexDeprecationPredicate && !instruction.mDeprecatedReason.IsEmpty;
		}
		let classCount = mClassesByHwMode.Count;
		let classTable = scope $"{name}RegClassByHwModeTables";
		/// The arguments of InitMCInstrInfo that both callers have.
		void EmitInitArguments()
		{
			os.AppendF($"InitMCInstrInfo({name}Descs.Insts, {name}InstrNameIndices, {name}InstrNameData, ");
			if (hasDeprecationFeatures)
				os.AppendF($"{name}InstrDeprecationFeatures, ");
			else
				os.Append("nullptr, ");
			if (hasDeprecationInfos)
				os.AppendF($"{name}InstrComplexDeprecationInfos, ");
			else
				os.Append("nullptr, ");
			os.AppendF($"{instructions.Count}");
		}

		{
			let ifDef = CodeScope.IfDef(os, "GET_INSTRINFO_MC_DESC");
			defer delete ifDef;
			let nameSpace = CodeScope.Namespace(os, "llvm");
			defer delete nameSpace;
			os.AppendF($"static_assert((sizeof {name}InstrTable::ImplicitOps + sizeof {name}InstrTable::Padding) % sizeof(MCOperandInfo) == 0);\n");
			os.AppendF($"static constexpr unsigned {name}OpInfoBase = (sizeof {name}InstrTable::ImplicitOps + sizeof {name}InstrTable::Padding) / sizeof(MCOperandInfo);\n\n");
			os.AppendF($"extern const {name}InstrTable {name}Descs = {{\n  {{\n");
			let names = scope StringOffsetTable();
			for (int i = instructions.Count - 1; i >= 0; i--)
			{
				names.Add(instructions[i].Name);
				EmitDescriptor(os, Resolve(instructions[i]), i);
			}
			os.Append("  }, {\n");
			mImplicitLists.Emit(os);
			os.Append("  }, {\n    0\n  }, {\n");
			mOperandLists.Emit(os);
			os.Append("  }\n};\n\n");

			names.Layout();
			names.Emit(os, scope $"extern const char {name}InstrNameData[]");
			EmitTable(os, scope $"unsigned {name}InstrNameIndices", scope [&] (instruction) => os.AppendF($"{names.Get(instruction.Name)}U, "));
			if (hasDeprecationFeatures)
			{
				EmitTable(os, scope $"uint8_t {name}InstrDeprecationFeatures", scope [&] (instruction) =>
					{
						if (instruction.mHasComplexDeprecationPredicate || instruction.mDeprecatedReason.IsEmpty)
							os.Append("uint8_t(-1), ");
						else
							os.AppendF($"{mNamespace}::{instruction.mDeprecatedReason}, ");
					});
			}
			if (hasDeprecationInfos)
			{
				EmitTable(os, scope $"MCInstrInfo::ComplexDeprecationPredicate {name}InstrComplexDeprecationInfos", scope [&] (instruction) =>
					{
						if (instruction.mHasComplexDeprecationPredicate)
							os.AppendF($"&get{instruction.mDeprecatedReason}DeprecationInfo, ");
						else
							os.Append("nullptr, ");
					});
			}
			if (classCount > 0)
			{
				os.AppendF($"extern const int16_t {classTable}[{modes.Count}][{classCount}] = {{\n");
				for (int mode < modes.Count)
				{
					os.AppendF($"  {{ // {modes.GetName(mode)}\n");
					classes: for (let cls in mClassesByHwMode)
					{
						for (let item in modes.GetSelect(cls))
						{
							if (item.mode != mode)
								continue;
							let regClass = mTarget.RegBank.GetRegClass(item.object);
							os.AppendF($"    {regClass.mNamespace}{regClass.mNamespace.IsEmpty ? "" : "::"}{regClass.mName}RegClassID, // {cls.Name}\n");
							continue classes;
						}
						os.AppendF($"    -1, // Missing mode entry for {cls.Name}\n");
					}
					os.Append("  },\n");
				}
				os.Append("};\n\n");
			}
			os.AppendF($"static inline void Init{name}MCInstrInfo(MCInstrInfo *II) {{\n  II->");
			EmitInitArguments();
			if (classCount > 0)
				os.AppendF($", &{classTable}[0][0], {classCount}");
			else
				os.Append(", nullptr, 0");
			os.Append(");\n}\n\n");
		}

		{
			let ifDef = CodeScope.IfDef(os, "GET_INSTRINFO_HEADER");
			defer delete ifDef;
			{
				let nameSpace = CodeScope.Namespace(os, "llvm");
				defer delete nameSpace;
				os.AppendF($$"""
					struct {{name}}GenInstrInfo : public TargetInstrInfo {
					  explicit {{name}}GenInstrInfo(const TargetSubtargetInfo &STI, const TargetRegisterInfo &TRI, unsigned CFSetupOpcode = ~0u, unsigned CFDestroyOpcode = ~0u, unsigned CatchRetOpcode = ~0u, unsigned ReturnOpcode = ~0u);
					  ~{{name}}GenInstrInfo() override = default;
					};

					""");
				if (classCount > 0)
					os.AppendF($"extern const int16_t {classTable}[{modes.Count}][{classCount}];\n");
			}
			os.Append('\n');
			let nameSpace = CodeScope.Namespace(os, scope $"llvm::{mNamespace}");
			defer delete nameSpace;
			for (let operand in mRecords.GetAllDerivedDefinitions("Operand"))
			{
				if (operand.IsAnonymous)
					continue;
				let parts = operand.GetDag("MIOperandInfo");
				for (int i < parts.Count)
				{
					let part = OperandList.NameOf(parts, i);
					if (parts.ArgNames[i] != null)
						os.AppendF($"constexpr unsigned SUBOP_{operand.Name}_{part} = {i};\n");
				}
			}
		}

		{
			let ifDef = CodeScope.IfDef(os, "GET_INSTRINFO_HELPER_DECLS");
			defer delete ifDef;
			for (let predicate in mRecords.GetAllDerivedDefinitions("TIIPredicate"))
				os.AppendF($"static bool {predicate.GetString("FunctionName")}(const MachineInstr &MI);\n");
		}
		{
			let ifDef = CodeScope.IfDef(os, "GET_INSTRINFO_HELPERS");
			defer delete ifDef;
			EmitPredicates(os, scope $"{name}InstrInfo::", "MachineInstr", false);
		}

		let ifDef = CodeScope.IfDef(os, "GET_INSTRINFO_CTOR_DTOR");
		defer delete ifDef;
		let nameSpace = CodeScope.Namespace(os, "llvm");
		defer delete nameSpace;
		os.AppendF($"extern const {name}InstrTable {name}Descs;\nextern const unsigned {name}InstrNameIndices[];\nextern const char {name}InstrNameData[];\n");
		if (hasDeprecationFeatures)
			os.AppendF($"extern const uint8_t {name}InstrDeprecationFeatures[];\n");
		if (hasDeprecationInfos)
			os.AppendF($"extern const MCInstrInfo::ComplexDeprecationPredicate {name}InstrComplexDeprecationInfos[];\n");
		os.AppendF($"{name}GenInstrInfo::{name}GenInstrInfo(const TargetSubtargetInfo &STI, const TargetRegisterInfo &TRI, unsigned CFSetupOpcode, unsigned CFDestroyOpcode, unsigned CatchRetOpcode, unsigned ReturnOpcode)\n");
		os.Append("  : TargetInstrInfo(TRI, CFSetupOpcode, CFDestroyOpcode, CatchRetOpcode, ReturnOpcode");
		if (classCount > 0)
			os.AppendF($", {classTable}[STI.getHwMode(MCSubtargetInfo::HwMode_RegInfo)]");
		os.Append(") {\n  ");
		EmitInitArguments();
		if (classCount > 0)
			os.AppendF($", &{classTable}[0][0], {classCount}");
		os.Append(");\n}\n");
	}

	/// Appends the functions for the TIIPredicate records.
	void EmitPredicates(String os, StringView prefix, StringView type, bool isForMC)
	{
		let expander = scope PredicateExpander(mTarget.Name);
		expander.mIsForMC = isForMC;
		for (let predicate in mRecords.GetAllDerivedDefinitions("TIIPredicate"))
		{
			os.AppendF($"bool {prefix}{predicate.GetString("FunctionName")}(const {type} &MI) {{\n");
			expander.AppendIndent(os);
			expander.ExpandStatement(os, predicate.GetDef("Body"));
			os.Append("\n}\n\n");
		}
	}

	void EmitMCHelpers(String os)
	{
		{
			let ifDef = CodeScope.IfDef(os, "GET_INSTRINFO_MC_HELPER_DECLS");
			defer delete ifDef;
			let nameSpace = CodeScope.Namespace(os, "llvm");
			defer delete nameSpace;
			os.Append("class MCInst;\nclass FeatureBitset;\n\n");
			let inner = CodeScope.Namespace(os, scope $"{mTarget.Name}_MC");
			defer delete inner;
			for (let predicate in mRecords.GetAllDerivedDefinitions("TIIPredicate"))
				os.AppendF($"bool {predicate.GetString("FunctionName")}(const MCInst &MI);\n");
			os.Append("void verifyInstructionPredicates(unsigned Opcode, const FeatureBitset &Features);\n");
		}
		let ifDef = CodeScope.IfDef(os, "GET_INSTRINFO_MC_HELPERS");
		defer delete ifDef;
		let nameSpace = CodeScope.Namespace(os, scope $"llvm::{mTarget.Name}_MC");
		defer delete nameSpace;
		EmitPredicates(os, "", "MCInst", true);
	}

	/// Appends the types of the operands. Only BOLT uses them, for X86.
	void EmitOperandTypes(String os)
	{
		if (mNamespace != "X86")
			return;
		int typeCount = 0;
		{
			let ifDef = CodeScope.IfDef(os, "GET_INSTRINFO_OPERAND_TYPES_ENUM");
			defer delete ifDef;
			let nameSpace = CodeScope.Namespace(os, scope $"llvm::{mNamespace}::OpTypes");
			defer delete nameSpace;
			os.Append("enum OperandType {\n");
			for (let cls in StringView[?]("Operand", "RegisterOperand", "RegisterClass"))
			{
				for (let def in mRecords.GetAllDerivedDefinitions(cls))
				{
					if (!def.IsAnonymous)
						os.AppendF($"  {def.Name} = {typeCount},\n");
					typeCount++;
				}
			}
			os.Append("  OPERAND_TYPE_LIST_END\n};\n");
		}

		{
			let ifDef = CodeScope.IfDef(os, "GET_INSTRINFO_OPERAND_TYPE");
			defer delete ifDef;
			let nameSpace = CodeScope.Namespace(os, scope $"llvm::{mNamespace}");
			defer delete nameSpace;
			os.Append("LLVM_READONLY\nstatic int getOperandType(uint16_t Opcode, uint16_t OpIdx) {\n");
			let instructions = mTarget.Instructions;
			let offsets = scope List<int>();
			let operands = scope List<Record>();
			for (let instruction in instructions)
			{
				offsets.Add(operands.Count);
				for (let operand in instruction.mOperands.mItems)
				{
					let parts = operand.mMIOperandInfo;
					if (!sExpandOperands || (parts == null) || (parts.Count == 0))
						operands.Add(operand.mDef);
					else
					{
						for (let part in parts.Args)
							operands.Add(((DefInit)part).mDef);
					}
				}
			}
			os.AppendF($"  static constexpr {CodeGenTypes.GetMinimalType((.)operands.Count)} Offsets[] = {{\n");
			for (let offset in offsets)
				os.AppendF($"    {offset}, // {instructions[@offset.Index].Name}\n");
			os.Append("  };\n\n  using namespace OpTypes;\n  static");
			os.AppendF($" constexpr {(typeCount <= 127) ? "int8_t" : "int16_t"} OpcodeOperandTypes[] = {{");
			offsets.Add(operands.Count);
			int current = 0;
			for (let operand in operands)
			{
				// Each instruction has its own line. Those without operands share the next one.
				if (@operand.Index == offsets[current])
				{
					os.AppendF($"\n    /* {instructions[current].Name} */\n    ");
					while (offsets[++current] == @operand.Index)
						os.AppendF($"/* {instructions[current].Name} */\n    ");
				}
				let isKnown = operand.IsSubClassOf("Operand") || operand.IsSubClassOf("RegisterOperand") || operand.IsSubClassOf("RegisterClass");
				os.AppendF($"{(isKnown && !operand.IsAnonymous) ? operand.Name : "-1"}, ");
			}
			os.Append("\n  };\n  return OpcodeOperandTypes[Offsets[Opcode] + OpIdx];\n}\n");
		}

		let ifDef = CodeScope.IfDef(os, "GET_INSTRINFO_MEM_OPERAND_SIZE");
		defer delete ifDef;
		let nameSpace = CodeScope.Namespace(os, scope $"llvm::{mNamespace}");
		defer delete nameSpace;
		os.Append("LLVM_READONLY\nstatic int getMemOperandSize(int OpType) {\n  switch (OpType) {\n  default: return 0;\n");
		let bySize = scope List<(int size, StringView name)>();
		for (let def in mRecords.GetAllDerivedDefinitions("Operand"))
		{
			if (def.IsSubClassOf("X86MemOperand") && (def.GetInt("Size") != 0))
				bySize.Add((def.GetInt("Size"), def.Name));
		}
		StableSort.Sort(bySize, scope (a, b) => a.size <=> b.size);
		for (let entry in bySize)
		{
			os.AppendF($"  case OpTypes::{entry.name}:\n");
			if ((@entry.Index + 1 == bySize.Count) || (bySize[@entry.Index + 1].size != entry.size))
				os.AppendF($"    return {entry.size};\n\n");
		}
		os.Append("  }\n}\n");
	}

	/// Appends functions that tell how many operands of the machine instruction an operand stands for.
	void EmitLogicalOperandSizes(String os)
	{
		let rows = scope List<List<int>>();
		let instructionsOfRow = scope List<List<CodeGenInstruction>>();
		defer
		{
			ClearAndDeleteItems!(rows);
			ClearAndDeleteItems!(instructionsOfRow);
		}
		int width = 0;
		for (int i = TargetOpcodes.cNames.Count; i < mTarget.Instructions.Count; i++)
		{
			let instruction = mTarget.Instructions[i];
			if (!instruction.mDef.GetBit("UseLogicalOperandMappings"))
				continue;
			let sizes = scope List<int>();
			for (let operand in instruction.mOperands.mItems)
				sizes.Add(Math.Max(operand.mMIOperandInfo?.Count ?? 0, 1));
			width = Math.Max(width, sizes.Count);
			int row = 0;
			while ((row < rows.Count) && !IndexSet.IsSame(rows[row], sizes))
				row++;
			if (row == rows.Count)
			{
				rows.Add(new .(sizes.GetEnumerator()));
				instructionsOfRow.Add(new .());
			}
			instructionsOfRow[row].Add(instruction);
		}

		let ifDef = CodeScope.IfDef(os, "GET_INSTRINFO_LOGICAL_OPERAND_SIZE_MAP");
		defer delete ifDef;
		let nameSpace = CodeScope.Namespace(os, scope $"llvm::{mTarget.Name}");
		defer delete nameSpace;
		os.Append("LLVM_READONLY static unsigned\ngetLogicalOperandSize(uint16_t Opcode, uint16_t LogicalOpIdx) {\n");
		if (rows.IsEmpty)
			os.Append("  return LogicalOpIdx;\n");
		else
		{
			os.AppendF($"  static const unsigned SizeMap[][{width}] = {{\n");
			for (let row in rows)
			{
				os.Append("   {");
				for (int i < width)
					os.AppendF($"{(i < row.Count) ? row[i] : 0}, ");
				os.Append("}, \n");
			}
			os.Append("  };\n  switch (Opcode) {\n  default: return LogicalOpIdx;\n");
			for (let list in instructionsOfRow)
			{
				for (let instruction in list)
					os.AppendF($"  case {mTarget.Name}::{instruction.Name}:\n");
				os.AppendF($"    return SizeMap[{@list.Index}][LogicalOpIdx];\n");
			}
			os.Append("  }\n");
		}
		os.Append("""
			}
			LLVM_READONLY static inline unsigned
			getLogicalOperandIdx(uint16_t Opcode, uint16_t LogicalOpIdx) {
			  auto S = 0U;
			  for (auto i = 0U; i < LogicalOpIdx; ++i)
			    S += getLogicalOperandSize(Opcode, i);
			  return S;
			}

			""");
	}
}
