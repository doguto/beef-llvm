// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/SubtargetEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the features, processors and scheduling models of a target.
class SubtargetEmitter : TargetFeaturesEmitter
{
	CodeGenTarget mTarget ~ delete _;
	CodeGenSchedModels mModels;
	int mNameCount;
	int mFeatureCount;
	int mProcessorCount;

	public this(RecordKeeper records) : base(records)
	{
		mTarget = new .(records);
		mModels = mTarget.SchedModels;
	}

	/// AArch64 has aliases for its processors.
	bool IsAArch64 => mTargetName == "AArch64";

	public override void Run(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "Subtarget Enumeration Source Fragment");
		void EmitSection(StringView macro, StringView nameSpace, delegate void() emit, StringView start = "", bool undefAtEnd = false)
		{
			let ifDef = CodeScope.IfDef(os, macro, undefAtEnd);
			os.Append(start);
			let inner = CodeScope.Namespace(os, nameSpace);
			emit();
			delete inner;
			delete ifDef;
		}
		EmitSection("GET_SUBTARGETINFO_ENUM", "llvm", scope () => EmitEnumeration(os));
		EmitSection("GET_SUBTARGETINFO_MACRO", "", scope () => EmitMacroCalls(os), "", true);
		EmitSection("GET_SUBTARGETINFO_MC_DESC", "llvm", scope () => EmitMCDesc(os), IsAArch64 ? "#include \"llvm/TargetParser/AArch64TargetParser.h\"\n\n" : "");
		EmitSection("GET_SUBTARGETINFO_TARGET_DESC", "", scope () => EmitTargetDesc(os));
		EmitSection("GET_SUBTARGETINFO_HEADER", "llvm", scope () => EmitHeader(os));
		EmitSection("GET_SUBTARGETINFO_CTOR", "llvm", scope () => EmitConstructor(os), "#include \"llvm/CodeGen/TargetSchedule.h\"\n\n");

		let expander = scope STIPredicateExpander(mTargetName, 0);
		expander.mIsForMC = true;
		EmitSection("GET_STIPREDICATE_DECLS_FOR_MC_ANALYSIS", "", scope () => EmitSTIPredicates(os, expander));
		expander.mWritesDefinitions = true;
		expander.mClassPrefix = scope $"{mTargetName}MCInstrAnalysis";
		EmitSection("GET_STIPREDICATE_DEFS_FOR_MC_ANALYSIS", "", scope () => EmitSTIPredicates(os, expander));
	}

	void EmitSTIPredicates(String os, STIPredicateExpander expander)
	{
		for (let fn in mModels.mSTIPredicates)
			expander.Expand(os, fn);
	}

	/// Calls a macro for each feature that sets a bool.
	void EmitMacroCalls(String os)
	{
		let features = scope List<Record>();
		features.AddRange(mRecords.GetAllDerivedDefinitions("SubtargetFeature"));
		UnstableSort.Sort(features, scope (a, b) => Record.CompareNames(a.GetString("FieldName"), b.GetString("FieldName")));
		for (let feature in features)
		{
			let field = feature.GetString("FieldName");
			let value = feature.GetString("Value");
			if (((value != "false") && (value != "true")) || field.Contains('['))
				continue;
			let getter = scope String(field);
			if (!getter.IsEmpty)
				getter[0] = getter[0].ToLower;
			os.AppendF($"GET_SUBTARGETINFO_MACRO({field}, {(value == "false") ? "true" : "false"}, {getter})\n");
		}
	}

	// The tables

	void EmitFeatures(String os)
	{
		let features = GetNamedFeatures(.. scope .());
		if (features.IsEmpty)
			return;
		CodeGenSchedModels.SortAndCheckNames(features, "Feature");
		os.AppendF($"// Sorted (by key) array of values for CPU features.\nextern const llvm::SubtargetFeatureKV {mTargetName}FeatureKV[] = {{\n");
		for (let feature in features)
		{
			os.AppendF($"  {{ \"{feature.GetString("Name")}\", \"{feature.GetString("Desc")}\", {mTargetName}::{feature.Name}, ");
			EmitFeatureMask(os, feature.GetListOfDefs("Implies", .. scope .()));
			os.Append(" },\n");
		}
		os.Append("};\n");
		mFeatureCount = features.Count;
	}

	/// Warns about features that a processor lists twice.
	void CheckFeatures(StringView name, List<Record> features, List<Record> tuneFeatures)
	{
		let diag = mRecords.mDiag;
		let set = scope HashSet<Record>(), tuneSet = scope HashSet<Record>();
		for (let feature in features)
		{
			if (!set.Add(feature))
				diag.Warning(scope $"Processor {name} contains duplicate feature '{feature.GetString("Name")}'");
		}
		for (let feature in tuneFeatures)
		{
			if (!tuneSet.Add(feature))
				diag.Warning(scope $"Processor {name} contains duplicate tune feature '{feature.GetString("Name")}'");
			if (set.Contains(feature))
				diag.Warning(scope $"Processor {name} has '{feature.GetString("Name")}' in both feature and tune feature sets");
		}
	}

	void EmitProcessors(String os)
	{
		let processors = GetProcessors(.. scope .());
		os.AppendF($"// Sorted (by key) array of values for CPU subtype.\nextern const llvm::SubtargetSubTypeKV {mTargetName}SubTypeKV[] = {{\n");
		for (let processor in processors)
		{
			let name = processor.GetString("Name");
			let features = processor.GetListOfDefs("Features", .. scope .()), tuneFeatures = processor.GetListOfDefs("TuneFeatures", .. scope .());
			CheckFeatures(name, features, tuneFeatures);
			os.AppendF($" {{ \"{name}\", ");
			EmitFeatureMask(os, features);
			os.Append(", ");
			EmitFeatureMask(os, tuneFeatures);
			os.AppendF($", &{mModels.GetModelForProcessor(processor).mName} }},\n");
		}
		os.Append("};\n");
		mProcessorCount = processors.Count;
	}

	void EmitProcessorNames(String os)
	{
		let names = scope List<StringView>();
		for (let def in mRecords.GetAllDerivedDefinitions("Processor"))
			names.Add(def.GetString("Name"));
		for (let def in mRecords.GetAllDerivedDefinitionsIfDefined("ProcessorAlias"))
			names.Add(def.GetString("Name"));
		names.Sort(scope => Record.CompareNames);
		os.AppendF($"// Sorted array of names of CPU subtypes, including aliases.\nextern const llvm::StringRef {mTargetName}Names[] = {{\n");
		for (let name in names)
			os.AppendF($"{(@name.Index == 0) ? "" : ",\n"}\"{name}\"");
		os.Append("};\n");
		mNameCount = names.Count;
	}

	/// The tables that the constructors of the base classes take.
	void AppendSchedTables(String os, int indent)
	{
		let name = mTargetName;
		os.Append('\n');
		os.Append(' ', indent);
		os.AppendF($"{name}WriteProcResTable, {name}WriteLatencyTable, {name}ReadAdvanceTable, \n");
		os.Append(' ', indent);
		if (mModels.HasItineraries)
			os.AppendF($"{name}Stages, {name}OperandCycles, {name}ForwardingPaths");
		else
			os.Append("nullptr, nullptr, nullptr");
	}

	void EmitMCDesc(String os)
	{
		let name = mTargetName;
		EmitFeatures(os);
		os.Append('\n');
		scope SubtargetSchedEmitter(mRecords, name, mModels).Run(os);
		os.Append('\n');
		EmitProcessors(os);
		os.Append('\n');
		EmitProcessorNames(os);
		os.Append('\n');

		{
			let nameSpace = CodeScope.Namespace(os, scope $"{name}_MC");
			os.Append("unsigned resolveVariantSchedClassImpl(unsigned SchedClass,\n    const MCInst *MI, const MCInstrInfo *MCII, const MCSubtargetInfo &STI, unsigned CPUID) {\n");
			scope SubtargetVariantEmitter(name, mModels, true).Run(os);
			os.Append("}\n");
			delete nameSpace;
		}
		os.AppendF($"struct {name}GenMCSubtargetInfo : public MCSubtargetInfo {{\n  {name}GenMCSubtargetInfo(const Triple &TT,\n");
		os.Append("""
			    StringRef CPU, StringRef TuneCPU, StringRef FS,
			    ArrayRef<StringRef> PN,
			    ArrayRef<SubtargetFeatureKV> PF,
			    ArrayRef<SubtargetSubTypeKV> PD,
			    const MCWriteProcResEntry *WPR,
			    const MCWriteLatencyEntry *WL,
			    const MCReadAdvanceEntry *RA, const InstrStage *IS,
			    const unsigned *OC, const unsigned *FP) :
			      MCSubtargetInfo(TT, CPU, TuneCPU, FS, PN, PF, PD,
			                      WPR, WL, RA, IS, OC, FP) { }

			  unsigned resolveVariantSchedClass(unsigned SchedClass,
			      const MCInst *MI, const MCInstrInfo *MCII,
			      unsigned CPUID) const override {

			""");
		os.AppendF($"    return {name}_MC::resolveVariantSchedClassImpl(SchedClass, MI, MCII, *this, CPUID);\n  }}\n");
		if (mTarget.mModes.Count > 1)
			os.Append(cHwModeMethods);
		if (IsAArch64)
			os.Append("  bool isCPUStringValid(StringRef CPU) const override {\n    CPU = AArch64::resolveCPUAlias(CPU);\n    return MCSubtargetInfo::isCPUStringValid(CPU);\n  }\n");
		os.Append("};\n");
		EmitHwModes(os, scope $"{name}GenMCSubtargetInfo", true);

		os.AppendF($"\nstatic inline MCSubtargetInfo *create{name}MCSubtargetInfoImpl(const Triple &TT, StringRef CPU, StringRef TuneCPU, StringRef FS) {{\n");
		if (IsAArch64)
			os.Append("  CPU = AArch64::resolveCPUAlias(CPU);\n  TuneCPU = AArch64::resolveCPUAlias(TuneCPU);\n");
		os.AppendF($"  return new {name}GenMCSubtargetInfo(TT, CPU, TuneCPU, FS, ");
		void AppendTable(int count, StringView table)
		{
			if (count > 0)
				os.AppendF($"{name}{table}, ");
			else
				os.Append("{}, ");
		}
		AppendTable(mNameCount, "Names");
		AppendTable(mFeatureCount, "FeatureKV");
		AppendTable(mProcessorCount, "SubTypeKV");
		AppendSchedTables(os, 22);
		os.Append(");\n}\n\n");
	}

	const String cHwModeMethods = "  unsigned getHwModeSet() const override;\n  unsigned getHwMode(enum HwModeType type = HwMode_Default) const override;\n";

	void EmitTargetDesc(String os)
	{
		os.Append("#include \"llvm/ADT/BitmaskEnum.h\"\n#include \"llvm/Support/Debug.h\"\n#include \"llvm/Support/raw_ostream.h\"\n\n");
		if (IsAArch64)
			os.Append("#include \"llvm/TargetParser/AArch64TargetParser.h\"\n\n");
		os.AppendF($"// ParseSubtargetFeatures - Parses features string setting specified\n// subtarget options.\nvoid llvm::{mTargetName}Subtarget::ParseSubtargetFeatures(StringRef CPU, StringRef TuneCPU, StringRef FS) {{\n");
		os.Append("""
			  LLVM_DEBUG(dbgs() << "\\nFeatures:" << FS);
			  LLVM_DEBUG(dbgs() << "\\nCPU:" << CPU);
			  LLVM_DEBUG(dbgs() << "\\nTuneCPU:" << TuneCPU << "\\n\\n");

			""");
		let features = mRecords.GetAllDerivedDefinitions("SubtargetFeature");
		if (features.IsEmpty)
		{
			os.Append("}\n");
			return;
		}
		if (IsAArch64)
			os.Append("  CPU = AArch64::resolveCPUAlias(CPU);\n  TuneCPU = AArch64::resolveCPUAlias(TuneCPU);\n");
		os.Append("  InitMCProcessorInfo(CPU, TuneCPU, FS);\n  const FeatureBitset &Bits = getFeatureBits();\n");
		for (let feature in features)
		{
			let field = feature.GetString("FieldName"), value = feature.GetString("Value");
			os.AppendF($"  if (Bits[{mTargetName}::{feature.Name}]");
			if ((value != "true") && (value != "false"))
				os.AppendF($" && {field} < {value}");
			os.AppendF($") {field} = {value};\n");
		}
		os.Append("}\n");
	}

	void EmitHeader(String os)
	{
		let name = mTargetName;
		os.Append("class DFAPacketizer;\n");
		{
			let nameSpace = CodeScope.Namespace(os, scope $"{name}_MC");
			os.Append("unsigned resolveVariantSchedClassImpl(unsigned SchedClass, const MCInst *MI, const MCInstrInfo *MCII, const MCSubtargetInfo &STI, unsigned CPUID);\n");
			delete nameSpace;
		}
		os.AppendF($"struct {name}GenSubtargetInfo : public TargetSubtargetInfo {{\n  explicit {name}GenSubtargetInfo(const Triple &TT, StringRef CPU, StringRef TuneCPU, StringRef FS);\n");
		os.Append("""
			public:
			  unsigned resolveSchedClass(unsigned SchedClass,  const MachineInstr *DefMI, const TargetSchedModel *SchedModel) const override;
			  unsigned resolveVariantSchedClass(unsigned SchedClass, const MCInst *MI, const MCInstrInfo *MCII, unsigned CPUID) const override;
			  DFAPacketizer *createDFAPacketizer(const InstrItineraryData *IID) const;

			""");
		let modes = mTarget.mModes;
		if (modes.Count > 1)
		{
			os.AppendF($"  enum class {name}HwModeBits : unsigned {{\n");
			for (int i < modes.Count)
			{
				os.AppendF($"    {modes.GetName(i)} = ");
				if (i == 0)
					os.Append("0,\n");
				else
					os.AppendF($"(1 << {i - 1}),\n");
			}
			os.AppendF($"\n    LLVM_MARK_AS_BITMASK_ENUM(/*LargestValue=*/{modes.GetName(modes.Count - 1)}),\n  }};\n{cHwModeMethods}");
		}
		if (!mTarget.mMacroFusions.IsEmpty)
			os.Append("  std::vector<MacroFusionPredTy> getMacroFusions() const override;\n");
		let expander = scope STIPredicateExpander(name);
		expander.mIsByRef = false;
		EmitSTIPredicates(os, expander);
		os.Append("};\n");
	}

	void EmitConstructor(String os)
	{
		let name = mTargetName;
		void AppendExtern(StringView type, StringView table) => os.AppendF($"extern const {type} {name}{table}[];\n");
		AppendExtern("llvm::StringRef", "Names");
		AppendExtern("llvm::SubtargetFeatureKV", "FeatureKV");
		AppendExtern("llvm::SubtargetSubTypeKV", "SubTypeKV");
		AppendExtern("llvm::MCWriteProcResEntry", "WriteProcResTable");
		AppendExtern("llvm::MCWriteLatencyEntry", "WriteLatencyTable");
		AppendExtern("llvm::MCReadAdvanceEntry", "ReadAdvanceTable");
		if (mModels.HasItineraries)
		{
			AppendExtern("llvm::InstrStage", "Stages");
			AppendExtern("unsigned", "OperandCycles");
			AppendExtern("unsigned", "ForwardingPaths");
		}
		let className = scope $"{name}GenSubtargetInfo";
		os.AppendF($"{className}::{className}(const Triple &TT, StringRef CPU, StringRef TuneCPU, StringRef FS)\n");
		if (IsAArch64)
			os.Append("  : TargetSubtargetInfo(TT, AArch64::resolveCPUAlias(CPU),\n                        AArch64::resolveCPUAlias(TuneCPU), FS, ");
		else
			os.Append("  : TargetSubtargetInfo(TT, CPU, TuneCPU, FS, ");
		void AppendTable(int count, StringView table)
		{
			if (count > 0)
				os.AppendF($"ArrayRef({name}{table}, {count}), ");
			else
				os.Append("{}, ");
		}
		AppendTable(mNameCount, "Names");
		AppendTable(mFeatureCount, "FeatureKV");
		AppendTable(mProcessorCount, "SubTypeKV");
		AppendSchedTables(os, 24);
		os.Append(") {}\n\n");

		os.AppendF($"unsigned {className}\n::resolveSchedClass(unsigned SchedClass, const MachineInstr *MI, const TargetSchedModel *SchedModel) const {{\n");
		for (let def in mRecords.GetAllDerivedDefinitions("PredicateProlog"))
			os.AppendF($"{def.GetString("Code")}\n");
		scope SubtargetVariantEmitter(name, mModels, false).Run(os);
		os.AppendF($"}} // {className}::resolveSchedClass\n\n");
		os.AppendF($"unsigned {className}\n::resolveVariantSchedClass(unsigned SchedClass, const MCInst *MI, const MCInstrInfo *MCII, unsigned CPUID) const {{\n");
		os.AppendF($"  return {name}_MC::resolveVariantSchedClassImpl(SchedClass, MI, MCII, *this, CPUID);\n}} // {className}::resolveVariantSchedClass\n\n");
		let expander = scope STIPredicateExpander(name, 0);
		expander.mClassPrefix = className;
		expander.mWritesDefinitions = true;
		expander.mIsByRef = false;
		EmitSTIPredicates(os, expander);

		EmitHwModes(os, className, false);
		if (mTarget.mMacroFusions.IsEmpty)
			return;
		os.AppendF($"std::vector<MacroFusionPredTy> {className}::getMacroFusions() const {{\n  std::vector<MacroFusionPredTy> Fusions;\n");
		for (let fusion in mTarget.mMacroFusions)
			os.AppendF($"  if (hasFeature({name}::{fusion.Name})) Fusions.push_back(llvm::is{fusion.Name});\n");
		os.Append("  return Fusions;\n}\n");
	}

	/// Appends the functions that tell which hardware modes are on.
	void EmitHwModes(String os, StringView className, bool isForMC)
	{
		let modes = mTarget.mModes;
		if (modes.Count == 1)
			return;
		// The modes that matter for each kind of object, as sets of bits.
		int valueTypes = 0, registers = 0, encodings = 0;
		for (let rec in modes.mSelectRecords)
		{
			for (let (mode, object) in modes.GetSelect(rec))
			{
				if (mode == 0)
					continue;
				let bit = (int)1 << (mode - 1);
				if (object.IsSubClassOf("ValueType"))
					valueTypes |= bit;
				else if (object.IsSubClassOf("RegInfo") || object.IsSubClassOf("SubRegRange") || object.IsSubClassOf("RegisterClassLike"))
					registers |= bit;
				else if (object.IsSubClassOf("InstructionEncoding"))
					encodings |= bit;
			}
		}

		os.AppendF($"unsigned {className}::getHwModeSet() const {{\n");
		if (isForMC)
			os.Append("  [[maybe_unused]] const FeatureBitset &FB = getFeatureBits();\n");
		else
		{
			let prologs = mRecords.GetAllDerivedDefinitions("HwModePredicateProlog");
			for (let def in prologs)
				os.AppendF($"{def.GetString("Code")}\n");
			if (prologs.IsEmpty)
				os.AppendF($"  [[maybe_unused]] const auto *Subtarget =\n      static_cast<const {mTargetName}Subtarget *>(this);\n");
		}
		os.Append("  // Collect HwModes and store them as a bit set.\n  unsigned Modes = 0;\n");
		for (let mode in modes.mModes)
		{
			os.Append("  if (");
			let predicates = mode.GetListOfDefs("Predicates", .. scope .());
			if (isForMC)
				SubtargetFeatureInfo.EmitMCPredicateCheck(os, mTargetName, predicates);
			else
				SubtargetFeatureInfo.EmitPredicateCheck(os, predicates);
			os.AppendF($") Modes |= (1 << {@mode.Index});\n");
		}
		os.Append("  return Modes;\n}\n");

		os.AppendF($"unsigned {className}::getHwMode(enum HwModeType type) const {{\n  unsigned Modes = getHwModeSet();\n\n  if (!Modes)\n    return Modes;\n\n");
		os.Append("  switch (type) {\n  case HwMode_Default:\n    return llvm::countr_zero(Modes) + 1;\n");
		void EmitCase(StringView kind, int set)
		{
			os.AppendF($"  case HwMode_{kind}:\n    Modes &= {set};\n    if (!Modes)\n      return Modes;\n");
			os.AppendF($"    if (!llvm::has_single_bit<unsigned>(Modes))\n      llvm_unreachable(\"Two or more HwModes for {kind} were found!\");\n    return llvm::countr_zero(Modes) + 1;\n");
		}
		EmitCase("ValueType", valueTypes);
		EmitCase("RegInfo", registers);
		EmitCase("EncodingInfo", encodings);
		os.Append("  }\n  llvm_unreachable(\"unexpected HwModeType\");\n  return 0; // should not get here\n}\n");
	}
}
