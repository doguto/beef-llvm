// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Basic/ARMTargetDefEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the architectures, extensions and processors of ARM and AArch64.
class ARMTargetDefEmitter
{
	RecordKeeper mRecords;
	/// Sorted by name.
	List<Record> mExtensions = new .() ~ delete _;

	public this(RecordKeeper records)
	{
		mRecords = records;
		mExtensions.AddRange(records.GetAllDerivedDefinitions("Extension"));
		StableSort.Sort(mExtensions, scope (a, b) => a.GetString("Name") <=> b.GetString("Name"));
	}

	/// Appends the name of an extension in the enumeration.
	static void AppendKind(String strBuffer, Record extensionDef) => strBuffer.Append(scope String(extensionDef.GetString("ArchExtKindSpelling"))..ToUpper());

	/// Emits a macro call for each value that features set a field to.
	void EmitFieldValues(String os, StringView field, StringView macro)
	{
		os.AppendF($"#ifndef {macro}\n#define {macro}(ENUM)\n#endif\n\n");
		let values = scope List<StringView>();
		let order = scope StringMapOrder();
		for (let feature in mRecords.GetAllDerivedDefinitions("SubtargetFeature"))
		{
			let value = feature.GetString("Value");
			if ((feature.GetString("FieldName") != field) || values.Contains(value))
				continue;
			values.Add(value);
			order.Add(value);
		}
		for (let index in order.GetOrder(.. scope .()))
			os.AppendF($"{macro}({values[index]})\n");
		os.AppendF($"\n#undef {macro}\n\n");
	}

	static void EndSection(String os, StringView name) => os.AppendF($"#undef {name}\n#endif // {name}\n");

	void EmitExtensions(String os)
	{
		os.Append("#ifdef EMIT_ARCHEXTKIND_ENUM\nenum ArchExtKind : unsigned {\n");
		for (let def in mExtensions)
			os.AppendF($"  {AppendKind(.. scope .(), def)},\n");
		os.Append("  AEK_NUM_EXTENSIONS\n};\n");
		EndSection(os, "EMIT_ARCHEXTKIND_ENUM");

		os.Append("#ifdef EMIT_EXTENSIONS\ninline constexpr ExtensionInfo Extensions[] = {\n");
		for (let def in mExtensions)
		{
			os.AppendF($"  {{\"{def.GetString("UserVisibleName")}\", ");
			let alias = def.GetString("UserVisibleAlias");
			if (alias.IsEmpty)
				os.Append("{}");
			else
				os.AppendF($"\"{alias}\"");
			let name = def.GetString("Name");
			os.AppendF($", AArch64::{AppendKind(.. scope .(), def)}, \"{def.GetString("ArchFeatureName")}\", \"{def.GetString("Desc")}\", \"+{name}\", \"-{name}\"}},\n");
		}
		os.Append("};\n");
		EndSection(os, "EMIT_EXTENSIONS");
		os.Append('\n');
	}

	/// Emits what function multiversioning can select by.
	void EmitVersions(String os)
	{
		// The last one with a name counts.
		let extensions = scope Dictionary<StringView, Record>();
		for (let def in mExtensions)
		{
			let name = def.GetString("UserVisibleName");
			extensions[name.IsEmpty ? def.GetString("Name") : name] = def;
		}
		let versions = mRecords.GetAllDerivedDefinitionsIfDefined("FMVExtension");
		os.Append("#ifdef EMIT_FMV_INFO\nconst std::vector<llvm::AArch64::FMVInfo>& llvm::AArch64::getFMVInfo() {\n  static std::vector<FMVInfo> I;\n  if(I.size()) return I;\n");
		os.AppendF($"  I.reserve({versions.Length});\n");
		for (let def in versions)
		{
			extensions.TryGetValue(def.GetString("BackendFeature"), let feature);
			let bit = (feature != null) ? def.GetString("FeatureBit") : "std::nullopt";
			let kind = scope String("std::nullopt");
			if (feature != null)
				AppendKind(kind..Clear(), feature);
			os.AppendF($"  I.emplace_back(\"{def.GetString("Name")}\", {bit}, {def.GetString("PriorityBit")}, {kind});\n");
		}
		os.Append("  return I;\n}\n");
		EndSection(os, "EMIT_FMV_INFO");
		os.Append('\n');
	}

	void EmitDependencies(String os)
	{
		os.Append("#ifdef EMIT_EXTENSION_DEPENDENCIES\ninline constexpr ExtensionDependency ExtensionDependencies[] = {\n");
		for (let later in mExtensions)
		{
			for (let earlier in later.GetListOfDefs("Implies", .. scope .()))
			{
				if ((earlier.GetValue("ArchExtKindSpelling") != null) && !earlier.IsUnset("ArchExtKindSpelling"))
					os.AppendF($"  {{{AppendKind(.. scope .(), earlier)}, {AppendKind(.. scope .(), later)}}},\n");
			}
		}
		// The feature between these two is not an extension.
		os.Append("  {AEK_RCPC, AEK_RCPC3},\n};\n");
		EndSection(os, "EMIT_EXTENSION_DEPENDENCIES");
		os.Append('\n');
	}

	/// Appends the name of the object for an architecture.
	static void AppendArchitecture(String strBuffer, Record def)
	{
		strBuffer.AppendF($"ARMV{def.GetInt("Major")}");
		if (def.GetInt("Minor") != 0)
			strBuffer.AppendF($"_{def.GetInt("Minor")}");
		strBuffer.Append(scope String(def.GetString("Profile"))..ToUpper());
	}

	void EmitArchitectures(String os)
	{
		let architectures = mRecords.GetAllDerivedDefinitionsIfDefined("Architecture64");
		os.Append("#ifdef EMIT_ARCHITECTURES\n");
		for (let def in architectures)
		{
			let major = def.GetInt("Major"), minor = def.GetInt("Minor");
			let profile = def.GetString("Profile");
			if ((profile != "a") && (profile != "r"))
				mRecords.mDiag.Fatal(def.mLocs, scope $"error: Profile must be one of 'a' or 'r', got '{profile}'");
			os.AppendF($"inline constexpr ArchInfo {AppendArchitecture(.. scope .(), def)} = {{\n  VersionTuple{{{major}, {minor}}},\n  {(profile == "a") ? "A" : "R"}Profile,\n");
			os.AppendF($"  \"armv{major}");
			if (minor != 0)
				os.AppendF($".{minor}");
			os.AppendF($"-{profile}\",\n  \"+{def.GetString("Name")}\",\n  (AArch64::ExtensionBitset({{");
			for (let extensionDef in def.GetListOfDefs("DefaultExts", .. scope .()))
				os.AppendF($"AArch64::{AppendKind(.. scope .(), extensionDef)}, ");
			os.Append("}))\n};\n");
		}
		os.AppendF($"\n/// The set of all architectures\nstatic constexpr std::array<const ArchInfo *, {architectures.Length}> ArchInfos = {{\n");
		for (let def in architectures)
			os.AppendF($"  &{AppendArchitecture(.. scope .(), def)},\n");
		os.Append("};\n");
		EndSection(os, "EMIT_ARCHITECTURES");
		os.Append('\n');
	}

	void EmitAliases(String os)
	{
		os.Append("#ifdef EMIT_CPU_ALIAS\ninline constexpr Alias CpuAliases[] = {\n");
		let processors = scope HashSet<StringView>();
		for (let def in mRecords.GetAllDerivedDefinitions("ProcessorModel"))
			processors.Add(def.GetString("Name"));
		let aliases = scope HashSet<StringView>();
		for (let def in mRecords.GetAllDerivedDefinitions("ProcessorAlias"))
		{
			let name = def.GetString("Name"), processor = def.GetString("Alias");
			if (!processors.Contains(processor))
				mRecords.mDiag.Fatal(def.mLocs, scope $"Alias '{name}' references a non-existent ProcessorModel '{processor}'");
			if (processors.Contains(name))
				mRecords.mDiag.Fatal(def.mLocs, scope $"Alias '{name}' duplicates an existing ProcessorModel");
			if (!aliases.Add(name))
				mRecords.mDiag.Fatal(def.mLocs, scope $"Alias '{name}' duplicates an existing ProcessorAlias");
			os.AppendF($"  {{ \"{name}\", \"{processor}\" }},\n");
		}
		os.Append("};\n");
		EndSection(os, "EMIT_CPU_ALIAS");
		os.Append('\n');
	}

	/// Checks that an architecture enables all extensions that it can't be without.
	void CheckFeatures(Record architecture)
	{
		let defaults = architecture.GetListOfDefs("DefaultExts", .. scope .());
		let features = scope List<Record>() { architecture };
		for (int i < features.Count)
		{
			let feature = features[i];
			if (feature.IsSubClassOf("ExtensionWithMArch") && !defaults.Contains(feature))
				mRecords.mDiag.Fatal(architecture.mLocs, scope $"ExtensionWithMArch {feature.Name} is implied (mandatory) as a SubtargetFeature, but is not present in DefaultExts");
			for (let implied in feature.GetListOfDefs("Implies", .. scope .()))
			{
				if (!features.Contains(implied))
					features.Add(implied);
			}
		}
	}

	void EmitProcessors(String os)
	{
		os.Append("#ifdef EMIT_CPU_INFO\ninline constexpr CpuInfo CpuInfos[] = {\n");
		for (let def in mRecords.GetAllDerivedDefinitions("ProcessorModel"))
		{
			let name = def.GetString("Name");
			// This one is only for the backend.
			if (name == "apple-latest")
				continue;
			let features = def.GetListOfDefs("Features", .. scope .());
			var architecture = default(Record);
			if (name == "generic")
			{
				// It has no architecture in the backend.
				architecture = mRecords.GetDef("HasV8_0aOps");
				if (architecture == null)
					mRecords.mDiag.Fatal(def.mLocs, "HasV8_0aOps is not defined");
			}
			else
			{
				for (let feature in features)
				{
					if (!feature.IsSubClassOf("Architecture64"))
						continue;
					if (architecture != null)
						mRecords.mDiag.Fatal(def.mLocs, "Features has multiple Architecture64 entries");
					architecture = feature;
				}
				if (architecture == null)
					mRecords.mDiag.Fatal(def.mLocs, "Features must include an Architecture64.");
			}
			CheckFeatures(architecture);
			os.AppendF($"  {{\n    \"{name}\",\n    {AppendArchitecture(.. scope .(), architecture)},\n    AArch64::ExtensionBitset({{\n");
			let seen = scope HashSet<StringView>();
			for (let feature in features)
			{
				if (!feature.IsSubClassOf("Extension"))
					continue;
				let kind = AppendKind(.. scope:: .(), feature);
				if (!seen.Add(kind))
					mRecords.mDiag.Fatal(def.mLocs, scope $"feature already added: {feature.Name}");
				os.AppendF($"      AArch64::{kind},\n");
			}
			os.Append("    })\n  },\n");
		}
		os.Append("};\n");
		EndSection(os, "EMIT_CPU_INFO");
		os.Append('\n');
	}

	public void Run(String os)
	{
		os.Append("// Autogenerated by ARMTargetDefEmitter.cpp\n\n");
		EmitFieldValues(os, "ARMProcFamily", "ARM_PROCESSOR_FAMILY");
		EmitFieldValues(os, "ARMArch", "ARM_ARCHITECTURE");
		// The rest is only for AArch64.
		if (mRecords.GetClass("Architecture64") == null)
			return;
		EmitExtensions(os);
		EmitVersions(os);
		EmitDependencies(os);
		EmitArchitectures(os);
		EmitAliases(os);
		EmitProcessors(os);
	}
}
