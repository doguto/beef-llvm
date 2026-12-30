// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Basic/RISCVTargetDefEmitter.cpp and llvm/lib/Support/RISCVISAUtils.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the extensions, profiles and processors of RISC-V.
class RISCVTargetDefEmitter
{
	RecordKeeper mRecords;

	public this(RecordKeeper records)
	{
		mRecords = records;
	}

	static StringView GetName(Record def)
	{
		var name = def.GetString("Name");
		if (name.StartsWith("experimental-"))
			name.RemoveFromStart("experimental-".Length);
		return name;
	}

	// The order of extensions in the name of an architecture

	static int GetLetterRank(char8 letter)
	{
		const String cStandard = "iemafdqlcbkjtpvnh";
		let index = cStandard.IndexOf(letter);
		return (index >= 0) ? index : cStandard.Length + (letter - 'a');
	}

	/// Single letters come first, then those with z, s, x and the rest.
	static int GetRank(StringView name)
	{
		switch (name[0])
		{
		case 's': return 2 << 6;
		case 'z': return (1 << 6) | GetLetterRank(name[1]);
		case 'x': return 3 << 6;
		default: return (name.Length == 1) ? GetLetterRank(name[0]) : 4 << 6;
		}
	}

	/// Appends the name of the architecture that has some features.
	void AppendArchitecture(String os, Record def, StringView field)
	{
		let extensions = scope List<Record>();
		int length = 0;
		for (let feature in def.GetListOfDefs(field, .. scope .()))
		{
			let name = GetName(feature);
			if (feature.IsSubClassOf("RISCVExtension"))
			{
				if (!extensions.Contains(feature))
					extensions.Add(feature);
			}
			else if (name == "64bit")
				length = 64;
			else if (name == "32bit")
				length = 32;
		}
		if (length == 0)
			mRecords.mDiag.Fatal(def.mLocs, "Unable to determine XLen");
		extensions.Sort(scope (a, b) =>
			{
				let aName = GetName(a), bName = GetName(b);
				let order = GetRank(aName) <=> GetRank(bName);
				return (order != 0) ? order : (aName <=> bName);
			});
		os.AppendF($"rv{length}");
		for (let feature in extensions)
			os.AppendF($"{(@feature.Index > 0) ? "_" : ""}{GetName(feature)}{feature.GetInt("MajorVersion")}p{feature.GetInt("MinorVersion")}");
	}

	void EmitExtensions(String os)
	{
		let extensions = scope List<Record>()..AddRange(mRecords.GetAllDerivedDefinitionsIfDefined("RISCVExtension"));
		StableSort.Sort(extensions, scope (a, b) => GetName(a) <=> GetName(b));
		os.Append("#ifdef GET_SUPPORTED_EXTENSIONS\n#undef GET_SUPPORTED_EXTENSIONS\n\n");
		if (!extensions.IsEmpty)
		{
			for (let isExperimental in bool[?](false, true))
			{
				os.AppendF($"static const RISCVSupportedExtension Supported{isExperimental ? "Experimental" : ""}Extensions[] = {{\n");
				for (let def in extensions)
				{
					if (def.GetBit("Experimental") == isExperimental)
						os.AppendF($"    {{\"{GetName(def)}\", {{{def.GetInt("MajorVersion")}, {def.GetInt("MinorVersion")}}}}},\n");
				}
				os.Append("};\n\n");
			}
		}
		os.Append("#endif // GET_SUPPORTED_EXTENSIONS\n\n#ifdef GET_IMPLIED_EXTENSIONS\n#undef GET_IMPLIED_EXTENSIONS\n\n");
		if (!extensions.IsEmpty)
		{
			os.Append("\nstatic constexpr ImpliedExtsEntry ImpliedExts[] = {\n");
			for (let def in extensions)
			{
				for (let implied in def.GetListOfDefs("Implies", .. scope .()))
				{
					if (implied.IsSubClassOf("RISCVExtension"))
						os.AppendF($"    {{ {{\"{GetName(def)}\"}}, \"{GetName(implied)}\"}},\n");
				}
			}
			os.Append("};\n\n");
		}
		os.Append("#endif // GET_IMPLIED_EXTENSIONS\n\n");
	}

	void EmitProfiles(String os)
	{
		let profiles = mRecords.GetAllDerivedDefinitionsIfDefined("RISCVProfile");
		os.Append("#ifdef GET_SUPPORTED_PROFILES\n#undef GET_SUPPORTED_PROFILES\n\n");
		for (let isExperimental in bool[?](false, true))
		{
			let entries = scope String();
			for (let def in profiles)
			{
				if (def.GetBit("Experimental") != isExperimental)
					continue;
				entries.AppendF($"    {{\"{GetName(def)}\",\"");
				AppendArchitecture(entries, def, "Implies");
				entries.Append("\"},\n");
			}
			if (isExperimental ? !entries.IsEmpty : !profiles.IsEmpty)
				os.AppendF($"static constexpr RISCVProfile Supported{isExperimental ? "Experimental" : ""}Profiles[] = {{\n{entries}}};\n\n");
		}
		os.Append("#endif // GET_SUPPORTED_PROFILES\n\n");
	}

	void EmitProcessors(String os)
	{
		os.Append("#ifndef PROC\n#define PROC(ENUM, NAME, DEFAULT_MARCH, FAST_SCALAR_UNALIGN, FAST_VECTOR_UNALIGN, MVENDORID, MARCHID, MIMPID)\n#endif\n\n");
		for (let def in mRecords.GetAllDerivedDefinitionsIfDefined("RISCVProcessorModel"))
		{
			int isScalarFast = 0, isVectorFast = 0;
			for (let feature in def.GetListOfDefs("Features", .. scope .()))
			{
				switch (feature.GetString("Name"))
				{
				case "unaligned-scalar-mem": isScalarFast = 1;
				case "unaligned-vector-mem": isVectorFast = 1;
				}
			}
			os.AppendF($"PROC({def.Name}, {{\"{def.GetString("Name")}\"}}, {{\"");
			let architecture = def.GetString("DefaultMarch");
			if (architecture.IsEmpty)
				AppendArchitecture(os, def, "Features");
			else
				os.Append(architecture);
			os.AppendF($"\"}}, {isScalarFast}, {isVectorFast}, 0x{(uint32)def.GetInt("MVendorID"):x8}, 0x{(uint64)def.GetInt("MArchID"):x16}, 0x{(uint64)def.GetInt("MImpID"):x16})\n");
		}
		os.Append("\n#undef PROC\n\n#ifndef TUNE_PROC\n#define TUNE_PROC(ENUM, NAME)\n#endif\n\n");
		for (let def in mRecords.GetAllDerivedDefinitionsIfDefined("RISCVTuneProcessorModel"))
			os.AppendF($"TUNE_PROC({def.Name}, \"{def.GetString("Name")}\")\n");
		os.Append("\n#undef TUNE_PROC\n");
	}

	/// Emits the bits by which programs ask for extensions.
	void EmitBitmasks(String os)
	{
		let extensions = scope List<Record>()..AddRange(mRecords.GetAllDerivedDefinitionsIfDefined("RISCVExtensionBitmask"));
		StableSort.Sort(extensions, scope (a, b) =>
			{
				let order = a.GetInt("GroupID") <=> b.GetInt("GroupID");
				return (order != 0) ? order : (a.GetInt("BitPos") <=> b.GetInt("BitPos"));
			});
		os.Append("#ifdef GET_RISCVExtensionBitmaskTable_IMPL\nstatic const RISCVExtensionBitmask ExtensionBitmask[]={\n");
		for (let def in extensions)
			os.AppendF($"    {{\"{GetName(def)}\", {def.GetInt("GroupID")}, {def.GetInt("BitPos")}ULL}},\n");
		os.Append("};\n#endif\n");
	}

	public void Run(String os)
	{
		EmitExtensions(os);
		EmitProfiles(os);
		EmitProcessors(os);
		EmitBitmasks(os);
	}
}
