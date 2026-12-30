// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Basic/DirectiveEmitter.cpp (functions of the library)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the functions that tell about directives and clauses.
class DirectiveImplEmitter
{
	/// What a directive applies to. Larger values win when a directive consists of several ones.
	enum Association { None, Block, Declaration, Delimited, LoopNest, LoopSeq, Separating, FromLeaves, Invalid }

	DirectiveLanguage mLanguage ~ delete _;
	String mQualifier = new .() ~ delete _;
	Dictionary<Record, Association> mAssociations = new .() ~ delete _;

	public this(RecordKeeper records)
	{
		mLanguage = new .(records);
		mLanguage.AppendQualifier(mQualifier);
	}

	Diagnostics Diag => mLanguage.mRecords.mDiag;

	void AppendDirective(String strBuffer, Record def) => DirectiveLanguage.AppendIdentifier(strBuffer, def, mLanguage.DirectivePrefix);

	public void Run(String os)
	{
		scope DirectiveFrontendEmitter(mLanguage).Run(os);
		let codeScope = CodeScope.IfDef(os, "GEN_DIRECTIVES_IMPL");
		defer delete codeScope;
		os.Append("#include \"llvm/Frontend/Directive/Spelling.h\"\n#include \"llvm/Support/ErrorHandling.h\"\n#include <utility>\n");
		EmitGetKind(os, "Directive", mLanguage.Directives, mLanguage.DirectivePrefix, false);
		EmitGetName(os, "Directive", mLanguage.Directives, mLanguage.DirectivePrefix);
		EmitGetKind(os, "Clause", mLanguage.Clauses, mLanguage.ClausePrefix, true);
		EmitGetName(os, "Clause", mLanguage.Clauses, mLanguage.ClausePrefix);
		EmitClauseValues(os);
		EmitIsAllowed(os);
		EmitAssociations(os);
		EmitDirectiveSwitch(os, "Category", "getDirectiveCategory", "Dir", "switch (Dir)", scope (def, strBuffer) =>
			strBuffer.AppendF($"Category::{def.GetDef("category").GetString("name")}"));
		EmitDirectiveSwitch(os, "SourceLanguage", "getDirectiveLanguages", "D", "switch(D)", scope (def, strBuffer) =>
			{
				for (let language in def.GetListOfDefs("languages", .. scope .()))
					strBuffer.AppendF($"{(@language.Index > 0) ? " | " : ""}SourceLanguage::{DirectiveItem.AppendSnakeName(.. scope .(), language.GetString("name"))}");
			});
		EmitLeafTable(os);
	}

	/// Emits the function from a spelling to the enumeration.
	void EmitGetKind(String os, StringView name, Span<Record> defs, StringView prefix, bool hidesImplicit)
	{
		var defaultDef = default(Record);
		for (let def in defs)
		{
			if ((defaultDef == null) && DirectiveItem(def).IsDefault)
				defaultDef = def;
		}
		if (defaultDef == null)
		{
			Diag.Error(scope $"At least one {name} must be defined as default.");
			return;
		}
		let defaultName = DirectiveLanguage.AppendIdentifier(.. scope .(), defaultDef, prefix);
		os.AppendF($"\nstd::pair<{mQualifier}{name}, llvm::directive::VersionRange> {mQualifier}get{mLanguage.Name}{name}KindAndVersions(llvm::StringRef Str) {{\n");
		os.AppendF($"  directive::VersionRange All; // Default-initialized to \"all versions\"\n  return StringSwitch<std::pair<{name}, directive::VersionRange>>(Str)\n");
		for (let def in defs)
		{
			let isHidden = hidesImplicit && def.GetBit("isImplicit");
			let identifier = DirectiveLanguage.AppendIdentifier(.. scope .(), isHidden ? defaultDef : def, prefix);
			for (let spelling in DirectiveItem(def).GetSpellings(.. scope .()))
			{
				os.AppendF($"    .Case(\"{spelling.mText}\", {{{identifier}, ");
				if (spelling.IsAlways)
					os.Append("All})\n");
				else
					os.AppendF($"{{{spelling.mMin}, {spelling.mMax}}}}})\n");
			}
		}
		os.AppendF($"    .Default({{{defaultName}, All}});\n}}\n");
	}

	/// Emits the function from the enumeration to the spelling in some version.
	void EmitGetName(String os, StringView name, Span<Record> defs, StringView prefix)
	{
		os.AppendF($"\nllvm::StringRef {mQualifier}get{mLanguage.Name}{name}Name({mQualifier}{name} Kind, unsigned Version) {{\n  switch (Kind) {{\n");
		for (let def in defs)
		{
			let identifier = DirectiveLanguage.AppendIdentifier(.. scope .(), def, prefix);
			os.AppendF($"    case {identifier}:");
			let spellings = DirectiveItem(def).GetSpellings(.. scope .());
			if (spellings.IsEmpty)
				Diag.Fatal(def.mLocs, scope $"No spellings for '{def.Name}'");
			if (spellings.Count == 1)
			{
				os.AppendF($"\n      return \"{spellings[0].mText}\";\n");
				continue;
			}
			// The order allows binary searches.
			StableSort.Sort(spellings, scope (a, b) => (a.mMin != b.mMin) ? (a.mMin <=> b.mMin) : (a.mMax <=> b.mMax));
			os.AppendF($" {{\n      static constexpr llvm::directive::Spelling {identifier}_spellings[] = {{\n");
			for (let spelling in spellings)
				os.AppendF($"          {{\"{spelling.mText}\", {{{spelling.mMin}, {spelling.mMax}}}}},\n");
			os.AppendF($"      }};\n      return llvm::directive::FindName({identifier}_spellings, Version);\n    }}\n");
		}
		os.AppendF($"  }}\n  llvm_unreachable(\"Invalid {mLanguage.Name} {name} kind\");\n}}\n");
	}

	/// Emits functions between the values of clauses and their spellings.
	void EmitClauseValues(String os)
	{
		for (let clause in mLanguage.Clauses)
		{
			let values = clause.GetListOfDefs("allowedClauseValues", .. scope .());
			if (values.IsEmpty)
				continue;
			var defaultValue = default(Record);
			for (let value in values)
			{
				if ((defaultValue == null) && value.GetBit("isDefault"))
					defaultValue = value;
			}
			if (defaultValue == null)
			{
				Diag.Error(scope $"At least one val in Clause {clause.Name} must be defined as default.");
				return;
			}
			let name = clause.GetString("enumClauseValue");
			if (name.IsEmpty)
			{
				Diag.Error(scope $"enumClauseValue field not set in Clause{clause.Name}.");
				return;
			}
			os.AppendF($"\n{mQualifier}{name} {mQualifier}get{name}(llvm::StringRef Str) {{\n  return StringSwitch<{name}>(Str)\n");
			for (let value in values)
				os.AppendF($"    .Case(\"{DirectiveItem(value).AppendFormattedName(.. scope .())}\",{value.Name})\n");
			os.AppendF($"    .Default({defaultValue.Name});\n}}\n\nllvm::StringRef {mQualifier}get{mLanguage.Name}{name}Name({mQualifier}{name} x) {{\n  switch (x) {{\n");
			for (let value in values)
				os.AppendF($"    case {value.Name}:\n      return \"{DirectiveItem(value).AppendFormattedName(.. scope .())}\";\n");
			os.AppendF($"  }}\n  llvm_unreachable(\"Invalid {mLanguage.Name} {name} kind\");\n}}\n");
		}
	}

	void EmitIsAllowed(String os)
	{
		os.AppendF($"\nbool {mQualifier}isAllowedClauseForDirective({mQualifier}Directive D, {mQualifier}Clause C, unsigned Version) {{\n");
		os.Append("  assert(unsigned(D) <= Directive_enumSize);\n  assert(unsigned(C) <= Clause_enumSize);\n  switch (D) {\n");
		for (let directive in mLanguage.Directives)
		{
			os.AppendF($"    case {AppendDirective(.. scope .(), directive)}:\n");
			let seen = scope List<Record>();
			let cases = scope String();
			for (let list in DirectiveLanguage.sClauseLists)
			{
				for (let versioned in directive.GetListOfDefs(list, .. scope .()))
				{
					let clause = versioned.GetDef("clause");
					if (seen.Contains(clause))
						continue;
					seen.Add(clause);
					cases.AppendF($"        case {DirectiveLanguage.AppendIdentifier(.. scope .(), clause, mLanguage.ClausePrefix)}:\n");
					cases.AppendF($"          return {versioned.GetInt("minVersion")} <= Version && {versioned.GetInt("maxVersion")} >= Version;\n");
				}
			}
			if (seen.IsEmpty)
				os.Append("      return false;\n");
			else
				os.AppendF($"      switch (C) {{\n{cases}        default:\n          return false;\n      }}\n");
			os.Append("      break;\n");
		}
		os.AppendF($"  }}\n  llvm_unreachable(\"Invalid {mLanguage.Name} Directive kind\");\n}}\n");
	}

	/// Emits a function with a result for each directive.
	void EmitDirectiveSwitch(String os, StringView type, StringView name, StringView parameter, StringView endComment, delegate void(Record def, String strBuffer) appendResult)
	{
		os.AppendF($"\n{mQualifier}{type} {mQualifier}{name}({mQualifier}Directive {parameter}) {{\n  switch ({parameter}) {{\n");
		for (let directive in mLanguage.Directives)
		{
			os.AppendF($"  case {AppendDirective(.. scope .(), directive)}:\n    return ");
			appendResult(directive, os);
			os.Append(";\n");
		}
		os.AppendF($"  }} // {endComment}\n  llvm_unreachable(\"Unexpected directive\");\n}}\n");
	}

	static Association GetAssociation(StringView name)
	{
		if (name.StartsWith("AS_") && (Enum.Parse<Association>(name.Substring(3)) case .Ok(let association)))
			return association;
		return .Invalid;
	}

	StringView GetName(Association association)
	{
		for (let def in mLanguage.mRecords.GetAllDerivedDefinitions("Association"))
		{
			if ((association != .Invalid) && (GetAssociation(def.Name) == association))
				return def.GetString("name");
		}
		Diag.Fatal("Unexpected association value");
	}

	static Association Combine(Association a, Association b)
	{
		let low = Math.Min(a, b), high = Math.Max(a, b);
		if ((low == .None) || (low == high))
			return high;
		return ((low == .Block) && ((high == .LoopNest) || (high == .LoopSeq))) ? high : .Invalid;
	}

	Association ComputeAssociation(Record directive)
	{
		if (mAssociations.TryGetValue(directive, let known))
			return known;
		let prefix = scope $"Directive '{directive.Name}' in namespace '{mLanguage.Namespace}' ";
		let name = directive.GetDef("association").Name;
		var result = GetAssociation(name);
		if (result == .Invalid)
			Diag.Fatal(scope $"{prefix}has an unrecognized value for association: '{name}'");
		if (result == .FromLeaves)
		{
			let leaves = directive.GetListOfDefs("leafConstructs", .. scope .());
			if (leaves.IsEmpty)
				Diag.Fatal(scope $"{prefix}requests association to be computed from leaves, but it has no leaves");
			result = ComputeAssociation(leaves[0]);
			for (int i = 1; i < leaves.Count; i++)
			{
				let next = ComputeAssociation(leaves[i]);
				let combined = Combine(result, next);
				if (combined == .Invalid)
					Diag.Fatal(scope $"{prefix}has leaves with incompatible association values: {GetName(next)} and {GetName(result)}");
				result = combined;
			}
		}
		mAssociations[directive] = result;
		return result;
	}

	void EmitAssociations(String os)
	{
		EmitDirectiveSwitch(os, "Association", "getDirectiveAssociation", "Dir", "switch (Dir)", scope (def, strBuffer) =>
			strBuffer.AppendF($"Association::{GetName(ComputeAssociation(def))}"));
	}

	/// Emits what compound directives consist of, sorted by the parts.
	void EmitLeafTable(String os)
	{
		let directives = mLanguage.Directives;
		let numbers = scope Dictionary<Record, int>();
		for (let directive in directives)
			numbers.Add(directive, @directive.Index);
		let leaves = scope List<List<int>>();
		defer { ClearAndDeleteItems!(leaves); }
		let isEnd = scope List<bool>();
		let order = scope List<int>();
		for (let directive in directives)
		{
			let list = new List<int>();
			for (let leaf in directive.GetListOfDefs("leafConstructs", .. scope .()))
				list.Add(numbers[leaf]);
			leaves.Add(list);
			// "end do simd" has the same leaves as "do simd", which is the one to find. So those with "end" come last.
			isEnd.Add(DirectiveItem(directive).OldestSpelling.StartsWith("end ", .OrdinalIgnoreCase));
			order.Add(@directive.Index);
		}
		order.Sort(scope (a, b) =>
			{
				if (isEnd[a] != isEnd[b])
					return isEnd[a] ? 1 : -1;
				let aLeaves = leaves[a], bLeaves = leaves[b];
				if (aLeaves.IsEmpty && bLeaves.IsEmpty)
					return a <=> b;
				for (int i < Math.Min(aLeaves.Count, bLeaves.Count))
				{
					if (aLeaves[i] != bLeaves[i])
						return aLeaves[i] <=> bLeaves[i];
				}
				return aLeaves.Count <=> bLeaves.Count;
			});

		let maxCount = mLanguage.MaxLeafCount;
		let type = scope $"{mQualifier}Directive";
		os.AppendF($"\nstatic_assert(sizeof({type}) == sizeof(int));\n[[maybe_unused]] static const {type} LeafConstructTable[][{maxCount + 2}] = {{\n");
		for (let number in order)
		{
			let list = leaves[number];
			os.AppendF($"    {{{mQualifier}{AppendDirective(.. scope .(), directives[number])}, static_cast<{type}>({list.Count}),");
			for (int i < maxCount)
			{
				if (i < list.Count)
					os.AppendF($" {mQualifier}{AppendDirective(.. scope .(), directives[list[i]])},");
				else
					os.AppendF($" static_cast<{type}>(-1),");
			}
			os.Append("},\n");
		}
		int endPosition = order.Count;
		let positions = scope List<int>();
		positions.Resize(order.Count);
		for (let number in order)
		{
			positions[number] = @number.Index;
			if (isEnd[number])
				endPosition = Math.Min(endPosition, @number.Index);
		}
		os.AppendF($"}};\n\n[[maybe_unused]] static auto LeafConstructTableEndDirective = LeafConstructTable + {endPosition};\n\n");
		os.Append("[[maybe_unused]] static const int LeafConstructTableOrdering[] = {\n   ");
		for (let position in positions)
			os.AppendF($" {position},");
		os.Append("\n};\n");
	}
}
