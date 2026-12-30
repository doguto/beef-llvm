// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Basic/DirectiveEmitter.cpp (declarations)
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the enumerations for directives and clauses.
class DirectiveDeclEmitter
{
	DirectiveLanguage mLanguage ~ delete _;

	public this(RecordKeeper records)
	{
		mLanguage = new .(records);
	}

	void EndEnum(String os, StringView name, Span<Record> defs, StringView prefix, bool exports)
	{
		os.AppendF($"}};\n\nstatic constexpr std::size_t {name}_enumSize = {defs.Length};\n\n");
		if (!exports)
			return;
		for (let def in defs)
		{
			let identifier = DirectiveLanguage.AppendIdentifier(.. scope .(), def, prefix);
			os.AppendF($"constexpr auto {identifier} = {name}::{identifier};\n");
		}
		os.Append('\n');
	}

	void EmitEnum(String os, StringView name, Span<Record> defs, StringView prefix = "", bool exports = false)
	{
		os.AppendF($"enum class {name} {{\n");
		for (let def in defs)
		{
			let identifier = DirectiveLanguage.AppendIdentifier(.. scope .(), def, prefix);
			os.AppendF($"  {identifier},\n");
			if (@def.Index == 0)
				os.AppendF($"  First_ = {identifier},\n");
			if (@def.Index == defs.Length - 1)
				os.AppendF($"  Last_ = {identifier},\n");
		}
		EndEnum(os, name, defs, prefix, exports);
	}

	/// Emits an enumeration whose values can be combined.
	void EmitBitmask(String os, StringView name, Span<Record> defs)
	{
		if (defs.Length > 64)
			mLanguage.mRecords.mDiag.Fatal(scope $"Too many values for the bitmask {name}");
		let isShort = defs.Length <= 32;
		os.AppendF($"enum class {name} : {isShort ? "uint32_t" : "uint64_t"} {{\n");
		let identifier = scope String();
		for (let def in defs)
		{
			DirectiveLanguage.AppendIdentifier(identifier..Clear(), def, "");
			os.AppendF($"  {identifier} = {(uint64)1 << @def.Index}{isShort ? "U" : "ULL"},\n");
		}
		os.AppendF($"  LLVM_MARK_AS_BITMASK_ENUM(/*LargestValue=*/{identifier})\n");
		EndEnum(os, name, defs, "", false);
	}

	/// Emits the values that clauses can take, and declares functions for them.
	void EmitClauseValues(String os, String functions)
	{
		for (let clause in mLanguage.Clauses)
		{
			let values = clause.GetListOfDefs("allowedClauseValues", .. scope .());
			if (values.IsEmpty)
				continue;
			let name = clause.GetString("enumClauseValue");
			if (name.IsEmpty)
			{
				mLanguage.mRecords.mDiag.Error(scope $"enumClauseValue field not set in Clause{DirectiveItem(clause).AppendFormattedName(.. scope .())}.");
				return;
			}
			os.AppendF($"enum class {name} {{\n");
			for (let value in values)
				os.AppendF($"  {value.Name}={value.GetInt("value")},\n");
			os.Append("};\n");
			if (!mLanguage.ExportsEnums)
				continue;
			os.Append('\n');
			for (let value in values)
				os.AppendF($"constexpr auto {value.Name} = {name}::{value.Name};\n");
			os.Append('\n');
			functions.AppendF($"LLVM_ABI {name} get{name}(StringRef Str);\nLLVM_ABI StringRef get{mLanguage.Name}{name}Name({name} x);\n");
		}
	}

	public void Run(String os)
	{
		let records = mLanguage.mRecords;
		os.AppendF($"#ifndef LLVM_{mLanguage.Name}_INC\n#define LLVM_{mLanguage.Name}_INC\n\n#include \"llvm/ADT/ArrayRef.h\"\n");
		if (mLanguage.HasBitmaskEnums)
			os.Append("#include \"llvm/ADT/BitmaskEnum.h\"\n");
		os.Append("""
			#include "llvm/ADT/Sequence.h"
			#include "llvm/ADT/StringRef.h"
			#include "llvm/Frontend/Directive/Spelling.h"
			#include "llvm/Support/Compiler.h"
			#include <cstddef>
			#include <utility>


			""");
		let outer = CodeScope.Namespace(os, "llvm");
		let inner = CodeScope.Namespace(os, mLanguage.Namespace);
		if (mLanguage.HasBitmaskEnums)
			os.Append("LLVM_ENABLE_BITMASK_ENUMS_IN_NAMESPACE();\n\n");
		let associations = scope List<Record>();
		for (let def in records.GetAllDerivedDefinitions("Association"))
		{
			// This one only tells to compute the association.
			if (def.Name != "AS_FromLeaves")
				associations.Add(def);
		}
		EmitEnum(os, "Association", associations);
		EmitEnum(os, "Category", records.GetAllDerivedDefinitions("Category"));
		EmitBitmask(os, "SourceLanguage", records.GetAllDerivedDefinitions("SourceLanguage"));
		EmitEnum(os, "Directive", mLanguage.Directives, mLanguage.DirectivePrefix, mLanguage.ExportsEnums);
		EmitEnum(os, "Clause", mLanguage.Clauses, mLanguage.ClausePrefix, mLanguage.ExportsEnums);
		let functions = scope String();
		EmitClauseValues(os, functions);

		let template = scope CodeTemplate();
		template.Set("Lang", mLanguage.Name);
		template.Set("MaxLeafCount", mLanguage.MaxLeafCount);
		template.Append(os, """
			// Enumeration helper functions
			LLVM_ABI std::pair<Directive, directive::VersionRange> get@Lang@DirectiveKindAndVersions(StringRef Str);
			inline Directive get@Lang@DirectiveKind(StringRef Str) {
			  return get@Lang@DirectiveKindAndVersions(Str).first;
			}

			LLVM_ABI StringRef get@Lang@DirectiveName(Directive D, unsigned Ver = 0);

			LLVM_ABI std::pair<Clause, directive::VersionRange> get@Lang@ClauseKindAndVersions(StringRef Str);

			inline Clause get@Lang@ClauseKind(StringRef Str) {
			  return get@Lang@ClauseKindAndVersions(Str).first;
			}

			LLVM_ABI StringRef get@Lang@ClauseName(Clause C, unsigned Ver = 0);

			/// Return true if \\p C is a valid clause for \\p D in version \\p Version.
			LLVM_ABI bool isAllowedClauseForDirective(Directive D, Clause C, unsigned Version);

			constexpr std::size_t getMaxLeafCount() { return @MaxLeafCount@; }
			LLVM_ABI Association getDirectiveAssociation(Directive D);
			LLVM_ABI Category getDirectiveCategory(Directive D);
			LLVM_ABI SourceLanguage getDirectiveLanguages(Directive D);

			""");
		os.Append(functions);
		delete inner;
		for (let name in StringView[?]("Association", "Category", "Directive", "Clause"))
			os.AppendF($"\ntemplate <> struct enum_iteration_traits<{mLanguage.Namespace}::{name}> {{\n  static constexpr bool is_iterable = true;\n}};\n");
		delete outer;
		os.AppendF($"\n#endif // LLVM_{mLanguage.Name}_INC\n\n");
	}
}
