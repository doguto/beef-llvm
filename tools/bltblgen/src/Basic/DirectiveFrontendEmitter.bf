// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Basic/DirectiveEmitter.cpp (parts for Flang and Clang)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the parts of the implementation of directives that belong to the front ends.
class DirectiveFrontendEmitter
{
	DirectiveLanguage mLanguage;

	public this(DirectiveLanguage language)
	{
		mLanguage = language;
	}

	public void Run(String os)
	{
		EmitClauseSets(os, .Flang);
		EmitClauseMap(os, .Flang);
		EmitFlang(os);
		if (mLanguage.Name == "OpenACC")
		{
			EmitClauseSets(os, .Clang);
			EmitClauseMap(os, .Clang);
		}
		EmitClassMacros(os);
	}

	/// Emits a set of clauses for each list of a directive.
	void EmitClauseSets(String os, DirectiveLanguage.Frontend frontend)
	{
		let codeScope = CodeScope.IfDef(os, (frontend == .Clang) ? "GEN_CLANG_DIRECTIVE_CLAUSE_SETS" : "GEN_FLANG_DIRECTIVE_CLAUSE_SETS");
		defer delete codeScope;
		// Types with the same name in the namespaces of both front ends would clash.
		let namespaceName = scope String((frontend == .Clang) ? "clang" : "llvm");
		if (!mLanguage.Namespace.IsEmpty)
			namespaceName.AppendF($"::{mLanguage.Namespace}");
		let namespaceScope = CodeScope.Namespace(os, namespaceName);
		defer delete namespaceScope;
		for (let directive in mLanguage.Directives)
		{
			os.AppendF($"// Sets for {DirectiveItem(directive).OldestSpelling}\n");
			for (let list in DirectiveLanguage.sClauseLists)
			{
				os.AppendF($"\nstatic {mLanguage.ClauseSetClass} {list}_{DirectiveLanguage.AppendIdentifier(.. scope .(), directive, mLanguage.DirectivePrefix)} {{\n");
				for (let versioned in directive.GetListOfDefs(list, .. scope .()))
				{
					let clause = versioned.GetDef("clause");
					if (frontend == .Clang)
						os.AppendF($"  OpenACCClauseKind::{DirectiveItem(clause).AppendClangClause(.. scope .())},\n");
					else
						os.AppendF($"  Clause::{DirectiveLanguage.AppendIdentifier(.. scope .(), clause, mLanguage.ClausePrefix)},\n");
				}
				os.Append("};\n");
			}
		}
	}

	/// Emits the map from directives to their sets.
	void EmitClauseMap(String os, DirectiveLanguage.Frontend frontend)
	{
		let codeScope = CodeScope.IfDef(os, (frontend == .Clang) ? "GEN_CLANG_DIRECTIVE_CLAUSE_MAP" : "GEN_FLANG_DIRECTIVE_CLAUSE_MAP");
		defer delete codeScope;
		let qualifier = mLanguage.AppendQualifier(.. scope .(), frontend);
		os.Append("{\n");
		for (let directive in mLanguage.Directives)
		{
			let name = DirectiveLanguage.AppendIdentifier(.. scope .(), directive, mLanguage.DirectivePrefix);
			if (frontend == .Clang)
				os.AppendF($"  {{clang::OpenACCDirectiveKind::{DirectiveItem(directive).AppendClangDirective(.. scope .())},\n    {{\n");
			else
				os.AppendF($"  {{{qualifier}Directive::{name},\n    {{\n");
			for (let list in DirectiveLanguage.sClauseLists)
				os.AppendF($"      {qualifier}{list}_{name},\n");
			os.Append("    }\n  },\n");
		}
		os.Append("}\n");
	}

	/// Appends the type of the value of a clause in the parse tree.
	static void AppendValueType(String os, Record clause)
	{
		let type = scope String(clause.GetString("flangClass"));
		if (clause.GetBit("isValueList"))
			type..Insert(0, "std::list<").Append('>');
		if (clause.GetBit("isValueOptional"))
			type..Insert(0, "std::optional<").Append('>');
		os.Append(type);
	}

	void EmitFlang(String os)
	{
		let clauses = mLanguage.Clauses;
		let baseClass = mLanguage.FlangClauseClass;
		void EmitForClauses(StringView macro, delegate void(Record clause, StringView parser, int index) emit)
		{
			let codeScope = CodeScope.IfDef(os, macro);
			for (let clause in clauses)
				emit(clause, DirectiveItem(clause).AppendParserName(.. scope .()), @clause.Index);
			if (macro == "GEN_FLANG_CLAUSE_PARSER_KIND_MAP")
				os.AppendF($"llvm_unreachable(\"Invalid {mLanguage.Name} Parser clause\");\n");
			delete codeScope;
		}

		EmitForClauses("GEN_FLANG_CLAUSE_PARSER_CLASSES", scope (clause, parser, index) =>
			{
				if (clause.GetString("flangClass").IsEmpty)
					os.AppendF($"EMPTY_CLASS({parser});\n");
				else
					os.AppendF($"WRAPPER_CLASS({parser}, {AppendValueType(.. scope .(), clause)});\n");
			});
		EmitForClauses("GEN_FLANG_CLAUSE_PARSER_CLASSES_LIST", scope (clause, parser, index) => os.AppendF($"{(index > 0) ? ", " : ""}{parser}\n"));
		EmitForClauses("GEN_FLANG_DUMP_PARSE_TREE_CLAUSES", scope (clause, parser, index) => os.AppendF($"NODE({baseClass}, {parser})\n"));
		EmitForClauses("GEN_FLANG_CLAUSE_UNPARSE", scope (clause, parser, index) => EmitUnparse(os, clause, parser));
		EmitForClauses("GEN_FLANG_CLAUSE_CHECK_ENTER", scope (clause, parser, index) => os.AppendF($"void Enter(const parser::{baseClass}::{parser} &);\n"));
		let qualifier = mLanguage.AppendQualifier(.. scope .());
		EmitForClauses("GEN_FLANG_CLAUSE_PARSER_KIND_MAP", scope (clause, parser, index) =>
			{
				os.AppendF($"if constexpr (std::is_same_v<A, parser::{baseClass}::{parser}>)\n");
				os.AppendF($"  return {qualifier}Clause::{DirectiveLanguage.AppendIdentifier(.. scope .(), clause, mLanguage.ClausePrefix)};\n");
			});
		EmitParser(os);
	}

	/// Emits the function that writes a clause as Fortran.
	void EmitUnparse(String os, Record clause, StringView parser)
	{
		if (clause.GetBit("skipFlangUnparser"))
			return;
		let name = scope String(DirectiveItem(clause).OldestSpelling)..ToUpper();
		if (clause.GetString("flangClass").IsEmpty)
		{
			os.AppendF($"void Before(const {mLanguage.FlangClauseClass}::{parser} &) {{ Word(\"{name}\"); }}\n");
			return;
		}
		os.AppendF($"void Unparse(const {mLanguage.FlangClauseClass}::{parser} &x) {{\n  Word(\"{name}\");\n");
		let defaultValue = clause.GetString("defaultValue");
		let isOptional = clause.GetBit("isValueOptional");
		let walk = clause.GetBit("isValueList") ? "Walk(x.v, \",\");\n" : "Walk(x.v);\n";
		if (isOptional && defaultValue.IsEmpty)
			os.Append("  Walk(\"(\", x.v, \")\");\n}\n");
		else if (isOptional)
			os.AppendF($"  Put(\"(\");\n  if (x.v.has_value())\n    {walk}  else\n    Put(\"{defaultValue}\");\n  Put(\")\");\n}}\n");
		else
			os.AppendF($"  Put(\"(\");\n  {walk}  Put(\")\");\n}}\n");
	}

	void EmitParser(String os)
	{
		let names = scope List<(Record clause, StringView name)>();
		for (let clause in mLanguage.Clauses)
		{
			for (let spelling in DirectiveItem(clause).GetSpellings(.. scope .()))
				names.Add((clause, spelling.mText));
		}
		// Longer names have to come before their beginnings.
		StableSort.Sort(names, scope (a, b) => b.name <=> a.name);
		let codeScope = CodeScope.IfDef(os, "GEN_FLANG_CLAUSES_PARSER");
		defer delete codeScope;
		let baseClass = mLanguage.FlangClauseClass;
		os.Append("TYPE_PARSER(\n");
		for (let entry in names)
		{
			let clause = entry.clause;
			os.AppendF($"  \"{entry.name}\" >> construct<{baseClass}>(construct<{baseClass}::{DirectiveItem(clause).AppendParserName(.. scope .())}>(");
			let type = clause.GetString("flangClass");
			if (!type.IsEmpty)
			{
				let parser = scope String();
				switch (type)
				{
				// Flang has parsers with these names.
				case "Name", "ScalarIntConstantExpr", "ScalarIntExpr", "ScalarExpr", "ScalarLogicalExpr":
					parser.AppendF($"{type[0].ToLower}{type.Substring(1)}");
				default:
					parser.AppendF($"Parser<{type}>{{}}");
				}
				let prefix = clause.GetString("prefix");
				if (!prefix.IsEmpty)
				{
					if (clause.GetBit("isPrefixOptional"))
						parser.AppendF($" || {scope String(parser)}");
					parser.Insert(0, scope $"\"{prefix}:\" >> ");
				}
				if (clause.GetBit("isValueList"))
					parser..Insert(0, "nonemptyList(").Append(')');
				parser..Insert(0, "parenthesized(").Append(')');
				if (clause.GetBit("isValueOptional"))
					parser..Insert(0, "maybe(").Append(')');
				os.Append(parser);
			}
			os.AppendF($")){(@entry.Index < names.Count - 1) ? " ||" : ""}\n");
		}
		os.Append(")\n");
	}

	/// Emits macros for older code of Clang.
	void EmitClassMacros(String os)
	{
		let codeScope = CodeScope.IfDef(os, "GEN_CLANG_CLAUSE_CLASS");
		defer delete codeScope;
		let template = scope CodeTemplate();
		template.Set("Prefix", mLanguage.ClausePrefix);
		template.Append(os, """
			#ifndef CLAUSE
			#define CLAUSE(Enum, Str, Implicit)
			#endif
			#ifndef CLAUSE_CLASS
			#define CLAUSE_CLASS(Enum, Str, Class)
			#endif
			#ifndef CLAUSE_NO_CLASS
			#define CLAUSE_NO_CLASS(Enum, Str)
			#endif

			#define __CLAUSE(Name, Class)                      \\
			  CLAUSE(@Prefix@##Name, #Name, /* Implicit */ false) \\
			  CLAUSE_CLASS(@Prefix@##Name, #Name, Class)
			#define __CLAUSE_NO_CLASS(Name)                    \\
			  CLAUSE(@Prefix@##Name, #Name, /* Implicit */ false) \\
			  CLAUSE_NO_CLASS(@Prefix@##Name, #Name)
			#define __IMPLICIT_CLAUSE_CLASS(Name, Str, Class)  \\
			  CLAUSE(@Prefix@##Name, Str, /* Implicit */ true)    \\
			  CLAUSE_CLASS(@Prefix@##Name, Str, Class)
			#define __IMPLICIT_CLAUSE_NO_CLASS(Name, Str)      \\
			  CLAUSE(@Prefix@##Name, Str, /* Implicit */ true)    \\
			  CLAUSE_NO_CLASS(@Prefix@##Name, Str)


			""");
		for (let clause in mLanguage.Clauses)
		{
			let name = DirectiveItem(clause).AppendFormattedName(.. scope .());
			let className = clause.GetString("clangClass");
			let isImplicit = clause.GetBit("isImplicit");
			os.AppendF($"__{isImplicit ? "IMPLICIT_" : ""}CLAUSE{className.IsEmpty ? "_NO_CLASS" : isImplicit ? "_CLASS" : ""}({name}");
			if (isImplicit)
				os.AppendF($", \"{name}\"");
			if (!className.IsEmpty)
				os.AppendF($", {className}");
			os.Append(")\n");
		}
		os.Append("""

			#undef __IMPLICIT_CLAUSE_NO_CLASS
			#undef __IMPLICIT_CLAUSE_CLASS
			#undef __CLAUSE_NO_CLASS
			#undef __CLAUSE
			#undef CLAUSE_NO_CLASS
			#undef CLAUSE_CLASS
			#undef CLAUSE

			""");
	}
}
