// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/TableGen/DirectiveEmitter.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// A directive or clause, or a value of a clause, that can have several spellings.
struct DirectiveItem : this(Record mDef)
{
	/// How something is written in some versions of a language.
	public struct Spelling : this(StringView mText, int mMin, int mMax)
	{
		public bool IsAlways => (mMin == 0) && (mMax == int32.MaxValue);
	}

	public StringView Name => mDef.Name;
	public bool IsDefault => mDef.GetBit("isDefault");

	public void GetSpellings(List<Spelling> spellings)
	{
		for (let def in mDef.GetListOfDefs("spellings", .. scope .()))
			spellings.Add(.(def.GetString("spelling"), def.GetInt("minVersion"), def.GetInt("maxVersion")));
	}

	/// The oldest spelling. New spellings don't change it.
	public StringView OldestSpelling
	{
		get
		{
			Spelling oldest = .("not found", int32.MaxValue, 0);
			for (let spelling in GetSpellings(.. scope .()))
			{
				if (spelling.mMin < oldest.mMin)
					oldest = spelling;
			}
			return oldest.mText;
		}
	}

	/// Appends a name with underscores between the words.
	public static void AppendSnakeName(String strBuffer, StringView name)
	{
		for (let c in name.RawChars)
			strBuffer.Append((c == ' ') ? '_' : c);
	}

	/// Appends a name with an upper-case letter at the start of each word.
	public static void AppendCamelName(String strBuffer, StringView name, StringView separators)
	{
		bool isStart = true;
		for (let c in name.RawChars)
		{
			if (separators.Contains(c))
			{
				isStart = true;
				continue;
			}
			strBuffer.Append(isStart ? c.ToUpper : c);
			isStart = false;
		}
	}

	/// Appends the name for use in identifiers.
	public void AppendFormattedName(String strBuffer)
	{
		let hasName = (mDef.GetValue("name") != null) && !mDef.IsUnset("name");
		AppendSnakeName(strBuffer, hasName ? mDef.GetString("name") : OldestSpelling);
	}

	/// Appends the name of a clause in the parser of Flang.
	public void AppendParserName(String strBuffer) => AppendCamelName(strBuffer, OldestSpelling, "_");

	/// Appends the name of a directive in the enumeration of Clang.
	public void AppendClangDirective(String strBuffer)
	{
		let name = OldestSpelling;
		if (name == "unknown")
			strBuffer.Append("Invalid");
		else
			AppendCamelName(strBuffer, name, " _");
	}

	/// Appends the name of a clause in the enumeration of Clang.
	public void AppendClangClause(String strBuffer)
	{
		let name = mDef.GetString("clangAccSpelling");
		if (name.IsEmpty)
			AppendParserName(strBuffer);
		else
			strBuffer.Append(name);
	}
}

/// A language extension like OpenMP that consists of directives with clauses.
class DirectiveLanguage
{
	public enum Frontend { Flang, Clang }

	/// The lists of clauses of a directive.
	public static StringView[4] sClauseLists = .("allowedClauses", "allowedOnceClauses", "allowedExclusiveClauses", "requiredClauses");

	public RecordKeeper mRecords;
	Record mDef;

	public this(RecordKeeper records)
	{
		mRecords = records;
		let languages = records.GetAllDerivedDefinitions("DirectiveLanguage");
		if (languages.Length != 1)
			records.mDiag.Fatal("A single definition of DirectiveLanguage is needed.");
		mDef = languages[0];
		CheckClauses();
	}

	public StringView Name => mDef.GetString("name");
	public StringView Namespace => mDef.GetString("cppNamespace");
	public StringView DirectivePrefix => mDef.GetString("directivePrefix");
	public StringView ClausePrefix => mDef.GetString("clausePrefix");
	public StringView ClauseSetClass => mDef.GetString("clauseEnumSetClass");
	public StringView FlangClauseClass => mDef.GetString("flangClauseBaseClass");
	public bool ExportsEnums => mDef.GetBit("makeEnumAvailableInNamespace");
	public bool HasBitmaskEnums => mDef.GetBit("enableBitmaskEnumInNamespace");
	public Span<Record> Directives => mRecords.GetAllDerivedDefinitions("Directive");
	public Span<Record> Clauses => mRecords.GetAllDerivedDefinitions("Clause");

	/// Appends the namespace with its separator.
	public void AppendQualifier(String strBuffer, Frontend frontend = .Flang) => strBuffer.AppendF($"{(frontend == .Clang) ? "clang" : "llvm"}::{Namespace}::");

	/// Appends the enumerator for a record.
	public static void AppendIdentifier(String strBuffer, Record def, StringView prefix)
	{
		strBuffer.Append(prefix);
		DirectiveItem(def).AppendFormattedName(strBuffer);
	}

	public int MaxLeafCount
	{
		get
		{
			int count = 0;
			for (let directive in Directives)
				count = Math.Max(count, directive.GetListOfDefs("leafConstructs", .. scope .()).Count);
			return count;
		}
	}

	/// True if a clause is in several of the lists.
	bool HasDuplicates(Record directive, params Span<StringView> lists)
	{
		let seen = scope HashSet<StringView>();
		for (let list in lists)
		{
			bool hasDuplicate = false;
			for (let versioned in directive.GetListOfDefs(list, .. scope .()))
			{
				let name = versioned.GetDef("clause").Name;
				if (seen.Add(name))
					continue;
				mRecords.mDiag.Error(scope $"Clause {name} already defined on directive {directive.Name}");
				hasDuplicate = true;
			}
			if (hasDuplicate)
				return true;
		}
		return false;
	}

	void CheckClauses()
	{
		for (let directive in Directives)
		{
			// Required clauses are also allowed.
			let isListedTwice = HasDuplicates(directive, "allowedClauses", "allowedOnceClauses", "allowedExclusiveClauses");
			if (HasDuplicates(directive, "allowedClauses", "requiredClauses") || isListedTwice)
				mRecords.mDiag.Fatal(scope $"One or more clauses are defined multiple times on directive {directive.Name}");
		}
	}
}
