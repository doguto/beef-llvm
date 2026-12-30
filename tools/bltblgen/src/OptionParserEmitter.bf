// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/OptionParserEmitter.cpp, Common/OptEmitter.cpp and llvm/lib/Support/OptionStrCmp.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The command line options in the order in which they are parsed.
static class OptionRecords
{
	/// Compares without case. A name comes after those that start with it.
	static int CompareNames(StringView a, StringView b, bool fallsBackToCase = true)
	{
		let common = Math.Min(a.Length, b.Length);
		for (int i < common)
		{
			// The corlib compares upper-case letters, which places '_' differently.
			let order = a[i].ToLower <=> b[i].ToLower;
			if (order != 0)
				return order;
		}
		if (a.Length == b.Length)
			return fallsBackToCase ? StringView.Compare(a, b, false) : 0;
		return (a.Length == common) ? 1 : -1;
	}

	static int Compare(Record a, Record b)
	{
		if (a == b)
			return 0;
		// Sentinels come first and are only ordered by precedence.
		let aKind = a.GetDef("Kind"), bKind = b.GetDef("Kind");
		let isSentinel = aKind.GetBit("Sentinel");
		if (isSentinel != bKind.GetBit("Sentinel"))
			return isSentinel ? -1 : 1;
		let aPrefixes = a.GetListOfStrings("Prefixes", .. scope .()), bPrefixes = b.GetListOfStrings("Prefixes", .. scope .());
		if (!isSentinel)
		{
			let order = CompareNames(a.GetString("Name"), b.GetString("Name"));
			if (order != 0)
				return order;
			for (int i < Math.Min(aPrefixes.Count, bPrefixes.Count))
			{
				let prefixOrder = CompareNames(aPrefixes[i], bPrefixes[i]);
				if (prefixOrder != 0)
					return prefixOrder;
			}
		}
		let aPrecedence = aKind.GetInt("Precedence"), bPrecedence = bKind.GetInt("Precedence");
		if ((aPrecedence == bPrecedence) && (CompareLists(aPrefixes, bPrefixes) == 0))
		{
			let diag = a.mRecords.mDiag;
			diag.Error(a.mLocs, "Option is equivalent to");
			diag.Error(b.mLocs, "Other defined here");
			diag.Fatal("Equivalent Options found.");
		}
		return aPrecedence <=> bPrecedence;
	}

	/// Compares lists of names, item by item.
	public static int CompareLists(List<StringView> a, List<StringView> b)
	{
		for (int i < Math.Min(a.Count, b.Count))
		{
			let order = StringView.Compare(a[i], b[i], false);
			if (order != 0)
				return order;
		}
		return a.Count <=> b.Count;
	}

	public static void Get(RecordKeeper records, List<Record> options)
	{
		options.AddRange(records.GetAllDerivedDefinitions("Option"));
		StableSort.Sort(options, scope => Compare);
	}
}

/// Writes tables for parsing command lines.
class OptionParserEmitter
{
	/// Lists of names, each of which is written only once, in order.
	class ListTable
	{
		List<List<StringView>> mLists = new .() ~ DeleteContainerAndItems!(_);
		List<int> mOffsets = new .() ~ delete _;

		public this()
		{
			// The empty one comes first.
			mLists.Add(new .());
		}

		/// Takes ownership of the list.
		public void Add(List<StringView> list)
		{
			int index = 0;
			while (index < mLists.Count)
			{
				let order = OptionRecords.CompareLists(mLists[index], list);
				if (order == 0)
				{
					delete list;
					return;
				}
				if (order > 0)
					break;
				index++;
			}
			mLists.Insert(index, list);
		}

		public List<List<StringView>>.Enumerator GetEnumerator() => mLists.GetEnumerator();

		public void Emit(String os, StringView kind, delegate int(StringView name) getNumber)
		{
			int offset = 0;
			for (let list in mLists)
			{
				mOffsets.Add(offset);
				os.AppendF($"{(@list.Index > 0) ? ",\n" : ""}  {list.Count} /* {kind} */");
				for (let name in list)
					os.AppendF($", {getNumber(name)} /* '{name}' */");
				offset += list.Count + 1;
			}
			os.Append("\n};\n");
		}

		/// The position in the table, once it is written.
		public int GetOffset(List<StringView> list)
		{
			for (let known in mLists)
			{
				if (OptionRecords.CompareLists(known, list) == 0)
					return mOffsets[@known.Index];
			}
			Runtime.FatalError("Unknown list");
		}
	}

	/// The most visibilities that a text for a variant of the help can have.
	const int cMaxVisibilities = 2;

	RecordKeeper mRecords;
	List<Record> mOptions = new .() ~ delete _;
	ListTable mPrefixes = new .() ~ delete _;
	ListTable mSubCommands = new .() ~ delete _;
	StringToOffsetTable mStrings = new .() ~ delete _;

	public this(RecordKeeper records)
	{
		mRecords = records;
	}

	public static StringView GetName(Record option) => option.IsUnset("EnumName") ? option.Name : option.GetString("EnumName");

	static void AppendPrefixedName(Record option, String strBuffer)
	{
		let prefixes = option.GetListOfStrings("Prefixes", .. scope .());
		if (!prefixes.IsEmpty)
			strBuffer.Append(prefixes[0]);
		strBuffer.Append(option.GetString("Name"));
	}

	static void AppendLiteral(String os, StringView str)
	{
		os.Append('"');
		StringOffsetTable.AppendEscaped(os, str);
		os.Append('"');
	}

	/// A string literal, or nullptr if the field is unset.
	static void AppendLiteralField(String os, Record def, StringView field)
	{
		if (def.IsUnset(field))
			os.Append("nullptr");
		else
			AppendLiteral(os, def.GetString(field));
	}

	static void GetSubCommands(Record option, List<StringView> names)
	{
		for (let command in option.GetListOfDefs("SubCommands", .. scope .()))
			names.Add(command.Name);
	}

	void AppendString(String os, StringView str)
	{
		os.AppendF($"{mStrings.Add(str)} /* ");
		StringOffsetTable.AppendEscaped(os, str);
		os.Append(" */");
	}

	void AppendSubCommands(String os, Record def)
	{
		if (def.GetValue("SubCommands") != null)
			os.AppendF($", {mSubCommands.GetOffset(GetSubCommands(def, .. scope .()))}");
		else
			os.Append(",  0");
	}

	static void AppendReference(String os, Record def, StringView field)
	{
		let referred = def.GetValueInit(field) as DefInit;
		os.AppendF($", {(referred != null) ? GetName(referred.mDef) : "INVALID"}");
	}

	void EmitHelp(String os, Record def, bool isGroup)
	{
		if (def.IsUnset("HelpText"))
			os.Append(", nullptr");
		else
		{
			os.Append(",\n       ");
			AppendLiteral(os, def.GetString("HelpText"));
		}

		let variants = scope List<Record>();
		if (!isGroup)
			def.GetListOfDefs("HelpTextsForVariants", variants);
		if (variants.Count > 1)
			mRecords.mDiag.Fatal(def.mLocs, "Too many help text variants to store in OptTable::HelpTextsForVariants");
		os.AppendF($", (std::array<std::pair<std::array<unsigned, {cMaxVisibilities}>, const char*>, 1>{{{{ {{std::array<unsigned, {cMaxVisibilities}>{{{{");
		int count = 0;
		StringView text = "";
		if (!variants.IsEmpty)
		{
			for (let visibility in variants[0].GetList("Visibilities").Elements)
			{
				if (count++ > 0)
					os.Append(", ");
				visibility.AppendUnquoted(os);
			}
			if (count > cMaxVisibilities)
				mRecords.mDiag.Fatal(def.mLocs, "Too many visibilities to store in an OptTable::HelpTextsForVariants entry");
			text = variants[0].GetString("Text");
		}
		for (; count < cMaxVisibilities; count++)
			os.Append((count > 0) ? ", 0" : "0");
		os.Append("}}, ");
		if (text.IsEmpty)
			os.Append("nullptr");
		else
			AppendLiteral(os, text);
		os.Append("} }})");
	}

	void EmitGroup(String os, Record group)
	{
		os.Append("OPTION(0 /* no prefixes */, ");
		AppendString(os, group.GetString("Name"));
		os.AppendF($", {GetName(group)}, Group");
		AppendReference(os, group, "Group");
		os.Append(", INVALID, nullptr, 0, 0, 0");
		EmitHelp(os, group, true);
		os.Append(", nullptr, nullptr");
		AppendSubCommands(os, group);
		os.Append(")\n");
	}

	/// Appends the names in a list of an option and of its group.
	static void EmitFlags(String os, Record option, StringView field)
	{
		os.Append(", ");
		int count = 0;
		void Add(Record def)
		{
			for (let flag in def.GetList(field).Elements)
				os.AppendF($"{(count++ > 0) ? " | " : ""}{((DefInit)flag).mDef.Name}");
		}
		Add(option);
		if (let group = option.GetValueInit("Group") as DefInit)
			Add(group.mDef);
		if (count == 0)
			os.Append('0');
	}

	void EmitFields(String os, Record option)
	{
		os.AppendF($"{mPrefixes.GetOffset(option.GetListOfStrings("Prefixes", .. scope .()))}, ");
		AppendString(os, AppendPrefixedName(option, .. scope .()));
		os.AppendF($", {GetName(option)}, {option.GetDef("Kind").GetString("Name")}");
		AppendReference(os, option, "Group");
		AppendReference(os, option, "Alias");
		let aliasArgs = option.GetListOfStrings("AliasArgs", .. scope .());
		if (aliasArgs.IsEmpty)
			os.Append(", nullptr");
		else
		{
			os.Append(", \"");
			for (let arg in aliasArgs)
				os.AppendF($"{arg}\\0");
			os.Append('"');
		}
		EmitFlags(os, option, "Flags");
		EmitFlags(os, option, "Visibility");
		os.AppendF($", {option.GetInt("NumArgs")}");
		EmitHelp(os, option, false);
		os.Append(", ");
		AppendLiteralField(os, option, "MetaVarName");
		os.Append(", ");
		if (option.IsUnset("Values") && !option.IsUnset("ValuesCode"))
			os.AppendF($"{GetName(option)}_Values");
		else
			AppendLiteralField(os, option, "Values");
		AppendSubCommands(os, option);
	}

	void BeginSection(String os, StringView title, StringView macro) => os.AppendF($"/////////\n// {title}\n\n#ifdef {macro}\n");

	void EmitTables(String os)
	{
		let subCommands = mRecords.GetAllDerivedDefinitions("SubCommand");
		let allPrefixes = scope List<StringView>();
		for (let option in mOptions)
		{
			let prefixes = option.GetListOfStrings("Prefixes", .. new .());
			for (let prefix in prefixes)
			{
				if (!allPrefixes.Contains(prefix))
					allPrefixes.Add(prefix);
			}
			mPrefixes.Add(prefixes);
			mSubCommands.Add(GetSubCommands(option, .. new .()));
		}
		allPrefixes.Sort(scope (a, b) => StringView.Compare(a, b, false));
		for (let prefix in allPrefixes)
			mStrings.Add(prefix);
		for (let group in mRecords.GetAllDerivedDefinitions("OptionGroup"))
			mStrings.Add(group.GetString("Name"));
		for (let option in mOptions)
			mStrings.Add(AppendPrefixedName(option, .. scope .()));

		BeginSection(os, "String table", "OPTTABLE_STR_TABLE_CODE");
		mStrings.EmitDefinition(os, "OptionStrTable");
		os.Append("#endif // OPTTABLE_STR_TABLE_CODE\n\n");

		BeginSection(os, "Prefixes", "OPTTABLE_PREFIXES_TABLE_CODE");
		os.Append("static constexpr llvm::StringTable::Offset OptionPrefixesTable[] = {\n");
		mPrefixes.Emit(os, "prefixes", scope (name) => mStrings.Add(name));
		os.Append("#endif // OPTTABLE_PREFIXES_TABLE_CODE\n\n");

		os.Append("/////////// SubCommand IDs\n\n#ifdef OPTTABLE_SUBCOMMAND_IDS_TABLE_CODE\n");
		os.Append("static constexpr unsigned OptionSubCommandIDsTable[] = {\n");
		mSubCommands.Emit(os, "subcommands", scope (name) =>
			{
				for (let command in subCommands)
				{
					if (command.Name == name)
						return @command.Index;
				}
				return -1;
			});
		os.Append("#endif // OPTTABLE_SUBCOMMAND_IDS_TABLE_CODE\n\n");

		BeginSection(os, "Prefix Union", "OPTTABLE_PREFIXES_UNION_CODE");
		os.Append("static constexpr llvm::StringTable::Offset OptionPrefixesUnion[] = {\n");
		for (let prefix in allPrefixes)
			os.AppendF($"{(@prefix.Index > 0) ? ", " : ""}  {mStrings.Add(prefix)} /* '{prefix}' */");
		os.Append("\n};\n#endif // OPTTABLE_PREFIXES_UNION_CODE\n\n");
	}

	public void Run(String os)
	{
		OptionRecords.Get(mRecords, mOptions);
		let subCommands = mRecords.GetAllDerivedDefinitions("SubCommand");
		TableGenBackend.AppendSourceFileHeader(os, "Option Parsing Definitions");
		EmitTables(os);

		BeginSection(os, "ValuesCode", "OPTTABLE_VALUES_CODE");
		for (let option in mOptions)
		{
			if (!option.IsUnset("ValuesCode"))
				os.AppendF($"#define VALUES_CODE {GetName(option)}_Values\n{option.GetString("ValuesCode")}\n#undef VALUES_CODE\n");
		}
		os.Append("#endif\n");

		BeginSection(os, "Groups", "OPTION");
		for (let group in mRecords.GetAllDerivedDefinitions("OptionGroup"))
			EmitGroup(os, group);
		os.Append("\n//////////\n// Options\n\n");
		for (let option in mOptions)
		{
			os.Append("OPTION(");
			EmitFields(os, option);
			os.Append(")\n");
		}
		os.Append("#endif // OPTION\n");
		EmitMarshalling(os);

		os.Append("/////////\n\n// SubCommands\n\n#ifdef OPTTABLE_SUBCOMMANDS_CODE\n");
		os.Append("static constexpr llvm::opt::OptTable::SubCommand OptionSubCommands[] = {\n");
		for (let command in subCommands)
			os.AppendF($"  {{ \"{command.GetString("Name")}\", \"{command.GetString("HelpText")}\", \"{command.GetString("Usage")}\" }},\n");
		os.Append("};\n#endif // OPTTABLE_SUBCOMMANDS_CODE\n\n\n");
	}

	// Options that stand for a field of a C++ object

	/// Appends a C++ value, which may have a scope.
	static void AppendValue(String os, Record option, StringView value)
	{
		let scopeName = option.GetString("NormalizedValuesScope");
		os.AppendF($"{scopeName}{scopeName.IsEmpty ? "" : "::"}{value}");
	}

	void EmitMarshalling(String os)
	{
		// The order of the definitions matters, as values can depend on earlier options.
		let options = scope List<Record>();
		for (let option in mOptions)
		{
			if (!option.IsUnset("KeyPath") && !option.GetString("KeyPath").IsEmpty)
				options.Add(option);
		}
		options.Sort(scope (a, b) => a.mId <=> b.mId);

		int tableCount = 0;
		for (let option in options)
		{
			let macro = scope $"{option.GetString("MacroPrefix")}OPTION_WITH_MARSHALLING";
			os.AppendF($"#ifdef {macro}\n{macro}(");
			EmitFields(os, option);
			os.AppendF($", {option.GetString("ShouldParse")}, {option.GetBit("ShouldAlwaysEmit") ? 1 : 0}, {option.GetString("KeyPath")}, ");
			let defaultValue = option.GetString("DefaultValue");
			AppendValue(os, option, defaultValue);
			os.AppendF($", {option.GetString("ImpliedCheck")}, ");
			AppendValue(os, option, option.IsUnset("ImpliedValue") ? defaultValue : option.GetString("ImpliedValue"));
			for (let field in StringView[?]("Normalizer", "Denormalizer", "ValueMerger", "ValueExtractor"))
				os.AppendF($", {option.GetString(field)}");
			os.AppendF($", {option.IsUnset("NormalizedValues") ? -1 : tableCount++})\n#endif // {macro}\n");
		}

		os.Append("""

			#ifdef SIMPLE_ENUM_VALUE_TABLE

			struct SimpleEnumValue {
			  const char *Name;
			  unsigned Value;
			};

			struct SimpleEnumValueTable {
			  const SimpleEnumValue *Table;
			  unsigned Size;
			};

			""");
		let names = scope List<String>();
		for (let option in options)
		{
			if (option.IsUnset("NormalizedValues"))
				continue;
			let name = scope:: $"{GetName(option)}ValueTable";
			names.Add(name);
			let values = scope List<StringView>();
			for (let value in option.GetString("Values").Split(',', .RemoveEmptyEntries))
				values.Add(value);
			let normalized = option.GetListOfStrings("NormalizedValues", .. scope .());
			if (values.Count != normalized.Count)
				mRecords.mDiag.Fatal(option.mLocs, "The number of normalized values doesn't match the number of values");
			os.AppendF($"static const SimpleEnumValue {name}[] = {{\n");
			for (let value in values)
			{
				os.Append('{');
				AppendLiteral(os, value);
				os.Append(",static_cast<unsigned>(");
				AppendValue(os, option, normalized[@value.Index]);
				os.Append(")},");
			}
			os.Append("};\n");
		}
		os.Append("static const SimpleEnumValueTable SimpleEnumValueTables[] = {");
		for (let name in names)
			os.AppendF($"{{{name}, std::size({name})}},\n");
		os.Append("""
			};
			static const unsigned SimpleEnumValueTablesSize = std::size(SimpleEnumValueTables);
			#endif // SIMPLE_ENUM_VALUE_TABLE


			""");
	}
}
