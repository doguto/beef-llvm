// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/SearchableTableEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes tables of records and functions that search them by some of the fields, and enumerations.
class SearchableTableEmitter
{
	class GenericEnum
	{
		public String mName = new .() ~ delete _;
		public String mGuard = new .() ~ delete _;
		public Record mClass;
		public List<(Record def, StringView name, int64 value)> mEntries = new .() ~ delete _;
		public Dictionary<Record, int> mIndexOfDef = new .() ~ delete _;
	}

	class Field
	{
		public StringView mName;
		public RecTy mType;
		public bool mIsCode;
		public bool mIsIntrinsic;
		public bool mIsInstruction;
		public GenericEnum mEnum;

		public this(StringView name)
		{
			mName = name;
		}

		public bool IsString => mType.mKind == .String;
	}

	/// The fields by which a function searches.
	class SearchIndex
	{
		public String mName = new .() ~ delete _;
		public SMLoc mLoc;
		public List<Field> mFields = new .() ~ delete _;
		/// Whether to check the range of the first field at first.
		public bool mIsEarlyOut;
		public bool mReturnsRange;
	}

	class Table
	{
		public String mName = new .() ~ delete _;
		public String mGuard = new .() ~ delete _;
		public StringView mTypeName;
		public Span<SMLoc> mLocs;
		public List<Field> mFields = new .() ~ DeleteContainerAndItems!(_);
		public List<Record> mEntries = new .() ~ delete _;
		public SearchIndex mPrimaryKey ~ delete _;
		public List<SearchIndex> mIndices = new .() ~ DeleteContainerAndItems!(_);

		public Field Find(StringView name)
		{
			for (let field in mFields)
			{
				if (field.mName == name)
					return field;
			}
			return null;
		}
	}

	enum TypePlace
	{
		StaticStruct,
		KeyStruct,
		Argument
	}

	RecordKeeper mRecords;
	/// Null if there are neither instructions nor intrinsics.
	CodeGenTarget mTarget ~ delete _;
	CodeGenIntrinsicTable mIntrinsics ~ delete _;
	Dictionary<Record, CodeGenIntrinsic> mIntrinsicOfDef = new .() ~ delete _;
	List<GenericEnum> mEnums = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<Record, GenericEnum> mEnumOfDef = new .() ~ delete _;
	List<Table> mTables = new .() ~ DeleteContainerAndItems!(_);
	List<String> mGuards = new .() ~ DeleteContainerAndItems!(_);

	public this(RecordKeeper records)
	{
		mRecords = records;
		if (!records.GetAllDerivedDefinitionsIfDefined("Instruction").IsEmpty || !records.GetAllDerivedDefinitionsIfDefined("Intrinsic").IsEmpty)
			mTarget = new .(records);
	}

	[NoReturn]
	void Fail(SMLoc loc, StringView message)
	{
		SMLoc[1] locs = .(loc);
		mRecords.mDiag.Fatal(locs, message);
	}

	int64 GetInt(Record def, Init init)
	{
		if (let number = init as IntInit)
			return number.mValue;
		if ((init is BitsInit) && (((BitsInit)init).ToInt() case .Ok(let value)))
			return value;
		mRecords.mDiag.Fatal(def, scope $"'{init}' in '{def.Name}' is not a number");
	}

	CodeGenIntrinsic GetIntrinsic(Init init)
	{
		if (mIntrinsics == null)
		{
			mIntrinsics = new .(mRecords);
			for (let intrinsic in mIntrinsics.mIntrinsics)
				mIntrinsicOfDef[intrinsic.mDef] = intrinsic;
		}
		return mIntrinsicOfDef[((DefInit)init).mDef];
	}

	/// The entry of the enumeration that a value of a field stands for.
	(Record def, StringView name, int64 value) GetEnumEntry(SMLoc loc, Field field, Init init)
	{
		if ((init is DefInit) && field.mEnum.mIndexOfDef.TryGetValue(((DefInit)init).mDef, let index))
			return field.mEnum.mEntries[index];
		Fail(loc, scope $"Entry for field '{field.mName}' is null");
	}

	/// Appends a value as it is in the generated tables.
	void AppendValue(String strBuffer, SMLoc loc, Field field, Init init)
	{
		if (let str = init as StringInit)
		{
			if (field.mIsCode || str.mIsCode)
				strBuffer.Append(str.mValue);
			else
				strBuffer.AppendF($"\"{str.mValue}\"");
		}
		else if (init is BitsInit)
		{
			strBuffer.Append("0x");
			((uint64)GetInt(null, init)).ToString(strBuffer, "X", null);
		}
		else if (let bit = init as BitInit)
			strBuffer.Append(bit.mValue ? "true" : "false");
		else if (field.mIsIntrinsic)
			strBuffer.AppendF($"Intrinsic::{GetIntrinsic(init).mEnumName}");
		else if (field.mIsInstruction)
			init.ToString(strBuffer);
		else if (field.mEnum != null)
			strBuffer.Append(GetEnumEntry(loc, field, init).name);
		else
			Fail(loc, scope $"invalid field type for field '{field.mName}'; expected: bit, bits, string, or code");
	}

	/// The type of a field in C++.
	StringView GetFieldType(Table table, SearchIndex index, Field field, TypePlace place)
	{
		if (field.IsString)
			return (place == .StaticStruct) ? "const char *" : ((place == .KeyStruct) ? "std::string" : "StringRef");
		if (field.mType.mKind == .Bits)
		{
			let size = ((BitsRecTy)field.mType).mSize;
			if (size <= 64)
				return (size <= 8) ? "uint8_t" : ((size <= 16) ? "uint16_t" : ((size <= 32) ? "uint32_t" : "uint64_t"));
			Fail(index.mLoc, scope $"In table '{table.mName}' lookup method '{index.mName}', key field '{field.mName}' of type bits is too large");
		}
		if (field.mType.mKind == .Bit)
			return "bool";
		if ((field.mEnum != null) || field.mIsIntrinsic || field.mIsInstruction)
			return "unsigned";
		Fail(index.mLoc, scope $"In table '{table.mName}' lookup method '{index.mName}', key field '{field.mName}' has invalid type: {field.mType}");
	}

	int Compare(SMLoc loc, Field field, Record a, Record b)
	{
		let aInit = a.GetValueInit(field.mName), bInit = b.GetValueInit(field.mName);
		if ((field.mType.mKind == .Bits) || (field.mType.mKind == .Int))
			return GetInt(a, aInit) <=> GetInt(b, bInit);
		if (field.mIsIntrinsic)
		{
			let aIntrinsic = GetIntrinsic(aInit), bIntrinsic = GetIntrinsic(bInit);
			let order = StringView.Compare(aIntrinsic.mTargetPrefix, bIntrinsic.mTargetPrefix, false);
			return (order != 0) ? order : StringView.Compare(aIntrinsic.mName, bIntrinsic.mName, false);
		}
		if (field.mIsInstruction)
		{
			// This is not the right order for the instructions of all targets, as for upstream.
			let aDef = ((DefInit)aInit).mDef, bDef = ((DefInit)bInit).mDef;
			let isPseudo = aDef.GetBit("isPseudo");
			if (isPseudo != bDef.GetBit("isPseudo"))
				return isPseudo ? -1 : 1;
			return StringView.Compare(aDef.Name, bDef.Name, false);
		}
		if (field.mEnum != null)
			return GetEnumEntry(loc, field, aInit).value <=> GetEnumEntry(loc, field, bInit).value;
		let aText = AppendValue(.. scope .(), loc, field, aInit), bText = AppendValue(.. scope .(), loc, field, bInit);
		if (field.IsString)
		{
			aText.ToUpper();
			bText.ToUpper();
		}
		return StringView.Compare(aText, bText, false);
	}

	int Compare(SMLoc loc, List<Field> fields, Record a, Record b)
	{
		for (let field in fields)
		{
			let order = Compare(loc, field, a, b);
			if (order != 0)
				return order;
		}
		return 0;
	}

	void AddEnumEntries(GenericEnum genericEnum, StringView nameField, StringView valueField, Span<Record> defs)
	{
		for (let def in defs)
		{
			let name = nameField.IsEmpty ? def.Name : def.GetString(nameField);
			genericEnum.mEntries.Add((def, name, valueField.IsEmpty ? 0 : GetInt(def, def.GetValueInit(valueField))));
		}
		if (valueField.IsEmpty)
		{
			StableSort.Sort(genericEnum.mEntries, scope (a, b) => StringView.Compare(a.name, b.name, false));
			for (var entry in ref genericEnum.mEntries)
				entry.value = @entry.Index;
		}
		for (let entry in genericEnum.mEntries)
			genericEnum.mIndexOfDef[entry.def] = @entry.Index;
	}

	void AddTableEntries(Table table, Span<Record> defs)
	{
		let diag = mRecords.mDiag;
		if (defs.IsEmpty)
			diag.Fatal(table.mLocs, scope $"Table '{table.mName}' has no entries");
		for (let def in defs)
		{
			for (let field in table.mFields)
			{
				let init = def.GetValueInit(field.mName) as TypedInit;
				if ((init == null) || !init.IsComplete)
					diag.Fatal(def, scope $"Record '{def.Name}' for table '{table.mName}' is missing field '{field.mName}'");
				if (field.mType == null)
				{
					field.mType = init.mType;
					continue;
				}
				let type = RecTy.Resolve(field.mType, init.mType);
				if (type == null)
					Fail(def.GetValue(field.mName).mLoc, scope $"Field '{field.mName}' of table '{table.mName}' entry has incompatible type: {init.mType} vs. {field.mType}");
				field.mType = type;
			}
			table.mEntries.Add(def);
		}

		let intrinsicClass = mRecords.GetClass("Intrinsic"), instructionClass = mRecords.GetClass("Instruction");
		for (let field in table.mFields)
		{
			if (let type = field.mType as RecordRecTy)
			{
				if ((intrinsicClass != null) && type.IsSubClassOf(intrinsicClass))
					field.mIsIntrinsic = true;
				else if ((instructionClass != null) && type.IsSubClassOf(instructionClass))
					field.mIsInstruction = true;
			}
		}
		StableSort.Sort(table.mEntries, scope (a, b) => Compare(default, table.mFields, a, b));
	}

	SearchIndex ReadIndex(Table table, RecordVal* key, StringView name, Span<StringView> fields, bool isEarlyOut, bool returnsRange)
	{
		let index = new SearchIndex();
		index.mName.Set(name);
		index.mLoc = key.mLoc;
		index.mIsEarlyOut = isEarlyOut;
		index.mReturnsRange = returnsRange;
		for (let fieldName in fields)
		{
			let field = table.Find(fieldName);
			if (field == null)
				Fail(key.mLoc, scope $"In table '{table.mName}', 'PrimaryKey' or 'Key' refers to nonexistent field '{fieldName}'");
			index.mFields.Add(field);
		}
		if (isEarlyOut && index.mFields[0].IsString)
			Fail(key.mLoc, scope $"In lookup method '{name}', early-out is not supported for a first key field of type string");
		return index;
	}

	/// The value of a field that may be unset, empty if it is.
	static StringView GetOptionalString(Record def, StringView field) => def.IsUnset(field) ? "" : def.GetString(field);

	void ReadEnums()
	{
		for (let def in mRecords.GetAllDerivedDefinitions("GenericEnum"))
		{
			let genericEnum = new GenericEnum();
			mEnums.Add(genericEnum);
			genericEnum.mName.Set(def.Name);
			genericEnum.mGuard.Set(def.Name);
			let filter = def.GetString("FilterClass");
			genericEnum.mClass = mRecords.GetClass(filter);
			if (genericEnum.mClass == null)
				Fail(def.GetValue("FilterClass").mLoc, scope $"Enum FilterClass '{filter}' does not exist");
			AddEnumEntries(genericEnum, GetOptionalString(def, "NameField"), GetOptionalString(def, "ValueField"), mRecords.GetAllDerivedDefinitions(filter));
			mEnumOfDef[def] = genericEnum;
		}
	}

	/// Reads the TypeOf_ field for a field. False if it is not valid.
	bool ReadFieldType(Field field, Init type)
	{
		let str = type as StringInit;
		if (str == null)
			return false;
		if (str.mValue == "code")
		{
			field.mIsCode = true;
			return true;
		}
		let def = mRecords.GetDef(str.mValue);
		if ((def == null) || !def.IsSubClassOf("GenericEnum"))
			return false;
		field.mEnum = mEnumOfDef[def];
		field.mType = mRecords.GetRecordTy(field.mEnum.mClass);
		return true;
	}

	Table ReadTable(Record def)
	{
		let table = new Table();
		mTables.Add(table);
		table.mName.Set(def.Name);
		table.mGuard.Set(def.Name);
		table.mLocs = def.mLocs;
		table.mTypeName = def.GetString("CppTypeName");
		for (let name in def.GetListOfStrings("Fields", .. scope .()))
		{
			let field = new Field(name);
			table.mFields.Add(field);
			let type = def.GetValue(scope $"TypeOf_{name}");
			if ((type == null) || ReadFieldType(field, type.mValue))
				continue;
			mRecords.mDiag.Error(type.mLoc, scope $"Table '{table.mName}' has invalid 'TypeOf_{name}': {type.mValue}");
			mRecords.mDiag.Note("The 'TypeOf_xxx' field must be a string naming a GenericEnum record, or \"code\"");
			mRecords.mDiag.Exit();
		}

		let filter = def.GetString("FilterClass");
		if (mRecords.GetClass(filter) == null)
			Fail(def.GetValue("FilterClass").mLoc, scope $"Table FilterClass '{filter}' does not exist");
		let entries = scope List<Record>();
		let filterField = def.GetValue("FilterClassField").mValue as StringInit;
		for (let entry in mRecords.GetAllDerivedDefinitions(filter))
		{
			if (filterField != null)
			{
				let value = entry.GetValue(filterField.mValue);
				if (value == null)
					mRecords.mDiag.Fatal(entry, scope $"'{entry.Name}' has no field '{filterField.mValue}'");
				let bit = value.mValue as BitInit;
				if (bit == null)
					Fail(value.mLoc, scope $"FilterClassField '{filter}' should be a bit value");
				if (!bit.mValue)
					continue;
			}
			entries.Add(entry);
		}
		AddTableEntries(table, entries);

		if (!def.IsUnset("PrimaryKey"))
		{
			let key = table.mPrimaryKey = ReadIndex(table, def.GetValue("PrimaryKey"), def.GetString("PrimaryKeyName"),
				def.GetListOfStrings("PrimaryKey", .. scope .()), def.GetBit("PrimaryKeyEarlyOut"), def.GetBit("PrimaryKeyReturnRange"));
			StableSort.Sort(table.mEntries, scope (a, b) => Compare(key.mLoc, key.mFields, a, b));
		}
		return table;
	}

	/// Reads a class that is derived from SearchableTable, the older way to define a table.
	void ReadLegacyTable(Record cls)
	{
		let entries = mRecords.GetAllDerivedDefinitions(cls.Name);
		let guard = cls.Name.ToString(.. scope .())..ToUpper();
		if (!cls.IsUnset("EnumNameField"))
		{
			let genericEnum = new GenericEnum();
			mEnums.Add(genericEnum);
			genericEnum.mName.AppendF($"{cls.Name}Values");
			genericEnum.mGuard.Set(guard);
			genericEnum.mClass = cls;
			AddEnumEntries(genericEnum, cls.GetString("EnumNameField"), GetOptionalString(cls, "EnumValueField"), entries);
		}

		let table = new Table();
		mTables.Add(table);
		table.mName.AppendF($"{cls.Name}sList");
		table.mGuard.Set(guard);
		table.mLocs = cls.mLocs;
		table.mTypeName = cls.Name;
		for (let value in cls.mValues)
		{
			let name = value.mName.AppendUnquoted(.. scope .());
			// Parameters of the template have a colon in their names.
			if (name.Contains(':') || (name == "SearchableFields") || (name == "EnumNameField") || (name == "EnumValueField"))
				continue;
			table.mFields.Add(new .(value.Name));
		}
		AddTableEntries(table, entries);
		for (let field in cls.GetListOfStrings("SearchableFields", .. scope .()))
		{
			let key = cls.GetValue(field);
			if (key == null)
				mRecords.mDiag.Fatal(cls, scope $"'{cls.Name}' has no field '{field}' to search for");
			StringView[1] fields = .(field);
			table.mIndices.Add(ReadIndex(table, key, scope $"lookup{cls.Name}By{field}", fields, false, false));
		}
	}

	void EmitIfDef(String os, StringView guard, StringView suffix)
	{
		let name = new $"GET_{guard}_{suffix}";
		mGuards.Add(name);
		os.AppendF($"#ifdef {name}\n");
	}

	void EmitEnum(String os, GenericEnum genericEnum)
	{
		EmitIfDef(os, genericEnum.mGuard, "DECL");
		os.AppendF($"enum {genericEnum.mName} {{\n");
		for (let entry in genericEnum.mEntries)
			os.AppendF($"  {entry.name} = {entry.value},\n");
		os.Append("};\n#endif\n\n");
	}

	void EmitDeclaration(String os, Table table, SearchIndex index)
	{
		if (index.mReturnsRange)
			os.AppendF($"llvm::iterator_range<const {table.mTypeName} *> ");
		else
			os.AppendF($"const {table.mTypeName} *");
		os.AppendF($"{index.mName}(");
		for (let field in index.mFields)
			os.AppendF($"{(@field.Index == 0) ? "" : ", "}{GetFieldType(table, index, field, .Argument)} {field.mName}");
		os.Append(')');
	}

	/// The number that a field stands for, if it has one.
	int64? GetNumericKey(SearchIndex index, Record entry)
	{
		let field = index.mFields[0];
		let init = entry.GetValueInit(field.mName);
		if (field.mIsInstruction)
		{
			// This numbers the instructions.
			let _ = mTarget.Instructions;
			return mTarget.GetInstruction(((DefInit)init).mDef).mEnumValue;
		}
		if (field.mEnum != null)
			return GetEnumEntry(index.mLoc, field, init).value;
		if (field.mType.mKind == .Bits)
			return GetInt(entry, init);
		return null;
	}

	/// Whether the rows have consecutive keys.
	bool IsContiguous(SearchIndex index, List<Record> rows)
	{
		if (index.mFields.Count != 1)
			return false;
		let first = GetNumericKey(index, rows[0]);
		if (!first.HasValue)
			return false;
		for (let row in rows)
		{
			if (GetNumericKey(index, row) != first.Value + @row.Index)
				return false;
		}
		return true;
	}

	static void EmitComparisons(String os, SearchIndex index)
	{
		for (let field in index.mFields)
		{
			let name = field.mName;
			if (field.IsString)
			{
				os.AppendF($"      int Cmp{name} = StringRef(LHS.{name}).compare(RHS.{name});\n");
				os.AppendF($"      if (Cmp{name} < 0) return true;\n      if (Cmp{name} > 0) return false;\n");
				continue;
			}
			// The compiler decides whether enumerations are signed.
			let cast = (field.mEnum != null) ? "(unsigned)" : "";
			os.AppendF($"      if ({cast}LHS.{name} < {cast}RHS.{name})\n        return true;\n");
			os.AppendF($"      if ({cast}LHS.{name} > {cast}RHS.{name})\n        return false;\n");
		}
		os.Append("      return false;\n    }\n");
	}

	void EmitLookup(String os, Table table, SearchIndex index)
	{
		let isPrimary = index == table.mPrimaryKey;
		os.Append('\n');
		EmitDeclaration(os, table, index);
		os.Append(" {\n");

		let rows = scope List<Record>();
		if (isPrimary)
			rows.AddRange(table.mEntries);
		else
		{
			os.Append("  struct IndexType {\n");
			for (let field in index.mFields)
				os.AppendF($"    {GetFieldType(table, index, field, .StaticStruct)} {field.mName};\n");
			os.Append("    unsigned _index;\n  };\n  static const struct IndexType Index[] = {\n");
			let order = scope List<int>();
			for (int i < table.mEntries.Count)
				order.Add(i);
			StableSort.Sort(order, scope (a, b) => Compare(index.mLoc, index.mFields, table.mEntries[a], table.mEntries[b]));
			for (let position in order)
			{
				let entry = table.mEntries[position];
				rows.Add(entry);
				os.Append("    { ");
				for (let field in index.mFields)
				{
					let value = AppendValue(.. scope .(), index.mLoc, field, entry.GetValueInit(field.mName));
					if (field.IsString)
						value.ToUpper();
					os.AppendF($"{value}, ");
				}
				os.AppendF($"{position} }},\n");
			}
			os.Append("  };\n\n");
		}
		let rowsName = isPrimary ? (StringView)table.mName : "Index";

		let isContiguous = IsContiguous(index, rows);
		if (index.mIsEarlyOut || isContiguous)
		{
			let field = index.mFields[0];
			let first = AppendValue(.. scope .(), index.mLoc, field, rows[0].GetValueInit(field.mName));
			let last = AppendValue(.. scope .(), index.mLoc, field, rows.Back.GetValueInit(field.mName));
			let type = GetFieldType(table, index, field, .StaticStruct);
			os.AppendF($"  if (({type}){field.mName} != std::clamp(({type}){field.mName}, ({type}){first}, ({type}){last}))\n    return nullptr;\n\n");
			if (isContiguous && !index.mIsEarlyOut)
			{
				os.AppendF($"  auto Table = ArrayRef({rowsName});\n  size_t Idx = {field.mName} - {first};\n  return ");
				if (isPrimary)
					os.Append("&Table[Idx]");
				else
					os.AppendF($"&{table.mName}[Table[Idx]._index]");
				os.Append(";\n}\n");
				return;
			}
		}

		os.Append("  struct KeyType {\n");
		for (let field in index.mFields)
			os.AppendF($"    {GetFieldType(table, index, field, .KeyStruct)} {field.mName};\n");
		os.Append("  };\n  KeyType Key = {");
		for (let field in index.mFields)
		{
			os.AppendF($"{(@field.Index == 0) ? "" : ", "}{field.mName}");
			if (!field.IsString)
				continue;
			os.Append(".upper()");
			if (isPrimary)
				Fail(index.mLoc, scope $"In table '{table.mName}', use a secondary lookup method for case-insensitive comparison of field '{field.mName}'");
		}
		let rowType = isPrimary ? table.mTypeName : "IndexType";
		os.AppendF($"}};\n  struct Comp {{\n    bool operator()(const {rowType} &LHS, const KeyType &RHS) const {{\n");
		EmitComparisons(os, index);
		if (index.mReturnsRange)
		{
			os.AppendF($"    bool operator()(const KeyType &LHS, const {rowType} &RHS) const {{\n");
			EmitComparisons(os, index);
		}
		os.AppendF($"  }};\n  auto Table = ArrayRef({rowsName});\n");
		if (index.mReturnsRange)
		{
			os.Append("  auto It = std::equal_range(Table.begin(), Table.end(), Key, Comp());\n  return llvm::make_range(It.first, It.second);\n}\n");
			return;
		}
		os.Append("  auto Idx = std::lower_bound(Table.begin(), Table.end(), Key, Comp());\n  if (Idx == Table.end()");
		for (let field in index.mFields)
			os.AppendF($" ||\n      Key.{field.mName} != Idx->{field.mName}");
		os.Append(")\n    return nullptr;\n\n");
		if (isPrimary)
			os.Append("  return &*Idx;\n}\n");
		else
			os.AppendF($"  return &{table.mName}[Idx->_index];\n}}\n");
	}

	void EmitTable(String os, Table table)
	{
		EmitIfDef(os, table.mGuard, "DECL");
		if (table.mPrimaryKey != null)
		{
			EmitDeclaration(os, table, table.mPrimaryKey);
			os.Append(";\n");
		}
		for (let index in table.mIndices)
		{
			EmitDeclaration(os, table, index);
			os.Append(";\n");
		}
		os.Append("#endif\n\n");

		EmitIfDef(os, table.mGuard, "IMPL");
		os.AppendF($"constexpr {table.mTypeName} {table.mName}[] = {{\n");
		for (let entry in table.mEntries)
		{
			os.Append("  { ");
			for (let field in table.mFields)
			{
				if (@field.Index > 0)
					os.Append(", ");
				AppendValue(os, table.mLocs[0], field, entry.GetValueInit(field.mName));
			}
			os.AppendF($" }}, // {@entry.Index}\n");
		}
		os.Append(" };\n");
		if (table.mPrimaryKey != null)
			EmitLookup(os, table, table.mPrimaryKey);
		for (let index in table.mIndices)
			EmitLookup(os, table, index);
		os.Append("#endif\n\n");
	}

	public void Run(String os)
	{
		ReadEnums();
		let tableOfDef = scope Dictionary<Record, Table>();
		for (let def in mRecords.GetAllDerivedDefinitions("GenericTable"))
			tableOfDef[def] = ReadTable(def);
		for (let def in mRecords.GetAllDerivedDefinitions("SearchIndex"))
		{
			let tableDef = def.GetDef("Table");
			if (!tableOfDef.TryGetValue(tableDef, let table))
				Fail(def.GetValue("Table").mLoc, scope $"SearchIndex '{def.Name}' refers to nonexistent table '{tableDef.Name}");
			table.mIndices.Add(ReadIndex(table, def.GetValue("Key"), def.Name, def.GetListOfStrings("Key", .. scope .()), def.GetBit("EarlyOut"), false));
		}
		let legacyClass = mRecords.GetClass("SearchableTable");
		if (legacyClass != null)
		{
			for (let cls in mRecords.mClasses.Sorted)
			{
				if ((cls.mSuperClasses.Count == 1) && cls.IsSubClassOf(legacyClass))
					ReadLegacyTable(cls);
			}
		}

		for (let genericEnum in mEnums)
			EmitEnum(os, genericEnum);
		for (let table in mTables)
			EmitTable(os, table);
		// Sections can have the same guard, so all of them are undefined at the end.
		mGuards.Sort(scope (a, b) => StringView.Compare(a, b, false));
		for (let guard in mGuards)
		{
			if ((@guard.Index == 0) || (mGuards[@guard.Index - 1] != guard))
				os.AppendF($"#undef {guard}\n");
		}
	}
}
