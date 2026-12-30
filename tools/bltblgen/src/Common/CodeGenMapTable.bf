// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/CodeGenMapTable.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes tables that relate instructions to variants of them, as told by InstrMapping records.
class CodeGenMapTable
{
	/// An InstrMapping record.
	class Mapping
	{
		public Record mDef;
		/// The fields that are the same for all instructions of a row.
		public ListInit mRowFields;
		/// The fields that tell the columns apart, and their values for the key and for each column.
		public ListInit mColumnFields;
		public ListInit mKeyColumn;
		public List<ListInit> mColumns = new .() ~ delete _;
		public Dictionary<String, List<Record>> mRows = new .() ~ DeleteDictionaryAndKeysAndValues!(_);

		public this(Record def)
		{
			mDef = def;
			mRowFields = def.GetList("RowFields");
			mColumnFields = def.GetList("ColFields");
			mKeyColumn = def.GetList("KeyCol");
			let diag = def.mRecords.mDiag;
			for (let column in def.GetList("ValueCols").Elements)
			{
				let values = (ListInit)column;
				if (values.Count != mColumnFields.Count)
					diag.Fatal(def.mLocs, scope $"Record `{def.Name}', field `ValueCols' entries don't match with  the entries in 'ColFields'!");
				mColumns.Add(values);
			}
			if (mColumns.IsEmpty)
				diag.Fatal(def.mLocs, scope $"InstrMapping record `{def.Name}' has empty `ValueCols' field!");
			for (let instruction in def.mRecords.GetAllDerivedDefinitions(Unquote(def.GetValueInit("FilterClass"), .. scope .())))
			{
				let key = GetRowKey(instruction, .. scope .());
				if (!mRows.TryGetValue(key, var row))
				{
					row = new .();
					mRows.Add(new .(key), row);
				}
				row.Add(instruction);
			}
		}

		static Init GetField(Record instruction, Init field)
		{
			let name = Unquote(field, .. scope .());
			if (instruction.GetValue(name) == null)
				instruction.mRecords.mDiag.Fatal(instruction.mLocs, scope $"No value {field} found in \"{instruction.Name}\" instruction description.");
			return instruction.GetValueInit(name);
		}

		void GetRowKey(Record instruction, String key)
		{
			for (let field in mRowFields.Elements)
			{
				if (@field.Index > 0)
					key.Append(", ");
				GetField(instruction, field).ToString(key);
			}
		}

		/// Whether the fields of the instruction have the values of a column.
		public bool IsInColumn(Record instruction, ListInit column)
		{
			for (let field in mColumnFields.Elements)
			{
				if (Unquote(GetField(instruction, field), .. scope .()) != Unquote(column.Elements[@field.Index], .. scope .()))
					return false;
			}
			return true;
		}

		/// The instruction in a column of the row of another one, or null.
		public Record Find(Record instruction, ListInit column)
		{
			let key = GetRowKey(instruction, .. scope .());
			if (!mRows.TryGetValue(key, let row))
				return null;
			Record found = null;
			for (let candidate in row)
			{
				if (!IsInColumn(candidate, column))
					continue;
				if (found != null)
					mDef.mRecords.mDiag.Fatal(scope $"Multiple matches found for `{instruction.Name}', for the relation `{mDef.Name}', row fields [{key}], column `{column}'");
				found = candidate;
			}
			return found;
		}

		public bool IsKey(Record instruction) => instruction.IsSubClassOf(Unquote(mDef.GetValueInit("FilterClass"), .. scope .())) && IsInColumn(instruction, mKeyColumn);
	}

	CodeGenTarget mTarget;

	public this(CodeGenTarget target)
	{
		mTarget = target;
	}

	static void Unquote(Init value, String strBuffer) => value.AppendUnquoted(strBuffer);

	public void Run(String os)
	{
		let defs = mTarget.mRecords.GetAllDerivedDefinitions("InstrMapping");
		if (defs.IsEmpty)
			return;
		let ifDef = CodeScope.IfDef(os, "GET_INSTRMAP_INFO");
		defer delete ifDef;
		let nameSpace = CodeScope.Namespace(os, scope $"llvm::{mTarget.InstructionNamespace}");
		defer delete nameSpace;
		let mappings = scope List<Mapping>();
		defer { ClearAndDeleteItems!(mappings); }
		for (let def in defs)
			mappings.Add(new .(def));
		EmitEnums(os, mappings);
		for (let mapping in mappings)
			EmitMapping(os, mapping);
	}

	/// Appends an enumeration of the values of each column field.
	static void EmitEnums(String os, List<Mapping> mappings)
	{
		let names = scope List<String>();
		let values = scope Dictionary<String, List<Init>>();
		for (let mapping in mappings)
		{
			for (let field in mapping.mColumnFields.Elements)
			{
				let name = Unquote(field, .. scope:: .());
				if (!values.TryGetValue(name, var list))
				{
					list = scope:: .();
					values.Add(name, list);
					names.Add(name);
				}
				for (let column in mapping.mColumns)
				{
					let value = column.Elements[@field.Index];
					if (!list.Contains(value))
						list.Add(value);
				}
			}
		}
		names.Sort(scope (a, b) => StringView.Compare(a, b, false));
		for (let name in names)
		{
			os.AppendF($"enum {name} {{\n");
			for (let value in values[name])
				os.AppendF($"{(@value.Index > 0) ? ",\n" : ""}  {name}_{Unquote(value, .. scope .())}");
			os.Append("\n};\n\n");
		}
	}

	void EmitMapping(String os, Mapping mapping)
	{
		let fields = scope List<String>();
		for (let field in mapping.mColumnFields.Elements)
			fields.Add(Unquote(field, .. scope:: .()));
		let columns = mapping.mColumns;
		os.AppendF($"// {mapping.mDef.Name}\nLLVM_READONLY\nint {mapping.mDef.Name}(uint16_t Opcode");
		if (columns.Count > 1)
		{
			for (let field in fields)
				os.AppendF($", enum {field} in{field}");
		}
		os.AppendF($") {{\n  using namespace {mTarget.InstructionNamespace};\n");

		int count = 0;
		for (let instruction in mTarget.Instructions)
		{
			let def = instruction.mDef;
			if (!mapping.IsKey(def))
				continue;
			let row = scope String();
			bool isRelated = false;
			for (let column in columns)
			{
				let other = mapping.Find(def, column);
				isRelated |= other != null;
				row.AppendF($", {(other != null) ? other.Name : "(uint16_t)-1U"}");
			}
			if (!isRelated)
				continue;
			if (count++ == 0)
				os.AppendF($"  static constexpr uint16_t Table[][{columns.Count + 1}] = {{\n");
			os.AppendF($"    {{ {def.Name}{row} }},\n");
		}
		if (count == 0)
		{
			os.Append("  return -1;\n}\n\n");
			return;
		}
		os.AppendF($$"""
			  }; // End of Table

			  unsigned mid;
			  unsigned start = 0;
			  unsigned end = {{count}};
			  while (start < end) {
			    mid = start + (end - start) / 2;
			    if (Opcode == Table[mid][0]) 
			      break;
			    if (Opcode < Table[mid][0])
			      end = mid;
			    else
			      start = mid + 1;
			  }
			  if (start == end)
			    return -1; // Instruction doesn't exist in this table.


			""");
		if (columns.Count == 1)
		{
			os.Append("  return Table[mid][1];\n}\n\n");
			return;
		}
		for (let column in columns)
		{
			os.Append("  if (");
			for (let field in fields)
				os.AppendF($"{(@field.Index > 0) ? " && " : ""}in{field} == {field}_{Unquote(column.Elements[@field.Index], .. scope .())}");
			os.AppendF($")\n    return Table[mid][{@column.Index + 1}];\n");
		}
		os.Append("  return -1;}\n\n");
	}
}
