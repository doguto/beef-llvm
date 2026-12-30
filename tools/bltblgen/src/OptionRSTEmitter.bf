// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/OptionRSTEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the options as documentation in reStructuredText.
static class OptionRSTEmitter
{
	public static void Emit(RecordKeeper records, String os)
	{
		let options = OptionRecords.Get(records, .. scope .());
		// Upstream keeps the groups in a hash table.
		let groups = scope List<(StringView name, List<Record> options)>();
		defer { for (let group in groups) delete group.options; }
		let order = scope StringMapOrder();
		List<Record> GetGroup(StringView name)
		{
			for (let group in groups)
			{
				if (group.name == name)
					return group.options;
			}
			order.Add(name);
			let list = new List<Record>();
			groups.Add((name, list));
			return list;
		}
		for (let group in records.GetAllDerivedDefinitions("OptionGroup"))
			GetGroup(group.GetString("Name"));
		for (let option in options)
		{
			let group = option.GetValueInit("Group") as DefInit;
			GetGroup((group != null) ? group.mDef.GetString("Name") : "options").Add(option);
		}

		for (let index in order.GetOrder(.. scope .()))
		{
			let title = scope String(groups[index].name)..ToUpper();
			os.AppendF($"{title}\n");
			os.Append('-', title.Length);
			os.Append("\n\n");
			for (let option in groups[index].options)
				EmitOption(option, os);
		}
	}

	static void EmitOption(Record option, String os)
	{
		os.Append(".. option:: ");
		let prefixes = option.GetListOfStrings("Prefixes", .. scope .());
		if (!prefixes.IsEmpty)
			os.Append(prefixes[0]);
		os.Append(option.GetString("Name"));
		let hasValues = !option.IsUnset("Values");
		StringView variable = !option.IsUnset("MetaVarName") ? option.GetString("MetaVarName") : hasValues ? "<value>" : "";
		if (!variable.IsEmpty)
		{
			os.Append('=');
			StringOffsetTable.AppendEscaped(os, variable);
		}
		os.Append("\n\n");

		let help = scope String();
		if (!option.IsUnset("HelpText"))
		{
			help.Append(option.GetString("HelpText")..Trim());
			if (!help.IsEmpty && !help.EndsWith('.'))
				help.Append('.');
		}
		if (hasValues)
		{
			let values = scope List<StringView>();
			for (let value in option.GetString("Values").Split(',', .RemoveEmptyEntries))
				values.Add(value);
			help.AppendF($" {variable} must be '");
			for (let value in values)
				help.AppendF($"{(@value.Index == 0) ? "" : (@value.Index == values.Count - 1) ? "' or '" : "', '"}{value}");
			help.Append("'.");
		}
		if (help.IsEmpty)
			return;
		os.Append(' ');
		StringOffsetTable.AppendEscaped(os, help);
		os.Append("\n\n");
	}
}
