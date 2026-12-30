// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/TableGen/StringMatcher.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Generates code that compares a string with many others and runs the code of the one that is the same.
class StringMatcher
{
	struct Entry : this(StringView mKey, StringView mCode);

	StringView mVariable;
	BumpAllocator mAlloc = new .() ~ delete _;
	List<Entry> mEntries = new .() ~ delete _;

	public this(StringView variable)
	{
		mVariable = variable;
	}

	public void Add(StringView key, StringView code)
	{
		mEntries.Add(.(new:mAlloc String(key), new:mAlloc String(code)));
	}

	public void Emit(String os, Diagnostics diag, int indent = 0, bool ignoresDuplicates = false)
	{
		if (mEntries.IsEmpty)
			return;
		let tabs = scope String()..Append(' ', indent * 2 + 2);
		os.AppendF($"{tabs}switch ({mVariable}.size()) {{\n{tabs}default: break;\n");
		let byLength = scope List<Entry>(mEntries.GetEnumerator());
		BeefLLVM.ADT.StableSort.Sort(byLength, scope (a, b) => a.mKey.Length <=> b.mKey.Length);
		ForEachGroup(byLength, scope (e) => e.mKey.Length, scope [&] (length, entries) =>
			{
				os.AppendF($"{tabs}case {length}:\t // {entries.Length} string{(entries.Length == 1) ? "" : "s"} to match.\n");
				if (EmitFrom(os, diag, entries, 0, indent, ignoresDuplicates))
					os.AppendF($"{tabs}  break;\n");
			});
		os.AppendF($"{tabs}}}\n");
	}

	/// Calls a method for each run of entries with the same number.
	static void ForEachGroup(Span<Entry> entries, delegate int(Entry) getNumber, delegate void(int number, Span<Entry> entries) method)
	{
		int start = 0;
		for (int i = 1; i <= entries.Length; i++)
		{
			if ((i < entries.Length) && (getNumber(entries[i]) == getNumber(entries[start])))
				continue;
			method(getNumber(entries[start]), entries.Slice(start, i - start));
			start = i;
		}
	}

	/// Appends the comparison from a position on, before which the strings are the same. They have the same length.
	/// Returns whether control can leave the code.
	bool EmitFrom(String os, Diagnostics diag, Span<Entry> entries, int position, int indent, bool ignoresDuplicates)
	{
		let tabs = scope String()..Append(' ', indent * 2 + 4);
		let first = entries[0].mKey;
		if (position == first.Length)
		{
			if ((entries.Length > 1) && !ignoresDuplicates)
				diag.Fatal(scope $"Had duplicate keys to match on: '{first}'");
			for (let line in entries[0].mCode.Split('\n'))
			{
				if (@line.MatchIndex == 0)
					os.AppendF($"{tabs}{line}\t // \"{first}\"\n");
				else if (!line.IsEmpty || @line.HasMore)
					os.AppendF($"{tabs}{line}\n");
			}
			return false;
		}

		int common = position;
		search: for (; common < first.Length; common++)
		{
			for (let entry in entries)
			{
				if (entry.mKey[common] != first[common])
					break search;
			}
		}
		if (common > position)
		{
			let count = common - position;
			if (count == 1)
				os.AppendF($"{tabs}if ({mVariable}[{position}] != '{first[position]}')\n");
			else
				os.AppendF($"{tabs}if (memcmp({mVariable}.data()+{position}, \"{first.Substring(position, count)}\", {count}) != 0)\n");
			os.AppendF($"{tabs}  break;\n");
			return EmitFrom(os, diag, entries, common, indent, ignoresDuplicates);
		}

		os.AppendF($"{tabs}switch ({mVariable}[{position}]) {{\n{tabs}default: break;\n");
		let byLetter = scope List<Entry>(entries.GetEnumerator());
		BeefLLVM.ADT.StableSort.Sort(byLetter, scope (a, b) => (int8)a.mKey[position] <=> (int8)b.mKey[position]);
		ForEachGroup(byLetter, scope (e) => (int8)e.mKey[position], scope [&] (letter, group) =>
			{
				os.AppendF($"{tabs}case '{(char8)(uint8)letter}':\t // {group.Length} string{(group.Length == 1) ? "" : "s"} to match.\n");
				if (EmitFrom(os, diag, group, position + 1, indent + 1, ignoresDuplicates))
					os.AppendF($"{tabs}  break;\n");
			});
		os.AppendF($"{tabs}}}\n");
		return true;
	}
}
