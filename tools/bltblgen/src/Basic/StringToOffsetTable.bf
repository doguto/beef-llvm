// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/TableGen/StringToOffsetTable.cpp
using System;
using System.Collections;

namespace bltblgen;

/// A table of strings in the order in which they were added. The empty string comes first.
class StringToOffsetTable
{
	Dictionary<String, int> mOffsets = new .() ~ DeleteDictionaryAndKeys!(_);
	List<String> mStrings = new .() ~ delete _;
	int mSize;
	/// Whether each string ends with a zero.
	bool mAppendsZero;

	public this(bool appendsZero = true)
	{
		mAppendsZero = appendsZero;
		Add("");
	}

	public int Size => mSize;

	/// Adds a string if it is not there yet. Returns its position.
	public int Add(StringView str)
	{
		if (mOffsets.TryGetValueAlt(str, let known))
			return known;
		let offset = mSize;
		let copy = new String(str);
		mOffsets.Add(copy, offset);
		mStrings.Add(copy);
		mSize += str.Length + (mAppendsZero ? 1 : 0);
		return offset;
	}

	/// Appends all strings as one literal.
	public void EmitString(String os)
	{
		let text = scope String(mSize);
		for (let str in mStrings)
		{
			StringOffsetTable.AppendEscaped(text, str);
			if (mAppendsZero)
				text.Append("\\000");
		}
		os.Append("    \"");
		int width = 0;
		for (int i = 0; i < text.Length;)
		{
			if (width > 70)
			{
				os.Append("\"\n    \"");
				width = 0;
			}
			// Escape sequences are not split.
			let length = (text[i] != '\\') ? 1 : (text[i + 1].IsDigit ? 4 : 2);
			os.Append(text.Substring(i, length));
			width += length;
			i += length;
		}
		os.Append('"');
	}

	/// Appends the definition of a llvm::StringTable.
	public void EmitDefinition(String os, StringView name, StringView classPrefix = "", bool usePrefixForStorage = true)
	{
		os.Append("\n#ifdef __GNUC__\n#pragma GCC diagnostic push\n#pragma GCC diagnostic ignored \"-Woverlength-strings\"\n#endif\n");
		os.AppendF($"{classPrefix.IsEmpty ? "static" : ""} constexpr char {usePrefixForStorage ? classPrefix : ""}{name}Storage[] =");
		let useChars = StringOffsetTable.sAsCharacters && (mSize > 64 * 1024);
		os.Append(useChars ? "{\n" : "\n");
		for (let str in mStrings)
		{
			if (@str.Index > 0)
				os.Append(useChars ? ",\n" : "\n");
			os.Append("  ");
			if (!useChars)
			{
				os.Append('"');
				StringOffsetTable.AppendEscaped(os, str);
				os.Append("\\0\"");
				continue;
			}
			for (int i < str.Length)
			{
				os.Append('\'');
				StringOffsetTable.AppendEscaped(os, .(str, i, 1));
				os.Append("', ");
			}
			os.Append("'\\0'");
		}
		os.Append(useChars ? ",\n};" : "\n  ;");
		os.Append("\n#ifdef __GNUC__\n#pragma GCC diagnostic pop\n#endif\n\n");
		os.AppendF($"{classPrefix.IsEmpty ? "static constexpr" : "const"} llvm::StringTable\n{classPrefix}{name} = {name}Storage;\n");
	}
}
