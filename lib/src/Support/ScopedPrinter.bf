// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Support/ScopedPrinter.h and llvm/lib/Support/ScopedPrinter.cpp
using System;
using System.Collections;

namespace BeefLLVM.Support;

struct EnumEntry : this(StringView mName, StringView mAltName, uint32 mValue)
{
	/// The alternative name of the value, or its hexadecimal digits.
	public static void AltName(Span<EnumEntry> entries, uint64 value, String strBuffer)
	{
		for (let entry in entries)
		{
			if (entry.mValue == value)
			{
				strBuffer.Append(entry.mAltName);
				return;
			}
		}
		OutStream.AppendHex(strBuffer, value);
	}

	public static bool Find(Span<EnumEntry> entries, uint64 value, out EnumEntry found)
	{
		for (let entry in entries)
		{
			if (entry.mValue == value)
			{
				found = entry;
				return true;
			}
		}
		found = default;
		return false;
	}
}

/// Labelled values in nested braces and brackets.
class ScopedPrinter
{
	public readonly OutStream mOut;
	public int mIndent;

	public this(OutStream stream)
	{
		mOut = stream;
	}

	public OutStream StartLine()
	{
		for (int i < mIndent)
			mOut.Write("  ");
		return mOut;
	}

	public void Unindent()
	{
		mIndent = Math.Max(mIndent - 1, 0);
	}

	public void ObjectBegin(StringView label = "") => Begin(label, '{');
	public void ArrayBegin(StringView label = "") => Begin(label, '[');

	void Begin(StringView label, char8 symbol)
	{
		StartLine().Write(label);
		if (!label.IsEmpty)
			mOut.Write(' ');
		mOut.Write(symbol).Write('\n');
		mIndent++;
	}

	public void ObjectEnd()
	{
		Unindent();
		StartLine().Write("}\n");
	}

	public void ArrayEnd()
	{
		Unindent();
		StartLine().Write("]\n");
	}

	public void Text(StringView text) => StartLine().Write(text).Write('\n');
	public void Text(StringView label, StringView text) => StartLine().Write(label).Write(": ").Write(text).Write('\n');
	public void Number(StringView label, uint64 value) => StartLine().Write(label).Write(": ").Dec(value).Write('\n');
	public void SNumber(StringView label, int64 value) => StartLine().Write(label).Write(": ").SDec(value).Write('\n');
	public void Number(StringView label, StringView text, uint64 value) => StartLine().Write(label).Write(": ").Write(text).Write(" (").Dec(value).Write(")\n");
	public void Hex(StringView label, uint64 value) => StartLine().Write(label).Write(": ").HexNumber(value).Write('\n');
	public void Hex(StringView label, StringView text, uint64 value) => StartLine().Write(label).Write(": ").Write(text).Write(" (").HexNumber(value).Write(")\n");
	public void Boolean(StringView label, bool value) => Text(label, value ? "Yes" : "No");

	public void Enum(StringView label, uint64 value, Span<EnumEntry> entries)
	{
		if (EnumEntry.Find(entries, value, let entry))
			Hex(label, entry.mName, value);
		else
			Hex(label, value);
	}

	/// The flags of value by name. Bits under one of the masks are the value of a field instead of a set of flags.
	public void Flags(StringView label, uint64 value, Span<EnumEntry> entries, params Span<uint32> masks)
	{
		let set = scope List<EnumEntry>();
		for (let entry in entries)
		{
			if (entry.mValue == 0)
				continue;
			uint32 mask = 0;
			for (let candidate in masks)
			{
				if ((entry.mValue & candidate) != 0)
				{
					mask = candidate;
					break;
				}
			}
			if ((mask != 0) ? ((value & mask) == entry.mValue) : ((value & entry.mValue) == entry.mValue))
				set.Add(entry);
		}
		FlagList(label, value, set);
	}

	public void FlagList(StringView label, uint64 value, List<EnumEntry> set)
	{
		set.Sort(scope (a, b) => StringView.Compare(a.mName, b.mName, false));
		StartLine().Write(label).Write(" [ (").HexNumber(value).Write(")\n");
		for (let entry in set)
			StartLine().Write("  ").Write(entry.mName).Write(" (").HexNumber(entry.mValue).Write(")\n");
		StartLine().Write("]\n");
	}

	/// The set bits of value.
	public void Bits(StringView label, uint64 value)
	{
		StartLine().Write(label).Write(" [ (").HexNumber(value).Write(")\n");
		for (int bit < 64)
		{
			if (((value >> bit) & 1) != 0)
				StartLine().Write("  ").HexNumber(1UL << bit).Write('\n');
		}
		StartLine().Write("]\n");
	}

	public void Strings(StringView label, Span<StringView> items)
	{
		StartLine().Write(label).Write(": [");
		for (let item in items)
			mOut.Write((@item.Index == 0) ? "" : ", ").Write(item);
		mOut.Write("]\n");
	}

	public void Numbers<T>(StringView label, Span<T> items) where uint64 : operator explicit T
	{
		StartLine().Write(label).Write(": [");
		for (let item in items)
			mOut.Write((@item.Index == 0) ? "" : ", ").Dec((uint64)item);
		mOut.Write("]\n");
	}

	public void Binary(StringView label, StringView text, Span<uint8> data, bool block = false)
	{
		StartLine().Write(label);
		if (block || (data.Length > 16))
		{
			if (!text.IsEmpty)
				mOut.Write(": ").Write(text);
			mOut.Write(" (\n");
			if (!data.IsEmpty)
				mOut.HexBytes(data, true, 0, 16, 4, (mIndent + 1) * 2, true, true).Write('\n');
			StartLine().Write(")\n");
			return;
		}
		mOut.Write(':');
		if (!text.IsEmpty)
			mOut.Write(' ').Write(text);
		mOut.Write(" (");
		if (!data.IsEmpty)
			mOut.HexBytes(data, false, 0, data.Length, 1, 0, true, false);
		mOut.Write(")\n");
	}
}
