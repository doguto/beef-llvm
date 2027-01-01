// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/StringTableBuilder.cpp
using System;
using System.Collections;

namespace BeefLLVM.MC;

/// The string table of an object, in which strings share space with others they are the end of. The strings must outlive it.
class StringTableBuilder
{
	public enum Format
	{
		/// Starts with an empty string.
		case ELF;
		/// Starts with the size in four bytes.
		case COFF;
	}

	readonly Format mFormat;
	Dictionary<StringView, int> mOffsets = new .() ~ delete _;
	List<uint8> mData = new .() ~ delete _;

	public this(Format format = .ELF)
	{
		mFormat = format;
	}

	public void Add(StringView string) => mOffsets.TryAdd(string, 0);

	/// Compares from the end, putting strings behind those they are the end of.
	static int CompareTails(StringView lhs, StringView rhs)
	{
		for (int i = 1;; i++)
		{
			let l = (i <= lhs.Length) ? (int)(uint8)lhs[lhs.Length - i] : -1;
			let r = (i <= rhs.Length) ? (int)(uint8)rhs[rhs.Length - i] : -1;
			if (l != r)
				return r <=> l;
			if (l == -1)
				return 0;
		}
	}

	/// Assigns the offsets. No string can be added after that.
	public void Finalize()
	{
		let strings = scope List<StringView>(mOffsets.Keys);
		strings.Sort(scope (lhs, rhs) => CompareTails(lhs, rhs));
		for (int i < (mFormat == .ELF) ? 1 : 4)
			mData.Add(0);
		StringView previous = default;
		for (let string in strings)
		{
			if (previous.EndsWith(string))
			{
				mOffsets[string] = mData.Count - string.Length - 1;
				continue;
			}
			mOffsets[string] = mData.Count;
			mData.AddRange(Span<uint8>((.)string.Ptr, string.Length));
			mData.Add(0);
			previous = string;
		}
		if (mFormat == .ELF)
			mOffsets[""] = 0;
		else
		{
			for (int i < 4)
				mData[i] = (uint8)(mData.Count >> (i * 8));
		}
	}

	public uint32 GetOffset(StringView string) => (.)mOffsets[string];
	public Span<uint8> Data => mData;

	[Test]
	static void TestTailMerging()
	{
		let table = scope StringTableBuilder();
		for (let string in StringView[?](".text", ".rela.text", "text", "", "b", "ab"))
			table.Add(string);
		table.Finalize();
		Test.Assert(table.GetOffset("") == 0);
		Test.Assert(table.GetOffset(".text") == table.GetOffset(".rela.text") + 5);
		Test.Assert(table.GetOffset("text") == table.GetOffset(".text") + 1);
		Test.Assert(table.GetOffset("b") == table.GetOffset("ab") + 1);
		Test.Assert(table.Data.Length == 1 + 11 + 3);
	}
}
