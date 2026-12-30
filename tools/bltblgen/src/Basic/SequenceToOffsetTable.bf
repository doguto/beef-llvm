// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Basic/SequenceToOffsetTable.h
using System;
using System.Collections;

namespace bltblgen;

/// Lays out sequences in one table, where a sequence that ends another one shares its place.
class SequenceToOffsetTable<T> where T : struct where int : operator T <=> T
{
	class Sequence
	{
		public T[] mItems ~ delete _;
		public int mOffset;

		public this(Span<T> items)
		{
			mItems = new T[items.Length];
			items.CopyTo(mItems);
		}

		public bool HasEnd(Span<T> items)
		{
			if (items.Length > mItems.Count)
				return false;
			for (int i < items.Length)
			{
				if ((mItems[mItems.Count - 1 - i] <=> items[items.Length - 1 - i]) != 0)
					return false;
			}
			return true;
		}
	}

	/// In the order of their items from the last to the first, which puts a sequence right after its ends.
	List<Sequence> mSequences = new .() ~ DeleteContainerAndItems!(_);
	T? mTerminator;
	/// The number of items in the table, known after Layout.
	public int mCount;

	public this(T? terminator = null)
	{
		mTerminator = terminator;
	}

	static int Compare(Span<T> a, Span<T> b)
	{
		for (int i = 1; i <= Math.Min(a.Length, b.Length); i++)
		{
			let order = a[a.Length - i] <=> b[b.Length - i];
			if (order != 0)
				return order;
		}
		return a.Length <=> b.Length;
	}

	/// The position of the first sequence that is not before the items.
	int Find(Span<T> items)
	{
		int low = 0, high = mSequences.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (Compare(mSequences[middle].mItems, items) < 0)
				low = middle + 1;
			else
				high = middle;
		}
		return low;
	}

	/// Adds a sequence. All have to be added before Layout.
	public void Add(Span<T> items)
	{
		let position = Find(items);
		if ((position < mSequences.Count) && mSequences[position].HasEnd(items))
			return;
		let sequence = new Sequence(items);
		if ((position > 0) && sequence.HasEnd(mSequences[position - 1].mItems))
		{
			delete mSequences[position - 1];
			mSequences[position - 1] = sequence;
		}
		else
			mSequences.Insert(position, sequence);
	}

	public void Layout()
	{
		for (let sequence in mSequences)
		{
			sequence.mOffset = mCount;
			mCount += sequence.mItems.Count + (mTerminator.HasValue ? 1 : 0);
		}
	}

	/// Where the items are in the table.
	public int Get(Span<T> items)
	{
		let sequence = mSequences[Find(items)];
		return sequence.mOffset + sequence.mItems.Count - items.Length;
	}

	/// Appends the table as the body of an array initializer.
	public void Emit(String strBuffer, delegate void(String strBuffer, T item) appendItem)
	{
		for (let sequence in mSequences)
		{
			strBuffer.AppendF($"  /* {sequence.mOffset} */ ");
			for (let item in sequence.mItems)
			{
				appendItem(strBuffer, item);
				strBuffer.Append(", ");
			}
			if (mTerminator.HasValue)
			{
				appendItem(strBuffer, mTerminator.Value);
				strBuffer.Append(',');
			}
			strBuffer.Append('\n');
		}
		if (mCount == 0)
		{
			strBuffer.Append("  /* dummy */ ");
			appendItem(strBuffer, default);
			strBuffer.Append('\n');
		}
	}

	public Enumerator GetEnumerator() => .(this);

	/// Goes over the sequences in the table and their offsets.
	public struct Enumerator : IEnumerator<(Span<T> items, int offset)>
	{
		SequenceToOffsetTable<T> mTable;
		int mIndex;

		public this(SequenceToOffsetTable<T> table)
		{
			mTable = table;
			mIndex = 0;
		}

		public Result<(Span<T> items, int offset)> GetNext() mut
		{
			if (mIndex == mTable.mSequences.Count)
				return .Err;
			let sequence = mTable.mSequences[mIndex++];
			return .Ok((sequence.mItems, sequence.mOffset));
		}
	}
}

/// A table of strings that end with a zero.
class StringOffsetTable
{
	/// Set by -long-string-literals=0, for compilers that do not accept long literals.
	public static bool sAsCharacters;

	SequenceToOffsetTable<char8> mTable = new .('\0') ~ delete _;

	public void Add(StringView str) => mTable.Add(str);
	public void Layout() => mTable.Layout();
	public int Get(StringView str) => mTable.Get(str);
	/// The number of characters in the table, known after Layout.
	public int Count => mTable.mCount;

	/// Appends a character as in a string literal of C++.
	public static void AppendEscaped(String strBuffer, StringView str)
	{
		for (let c in str.RawChars)
		{
			switch (c)
			{
			case '\\': strBuffer.Append(@"\\");
			case '\t': strBuffer.Append(@"\t");
			case '\n': strBuffer.Append(@"\n");
			case '"': strBuffer.Append("\\\"");
			default:
				if ((c >= ' ') && (c <= '~'))
				{
					strBuffer.Append(c);
					continue;
				}
				strBuffer.Append('\\');
				for (int shift = 6; shift >= 0; shift -= 3)
					strBuffer.Append((char8)('0' + (((uint8)c >> shift) & 7)));
			}
		}
	}

	static void AppendCharacter(String strBuffer, char8 c)
	{
		if ((c > ' ') && (c <= '~'))
			strBuffer.AppendF($"'{((c == '\\') || (c == '\'')) ? "\\" : ""}{c}'");
		else
			strBuffer.AppendF($"{(uint8)c}");
	}

	/// Appends a definition of the table.
	public void Emit(String strBuffer, StringView declaration)
	{
		if (sAsCharacters)
		{
			strBuffer.AppendF($"{declaration} = {{\n");
			mTable.Emit(strBuffer, scope => AppendCharacter);
			strBuffer.Append("  0\n};\n\n");
			return;
		}
		strBuffer.Append("\n#ifdef __GNUC__\n#pragma GCC diagnostic push\n#pragma GCC diagnostic ignored \"-Woverlength-strings\"\n#endif\n");
		strBuffer.AppendF($"{declaration} = {{\n");
		for (let (str, offset) in mTable)
		{
			strBuffer.AppendF($"  /* {offset} */ \"");
			AppendEscaped(strBuffer, .(str.Ptr, str.Length));
			strBuffer.Append("\\000\"\n");
		}
		strBuffer.Append("};\n#ifdef __GNUC__\n#pragma GCC diagnostic pop\n#endif\n\n");
	}
}
