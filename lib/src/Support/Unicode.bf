// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/Unicode.cpp, with the parts of ConvertUTF.cpp that it uses
//
// The notice of ConvertUTF.cpp follows. This is a modified version of that software: its
// decoding of UTF-8 has been rewritten in Beef.
/*
 * Copyright © 1991-2015 Unicode, Inc. All rights reserved.
 * Distributed under the Terms of Use in
 * http://www.unicode.org/copyright.html.
 *
 * Permission is hereby granted, free of charge, to any person obtaining
 * a copy of the Unicode data files and any associated documentation
 * (the "Data Files") or Unicode software and any associated documentation
 * (the "Software") to deal in the Data Files or Software
 * without restriction, including without limitation the rights to use,
 * copy, modify, merge, publish, distribute, and/or sell copies of
 * the Data Files or Software, and to permit persons to whom the Data Files
 * or Software are furnished to do so, provided that
 * (a) this copyright and permission notice appear with all copies
 * of the Data Files or Software,
 * (b) this copyright and permission notice appear in associated
 * documentation, and
 * (c) there is clear notice in each modified Data File or in the Software
 * as well as in the documentation associated with the Data File(s) or
 * Software that the data or software has been modified.
 *
 * THE DATA FILES AND SOFTWARE ARE PROVIDED "AS IS", WITHOUT WARRANTY OF
 * ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE
 * WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
 * NONINFRINGEMENT OF THIRD PARTY RIGHTS.
 * IN NO EVENT SHALL THE COPYRIGHT HOLDER OR HOLDERS INCLUDED IN THIS
 * NOTICE BE LIABLE FOR ANY CLAIM, OR ANY SPECIAL INDIRECT OR CONSEQUENTIAL
 * DAMAGES, OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE,
 * DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER
 * TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR
 * PERFORMANCE OF THE DATA FILES OR SOFTWARE.
 *
 * Except as contained in this notice, the name of a copyright holder
 * shall not be used in advertising or otherwise to promote the sale,
 * use or other dealings in these Data Files or Software without prior
 * written authorization of the copyright holder.
 */
using System;

namespace BeefLLVM.Support;

static class Unicode
{
	public const int32 cNotPrintable = -1;
	public const int32 cInvalidUTF8 = -2;

	/// Whether sorted pairs of first and last characters contain a character.
	static bool Contains(Span<uint32> ranges, uint32 character)
	{
		int low = 0;
		int high = ranges.Length / 2;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (character > ranges[middle * 2 + 1])
				low = middle + 1;
			else
				high = middle;
		}
		return (low < ranges.Length / 2) && (character >= ranges[low * 2]);
	}

	public static bool IsPrintable(uint32 character) => (character == 0xAD) || Contains(UnicodeRanges.cPrintable, character);
	public static bool IsFormatting(uint32 character) => Contains(UnicodeRanges.cFormatting, character);

	/// The character that a character is the same as when case does not matter.
	public static uint32 Fold(uint32 character)
	{
		int low = 0;
		int high = UnicodeRanges.cFold.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (character > UnicodeRanges.cFold[middle].1)
				low = middle + 1;
			else
				high = middle;
		}
		if (low == UnicodeRanges.cFold.Count)
			return character;
		let run = UnicodeRanges.cFold[low];
		return ((character >= run.0) && ((character - run.0) % run.2 == 0)) ? (uint32)((int32)character + run.3) : character;
	}

	/// Takes the first character off a text, or as many bytes as can not be the start of one, which stand for U+FFFD.
	public static uint32 TakeCharacter(ref StringView text)
	{
		let first = (uint8)text[0];
		let length = ((first < 0x80) || (first >= 0xC2) && (first <= 0xF4)) ? SequenceLength(first) : 1;
		// The second byte has to rule out overlong forms, surrogates and what is past 0x10FFFF.
		let low = (first == 0xE0) ? 0xA0 : (first == 0xF0) ? 0x90 : 0x80;
		let high = (first == 0xED) ? 0x9F : (first == 0xF4) ? 0x8F : 0xBF;
		int count = 1;
		while ((count < length) && (count < text.Length))
		{
			let next = (uint8)text[count];
			if ((next < ((count == 1) ? low : 0x80)) || (next > ((count == 1) ? high : 0xBF)))
				break;
			count++;
		}
		let isValid = Decode(text.Substring(0, count), var character);
		text.RemoveFromStart(count);
		return (isValid && (count == length)) ? character : 0xFFFD;
	}

	/// How many bytes a sequence has by its first byte, valid or not.
	public static int SequenceLength(uint8 first) =>
		(first < 0xC0) ? 1 : (first < 0xE0) ? 2 : (first < 0xF0) ? 3 : (first < 0xF8) ? 4 : (first < 0xFC) ? 5 : 6;

	/// The character of a whole sequence. Overlong forms, surrogates and numbers past 0x10FFFF are invalid.
	public static bool Decode(StringView sequence, out uint32 character)
	{
		character = 0;
		if (sequence.IsEmpty)
			return false;
		let first = (uint8)sequence[0];
		let length = SequenceLength(first);
		if (length != sequence.Length)
			return false;
		if (length == 1)
		{
			character = first;
			return first < 0x80;
		}
		if (length > 4)
			return false;
		character = first & ((uint32)0x7F >> length);
		for (int i = 1; i < length; i++)
		{
			let next = (uint8)sequence[i];
			if ((next & 0xC0) != 0x80)
				return false;
			character = (character << 6) | (uint32)(next & 0x3F);
		}
		let minimum = (length == 2) ? (uint32)0x80 : (length == 3) ? 0x800 : 0x10000;
		return (character >= minimum) && (character <= 0x10FFFF) && ((character < 0xD800) || (character > 0xDFFF));
	}

	/// How many columns the text takes on a terminal, or one of the two negative codes.
	public static int32 ColumnWidth(StringView text)
	{
		int32 width = 0;
		int length;
		for (int i = 0; i < text.Length; i += length)
		{
			length = SequenceLength((uint8)text[i]);
			if (length == 1)
			{
				if ((text[i] < ' ') || (text[i] > '~'))
					return cNotPrintable;
				width++;
				continue;
			}
			uint32 character = 0;
			if ((i + length > text.Length) || !Decode(text.Substring(i, length), out character))
				return cInvalidUTF8;
			if (!IsPrintable(character))
				return cNotPrintable;
			if (!Contains(UnicodeRanges.cCombiningCharacter, character))
				width += Contains(UnicodeRanges.cDoubleWidthCharacter, character) ? 2 : 1;
		}
		return width;
	}
}
