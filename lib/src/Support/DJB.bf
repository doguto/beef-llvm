// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/DJB.cpp and llvm/include/llvm/Support/DJB.h
using System;

namespace BeefLLVM.Support;

/// The hash functions of the tables of names in debug information.
static class DJB
{
	public const uint32 cStart = 5381;

	public static uint32 Hash(StringView text, uint32 start = cStart)
	{
		var hash = start;
		for (let c in text.RawChars)
			hash = hash &* 33 &+ (uint8)c;
		return hash;
	}

	/// The same for texts that differ in case only, by the rules of DWARF 5.
	public static uint32 FoldedHash(StringView text)
	{
		var hash = cStart;
		var rest = text;
		while (!rest.IsEmpty)
		{
			var character = Unicode.TakeCharacter(ref rest);
			// Both of the letters i that Turkish has are taken as the usual one.
			character = ((character == 0x130) || (character == 0x131)) ? (uint32)'i' : Unicode.Fold(character);
			char8[4] bytes;
			int count = 0;
			if (character < 0x80)
				bytes[count++] = (.)character;
			else if (character < 0x800)
			{
				bytes[count++] = (.)(0xC0 | (character >> 6));
				bytes[count++] = (.)(0x80 | (character & 0x3F));
			}
			else
			{
				if (character < 0x10000)
					bytes[count++] = (.)(0xE0 | (character >> 12));
				else
				{
					bytes[count++] = (.)(0xF0 | (character >> 18));
					bytes[count++] = (.)(0x80 | ((character >> 12) & 0x3F));
				}
				bytes[count++] = (.)(0x80 | ((character >> 6) & 0x3F));
				bytes[count++] = (.)(0x80 | (character & 0x3F));
			}
			hash = Hash(StringView(&bytes[0], count), hash);
		}
		return hash;
	}
}
