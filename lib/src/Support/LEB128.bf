// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Support/LEB128.h
using System;
using System.Collections;

namespace BeefLLVM.Support;

/// Integers in groups of seven bits, lowest first. All but the last byte have the high bit set.
static class LEB128
{
	public static int GetULEB128Size(uint64 value)
	{
		int size = 1;
		for (var rest = value >> 7; rest != 0; rest >>= 7)
			size++;
		return size;
	}

	public static int GetSLEB128Size(int64 value)
	{
		int size = 1;
		for (var rest = value; (rest < -64) || (rest > 63); rest >>= 7)
			size++;
		return size;
	}

	/// Appends value with at least padTo bytes.
	public static void EncodeULEB128(uint64 value, List<uint8> bytes, int padTo = 0)
	{
		var rest = value;
		for (int count = 1;; count++)
		{
			let byte = (uint8)(rest & 0x7F);
			rest >>= 7;
			let more = (rest != 0) || (count < padTo);
			bytes.Add(more ? (byte | 0x80) : byte);
			if (!more)
				break;
		}
	}

	/// Appends value with at least padTo bytes.
	public static void EncodeSLEB128(int64 value, List<uint8> bytes, int padTo = 0)
	{
		var rest = value;
		for (int count = 1;; count++)
		{
			let byte = (uint8)(rest & 0x7F);
			rest >>= 7;
			let more = (rest != (((byte & 0x40) != 0) ? -1 : 0)) || (count < padTo);
			bytes.Add(more ? (byte | 0x80) : byte);
			if (!more)
				break;
		}
	}

	[Test]
	static void TestEncode()
	{
		void Check(bool isSigned, int64 value, int padTo, params Span<uint8> expected)
		{
			let bytes = scope List<uint8>();
			if (isSigned)
				EncodeSLEB128(value, bytes, padTo);
			else
				EncodeULEB128((.)value, bytes, padTo);
			Test.Assert(bytes.Count == expected.Length);
			for (int i < bytes.Count)
				Test.Assert(bytes[i] == expected[i]);
		}

		// From llvm/unittests/Support/LEB128Test.cpp
		Check(false, 0, 0, 0x00);
		Check(false, 127, 0, 0x7F);
		Check(false, 128, 0, 0x80, 0x01);
		Check(false, 0x100, 0, 0x80, 0x02);
		Check(false, 0x7F, 3, 0xFF, 0x80, 0x00);
		Check(true, 63, 0, 0x3F);
		Check(true, 64, 0, 0xC0, 0x00);
		Check(true, -1, 0, 0x7F);
		Check(true, -64, 0, 0x40);
		Check(true, -65, 0, 0xBF, 0x7F);
		Check(true, 1, 2, 0x81, 0x00);
		Check(true, -2, 3, 0xFE, 0xFF, 0x7F);
	}
}
