// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/CRC.cpp
using System;

namespace BeefLLVM.Support;

/// CRC-32 without the inversions at the beginning and the end. ("JAMCRC")
struct JamCRC
{
	static uint32[256] sTable = MakeTable();

	public uint32 mCRC = uint32.MaxValue;

	static uint32[256] MakeTable()
	{
		uint32[256] table = default;
		for (int i < 256)
		{
			var value = (uint32)i;
			for (int bit < 8)
				value = ((value & 1) != 0) ? (value >> 1) ^ 0xEDB88320 : value >> 1;
			table[i] = value;
		}
		return table;
	}

	public void Update(Span<uint8> data) mut
	{
		for (let byte in data)
			mCRC = sTable[(mCRC ^ byte) & 0xFF] ^ (mCRC >> 8);
	}
}
