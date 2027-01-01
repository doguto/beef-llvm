// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/BLAKE3/{blake3,blake3_portable}.c, for input that is in memory as a whole.
// That code was released into the public domain with CC0 1.0, alternatively it is licensed under the Apache License 2.0, see licenses/LICENSE.blake3.
// Copyright 2019 Jack O'Connor and Samuel Neves
using System;

namespace BeefLLVM.Support;

/// The BLAKE3 hash function.
static class BLAKE3
{
	const int cBlockLength = 64, cChunkLength = 1024;
	const uint32 cChunkStart = 1, cChunkEnd = 2, cParent = 4, cRoot = 8;

	static uint32[8] sInitial = .(0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19);
	static uint8[16] sPermutation = .(2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8);

	static uint32 RotateRight(uint32 value, int count) => (value >> count) | (value << (32 - count));

	static void Mix(ref uint32[16] state, int a, int b, int c, int d, uint32 x, uint32 y)
	{
		state[a] = state[a] &+ state[b] &+ x;
		state[d] = RotateRight(state[d] ^ state[a], 16);
		state[c] = state[c] &+ state[d];
		state[b] = RotateRight(state[b] ^ state[c], 12);
		state[a] = state[a] &+ state[b] &+ y;
		state[d] = RotateRight(state[d] ^ state[a], 8);
		state[c] = state[c] &+ state[d];
		state[b] = RotateRight(state[b] ^ state[c], 7);
	}

	static uint32[8] Compress(uint32[8] value, uint32[16] block, int blockLength, uint64 counter, uint32 flags)
	{
		var message = block;
		uint32[16] state = .(value[0], value[1], value[2], value[3], value[4], value[5], value[6], value[7],
			sInitial[0], sInitial[1], sInitial[2], sInitial[3], (uint32)(counter & 0xffffffff), (uint32)(counter >> 32), (uint32)blockLength, flags);
		for (int round < 7)
		{
			// Mix the columns.
			Mix(ref state, 0, 4, 8, 12, message[0], message[1]);
			Mix(ref state, 1, 5, 9, 13, message[2], message[3]);
			Mix(ref state, 2, 6, 10, 14, message[4], message[5]);
			Mix(ref state, 3, 7, 11, 15, message[6], message[7]);
			// Mix the rows.
			Mix(ref state, 0, 5, 10, 15, message[8], message[9]);
			Mix(ref state, 1, 6, 11, 12, message[10], message[11]);
			Mix(ref state, 2, 7, 8, 13, message[12], message[13]);
			Mix(ref state, 3, 4, 9, 14, message[14], message[15]);
			let previous = message;
			for (int i < 16)
				message[i] = previous[sPermutation[i]];
		}
		uint32[8] result = ?;
		for (int i < 8)
			result[i] = state[i] ^ state[i + 8];
		return result;
	}

	/// The value of a part of the input, which starts at the given chunk. flags are for the last step.
	static uint32[8] HashTree(Span<uint8> data, uint64 chunk, uint32 flags)
	{
		if (data.Length <= cChunkLength)
		{
			var value = sInitial;
			int offset = 0;
			while (true)
			{
				let length = Math.Min(data.Length - offset, cBlockLength);
				uint32[16] block = default;
				for (int i < length)
					block[i / 4] |= (uint32)data[offset + i] << (i % 4 * 8);
				let isLast = offset + length == data.Length;
				value = Compress(value, block, length, chunk, ((offset == 0) ? cChunkStart : 0) | (isLast ? (cChunkEnd | flags) : 0));
				if (isLast)
					return value;
				offset += length;
			}
		}
		// The left side is the largest complete tree that leaves something for the right one.
		int left = cChunkLength;
		while (left * 2 < data.Length)
			left *= 2;
		let leftValue = HashTree(data.Slice(0, left), chunk, 0);
		let rightValue = HashTree(data.Slice(left), chunk + (uint64)(left / cChunkLength), 0);
		uint32[16] block = ?;
		for (int i < 8)
		{
			block[i] = leftValue[i];
			block[i + 8] = rightValue[i];
		}
		return Compress(sInitial, block, cBlockLength, 0, cParent | flags);
	}

	public static uint8[32] Hash(Span<uint8> data)
	{
		let value = HashTree(data, 0, cRoot);
		uint8[32] result = ?;
		for (int i < 32)
			result[i] = (uint8)((value[i / 4] >> (i % 4 * 8)) & 0xff);
		return result;
	}
}
