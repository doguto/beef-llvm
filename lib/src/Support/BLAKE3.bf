// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/BLAKE3/blake3.c and blake3_portable.c. Their notice:
/*
 * Released into the public domain with CC0 1.0
 * See 'llvm/lib/Support/BLAKE3/LICENSE' for info.
 * SPDX-License-Identifier: CC0-1.0
 */
using System;
using System.Collections;

namespace BeefLLVM.Support;

/// A hash of numbers, of which upstream uses the first eight bytes for the frames of profiles of allocations.
class BLAKE3
{
	const int cBlock = 64, cChunk = 1024;
	const uint32 cChunkStart = 1, cChunkEnd = 2, cParent = 4, cRoot = 8;

	static uint32[8] sInitial = .(0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19);
	static uint8[16] sOrder = .(2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8);

	List<uint8> mBytes = new .() ~ delete _;

	public void Add(uint64 value, int size = 8)
	{
		for (int i < size)
			mBytes.Add((uint8)(value >> (i * 8)));
	}

	static void Mix(ref uint32[16] state, int a, int b, int c, int d, uint32 x, uint32 y)
	{
		static uint32 Rotate(uint32 value, int count) => (value >> count) | (value << (32 - count));
		state[a] = state[a] &+ state[b] &+ x;
		state[d] = Rotate(state[d] ^ state[a], 16);
		state[c] = state[c] &+ state[d];
		state[b] = Rotate(state[b] ^ state[c], 12);
		state[a] = state[a] &+ state[b] &+ y;
		state[d] = Rotate(state[d] ^ state[a], 8);
		state[c] = state[c] &+ state[d];
		state[b] = Rotate(state[b] ^ state[c], 7);
	}

	static uint32[8] Compress(uint32[8] chaining, uint32[16] block, uint64 counter, int length, uint32 flags)
	{
		var words = block;
		uint32[16] state = .();
		for (int i < 8)
			state[i] = chaining[i];
		for (int i < 4)
			state[8 + i] = sInitial[i];
		state[12] = (uint32)counter;
		state[13] = (uint32)(counter >> 32);
		state[14] = (uint32)length;
		state[15] = flags;
		for (int round < 7)
		{
			for (int i < 4)
				Mix(ref state, i, 4 + i, 8 + i, 12 + i, words[2 * i], words[2 * i + 1]);
			for (int i < 4)
				Mix(ref state, i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4, words[8 + 2 * i], words[9 + 2 * i]);
			let old = words;
			for (int i < 16)
				words[i] = old[sOrder[i]];
		}
		uint32[8] result = .();
		for (int i < 8)
			result[i] = state[i] ^ state[i + 8];
		return result;
	}

	static uint32[8] HashChunk(Span<uint8> bytes, uint64 index, uint32 rootFlag)
	{
		var chaining = sInitial;
		int position = 0;
		repeat
		{
			let length = Math.Min(cBlock, bytes.Length - position);
			uint32[16] words = .();
			for (int i < length)
				words[i / 4] |= (uint32)bytes[position + i] << (8 * (i % 4));
			uint32 flags = (position == 0) ? cChunkStart : 0;
			position += length;
			if (position == bytes.Length)
				flags |= cChunkEnd | rootFlag;
			chaining = Compress(chaining, words, index, length, flags);
		}
		while (position < bytes.Length);
		return chaining;
	}

	/// The left part of a tree is the largest complete one that leaves something for the right part.
	static uint32[8] HashTree(Span<uint8> bytes, uint64 index, uint32 rootFlag)
	{
		if (bytes.Length <= cChunk)
			return HashChunk(bytes, index, rootFlag);
		int left = cChunk;
		while (left * 2 < bytes.Length)
			left *= 2;
		let first = HashTree(bytes.Slice(0, left), index, 0), second = HashTree(bytes.Slice(left), index + (uint64)(left / cChunk), 0);
		uint32[16] words = .();
		for (int i < 8)
		{
			words[i] = first[i];
			words[8 + i] = second[i];
		}
		return Compress(sInitial, words, 0, cBlock, cParent | rootFlag);
	}

	/// The first eight bytes of the hash. Starts anew after that.
	public uint64 Finish()
	{
		let hash = HashTree(mBytes, 0, cRoot);
		mBytes.Clear();
		return ((uint64)hash[1] << 32) | hash[0];
	}
}
