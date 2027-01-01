// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Decompression for what llvm/lib/Support/Compression.cpp does with zlib. Written from the descriptions of the formats in RFC 1950 and RFC 1951.
using System;
using System.Collections;

namespace BeefLLVM.Support;

/// Reads data in the zlib format.
struct Inflate
{
	const int cMaxBits = 15;
	static readonly uint16[?] cLengthBases = .(3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258);
	static readonly uint8[?] cLengthBits = .(0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0);
	static readonly uint16[?] cDistanceBases = .(1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097,
		6145, 8193, 12289, 16385, 24577);
	static readonly uint8[?] cCodeOrder = .(16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15);

	/// Canonical codes: the number of codes of each length, and the symbols in the order of their codes.
	struct Code
	{
		public uint16[cMaxBits + 1] mCounts;
		public uint16[288] mSymbols;

		public this(Span<uint8> lengths)
		{
			mCounts = default;
			mSymbols = default;
			for (let length in lengths)
				mCounts[length]++;
			mCounts[0] = 0;
			uint16[cMaxBits + 2] starts = default;
			for (int i = 1; i <= cMaxBits; i++)
				starts[i + 1] = starts[i] + mCounts[i];
			for (int i < lengths.Length)
			{
				if (lengths[i] != 0)
					mSymbols[starts[lengths[i]]++] = (.)i;
			}
		}
	}

	Span<uint8> mInput;
	int mPosition;
	uint32 mBits;
	int mNumBits;

	Result<int> Bits(int count) mut
	{
		while (mNumBits < count)
		{
			if (mPosition >= mInput.Length)
				return .Err;
			mBits |= (uint32)mInput[mPosition++] << mNumBits;
			mNumBits += 8;
		}
		let result = (int)(mBits & ((1U << count) - 1));
		mBits >>= count;
		mNumBits -= count;
		return result;
	}

	Result<int> Symbol(ref Code code) mut
	{
		int value = 0, first = 0, index = 0;
		for (int length = 1; length <= cMaxBits; length++)
		{
			value |= Try!(Bits(1));
			let count = (int)code.mCounts[length];
			if (value - first < count)
				return (int)code.mSymbols[index + value - first];
			index += count;
			first = (first + count) << 1;
			value <<= 1;
		}
		return .Err;
	}

	Result<void> ReadCodes(ref Code literals, ref Code distances) mut
	{
		let numLiterals = Try!(Bits(5)) + 257, numDistances = Try!(Bits(5)) + 1, numCodes = Try!(Bits(4)) + 4;
		uint8[320] lengths = default;
		for (int i < numCodes)
			lengths[cCodeOrder[i]] = (.)Try!(Bits(3));
		var code = Code(.(&lengths, 19));
		lengths = default;
		for (int i = 0; i < numLiterals + numDistances;)
		{
			let symbol = Try!(Symbol(ref code));
			if (symbol < 16)
			{
				lengths[i++] = (.)symbol;
				continue;
			}
			uint8 length = 0;
			int count;
			if (symbol == 16)
			{
				if (i == 0)
					return .Err;
				length = lengths[i - 1];
				count = 3 + Try!(Bits(2));
			}
			else
				count = (symbol == 17) ? 3 + Try!(Bits(3)) : 11 + Try!(Bits(7));
			if (i + count > numLiterals + numDistances)
				return .Err;
			for (int j < count)
				lengths[i++] = length;
		}
		literals = Code(.(&lengths, numLiterals));
		distances = Code(.(&lengths[numLiterals], numDistances));
		return .Ok;
	}

	Result<void> Block(List<uint8> output) mut
	{
		let kind = Try!(Bits(2));
		if (kind == 0)
		{
			mBits = 0;
			mNumBits = 0;
			if (mPosition + 4 > mInput.Length)
				return .Err;
			let length = (int)mInput[mPosition] | ((int)mInput[mPosition + 1] << 8);
			mPosition += 4;
			if (mPosition + length > mInput.Length)
				return .Err;
			output.AddRange(mInput.Slice(mPosition, length));
			mPosition += length;
			return .Ok;
		}
		if (kind == 3)
			return .Err;
		Code literals = ?, distances = ?;
		if (kind == 1)
		{
			uint8[288] lengths = ?;
			for (int i < 288)
				lengths[i] = (i < 144) ? 8 : (i < 256) ? 9 : (i < 280) ? 7 : 8;
			literals = Code(.(&lengths, 288));
			for (int i < 30)
				lengths[i] = 5;
			distances = Code(.(&lengths, 30));
		}
		else
			Try!(ReadCodes(ref literals, ref distances));
		for (;;)
		{
			let symbol = Try!(Symbol(ref literals));
			if (symbol < 256)
			{
				output.Add((.)symbol);
				continue;
			}
			if (symbol == 256)
				return .Ok;
			if (symbol > 285)
				return .Err;
			let length = cLengthBases[symbol - 257] + Try!(Bits(cLengthBits[symbol - 257]));
			let code = Try!(Symbol(ref distances));
			if (code > 29)
				return .Err;
			let distance = cDistanceBases[code] + Try!(Bits((code < 2) ? 0 : code / 2 - 1));
			if (distance > output.Count)
				return .Err;
			for (int i < length)
				output.Add(output[output.Count - distance]);
		}
	}

	/// Appends the decompressed data, which has to be of this size.
	public static Result<void> Zlib(Span<uint8> data, int size, List<uint8> output)
	{
		// The header has no dictionary and is a multiple of 31.
		if ((data.Length < 6) || ((data[0] & 15) != 8) || ((((int)data[0] << 8) | data[1]) % 31 != 0) || ((data[1] & 0x20) != 0))
			return .Err;
		var stream = Inflate() { mInput = data.Slice(2, data.Length - 6) };
		let start = output.Count;
		for (bool isLast = false; !isLast;)
		{
			isLast = Try!(stream.Bits(1)) != 0;
			Try!(stream.Block(output));
		}
		uint32 a = 1, b = 0;
		for (int i = start; i < output.Count; i++)
		{
			a = (a + output[i]) % 65521;
			b = (b + a) % 65521;
		}
		uint32 checksum = 0;
		for (int i < 4)
			checksum = (checksum << 8) | data[data.Length - 4 + i];
		return ((output.Count - start == size) && (checksum == ((b << 16) | a))) ? .Ok : .Err;
	}
}
