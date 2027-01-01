// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of xxh3_64bits and xxHash64 in llvm/lib/Support/xxhash.cpp
/*
 *  xxHash - Extremely Fast Hash algorithm
 *  Copyright (C) 2012-2023, Yann Collet
 *
 *  BSD 2-Clause License (http://www.opensource.org/licenses/bsd-license.php)
 *
 *  Redistribution and use in source and binary forms, with or without
 *  modification, are permitted provided that the following conditions are
 *  met:
 *
 *  * Redistributions of source code must retain the above copyright
 *  notice, this list of conditions and the following disclaimer.
 *  * Redistributions in binary form must reproduce the above
 *  copyright notice, this list of conditions and the following disclaimer
 *  in the documentation and/or other materials provided with the
 *  distribution.
 *
 *  THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
 *  "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
 *  LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
 *  A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
 *  OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
 *  SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
 *  LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
 *  DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
 *  THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
 *  (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
 *  OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
 *
 *  You can contact the author at :
 *  - xxHash homepage: http://www.xxhash.com
 *  - xxHash source repository : https://github.com/Cyan4973/xxHash
 */
using System;

namespace BeefLLVM.Support;

/// The hash behind the iteration order of upstream's string maps, which shows in some output formats.
static class XXHash
{
	const uint32 cPrime32_1 = 0x9E3779B1, cPrime32_2 = 0x85EBCA77, cPrime32_3 = 0xC2B2AE3D;
	const uint64 cPrime1 = 11400714785074694791, cPrime2 = 14029467366897019727, cPrime3 = 1609587929392839161,
		cPrime4 = 9650029242287828579, cPrime5 = 2870177450012600261;
	const uint64 cMix1 = 0x165667919E3779F9, cMix2 = 0x9FB21C651E98DF25;
	const int cStripe = 64;

	static uint8[192] sSecret = .(
		0xb8, 0xfe, 0x6c, 0x39, 0x23, 0xa4, 0x4b, 0xbe, 0x7c, 0x01, 0x81, 0x2c, 0xf7, 0x21, 0xad, 0x1c,
		0xde, 0xd4, 0x6d, 0xe9, 0x83, 0x90, 0x97, 0xdb, 0x72, 0x40, 0xa4, 0xa4, 0xb7, 0xb3, 0x67, 0x1f,
		0xcb, 0x79, 0xe6, 0x4e, 0xcc, 0xc0, 0xe5, 0x78, 0x82, 0x5a, 0xd0, 0x7d, 0xcc, 0xff, 0x72, 0x21,
		0xb8, 0x08, 0x46, 0x74, 0xf7, 0x43, 0x24, 0x8e, 0xe0, 0x35, 0x90, 0xe6, 0x81, 0x3a, 0x26, 0x4c,
		0x3c, 0x28, 0x52, 0xbb, 0x91, 0xc3, 0x00, 0xcb, 0x88, 0xd0, 0x65, 0x8b, 0x1b, 0x53, 0x2e, 0xa3,
		0x71, 0x64, 0x48, 0x97, 0xa2, 0x0d, 0xf9, 0x4e, 0x38, 0x19, 0xef, 0x46, 0xa9, 0xde, 0xac, 0xd8,
		0xa8, 0xfa, 0x76, 0x3f, 0xe3, 0x9c, 0x34, 0x3f, 0xf9, 0xdc, 0xbb, 0xc7, 0xc7, 0x0b, 0x4f, 0x1d,
		0x8a, 0x51, 0xe0, 0x4b, 0xcd, 0xb4, 0x59, 0x31, 0xc8, 0x9f, 0x7e, 0xc9, 0xd9, 0x78, 0x73, 0x64,
		0xea, 0xc5, 0xac, 0x83, 0x34, 0xd3, 0xeb, 0xc3, 0xc5, 0x81, 0xa0, 0xff, 0xfa, 0x13, 0x63, 0xeb,
		0x17, 0x0d, 0xdd, 0x51, 0xb7, 0xf0, 0xda, 0x49, 0xd3, 0x16, 0x55, 0x26, 0x29, 0xd4, 0x68, 0x9e,
		0x2b, 0x16, 0xbe, 0x58, 0x7d, 0x47, 0xa1, 0xfc, 0x8f, 0xf8, 0xb8, 0xd1, 0x7a, 0xd0, 0x31, 0xce,
		0x45, 0xcb, 0x3a, 0x8f, 0x95, 0x16, 0x04, 0x28, 0xaf, 0xd7, 0xfb, 0xca, 0xbb, 0x4b, 0x40, 0x7e);

	static uint64 Rotl(uint64 value, int count) => (value << count) | (value >> (64 - count));

	static uint32 Read32(uint8* data)
	{
		uint32 value = 0;
		Internal.MemCpy(&value, data, 4);
		return value;
	}

	static uint64 Read64(uint8* data)
	{
		uint64 value = 0;
		Internal.MemCpy(&value, data, 8);
		return value;
	}

	static uint64 ByteSwap(uint64 value)
	{
		uint64 result = 0;
		for (int i < 8)
			result = (result << 8) | ((value >> (i * 8)) & 0xFF);
		return result;
	}

	/// The two halves of the 128 bit product, xored.
	static uint64 MulFold(uint64 a, uint64 b)
	{
		let lowLow = (a & 0xFFFFFFFF) &* (b & 0xFFFFFFFF);
		let highLow = (a >> 32) &* (b & 0xFFFFFFFF);
		let lowHigh = (a & 0xFFFFFFFF) &* (b >> 32);
		let highHigh = (a >> 32) &* (b >> 32);
		let cross = (lowLow >> 32) &+ (highLow & 0xFFFFFFFF) &+ lowHigh;
		let upper = (highLow >> 32) &+ (cross >> 32) &+ highHigh;
		return upper ^ ((cross << 32) | (lowLow & 0xFFFFFFFF));
	}

	static uint64 Avalanche64(uint64 value)
	{
		var hash = value;
		hash = (hash ^ (hash >> 33)) &* cPrime2;
		hash = (hash ^ (hash >> 29)) &* cPrime3;
		return hash ^ (hash >> 32);
	}

	static uint64 Avalanche(uint64 value)
	{
		var hash = value;
		hash = (hash ^ (hash >> 37)) &* cMix1;
		return hash ^ (hash >> 32);
	}

	static uint64 Mix16(uint8* input, uint8* secret) => MulFold(Read64(input) ^ Read64(secret), Read64(input + 8) ^ Read64(secret + 8));

	static uint64 HashShort(uint8* input, int length, uint8* secret)
	{
		if (length > 8)
		{
			let low = Read64(secret + 24) ^ Read64(secret + 32) ^ Read64(input);
			let high = Read64(secret + 40) ^ Read64(secret + 48) ^ Read64(input + length - 8);
			return Avalanche((uint64)length &+ ByteSwap(low) &+ high &+ MulFold(low, high));
		}
		if (length >= 4)
		{
			var hash = Read64(secret + 8) ^ Read64(secret + 16) ^ ((uint64)Read32(input + length - 4) | ((uint64)Read32(input) << 32));
			hash = (hash ^ Rotl(hash, 49) ^ Rotl(hash, 24)) &* cMix2;
			hash = (hash ^ ((hash >> 35) &+ (uint64)length)) &* cMix2;
			return hash ^ (hash >> 28);
		}
		if (length != 0)
		{
			let combined = ((uint32)input[0] << 16) | ((uint32)input[length >> 1] << 24) | (uint32)input[length - 1] | ((uint32)length << 8);
			return Avalanche64((uint64)combined ^ (uint64)(Read32(secret) ^ Read32(secret + 4)));
		}
		return Avalanche64(Read64(secret + 56) ^ Read64(secret + 64));
	}

	static void Accumulate(ref uint64[8] state, uint8* input, uint8* secret)
	{
		for (int i < 8)
		{
			let data = Read64(input + 8 * i);
			let key = data ^ Read64(secret + 8 * i);
			state[i ^ 1] &+= data;
			state[i] &+= (key & 0xFFFFFFFF) &* (key >> 32);
		}
	}

	static uint64 HashLong(uint8* input, int length, uint8* secret)
	{
		let stripesPerBlock = (sSecret.Count - cStripe) / 8;
		let blockLength = cStripe * stripesPerBlock;
		let blocks = (length - 1) / blockLength;
		uint64[8] state = .(cPrime32_3, cPrime1, cPrime2, cPrime3, cPrime4, cPrime32_2, cPrime5, cPrime32_1);
		for (int block < blocks)
		{
			for (int stripe < stripesPerBlock)
				Accumulate(ref state, input + block * blockLength + stripe * cStripe, secret + stripe * 8);
			for (int i < 8)
				state[i] = (state[i] ^ (state[i] >> 47) ^ Read64(secret + sSecret.Count - cStripe + 8 * i)) &* cPrime32_1;
		}
		for (int stripe < (length - 1 - blockLength * blocks) / cStripe)
			Accumulate(ref state, input + blocks * blockLength + stripe * cStripe, secret + stripe * 8);
		Accumulate(ref state, input + length - cStripe, secret + sSecret.Count - cStripe - 7);
		var result = (uint64)length &* cPrime1;
		for (int i < 4)
			result &+= MulFold(state[2 * i] ^ Read64(secret + 11 + 16 * i), state[2 * i + 1] ^ Read64(secret + 19 + 16 * i));
		return Avalanche(result);
	}

	public static uint64 XXH3(StringView data)
	{
		let input = (uint8*)data.Ptr;
		let length = data.Length;
		let secret = &sSecret[0];
		if (length <= 16)
			return HashShort(input, length, secret);
		if (length > 240)
			return HashLong(input, length, secret);
		var hash = (uint64)length &* cPrime1;
		if (length <= 128)
		{
			// Pairs from both ends towards the middle.
			for (int i < (length - 1) / 32 + 1)
			{
				hash &+= Mix16(input + 16 * i, secret + 32 * i);
				hash &+= Mix16(input + length - 16 * (i + 1), secret + 32 * i + 16);
			}
			return Avalanche(hash);
		}
		for (int i < 8)
			hash &+= Mix16(input + 16 * i, secret + 16 * i);
		hash = Avalanche(hash);
		for (int i = 8; i < length / 16; i++)
			hash &+= Mix16(input + 16 * i, secret + 16 * (i - 8) + 3);
		hash &+= Mix16(input + length - 16, secret + 136 - 17);
		return Avalanche(hash);
	}

	static uint64 Round(uint64 state, uint64 input) => Rotl(state &+ input &* cPrime2, 31) &* cPrime1;

	/// The older hash of 64 bits
	public static uint64 XXH64(StringView data)
	{
		var input = (uint8*)data.Ptr;
		let end = input + data.Length;
		uint64 hash = cPrime5;
		if (data.Length >= 32)
		{
			uint64[4] state = .(cPrime1 &+ cPrime2, cPrime2, 0, 0UL &- cPrime1);
			for (; end - input >= 32; input += 32)
			{
				for (int i < 4)
					state[i] = Round(state[i], Read64(input + 8 * i));
			}
			hash = Rotl(state[0], 1) &+ Rotl(state[1], 7) &+ Rotl(state[2], 12) &+ Rotl(state[3], 18);
			for (int i < 4)
				hash = (hash ^ Round(0, state[i])) &* cPrime1 &+ cPrime4;
		}
		hash = hash &+ (uint64)data.Length;
		for (; end - input >= 8; input += 8)
			hash = Rotl(hash ^ Round(0, Read64(input)), 27) &* cPrime1 &+ cPrime4;
		if (end - input >= 4)
		{
			hash = Rotl(hash ^ ((uint64)Read32(input) &* cPrime1), 23) &* cPrime2 &+ cPrime3;
			input += 4;
		}
		for (; input != end; input++)
			hash = Rotl(hash ^ ((uint64)*input &* cPrime5), 11) &* cPrime1;
		return Avalanche64(hash);
	}
}
