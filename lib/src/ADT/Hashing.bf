// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/Hashing.h, only for sequences of numbers
using System;

namespace BeefLLVM.ADT;

/// The hash functions of upstream, for tables whose order depends on them. They are based on those of CityHash.
static class Hashing
{
	const uint64 k0 = 0xC3A5C85C97CB3127;
	const uint64 k1 = 0xB492B66FBE98F273;
	const uint64 k2 = 0x9AE16A3B2F90404F;
	const uint64 k3 = 0xC949D7C7509E6557;
	const uint64 cSeed = 0xFF51AFD7ED558CCD;

	static uint64 Rotate(uint64 value, int shift) => (value >> shift) | (value << (64 - shift));
	static uint64 ShiftMix(uint64 value) => value ^ (value >> 47);

	static uint64 Hash16(uint64 low, uint64 high)
	{
		const uint64 cMul = 0x9DDFEA08EB382D69;
		let a = ShiftMix((low ^ high) &* cMul);
		return ShiftMix((high ^ a) &* cMul) &* cMul;
	}

	static uint64 Get(uint8* data) => *(uint64*)data;
	static uint64 GetHalf(uint8* data) => *(uint32*)data;

	/// For up to 64 bytes
	static uint64 HashShort(uint8* data, int count)
	{
		let length = (uint64)count;
		let end = data + count;
		if (count == 0)
			return k2 ^ cSeed;
		if (count <= 3)
		{
			let low = (uint64)data[0] + ((uint64)data[count >> 1] << 8), high = length + ((uint64)data[count - 1] << 2);
			return ShiftMix((low &* k2) ^ (high &* k3) ^ cSeed) &* k2;
		}
		if (count <= 8)
			return Hash16(length &+ (GetHalf(data) << 3), cSeed ^ GetHalf(end - 4));
		let last = Get(end - 8);
		if (count <= 16)
			return Hash16(cSeed ^ Get(data), Rotate(last &+ length, count)) ^ last;
		if (count <= 32)
		{
			let a = Get(data) &* k1, b = Get(data + 8), c = last &* k2, d = Get(end - 16) &* k0;
			return Hash16(Rotate(a &- b, 43) &+ Rotate(c ^ cSeed, 30) &+ d, a &+ Rotate(b ^ k3, 20) &- c &+ length &+ cSeed);
		}
		var z = Get(data + 24);
		var a = Get(data) &+ (length &+ Get(end - 16)) &* k0;
		var b = Rotate(a &+ z, 52), c = Rotate(a, 37);
		a = a &+ Get(data + 8);
		c = c &+ Rotate(a, 7);
		a = a &+ Get(data + 16);
		let vf = a &+ z, vs = b &+ Rotate(a, 31) &+ c;
		a = Get(data + 16) &+ Get(end - 32);
		z = last;
		b = Rotate(a &+ z, 52);
		c = Rotate(a, 37);
		a = a &+ Get(end - 24);
		c = c &+ Rotate(a, 7);
		a = a &+ Get(end - 16);
		let wf = a &+ z, ws = b &+ Rotate(a, 31) &+ c;
		let r = ShiftMix((vf &+ ws) &* k2 &+ (wf &+ vs) &* k0);
		return ShiftMix((cSeed ^ (r &* k0)) &+ vs) &* k2;
	}

	static void Mix32(uint64* data, ref uint64 a, ref uint64 b)
	{
		a = a &+ data[0];
		let c = data[3];
		b = Rotate(b &+ a &+ c, 21);
		let d = a;
		a = a &+ data[1] &+ data[2];
		b = b &+ Rotate(a, 44) &+ d;
		a = a &+ c;
	}

	static void Mix(ref uint64[7] h, uint64* data)
	{
		h[0] = Rotate(h[0] &+ h[1] &+ h[3] &+ data[1], 37) &* k1;
		h[1] = Rotate(h[1] &+ h[4] &+ data[6], 42) &* k1;
		h[0] ^= h[6];
		h[1] = h[1] &+ h[3] &+ data[5];
		h[2] = Rotate(h[2] &+ h[5], 33) &* k1;
		h[3] = h[4] &* k1;
		h[4] = h[0] &+ h[5];
		Mix32(data, ref h[3], ref h[4]);
		h[5] = h[2] &+ h[6];
		h[6] = h[1] &+ data[2];
		Mix32(data + 4, ref h[5], ref h[6]);
		Swap!(h[2], h[0]);
	}

	/// hash_combine_range of numbers
	public static uint64 CombineRange(Span<uint64> numbers) => CombineRange(Span<uint8>((uint8*)numbers.Ptr, numbers.Length * 8));
	/// hash_value of a string
	public static uint64 HashString(StringView text) => CombineRange(Span<uint8>((uint8*)text.Ptr, text.Length));

	static uint64 CombineRange(Span<uint8> bytes)
	{
		if (bytes.Length <= 64)
			return HashShort(bytes.Ptr, bytes.Length);
		uint64[7] h = .(0, cSeed, Hash16(cSeed, k1), Rotate(cSeed ^ k1, 49), cSeed &* k1, ShiftMix(cSeed), 0);
		h[6] = Hash16(h[4], h[5]);
		int position = 0;
		for (; position + 64 <= bytes.Length; position += 64)
			Mix(ref h, (uint64*)(bytes.Ptr + position));
		// The last 64 bytes, some of them again
		if (position < bytes.Length)
			Mix(ref h, (uint64*)(bytes.Ptr + bytes.Length - 64));
		let length = (uint64)bytes.Length;
		return Hash16(Hash16(h[3], h[5]) &+ ShiftMix(h[1]) &* k1 &+ h[2], Hash16(h[4], h[6]) &+ ShiftMix(length) &* k1 &+ h[0]);
	}
}
