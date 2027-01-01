// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Support/OnDiskHashTable.h
using System;
using System.Collections;

namespace BeefLLVM.ProfileData;

/// Tables inside files: lists of entries for buckets, and behind them the positions of these lists
static class OnDiskHashTable
{
	public static void Write(List<uint8> bytes, uint64 value, int size = 8)
	{
		for (int i < size)
			bytes.Add((uint8)(value >> (i * 8)));
	}

	public static void Patch(List<uint8> bytes, int position, uint64 value)
	{
		for (int i < 8)
			bytes[position + i] = (uint8)(value >> (i * 8));
	}

	/// Writes entries, which are given by their hashes. writeEntry adds what comes behind the hash. Returns the position of the part behind the entries.
	public static int Write(List<uint8> bytes, Span<uint64> hashes, delegate void(int index) writeEntry)
	{
		int bucketCount = 1;
		if (hashes.Length > 2)
		{
			while (bucketCount < hashes.Length * 4 / 3 + 1)
				bucketCount *= 2;
		}
		// The entries of a bucket are a linked list whose order changes whenever the table grows.
		let heads = scope List<int>();
		let links = scope List<int>();
		heads.Resize(64);
		void Insert(int entry)
		{
			let bucket = (int)(hashes[entry] & (uint64)(heads.Count - 1));
			links[entry] = heads[bucket];
			heads[bucket] = entry + 1;
		}
		void Resize(int size)
		{
			let old = scope List<int>()..AddRange(heads);
			heads.Clear();
			heads.Resize(size);
			for (let head in old)
			{
				for (var entry = head; entry != 0;)
				{
					let next = links[entry - 1];
					Insert(entry - 1);
					entry = next;
				}
			}
		}
		for (int i < hashes.Length)
		{
			if (4 * (i + 1) >= 3 * heads.Count)
				Resize(heads.Count * 2);
			links.Add(0);
			Insert(i);
		}
		if (bucketCount != heads.Count)
			Resize(bucketCount);
		let offsets = scope List<uint64>();
		for (let head in heads)
		{
			offsets.Add((head == 0) ? 0 : (.)bytes.Count);
			if (head == 0)
				continue;
			uint64 length = 0;
			for (var entry = head; entry != 0; entry = links[entry - 1])
				length++;
			Write(bytes, length, 2);
			for (var entry = head; entry != 0; entry = links[entry - 1])
			{
				Write(bytes, hashes[entry - 1]);
				writeEntry(entry - 1);
			}
		}
		while (bytes.Count % 8 != 0)
			bytes.Add(0);
		let result = bytes.Count;
		Write(bytes, (.)bucketCount);
		Write(bytes, (.)hashes.Length);
		for (let offset in offsets)
			Write(bytes, offset);
		return result;
	}
}
