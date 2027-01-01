// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the writing functions in llvm/lib/ProfileData/IndexedMemProfData.cpp and of llvm/lib/ProfileData/MemProfRadixTree.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.ProfileData;

/// Writes the part of an indexed profile that is about allocations.
class MemProfWriter
{
	struct FrameStat : this(uint64 mCount, uint64 mPositions);

	List<uint8> mBytes;
	IndexedMemProfData mData;
	int mVersion;
	uint32 mFields;
	/// How often a call is in stacks and the sum of its positions there
	Dictionary<uint64, FrameStat> mStats = new .() ~ delete _;
	Dictionary<uint64, uint32> mFrameIndices = new .() ~ delete _;
	Dictionary<uint64, uint32> mStackIndices = new .() ~ delete _;

	this(List<uint8> bytes, IndexedMemProfData data, int version, bool isFull)
	{
		mBytes = bytes;
		mData = data;
		mVersion = version;
		mFields = isFull ? MemInfo.cAllFields : MemInfo.cHotColdFields;
	}

	void Write(uint64 value, int size = 8) => OnDiskHashTable.Write(mBytes, value, size);

	/// Versions 2 to 4 exist. accesses may be null.
	public static void Write(List<uint8> bytes, IndexedMemProfData data, int version, bool isFull, DataAccessProfile accesses)
	{
		let writer = scope MemProfWriter(bytes, data, version, isFull);
		writer.Write((.)version);
		if (version == 2)
			writer.WriteTables();
		else
			writer.WriteTrees(accesses);
	}

	void WriteFields()
	{
		uint64 count = 0;
		for (int i < MemInfo.cFields)
			count += (mFields >> i) & 1;
		Write(count);
		for (int i < MemInfo.cFields)
		{
			if ((mFields & (1 << i)) != 0)
				Write((.)i);
		}
	}

	int WriteTable<V>(InsertionMap<uint64, V> map, bool hasKeySize, delegate void(V value) write)
	{
		let hashes = scope List<uint64>();
		for (let item in map)
			hashes.Add(item.key);
		return OnDiskHashTable.Write(mBytes, hashes, scope [&](index) =>
			{
				if (hasKeySize)
					Write(8);
				let position = mBytes.Count;
				Write(0);
				Write(hashes[index]);
				let start = mBytes.Count;
				write(map[index].value);
				OnDiskHashTable.Patch(mBytes, position, (.)(mBytes.Count - start));
			});
	}

	void WriteStack(uint64 stack)
	{
		if (mVersion == 2)
			Write(stack);
		else
			Write(mStackIndices.TryGetValue(stack, let index) ? index : 0, 4);
	}

	int WriteRecords() => WriteTable<IndexedMemProfData.Record>(mData.mRecords, true, scope (record) =>
		{
			Write((.)record.mAllocations.Count);
			for (let allocation in record.mAllocations)
			{
				WriteStack(allocation.stack);
				allocation.info.Write(mBytes, mFields);
			}
			Write((.)record.mCallSites.Count);
			for (let site in record.mCallSites)
			{
				WriteStack(site.mStack);
				if (mVersion < 4)
					continue;
				Write((.)site.mCallees.Count);
				for (let callee in site.mCallees)
					Write(callee);
			}
		});

	void WriteFrame(MemFrame frame)
	{
		Write(frame.mFunction);
		Write(frame.mLine, 4);
		Write(frame.mColumn, 4);
		Write(frame.mIsInline ? 1 : 0, 1);
	}

	/// The old format: tables for everything
	void WriteTables()
	{
		let header = mBytes.Count;
		for (int i < 5)
			Write(0);
		WriteFields();
		int[5] offsets;
		offsets[0] = WriteRecords();
		offsets[1] = mBytes.Count;
		offsets[2] = WriteTable<MemFrame>(mData.mFrames, true, scope (frame) => { WriteFrame(frame); });
		offsets[3] = mBytes.Count;
		offsets[4] = WriteTable<List<uint64>>(mData.mStacks, false, scope (stack) =>
			{
				for (let frame in stack)
					Write(frame);
			});
		for (int i < 5)
			OnDiskHashTable.Patch(mBytes, header + i * 8, (.)offsets[i]);
	}

	void WriteTrees(DataAccessProfile accesses)
	{
		let header = mBytes.Count;
		for (int i < ((mVersion >= 4) ? 4 : 3))
			Write(0);
		if (mVersion >= 4)
		{
			let summary = scope MemProfSummary();
			for (let item in mData.mRecords)
			{
				for (let allocation in item.value.mAllocations)
					summary.Add(allocation.stack, allocation.info);
			}
			Write(MemProfSummary.cFields, 4);
			for (int i < MemProfSummary.cFields)
				Write(summary.mValues[i]);
		}
		WriteFields();
		for (let item in mData.mStacks)
		{
			for (let frame in item.value)
			{
				if (mStats.TryAdd(frame, ?, let stat))
					*stat = .(0, 0);
				stat.mCount++;
				stat.mPositions += (.)@frame.Index;
			}
		}
		WriteFrames();
		OnDiskHashTable.Patch(mBytes, header, (.)mBytes.Count);
		WriteStacks();
		OnDiskHashTable.Patch(mBytes, header + 8, (.)mBytes.Count);
		OnDiskHashTable.Patch(mBytes, header + 16, (.)WriteRecords());
		if (accesses != null)
		{
			OnDiskHashTable.Patch(mBytes, header + 24, (.)mBytes.Count);
			accesses.Write(mBytes);
		}
	}

	FrameStat GetStat(uint64 frame) => mStats.TryGetValue(frame, let stat) ? stat : .(0, 0);

	/// Calls in many stacks come first, so that their numbers compress well.
	void WriteFrames()
	{
		let order = scope List<(uint64 id, FrameStat stat, MemFrame frame)>();
		for (let item in mData.mFrames)
			order.Add((item.key, GetStat(item.key), item.value));
		order.Sort(scope (a, b) => (a.stat.mCount != b.stat.mCount) ? b.stat.mCount <=> a.stat.mCount :
			(a.stat.mPositions != b.stat.mPositions) ? a.stat.mPositions <=> b.stat.mPositions : a.id <=> b.id);
		for (let item in order)
		{
			WriteFrame(item.frame);
			mFrameIndices[item.id] = (.)@item.Index;
		}
	}

	/// Stacks share what they have in common at their outer ends. A negative number says where the rest of a stack is.
	void WriteStacks()
	{
		let stacks = scope List<(uint64 id, List<uint64> frames)>();
		for (let item in mData.mStacks)
			stacks.Add((item.key, item.value));
		stacks.Sort(scope (a, b) =>
			{
				let common = Math.Min(a.frames.Count, b.frames.Count);
				for (int i < common)
				{
					let frameA = a.frames[a.frames.Count - 1 - i], frameB = b.frames[b.frames.Count - 1 - i];
					if (frameA == frameB)
						continue;
					let countA = GetStat(frameA).mCount, countB = GetStat(frameB).mCount;
					return (countA != countB) ? countA <=> countB : frameA <=> frameB;
				}
				return a.frames.Count <=> b.frames.Count;
			});
		// Everything is found from the last stack to the first one, and from the outer end, and turned around in the end.
		let elements = scope List<uint32>();
		let positions = scope List<int>();
		List<uint64> previous = null;
		for (let stack in stacks.Reversed)
		{
			let frames = stack.frames;
			int common = 0;
			if (previous != null)
			{
				while ((common < frames.Count) && (common < previous.Count) && (frames[frames.Count - 1 - common] == previous[previous.Count - 1 - common]))
					common++;
			}
			positions.RemoveRange(common, positions.Count - common);
			if (common != 0)
				elements.Add((uint32)(positions.Back - elements.Count));
			for (int i = common; i < frames.Count; i++)
			{
				positions.Add(elements.Count);
				elements.Add(mFrameIndices.TryGetValue(frames[frames.Count - 1 - i], let index) ? index : 0);
			}
			elements.Add((.)frames.Count);
			mStackIndices[stack.id] = (.)(elements.Count - 1);
			previous = frames;
		}
		for (let stack in stacks)
			mStackIndices[stack.id] = (.)elements.Count - 1 - mStackIndices[stack.id];
		for (let element in elements.Reversed)
			Write(element, 4);
	}
}
