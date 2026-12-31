// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SlotIndexes.cpp and llvm/include/llvm/CodeGen/SlotIndexes.h
using System;
using System.Collections;

namespace BeefLLVM.CodeGen;

/// A place in the order of all instructions of a function. The numbers change when instructions are inserted, the entries do not.
struct IndexListEntry
{
	public IndexListEntry* mPrev;
	public IndexListEntry* mNext;
	/// Null at the boundaries of blocks and for deleted instructions.
	public MachineInstr mInst;
	public uint32 mIndex;
}

/// A point in the live range of a register. Each instruction has four of them, in the order of the constants.
struct SlotIndex : IHashable
{
	/// The boundary of the block, where registers that are live in are defined.
	public const int cBlock = 0;
	/// Where early clobbers are defined, which is before the operands are read.
	public const int cEarlyClobber = 1;
	/// Where registers are read and written.
	public const int cRegister = 2;
	/// Where definitions that nothing uses end.
	public const int cDead = 3;
	const uint32 cCount = 4;
	/// The distance between instructions at first.
	public const uint32 cInstrDistance = 4 * cCount;

	/// The entry, with the slot in the lowest two bits.
	uint mBits = 0;

	public this()
	{
	}

	public this(IndexListEntry* entry, int slot)
	{
		mBits = (uint)(void*)entry | (uint)slot;
	}

	public bool IsValid => mBits > 3;
	public IndexListEntry* Entry => (.)(void*)(mBits & ~(uint)3);
	public int Slot => (int)(mBits & 3);
	/// The number, which is only good for comparisons with others at the same time.
	public uint32 Number => Entry.mIndex | (uint32)(mBits & 3);

	public int GetHashCode() => (int)mBits;
	public static bool operator==(Self a, Self b) => a.mBits == b.mBits;
	public static bool operator!=(Self a, Self b) => a.mBits != b.mBits;
	public static bool operator<(Self a, Self b) => a.Number < b.Number;
	public static bool operator<=(Self a, Self b) => a.Number <= b.Number;
	public static bool operator>(Self a, Self b) => a.Number > b.Number;
	public static bool operator>=(Self a, Self b) => a.Number >= b.Number;
	public static int operator<=>(Self a, Self b) => a.Number <=> b.Number;
	public static Self Min(Self a, Self b) => (b < a) ? b : a;
	public static Self Max(Self a, Self b) => (a < b) ? b : a;

	public static bool IsSameInstr(Self a, Self b) => a.Entry == b.Entry;
	public static bool IsEarlierInstr(Self a, Self b) => a.Entry.mIndex < b.Entry.mIndex;
	public static bool IsEarlierEqualInstr(Self a, Self b) => !IsEarlierInstr(b, a);

	public int Distance(Self other) => (int)other.Number - (int)Number;
	/// About how many instructions are in between.
	public int GetApproxInstrDistance(Self other) => ((int)other.Entry.mIndex - (int)Entry.mIndex) / (int)cCount;

	public bool IsBlock => Slot == cBlock;
	public bool IsEarlyClobber => Slot == cEarlyClobber;
	public bool IsRegister => Slot == cRegister;
	public bool IsDead => Slot == cDead;

	/// The first point of the instruction, and the last one.
	public Self BaseIndex => .(Entry, cBlock);
	public Self BoundaryIndex => .(Entry, cDead);
	/// Where the instruction defines registers.
	public Self GetRegSlot(bool isEarlyClobber = false) => .(Entry, isEarlyClobber ? cEarlyClobber : cRegister);
	public Self DeadSlot => .(Entry, cDead);
	public Self NextSlot => (Slot == cDead) ? .(Entry.mNext, cBlock) : .(Entry, Slot + 1);
	public Self PrevSlot => (Slot == cBlock) ? .(Entry.mPrev, cDead) : .(Entry, Slot - 1);
	/// The same slot of the next or previous instruction.
	public Self NextIndex => .(Entry.mNext, Slot);
	public Self PrevIndex => .(Entry.mPrev, Slot);

	public override void ToString(String strBuffer)
	{
		if (IsValid)
		{
			strBuffer.AppendF($"{Entry.mIndex}");
			strBuffer.Append("Berd"[Slot]);
		}
		else
			strBuffer.Append("invalid");
	}
}

/// Numbers instructions and blocks in the order of the function.
class SlotIndexes
{
	MachineFunction mFunc;
	BumpAllocator mAlloc = new .() ~ delete _;
	IndexListEntry* mFirst;
	IndexListEntry* mLast;
	Dictionary<MachineInstr, SlotIndex> mIndices = new .() ~ delete _;
	/// Start and end of each block by its number. The end is the start of the next one.
	List<(SlotIndex mStart, SlotIndex mEnd)> mRanges = new .() ~ delete _;
	/// Blocks in the order of their starts.
	List<(SlotIndex mStart, MachineBasicBlock mBlock)> mBlocks = new .() ~ delete _;

	public this(MachineFunction func)
	{
		mFunc = func;
		mRanges.Resize(func.NumBlockIDs);
		uint32 index = 0;
		Append(null, index);
		for (let block in func.Blocks)
		{
			let start = SlotIndex(mLast, SlotIndex.cBlock);
			for (let inst in block.Instructions)
			{
				if (inst.IsDebugOrPseudoInstr)
					continue;
				Append(inst, index += SlotIndex.cInstrDistance);
				mIndices[inst] = .(mLast, SlotIndex.cBlock);
			}
			// One for the end of the block, which is the start of the next.
			Append(null, index += SlotIndex.cInstrDistance);
			mRanges[block.mNumber] = (start, .(mLast, SlotIndex.cBlock));
			mBlocks.Add((start, block));
		}
	}

	IndexListEntry* CreateEntry(MachineInstr inst, uint32 index)
	{
		let entry = new:mAlloc IndexListEntry();
		entry.mInst = inst;
		entry.mIndex = index;
		return entry;
	}

	void Append(MachineInstr inst, uint32 index)
	{
		let entry = CreateEntry(inst, index);
		entry.mPrev = mLast;
		if (mLast != null)
			mLast.mNext = entry;
		else
			mFirst = entry;
		mLast = entry;
	}

	static void InsertBefore(IndexListEntry* entry, IndexListEntry* next)
	{
		entry.mPrev = next.mPrev;
		entry.mNext = next;
		next.mPrev.mNext = entry;
		next.mPrev = entry;
	}

	/// Gives an entry a number after the previous one, and as many after it as need a new one.
	void Renumber(IndexListEntry* from)
	{
		var entry = from;
		var index = from.mPrev.mIndex;
		repeat
		{
			index += SlotIndex.cInstrDistance / 2;
			entry.mIndex = index;
			entry = entry.mNext;
		}
		while ((entry != null) && (entry.mIndex <= index));
	}

	/// Numbers everything again with the same distances.
	public void Pack()
	{
		uint32 index = 0;
		for (var entry = mFirst; entry != null; entry = entry.mNext)
		{
			entry.mIndex = index;
			index += SlotIndex.cInstrDistance;
		}
	}

	public SlotIndex ZeroIndex => .(mFirst, SlotIndex.cBlock);
	public SlotIndex LastIndex => .(mLast, SlotIndex.cBlock);

	public bool HasIndex(MachineInstr inst) => mIndices.ContainsKey(inst);

	/// The index of an instruction or the bundle it is in.
	public SlotIndex this[MachineInstr inst] => GetIndex(inst);
	public SlotIndex GetIndex(MachineInstr inst, bool ignoresBundle = false)
	{
		var indexed = inst;
		if (!ignoresBundle && inst.IsBundled)
		{
			indexed = inst.BundleStart;
			while (indexed.IsDebugInstr && indexed.IsBundledWithSucc)
				indexed = indexed.mNext;
		}
		return mIndices[indexed];
	}

	/// Null for a deleted instruction and for the start of a block.
	public MachineInstr GetInstr(SlotIndex index) => index.Entry.mInst;

	/// The next index that belongs to an instruction.
	public SlotIndex GetNextNonNullIndex(SlotIndex index)
	{
		for (var entry = index.Entry.mNext; entry != null; entry = entry.mNext)
		{
			if (entry.mInst != null)
				return .(entry, index.Slot);
		}
		return LastIndex;
	}

	/// The last index before an instruction that need not have one.
	public SlotIndex GetIndexBefore(MachineInstr inst)
	{
		for (var other = inst.PrevBundle; other != null; other = other.PrevBundle)
		{
			if (mIndices.TryGetValue(other, let index))
				return index;
		}
		return GetStart(inst.mParent);
	}

	public SlotIndex GetIndexAfter(MachineInstr inst)
	{
		for (var other = inst.NextBundle; other != null; other = other.NextBundle)
		{
			if (mIndices.TryGetValue(other, let index))
				return index;
		}
		return GetEnd(inst.mParent);
	}

	public (SlotIndex mStart, SlotIndex mEnd) GetRange(int number) => mRanges[number];
	public (SlotIndex mStart, SlotIndex mEnd) GetRange(MachineBasicBlock block) => mRanges[block.mNumber];
	public SlotIndex GetStart(MachineBasicBlock block) => mRanges[block.mNumber].mStart;
	public SlotIndex GetEnd(MachineBasicBlock block) => mRanges[block.mNumber].mEnd;
	public SlotIndex GetStart(int number) => mRanges[number].mStart;
	public SlotIndex GetEnd(int number) => mRanges[number].mEnd;
	/// The last point in the block.
	public SlotIndex GetLast(MachineBasicBlock block) => GetEnd(block).PrevSlot;

	/// Blocks with their starts, in order.
	public List<(SlotIndex mStart, MachineBasicBlock mBlock)> Blocks => mBlocks;

	/// The place in Blocks of the first block that starts at the index or after it.
	public int GetBlockLowerBound(SlotIndex index, int from = 0)
	{
		int low = from, high = mBlocks.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (mBlocks[middle].mStart < index)
				low = middle + 1;
			else
				high = middle;
		}
		return low;
	}

	/// The place in Blocks of the first block that starts after the index.
	public int GetBlockUpperBound(SlotIndex index)
	{
		int low = 0, high = mBlocks.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (index < mBlocks[middle].mStart)
				high = middle;
			else
				low = middle + 1;
		}
		return low;
	}

	public MachineBasicBlock GetBlock(SlotIndex index)
	{
		let inst = GetInstr(index);
		return (inst != null) ? inst.mParent : mBlocks[GetBlockUpperBound(index) - 1].mBlock;
	}

	/// Gives an instruction an index. If the ones next to it have been deleted, it comes right after the previous instruction, or if late right before the next.
	public SlotIndex Insert(MachineInstr inst, bool isLate = false)
	{
		Runtime.Assert(!inst.IsBundledWithPred && !mIndices.ContainsKey(inst));
		IndexListEntry* prev, next;
		if (isLate)
		{
			next = GetIndexAfter(inst).Entry;
			prev = next.mPrev;
		}
		else
		{
			prev = GetIndexBefore(inst).Entry;
			next = prev.mNext;
		}
		let distance = (uint32)((next.mIndex - prev.mIndex) / 2) & ~3;
		let entry = CreateEntry(inst, (.)(prev.mIndex + distance));
		InsertBefore(entry, next);
		if (distance == 0)
			Renumber(entry);
		let index = SlotIndex(entry, SlotIndex.cBlock);
		mIndices[inst] = index;
		return index;
	}

	/// Forgets an instruction. The index stays.
	public void Remove(MachineInstr inst)
	{
		if (!(mIndices.GetAndRemove(inst) case .Ok((?, let index))))
			return;
		index.Entry.mInst = null;
	}

	/// Forgets an instruction that may be the first of a bundle, for which the next one then stands.
	public void RemoveSingle(MachineInstr inst)
	{
		if (!(mIndices.GetAndRemove(inst) case .Ok((?, let index))))
			return;
		if (inst.IsBundledWithSucc)
		{
			index.Entry.mInst = inst.mNext;
			mIndices[inst.mNext] = index;
		}
		else
			index.Entry.mInst = null;
	}

	/// Gives the index of an instruction to another one. The result is invalid if it has none.
	public SlotIndex Replace(MachineInstr inst, MachineInstr replacement)
	{
		if (!(mIndices.GetAndRemove(inst) case .Ok((?, let index))))
			return .();
		index.Entry.mInst = replacement;
		mIndices[replacement] = index;
		return index;
	}

	/// Adds a block that is new and has the highest number. It must not be the first one.
	public void InsertBlock(MachineBasicBlock block)
	{
		let prev = block.mPrev;
		let start = CreateEntry(null, 0);
		let end = GetEnd(prev).Entry;
		InsertBefore(start, block.IsEmpty ? end : GetIndex(block.mFirst).Entry);
		let index = SlotIndex(start, SlotIndex.cBlock);
		mRanges[prev.mNumber].mEnd = index;
		Runtime.Assert(block.mNumber == mRanges.Count, "blocks must be added in order");
		mRanges.Add((index, .(end, SlotIndex.cBlock)));
		Renumber(start);
		mBlocks.Insert(GetBlockLowerBound(index), (index, block));
	}
}
