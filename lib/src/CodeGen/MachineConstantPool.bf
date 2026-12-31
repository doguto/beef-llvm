// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/{MachineConstantPool,MachineJumpTableInfo}.h and of their parts in llvm/lib/CodeGen/MachineFunction.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

struct ConstantPoolEntry
{
	public Constant mValue;
	public uint64 mAlign;
}

/// Constants that the instructions of a function load from memory. Entries that belong to a target are not supported.
class MachineConstantPool
{
	readonly DataLayout mLayout;
	public List<ConstantPoolEntry> mEntries = new .() ~ delete _;
	public uint64 mAlign = 1;

	public this(DataLayout layout)
	{
		mLayout = layout;
	}

	/// Whether both have the same bytes in memory.
	static bool CanShare(Constant a, Constant b, DataLayout layout)
	{
		if (a == b)
			return true;
		if ((a.mType == b.mType) || a.mType.IsAggregate || b.mType.IsAggregate)
			return false;
		let size = layout.StoreSize(a.mType);
		if ((size != layout.StoreSize(b.mType)) || (size > 128))
			return false;
		// An undefined element could take any value, but each use would need the same one.
		if (a.ContainsUndefOrPoisonElement)
			return false;
		let intType = a.mType.mContext.GetInt((.)size * 8);
		Constant ToInt(Constant value)
		{
			if (value.mType.IsPointer)
				return ConstantFolding.ConstantFoldCastOperand(.PtrToInt, value, intType, layout);
			return (value.mType == intType) ? value : ConstantFolding.ConstantFoldCastOperand(.BitCast, value, intType, layout);
		}
		return ToInt(a) == ToInt(b);
	}

	public int GetIndex(Constant value, uint64 align)
	{
		mAlign = Math.Max(mAlign, align);
		for (var entry in ref mEntries)
		{
			if (!CanShare(entry.mValue, value, mLayout))
				continue;
			entry.mAlign = Math.Max(entry.mAlign, align);
			return @entry.Index;
		}
		mEntries.Add(.() { mValue = value, mAlign = align });
		return mEntries.Count - 1;
	}
}

class MachineJumpTableInfo
{
	public enum EntryKind : uint8
	{
		case BlockAddress, GPRel64BlockAddress, GPRel32BlockAddress, LabelDifference32, LabelDifference64, Inline, Custom32;
	}

	public readonly EntryKind mKind;
	public List<List<MachineBasicBlock>> mTables = new .() ~ DeleteContainerAndItems!(_);

	public this(EntryKind kind)
	{
		mKind = kind;
	}

	/// Shorter than the list of tables if nothing is known about the others.
	List<DataHotness> mHotness = new .() ~ delete _;

	public DataHotness GetHotness(int table) => (table < mHotness.Count) ? mHotness[table] : .Unknown;

	/// Keeps the hottest one.
	public void UpdateHotness(int table, DataHotness hotness)
	{
		while (mHotness.Count <= table)
			mHotness.Add(.Unknown);
		if (hotness > mHotness[table])
			mHotness[table] = hotness;
	}

	public int GetEntrySize(DataLayout layout)
	{
		switch (mKind)
		{
		case .BlockAddress: return layout.PointerBits() / 8;
		case .GPRel64BlockAddress, .LabelDifference64: return 8;
		case .GPRel32BlockAddress, .LabelDifference32, .Custom32: return 4;
		case .Inline: return 0;
		}
	}

	/// The list belongs to the table afterwards.
	public int Add(List<MachineBasicBlock> targets)
	{
		mTables.Add(targets);
		return mTables.Count - 1;
	}

	public void ReplaceBlock(MachineBasicBlock old, MachineBasicBlock replacement)
	{
		for (int i < mTables.Count)
			ReplaceBlock(i, old, replacement);
	}
	public bool ReplaceBlock(int table, MachineBasicBlock old, MachineBasicBlock replacement)
	{
		bool changed = false;
		for (var target in ref mTables[table])
		{
			if (target == old)
			{
				target = replacement;
				changed = true;
			}
		}
		return changed;
	}
	public bool RemoveBlock(MachineBasicBlock block)
	{
		int removed = 0;
		for (let table in mTables)
			removed += table.RemoveAll(scope (target) => target == block);
		return removed != 0;
	}
	/// A table that nobody uses any more keeps its number.
	public void RemoveTable(int table) => mTables[table].Clear();
}
