// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineBlockPlacement.cpp (BlockFilterSet)
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.CodeGen;

/// The blocks of a loop in the order of their numbers, for block placement. Remembers up to where all of them have been placed.
class BlockFilter
{
	public List<MachineBasicBlock> mBlocks = new .() ~ delete _;
	/// The first one that may not be placed yet.
	public int mNextUnplaced;
	BitVector mNumbers ~ delete _;

	public this(MachineFunction func)
	{
		mNumbers = new .(func.NumBlockIDs);
	}

	public bool Contains(MachineBasicBlock block) => mNumbers[block.mNumber];

	/// They must be sorted before they are used.
	public void Add(MachineBasicBlock block)
	{
		if (Contains(block))
			return;
		mNumbers.Add(block.mNumber);
		mBlocks.Add(block);
	}

	public void Remove(MachineBasicBlock block)
	{
		if (!Contains(block))
			return;
		mNumbers.Remove(block.mNumber);
		let index = mBlocks.IndexOf(block);
		mBlocks.RemoveAt(index);
		if (index < mNextUnplaced)
			mNextUnplaced--;
	}
}
