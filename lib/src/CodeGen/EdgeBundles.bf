// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/EdgeBundles.cpp and llvm/include/llvm/CodeGen/EdgeBundles.h
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Groups the edges between blocks: all edges into a block are in one bundle, and all edges out of a block. A value must be in one place on them.
class EdgeBundles
{
	IntEqClasses mClasses ~ delete _;
	/// The numbers of the blocks at each bundle.
	List<int>[] mBlocks ~ DeleteContainerAndItems!(_);

	public this(MachineFunction func)
	{
		mClasses = new .(2 * func.NumBlockIDs);
		for (let block in func.Blocks)
		{
			for (let successor in block.mSuccessors)
				mClasses.Join(2 * block.mNumber + 1, 2 * successor.mNumber);
		}
		mClasses.Compress();
		mBlocks = new .[mClasses.mCount];
		for (var blocks in ref mBlocks)
			blocks = new .();
		for (int i < func.NumBlockIDs)
		{
			let before = GetBundle(i, false), after = GetBundle(i, true);
			mBlocks[before].Add(i);
			if (after != before)
				mBlocks[after].Add(i);
		}
	}

	public int Count => mClasses.mCount;
	/// The bundle of the edges into or out of a block.
	public int GetBundle(int block, bool isOut) => mClasses[2 * block + (isOut ? 1 : 0)];
	public List<int> GetBlocks(int bundle) => mBlocks[bundle];
}
