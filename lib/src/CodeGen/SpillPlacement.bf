// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SpillPlacement.cpp and llvm/include/llvm/CodeGen/SpillPlacement.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Finds the edge bundles where a value should be in a register, given what blocks prefer. This is a Hopfield network whose nodes are the bundles.
class SpillPlacement
{
	/// What a block wants at one of its ends.
	public enum Border
	{
		case Any, PrefersRegister, PrefersSpill, MustSpill;
	}

	public struct BlockConstraint
	{
		public int mNumber;
		public Border mEntry;
		public Border mExit;
	}

	struct Link
	{
		public BlockFrequency mWeight;
		public int mBundle;
	}

	class Node
	{
		/// How much this wants to spill, and to be in a register.
		public BlockFrequency mSpillBias;
		public BlockFrequency mRegisterBias;
		/// 1 for a register, -1 for memory, and 0 if it does not matter.
		public int mValue;
		public List<Link> mLinks = new .() ~ delete _;
		public BlockFrequency mSumOfWeights;

		public bool PrefersRegister => mValue > 0;
		/// Whether the neighbours cannot change that this spills.
		public bool MustSpill => mSpillBias >= mRegisterBias + mSumOfWeights;

		public void Clear(BlockFrequency threshold)
		{
			mSpillBias = default;
			mRegisterBias = default;
			mValue = 0;
			mSumOfWeights = threshold;
			mLinks.Clear();
		}

		public void AddLink(int bundle, BlockFrequency weight)
		{
			mSumOfWeights += weight;
			for (var link in ref mLinks)
			{
				if (link.mBundle == bundle)
				{
					link.mWeight += weight;
					return;
				}
			}
			mLinks.Add(.() { mWeight = weight, mBundle = bundle });
		}

		public void AddBias(BlockFrequency frequency, Border border)
		{
			switch (border)
			{
			case .Any:
			case .PrefersRegister: mRegisterBias += frequency;
			case .PrefersSpill: mSpillBias += frequency;
			case .MustSpill: mSpillBias = .Max;
			}
		}

		/// Returns whether the preference changed.
		public bool Update(Node[] nodes, BlockFrequency threshold)
		{
			var spill = mSpillBias, register = mRegisterBias;
			for (let link in ref mLinks)
			{
				if (nodes[link.mBundle].mValue == -1)
					spill += link.mWeight;
				else if (nodes[link.mBundle].mValue == 1)
					register += link.mWeight;
			}
			let before = PrefersRegister;
			// Small differences do not count, so that this comes to an end.
			mValue = (spill >= register + threshold) ? -1 : (register >= spill + threshold) ? 1 : 0;
			return before != PrefersRegister;
		}
	}

	EdgeBundles mBundles;
	MachineBlockFrequencyInfo mFrequencyInfo;
	Node[] mNodes ~ DeleteContainerAndItems!(_);
	BlockFrequency[] mFrequencies ~ delete _;
	BlockFrequency mThreshold;
	/// The bundles with constraints. This is the caller's set.
	BitVector mActive;
	/// Bundles to update, the last one first.
	List<int> mTodo = new .() ~ delete _;
	BitVector mIsTodo = new .() ~ delete _;
	List<int> mRecentPositive = new .() ~ delete _;

	public this(MachineFunction func, EdgeBundles bundles, MachineBlockFrequencyInfo frequencyInfo)
	{
		mBundles = bundles;
		mFrequencyInfo = frequencyInfo;
		mNodes = new .[bundles.Count];
		for (var node in ref mNodes)
			node = new .();
		mFrequencies = new .[func.NumBlockIDs];
		for (let block in func.Blocks)
			mFrequencies[block.mNumber] = frequencyInfo[block];
		let entry = frequencyInfo.Entry.mValue;
		mThreshold = .(Math.Max(1, (entry >> 13) + ((entry >> 12) & 1)));
	}

	public BlockFrequency GetFrequency(int block) => mFrequencies[block];

	/// Starts a computation. The set gets the bundles where the value should be in a register.
	public void Prepare(BitVector bundles)
	{
		mRecentPositive.Clear();
		while (!mTodo.IsEmpty)
			mIsTodo.Remove(mTodo.PopBack());
		mActive = bundles;
		mActive.Resize(mBundles.Count);
		mActive.Clear();
	}

	void AddTodo(int bundle)
	{
		if (mIsTodo[bundle])
			return;
		mIsTodo.Add(bundle);
		mTodo.Add(bundle);
	}

	void Activate(int bundle)
	{
		AddTodo(bundle);
		if (mActive[bundle])
			return;
		mActive.Add(bundle);
		let node = mNodes[bundle];
		node.Clear(mThreshold);
		// Many blocks at one bundle come from indirect branches, among others. A register there costs a lot, so start with some bias against it.
		if (mBundles.GetBlocks(bundle).Count > 100)
			node.mSpillBias = mFrequencyInfo.Entry >> 4;
	}

	public void AddConstraints(Span<BlockConstraint> constraints)
	{
		for (let constraint in ref constraints)
		{
			let frequency = mFrequencies[constraint.mNumber];
			if (constraint.mEntry != .Any)
				AddBias(mBundles.GetBundle(constraint.mNumber, false), frequency, constraint.mEntry);
			if (constraint.mExit != .Any)
				AddBias(mBundles.GetBundle(constraint.mNumber, true), frequency, constraint.mExit);
		}
	}

	void AddBias(int bundle, BlockFrequency frequency, Border border)
	{
		Activate(bundle);
		mNodes[bundle].AddBias(frequency, border);
	}

	/// Says that blocks through which the value is only live prefer it in memory.
	public void AddPrefersSpill(Span<int> blocks, bool isStrong)
	{
		for (let block in blocks)
		{
			var frequency = mFrequencies[block];
			if (isStrong)
				frequency += frequency;
			let before = mBundles.GetBundle(block, false), after = mBundles.GetBundle(block, true);
			Activate(before);
			Activate(after);
			mNodes[before].AddBias(frequency, .PrefersSpill);
			mNodes[after].AddBias(frequency, .PrefersSpill);
		}
	}

	/// Says that the value should be in the same place before and after blocks.
	public void AddLinks(Span<int> blocks)
	{
		for (let block in blocks)
		{
			let before = mBundles.GetBundle(block, false), after = mBundles.GetBundle(block, true);
			if (before == after)
				continue;
			Activate(before);
			Activate(after);
			let frequency = mFrequencies[block];
			mNodes[before].AddLink(after, frequency);
			mNodes[after].AddLink(before, frequency);
		}
	}

	/// Updates all bundles once. Returns whether some prefer a register.
	public bool ScanActive()
	{
		mRecentPositive.Clear();
		for (let bundle in mActive)
		{
			Update(bundle);
			if (!mNodes[bundle].MustSpill && mNodes[bundle].PrefersRegister)
				mRecentPositive.Add(bundle);
		}
		return !mRecentPositive.IsEmpty;
	}

	bool Update(int bundle)
	{
		let node = mNodes[bundle];
		if (!node.Update(mNodes, mThreshold))
			return false;
		for (let link in ref node.mLinks)
		{
			if (mNodes[link.mBundle].mValue != node.mValue)
				AddTodo(link.mBundle);
		}
		return true;
	}

	/// Updates bundles until nothing changes, or it takes too long.
	public void Iterate()
	{
		mRecentPositive.Clear();
		var limit = mBundles.Count * 10;
		while ((limit-- > 0) && !mTodo.IsEmpty)
		{
			let bundle = mTodo.PopBack();
			mIsTodo.Remove(bundle);
			if (Update(bundle) && mNodes[bundle].PrefersRegister)
				mRecentPositive.Add(bundle);
		}
	}

	/// The bundles that prefer a register since the last ScanActive or Iterate.
	public Span<int> RecentPositive => mRecentPositive;

	/// Leaves only the bundles in the set where the value should be in a register.
	public void Finish()
	{
		for (let bundle in mActive)
		{
			if (!mNodes[bundle].PrefersRegister)
				mActive.Remove(bundle);
		}
		mActive = null;
	}
}
