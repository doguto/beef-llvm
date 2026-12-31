// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/{GenericCycleInfo,GenericCycleImpl}.h for machine code
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Blocks that can all reach each other. Unlike a loop it can have several entries.
class MachineCycle
{
	public MachineCycle mParent;
	public List<MachineCycle> mChildren = new .() ~ DeleteContainerAndItems!(_);
	/// The header, which a depth-first walk reaches first, and then the others.
	public List<MachineBasicBlock> mEntries = new .() ~ delete _;
	public HashSet<MachineBasicBlock> mBlocks = new .() ~ delete _;
	/// 1 for outermost cycles.
	public int mDepth;

	public MachineBasicBlock Header => mEntries[0];
	public bool IsReducible => mEntries.Count == 1;
	public bool Contains(MachineBasicBlock block) => mBlocks.Contains(block);
	/// Whether the block is the only entry.
	public bool IsSingleEntry(MachineBasicBlock block) => IsReducible && (Header == block);
}

class MachineCycleInfo
{
	/// What a depth-first walk of the blocks finds out: their numbers, and the highest one below them.
	struct Visit
	{
		public int mStart, mEnd;

		/// Blocks that are not reachable have the start 0.
		public bool IsAncestorOf(Self other) => (mStart <= other.mStart) && (other.mEnd <= mEnd);
	}

	List<MachineCycle> mTopLevel = new .() ~ DeleteContainerAndItems!(_);
	/// The innermost cycles.
	Dictionary<MachineBasicBlock, MachineCycle> mCycles = new .() ~ delete _;

	public this(MachineFunction func)
	{
		let preorder = scope List<MachineBasicBlock>();
		let visits = scope Dictionary<MachineBasicBlock, Visit>();
		Walk(func.FirstBlock, preorder, visits);
		let work = scope List<MachineBasicBlock>();
		// Inner cycles come first.
		for (int i = preorder.Count - 1; i >= 0; i--)
		{
			let header = preorder[i];
			let visit = visits[header];
			for (let pred in header.mPredecessors)
			{
				if (visits.TryGetValue(pred, let other) && visit.IsAncestorOf(other))
					work.Add(pred);
			}
			if (work.IsEmpty)
				continue;
			let cycle = new MachineCycle();
			cycle.mEntries.Add(header);
			cycle.mBlocks.Add(header);
			mCycles.TryAdd(header, cycle);
			while (!work.IsEmpty)
			{
				let block = work.PopBack();
				if (block == header)
					continue;
				if (!mCycles.TryGetValue(block, var inner))
				{
					mCycles[block] = cycle;
					cycle.mBlocks.Add(block);
					AddPredecessors(cycle, block, visit, visits, work);
					continue;
				}
				while (inner.mParent != null)
					inner = inner.mParent;
				if (inner == cycle)
					continue;
				mTopLevel.Remove(inner);
				cycle.mChildren.Add(inner);
				inner.mParent = cycle;
				for (let part in inner.mBlocks)
					cycle.mBlocks.Add(part);
				for (let entry in inner.mEntries)
					AddPredecessors(cycle, entry, visit, visits, work);
			}
			mTopLevel.Add(cycle);
		}
		for (let cycle in mTopLevel)
			SetDepths(cycle, 1);
	}

	static void Walk(MachineBasicBlock entry, List<MachineBasicBlock> preorder, Dictionary<MachineBasicBlock, Visit> visits)
	{
		// By visited block, the size of the stack with it on top.
		let open = scope List<int>();
		let stack = scope List<MachineBasicBlock>();
		int count = 0;
		stack.Add(entry);
		while (!stack.IsEmpty)
		{
			let block = stack.Back;
			if (visits.TryAdd(block, ?, let visit))
			{
				*visit = .() { mStart = ++count };
				open.Add(stack.Count);
				stack.AddRange(block.mSuccessors);
				preorder.Add(block);
				continue;
			}
			if (open.Back == stack.Count)
			{
				visit.mEnd = count;
				open.PopBack();
			}
			stack.PopBack();
		}
	}

	/// A block of the cycle also leads to the predecessors that the header leads to. If there are others, it is an entry.
	static void AddPredecessors(MachineCycle cycle, MachineBasicBlock block, Visit header, Dictionary<MachineBasicBlock, Visit> visits, List<MachineBasicBlock> work)
	{
		bool isEntry = false;
		for (let pred in block.mPredecessors)
		{
			if (!visits.TryGetValue(pred, let visit))
				continue;
			if (header.IsAncestorOf(visit))
				work.Add(pred);
			else
				isEntry = true;
		}
		if (isEntry)
			cycle.mEntries.Add(block);
	}

	static void SetDepths(MachineCycle cycle, int depth)
	{
		cycle.mDepth = depth;
		for (let child in cycle.mChildren)
			SetDepths(child, depth + 1);
	}

	/// The innermost cycle around a block, or null.
	public MachineCycle this[MachineBasicBlock block] => mCycles.TryGetValue(block, let cycle) ? cycle : null;
	public int GetDepth(MachineBasicBlock block) => this[block]?.mDepth ?? 0;

	/// Takes a new block on an edge into account.
	public void OnEdgeSplit(MachineBasicBlock from, MachineBasicBlock added, MachineBasicBlock to)
	{
		var a = this[from], b = this[to];
		if ((a == null) || (b == null))
			return;
		while (a != b)
		{
			if (a == null || b == null)
				return;
			if (a.mDepth >= b.mDepth)
				a = a.mParent;
			else
				b = b.mParent;
		}
		if (a == null)
			return;
		mCycles[added] = a;
		for (var cycle = a; cycle != null; cycle = cycle.mParent)
			cycle.mBlocks.Add(added);
	}
}
