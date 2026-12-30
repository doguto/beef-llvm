// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/GenericCycle{Info,Impl}.h and llvm/lib/IR/CycleInfo.cpp
using System;
using System.Collections;

namespace BeefLLVM.IR;

/// A strongly connected part of the control flow. Unlike a loop, it may have several entries.
class Cycle
{
	/// The header comes first. A cycle with other entries is irreducible.
	public List<BasicBlock> mEntries = new .() ~ delete _;
	/// Without the blocks of nested cycles.
	public List<BasicBlock> mOwnBlocks = new .() ~ delete _;
	public Cycle mParent;
	public List<Cycle> mChildren = new .() ~ delete _;

	public BasicBlock Header => mEntries[0];
	public bool IsReducible => mEntries.Count == 1;

	public int Depth
	{
		get
		{
			int depth = 0;
			for (var cycle = this; cycle != null; cycle = cycle.mParent)
				depth++;
			return depth;
		}
	}
}

class CycleInfo
{
	public List<Cycle> mCycles = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<BasicBlock, Cycle> mInnermost = new .() ~ delete _;

	/// The time a block was first and last seen by a depth-first search.
	struct Interval
	{
		public int mStart, mEnd;

		public bool IsAncestorOf(Interval other) => (mStart <= other.mStart) && (mEnd >= other.mEnd) && (other.mStart != 0);
	}

	public this(IRFunction func)
	{
		let intervals = scope Dictionary<BasicBlock, Interval>();
		let preorder = scope List<BasicBlock>();
		Search(func.mFirst, intervals, preorder);
		let preds = scope List<BasicBlock>();
		let worklist = scope List<BasicBlock>();
		for (int i = preorder.Count - 1; i >= 0; i--)
		{
			let header = preorder[i];
			let candidate = intervals[header];
			preds.Clear();
			header.GetPredecessors(preds);
			for (let pred in preds)
			{
				if (intervals.TryGetValue(pred, let interval) && candidate.IsAncestorOf(interval))
					worklist.Add(pred);
			}
			if (worklist.IsEmpty)
				continue;

			let cycle = new Cycle();
			mCycles.Add(cycle);
			cycle.mEntries.Add(header);
			cycle.mOwnBlocks.Add(header);
			mInnermost[header] = cycle;

			void ProcessPredecessors(BasicBlock block)
			{
				bool isEntry = false;
				preds.Clear();
				block.GetPredecessors(preds);
				for (let pred in preds)
				{
					if (!intervals.TryGetValue(pred, let interval))
						continue;
					if (candidate.IsAncestorOf(interval))
						worklist.Add(pred);
					else
						isEntry = true;
				}
				if (isEntry)
					cycle.mEntries.Add(block);
			}

			while (!worklist.IsEmpty)
			{
				let block = worklist.PopBack();
				if (block == header)
					continue;
				let outermost = GetOutermost(block);
				if (outermost == cycle)
					continue;
				if (outermost != null)
				{
					outermost.mParent = cycle;
					cycle.mChildren.Add(outermost);
					for (let entry in outermost.mEntries)
						ProcessPredecessors(entry);
					continue;
				}
				mInnermost[block] = cycle;
				cycle.mOwnBlocks.Add(block);
				ProcessPredecessors(block);
			}
		}
	}

	static void Search(BasicBlock entry, Dictionary<BasicBlock, Interval> intervals, List<BasicBlock> preorder)
	{
		int counter = 0;
		let stack = scope List<BasicBlock>()..Add(entry);
		let open = scope List<int>();
		while (!stack.IsEmpty)
		{
			let block = stack.Back;
			if (!intervals.ContainsKey(block))
			{
				intervals[block] = .() { mStart = ++counter };
				open.Add(stack.Count);
				block.GetSuccessors(stack);
				preorder.Add(block);
				continue;
			}
			if (open.Back == stack.Count)
			{
				intervals[block] = .() { mStart = intervals[block].mStart, mEnd = counter };
				open.PopBack();
			}
			stack.PopBack();
		}
	}

	Cycle GetOutermost(BasicBlock block)
	{
		var cycle = GetCycle(block);
		while ((cycle != null) && (cycle.mParent != null))
			cycle = cycle.mParent;
		return cycle;
	}

	/// The innermost cycle around a block, or null.
	public Cycle GetCycle(BasicBlock block) => mInnermost.TryGetValue(block, let cycle) ? cycle : null;

	public bool Contains(Cycle cycle, BasicBlock block)
	{
		for (var current = GetCycle(block); current != null; current = current.mParent)
		{
			if (current == cycle)
				return true;
		}
		return false;
	}

	[Test]
	static void Test()
	{
		let context = scope Context();
		let module = new Module(context, "test");
		let func = module.AddFunction("f", context.GetFunction(context.VoidType, scope IRType[](context.Int1Type)));
		let builder = scope IRBuilder(context);
		let blocks = scope List<BasicBlock>();
		for (int i < 5)
			blocks.Add(func.AddBlock());
		void Branch(int from, int first, int second)
		{
			builder.SetInsertPoint(blocks[from]);
			builder.CondBr(func.mArgs[0], blocks[first], blocks[second]);
		}
		// 1 and 2 form a cycle that can be entered at both; 3 jumps to itself.
		Branch(0, 1, 2);
		Branch(1, 2, 3);
		Branch(2, 1, 3);
		Branch(3, 3, 4);
		builder.SetInsertPoint(blocks[4]);
		builder.Ret();

		let cycles = scope CycleInfo(func);
		Test.Assert(cycles.mCycles.Count == 2);
		Test.Assert(!cycles.GetCycle(blocks[1]).IsReducible && (cycles.GetCycle(blocks[1]) == cycles.GetCycle(blocks[2])));
		Test.Assert(cycles.GetCycle(blocks[3]).IsReducible && (cycles.GetCycle(blocks[3]).Header == blocks[3]));
		Test.Assert((cycles.GetCycle(blocks[0]) == null) && (cycles.GetCycle(blocks[4]) == null));
	}
}
