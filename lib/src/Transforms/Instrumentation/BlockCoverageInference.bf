// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Instrumentation/BlockCoverageInference.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Instrumentation;

/// Finds the blocks for which it has to be recorded whether they ran, so that it is known for all others.
class BlockCoverageInference
{
	typealias BlockSet = SetVector<BasicBlock>;

	IRFunction mFunc;
	/// The block ran if and only if one of these did.
	Dictionary<BasicBlock, BlockSet> mByPreds = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<BasicBlock, BlockSet> mBySuccs = new .() ~ DeleteDictionaryAndValues!(_);

	public this(IRFunction func, bool forcesEntry)
	{
		mFunc = func;
		for (let block in func.Blocks)
		{
			mByPreds[block] = new .();
			mBySuccs[block] = new .();
		}
		FindDependencies(forcesEntry);
	}

	public bool ShouldInstrument(BasicBlock block) => mByPreds[block].IsEmpty && mBySuccs[block].IsEmpty;

	public void GetDependencies(BasicBlock block, SetVector<BasicBlock> result)
	{
		for (let other in mByPreds[block])
			result.Add(other);
		for (let other in mBySuccs[block])
			result.Add(other);
	}

	public uint64 GetHash()
	{
		var crc = JamCRC();
		uint64 index = 0;
		for (let block in mFunc.Blocks)
		{
			if (ShouldInstrument(block))
			{
				var bytes = index;
				crc.Update(.((uint8*)&bytes, 8));
			}
			index++;
		}
		return crc.mCRC;
	}

	static void Visit(BasicBlock start, bool isForward, HashSet<BasicBlock> visited)
	{
		if (!visited.Add(start))
			return;
		let work = scope List<BasicBlock>() { start };
		let next = scope List<BasicBlock>();
		while (!work.IsEmpty)
		{
			next.Clear();
			if (isForward)
				work.PopBack().GetSuccessors(next);
			else
				work.PopBack().GetPredecessors(next);
			for (let block in next)
			{
				if (visited.Add(block))
					work.Add(block);
			}
		}
	}

	void FindDependencies(bool forcesEntry)
	{
		int count = 0;
		let exits = scope List<BasicBlock>();
		for (let block in mFunc.Blocks)
		{
			count++;
			if (block.Terminator.NumSuccessors == 0)
				exits.Add(block);
		}
		// This takes quadratic time.
		if (mFunc.HasFnAttribute(.NoReturn) || (count > 1500))
			return;
		let visited = scope HashSet<BasicBlock>();
		for (let exit in exits)
			Visit(exit, false, visited);
		if (visited.Count != count)
			return;

		let entry = mFunc.mFirst;
		let fromEntry = scope HashSet<BasicBlock>(), fromExit = scope HashSet<BasicBlock>();
		let neighbors = scope List<BasicBlock>();
		for (let block in mFunc.Blocks)
		{
			// What can be reached without this block, which then has to be taken out again
			fromEntry.Clear();
			fromEntry.Add(block);
			Visit(entry, true, fromEntry);
			fromExit.Clear();
			fromExit.Add(block);
			for (let exit in exits)
				Visit(exit, false, fromExit);
			fromEntry.Remove(block);
			fromExit.Remove(block);

			void AddUnlessReachable(HashSet<BasicBlock> reachable, BlockSet result)
			{
				for (let other in neighbors)
				{
					if (fromEntry.Contains(other) && fromExit.Contains(other))
						return;
				}
				for (let other in neighbors)
				{
					if (reachable.Contains(other))
						result.Add(other);
				}
			}
			neighbors.Clear();
			block.GetPredecessors(neighbors);
			AddUnlessReachable(fromEntry, mByPreds[block]);
			neighbors.Clear();
			block.GetSuccessors(neighbors);
			AddUnlessReachable(fromExit, mBySuccs[block]);
		}
		if (forcesEntry)
		{
			mByPreds[entry].Clear();
			mBySuccs[entry].Clear();
		}
		BreakCycles();
	}

	/// Blocks that depend on each other form paths. One of each has to be recorded.
	void BreakCycles()
	{
		let adjacent = scope Dictionary<BasicBlock, BlockSet>();
		defer { for (let set in adjacent.Values) delete set; }
		for (let block in mFunc.Blocks)
			adjacent[block] = new .();
		let successors = scope List<BasicBlock>();
		for (let block in mFunc.Blocks)
		{
			successors.Clear();
			block.GetSuccessors(successors);
			for (let next in successors)
			{
				if (mBySuccs[block].Contains(next) && mByPreds[next].Contains(block))
				{
					adjacent[block].Add(next);
					adjacent[next].Add(block);
				}
			}
		}
		let path = scope BlockSet();
		for (let block in mFunc.Blocks)
		{
			if (adjacent[block].Count != 1)
				continue;
			path.Clear();
			path.Add(block);
			for (var next = adjacent[block][0]; next != null;)
			{
				path.Add(next);
				let others = adjacent[next];
				next = (others.Count == 2) ? (path.Contains(others[0]) ? others[1] : others[0]) : null;
			}
			for (let other in path)
				adjacent[other].Clear();
			let first = path[0], last = path[path.Count - 1];
			if (!mByPreds[first].IsEmpty)
			{
				for (let other in path)
				{
					if (other != last)
						mBySuccs[other].Clear();
				}
			}
			else
			{
				for (let other in path)
				{
					if (other != first)
						mByPreds[other].Clear();
				}
			}
		}
	}
}
