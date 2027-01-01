// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of applyIterativeInference in llvm/include/llvm/Analysis/BlockFrequencyInfoImpl.h
using System;
using System.Collections;

namespace BeefLLVM.Support;

/// Improves block frequencies step by step until as much flows into each block as out of it. Irreducible loops need that.
class IterativeBlockFrequency<T> where T : class, IHashable, IGraphNode<T>
{
	// The defaults of -iterative-bfi-max-iterations-per-block and -iterative-bfi-precision
	const int cMaxIterations = 1000;
	const double cPrecision = 1e-12;

	typealias GetProbability = delegate BranchProbability(T block, int successor);

	struct Jump : this(int mSource, ScaledNumber mProbability);

	List<T> mBlocks = new .() ~ delete _;
	Dictionary<T, int> mIndices = new .() ~ delete _;
	List<ScaledNumber> mFrequencies = new .() ~ delete _;
	/// Where each block gets its frequency from. What leaves the function comes back to the entry.
	List<List<Jump>> mSources = new .() ~ DeleteContainerAndItems!(_);

	/// The blocks in the order of the function. Frequencies are zero for blocks that the probabilities never lead to.
	public static void Run(List<T> blocks, GetProbability probability, delegate ScaledNumber(T block) get, delegate void(T block, ScaledNumber value) set)
	{
		let inference = scope Self();
		inference.FindBlocks(blocks, probability);
		if (inference.mBlocks.IsEmpty)
			return;
		var sum = ScaledNumber.Zero;
		for (let block in inference.mBlocks)
		{
			inference.mIndices[block] = @block.Index;
			inference.mFrequencies.Add(get(block));
			sum = sum + inference.mFrequencies.Back;
		}
		for (var frequency in ref inference.mFrequencies)
			frequency = frequency / sum;
		inference.FindSources(blocks[0], probability);
		inference.Iterate();
		for (let block in blocks)
			set(block, inference.mIndices.TryGetValue(block, let index) ? inference.mFrequencies[index] : .Zero);
	}

	/// The sum for edges that exist several times
	static BranchProbability Sum(T from, T to, GetProbability probability, List<T> successors)
	{
		successors.Clear();
		from.GetSuccessors(successors);
		var sum = BranchProbability.Zero;
		for (let successor in successors)
		{
			if (successor == to)
				sum = sum + probability(from, @successor.Index);
		}
		return sum;
	}

	void FindBlocks(List<T> blocks, GetProbability probability)
	{
		let reachable = scope HashSet<T>() { blocks[0] };
		let work = scope List<T>() { blocks[0] };
		let nodes = scope List<T>();
		for (int i = 0; i < work.Count; i++)
		{
			nodes.Clear();
			work[i].GetSuccessors(nodes);
			for (let next in nodes)
			{
				// A sum is zero only if all of its parts are.
				if (!probability(work[i], @next.Index).IsZero && reachable.Add(next))
					work.Add(next);
			}
		}
		let leading = scope HashSet<T>();
		work.Clear();
		for (let block in blocks)
		{
			nodes.Clear();
			block.GetSuccessors(nodes);
			if (nodes.IsEmpty && reachable.Contains(block))
			{
				work.Add(block);
				leading.Add(block);
			}
		}
		let successors = scope List<T>();
		for (int i = 0; i < work.Count; i++)
		{
			nodes.Clear();
			work[i].GetPredecessors(nodes);
			for (let previous in nodes)
			{
				if (!leading.Contains(previous) && !Sum(previous, work[i], probability, successors).IsZero)
				{
					leading.Add(previous);
					work.Add(previous);
				}
			}
		}
		for (let block in blocks)
		{
			if (reachable.Contains(block) && leading.Contains(block))
				mBlocks.Add(block);
		}
	}

	void FindSources(T entry, GetProbability probability)
	{
		for (int i < mBlocks.Count)
			mSources.Add(new .());
		let sinks = scope List<int>();
		let nodes = scope List<T>(), successors = scope List<T>();
		let jumps = scope List<(int target, ScaledNumber probability)>();
		for (int source < mBlocks.Count)
		{
			jumps.Clear();
			var total = ScaledNumber.Zero;
			nodes.Clear();
			mBlocks[source].GetSuccessors(nodes);
			for (let next in nodes)
			{
				if (!mIndices.TryGetValue(next, let target) || (nodes.IndexOf(next) != @next.Index))
					continue;
				let sum = Sum(mBlocks[source], next, probability, successors);
				if (sum.IsZero)
					continue;
				let scaled = ScaledNumber(sum.Numerator, 0) / ScaledNumber(BranchProbability.One.Numerator, 0);
				jumps.Add((target, scaled));
				total = total + scaled;
			}
			for (let jump in jumps)
				mSources[jump.target].Add(.(source, jump.probability / total));
			if (jumps.IsEmpty)
				sinks.Add(source);
		}
		for (let source in sinks)
			mSources[mIndices[entry]].Add(.(source, .One));
	}

	void Iterate()
	{
		let count = mBlocks.Count;
		let precision = ScaledNumber((uint64)(1.0 / cPrecision), 0).Inverse;
		let users = scope List<int>[count];
		for (int i < count)
			users[i] = scope:: .();
		for (int i < count)
		{
			for (let jump in mSources[i])
				users[jump.mSource].Add(i);
		}
		let isActive = scope bool[count];
		let active = scope Queue<int>();
		for (int i < count)
		{
			if (!mFrequencies[i].IsZero)
			{
				active.Add(i);
				isActive[i] = true;
			}
		}
		for (int step = 0; (step < cMaxIterations * count) && !active.IsEmpty; step++)
		{
			let index = active.PopFront();
			isActive[index] = false;
			var frequency = ScaledNumber.Zero, rest = ScaledNumber.One;
			for (let jump in mSources[index])
			{
				if (jump.mSource == index)
					rest = rest - jump.mProbability;
				else
					frequency = frequency + mFrequencies[jump.mSource] * jump.mProbability;
			}
			if ((rest <=> ScaledNumber.One) != 0)
				frequency = frequency / rest;
			let old = mFrequencies[index];
			let change = ((old <=> frequency) >= 0) ? old - frequency : frequency - old;
			if ((change <=> precision) > 0)
			{
				active.Add(index);
				isActive[index] = true;
				for (let user in users[index])
				{
					if (!isActive[user])
					{
						active.Add(user);
						isActive[user] = true;
					}
				}
			}
			mFrequencies[index] = frequency;
		}
	}
}

static class IterativeBlockFrequencyOptions
{
	/// -use-iterative-bfi-inference. Null if nobody said anything.
	public static bool? sIsUsed;
}
