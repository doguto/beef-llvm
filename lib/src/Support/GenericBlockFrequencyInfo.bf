// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/BlockFrequencyInfoImpl.h and llvm/lib/Analysis/BlockFrequencyInfoImpl.cpp
using System;
using System.Collections;

namespace BeefLLVM.Support;

/// Estimates how often each block is executed from the probabilities of the edges.
/// The entry block has the mass 1, which is split among the successors of each block. Loops are handled from the inside to the outside: the mass that
/// comes back to the header gives the number of iterations, and after that the loop is like a single block.
abstract class GenericBlockFrequencyInfo<T, TLoop> where T : class, IHashable, IGraphNode<T> where TLoop : GenericLoop<T>, delete
{
	class LoopData
	{
		public LoopData mParent;
		public bool mIsPackaged;
		/// More than one for irreducible loops. In that case the headers are sorted.
		public int mNumHeaders = 1;
		public List<(int mNode, uint64 mMass)> mExits = new .() ~ delete _;
		/// Headers, then the other blocks. Of inner loops there is only the header.
		public List<int> mNodes = new .() ~ delete _;
		/// For each header.
		public List<uint64> mBackedgeMass = new .() ~ delete _;
		public uint64 mMass;
		public ScaledNumber mScale;

		public bool IsIrreducible => mNumHeaders > 1;
		public bool IsHeader(int node) => GetHeaderIndex(node) >= 0;
		public int GetHeaderIndex(int node) => IsIrreducible ? mNodes.BinarySearch(0, mNumHeaders, node, scope (a, b) => a <=> b) : (mNodes[0] == node) ? 0 : -1;
	}

	/// What is known about a block. They are in reverse post-order.
	struct Working
	{
		public LoopData mLoop;
		public uint64 mMass;
		public ScaledNumber mFrequency;
	}

	enum EdgeType : uint8
	{
		case Local, Exit, Backedge;
	}

	class Distribution
	{
		public List<(int mNode, EdgeType mType, uint64 mWeight)> mWeights = new .() ~ delete _;
		uint64 mTotal;
		bool mDidOverflow;

		public void Add(int node, uint64 weight, EdgeType type)
		{
			let total = mTotal &+ weight;
			mDidOverflow |= total < mTotal;
			mTotal = total;
			mWeights.Add((node, type, weight));
		}

		/// Combines edges to the same block, and makes the total fit in 32 bits.
		public uint64 Normalize()
		{
			if (mWeights.Count > 1)
			{
				mWeights.Sort(scope (a, b) => a.mNode <=> b.mNode);
				int count = 1;
				for (int i = 1; i < mWeights.Count; i++)
				{
					let weight = mWeights[i];
					var last = ref mWeights[count - 1];
					if (last.mNode == weight.mNode)
						last.mWeight = (last.mWeight &+ weight.mWeight < last.mWeight) ? uint64.MaxValue : last.mWeight + weight.mWeight;
					else
						mWeights[count++] = weight;
				}
				mWeights.RemoveRange(count, mWeights.Count - count);
			}
			if (mWeights.Count == 1)
			{
				mWeights[0].mWeight = 1;
				return mTotal = 1;
			}
			int shift = 0;
			if (mDidOverflow)
				shift = 33;
			else
			{
				// One bit less than what would fit leaves place for rounding.
				while ((mTotal >> shift) > uint32.MaxValue)
					shift++;
				if (shift != 0)
					shift++;
			}
			if (shift == 0)
				return mTotal;
			mTotal = 0;
			for (var weight in ref mWeights)
			{
				weight.mWeight = Math.Max((weight.mWeight >> shift) + ((weight.mWeight >> (shift - 1)) & 1), 1);
				mTotal += weight.mWeight;
			}
			return mTotal;
		}
	}

	/// Splits a mass without losing any of it to rounding.
	struct Distributer
	{
		uint64 mWeight;
		uint64 mMass;

		public this(Distribution distribution, uint64 mass)
		{
			mWeight = distribution.Normalize();
			mMass = mass;
		}

		public uint64 Take(uint64 weight) mut
		{
			let mass = BranchProbability.Get(weight, mWeight).Scale(mMass);
			mWeight -= weight;
			mMass -= mass;
			return mass;
		}
	}

	GenericLoopInfo<T, TLoop> mLoopInfo;
	List<T> mBlocks = new .() ~ delete _;
	Dictionary<T, int> mNodes = new .() ~ delete _;
	Working[] mWorking ~ delete _;
	/// Outer loops come before inner ones.
	List<LoopData> mLoops = new .() ~ DeleteContainerAndItems!(_);
	List<BlockFrequency> mFrequencies = new .() ~ delete _;
	HashSet<T> mIrreducibleHeaders = new .() ~ delete _;

	protected abstract BranchProbability GetEdgeProbability(T block, int successor);
	/// How often the header of an irreducible loop was executed when profiling, if that is known.
	protected abstract uint64? GetIrreducibleHeaderWeight(T block);
	/// Whether the profile has a count for the function
	protected abstract bool HasProfile { get; }
	/// All blocks in the order of the function
	protected abstract void GetLayout(List<T> blocks);

	public this(GenericLoopInfo<T, TLoop> loops)
	{
		mLoopInfo = loops;
	}

	/// The frequency of a block, 0 if it is unreachable.
	public BlockFrequency this[T block]
	{
		get => mNodes.TryGetValue(block, let node) ? mFrequencies[node] : .(0);
		set
		{
			if (mNodes.TryAdd(block, let key, let node))
			{
				*node = mFrequencies.Count;
				mFrequencies.Add(value);
			}
			else
				mFrequencies[*node] = value;
		}
	}

	/// The frequency before it was scaled to an integer.
	protected ScaledNumber GetScaled(T block) => mNodes.TryGetValue(block, let node) && (node < mWorking.Count) ? mWorking[node].mFrequency : .Zero;

	public BlockFrequency Entry => mFrequencies[0];
	public bool IsIrreducibleHeader(T block) => mIrreducibleHeaders.Contains(block);

	protected void Calculate(T entry)
	{
		GraphUtils.GetReversePostOrder(entry, mBlocks);
		mWorking = new .[mBlocks.Count];
		for (int i < mBlocks.Count)
			mNodes[mBlocks[i]] = i;
		InitializeLoops();
		for (int i = mLoops.Count - 1; i >= 0; i--)
		{
			if (ComputeMassInLoop(mLoops[i]))
				continue;
			ComputeIrreducibleMass(mLoops[i], i + 1);
			if (!ComputeMassInLoop(mLoops[i]))
				Runtime.FatalError("unhandled irreducible control flow");
		}
		if (!ComputeMassInFunction())
		{
			ComputeIrreducibleMass(null, 0);
			if (!ComputeMassInFunction())
				Runtime.FatalError("unhandled irreducible control flow");
		}
		UnwrapLoops();
		if ((IterativeBlockFrequencyOptions.sIsUsed ?? false) && HasProfile)
		{
			for (let loop in mLoops)
			{
				if (!loop.IsIrreducible)
					continue;
				// Otherwise the frequencies are good enough.
				IterativeBlockFrequency<T>.Run(GetLayout(.. scope .()), scope => GetEdgeProbability, scope => GetScaled,
					scope (block, value) =>
					{
						if (mNodes.TryGetValue(block, let node))
							mWorking[node].mFrequency = value;
					});
				break;
			}
		}
		// Make the largest frequency use most of the bits.
		var max = ScaledNumber.Zero;
		for (let working in ref mWorking)
		{
			if (max < working.mFrequency)
				max = working.mFrequency;
		}
		let factor = ScaledNumber(1, 54) / max;
		for (let working in ref mWorking)
			mFrequencies.Add(.(Math.Max((working.mFrequency * factor).ToInt(), 1)));
	}

	void InitializeLoops()
	{
		let queue = scope List<(GenericLoop<T> mLoop, LoopData mParent)>();
		for (let loop in mLoopInfo.mTopLevel)
			queue.Add((loop, null));
		for (int i = 0; i < queue.Count; i++)
		{
			let (loop, parent) = queue[i];
			let header = mNodes[loop.Header];
			let data = new LoopData() { mParent = parent };
			data.mNodes.Add(header);
			data.mBackedgeMass.Add(0);
			mLoops.Add(data);
			mWorking[header].mLoop = data;
			for (let inner in loop.mSubLoops)
				queue.Add((inner, data));
		}
		for (int i < mBlocks.Count)
		{
			if (IsLoopHeader(i))
			{
				GetContainingLoop(i)?.mNodes.Add(i);
				continue;
			}
			let loop = mLoopInfo.GetLoop(mBlocks[i]);
			if (loop == null)
				continue;
			let data = mWorking[mNodes[loop.Header]].mLoop;
			mWorking[i].mLoop = data;
			data.mNodes.Add(i);
		}
	}

	bool IsLoopHeader(int node) => (mWorking[node].mLoop != null) && mWorking[node].mLoop.IsHeader(node);
	/// A header of an irreducible loop can also be the header of a loop in it.
	bool IsDoubleLoopHeader(int node) => IsLoopHeader(node) && (mWorking[node].mLoop.mParent != null) && mWorking[node].mLoop.mParent.IsIrreducible &&
		mWorking[node].mLoop.mParent.IsHeader(node);
	bool IsPackage(int node) => IsLoopHeader(node) && mWorking[node].mLoop.mIsPackaged;

	/// The loop around a block, or around the loop whose header it is.
	LoopData GetContainingLoop(int node)
	{
		let loop = mWorking[node].mLoop;
		if (!IsLoopHeader(node))
			return loop;
		return IsDoubleLoopHeader(node) ? loop.mParent.mParent : loop.mParent;
	}

	/// The outermost loop with the block that is like a single block now, or null.
	LoopData GetPackagedLoop(int node)
	{
		var loop = mWorking[node].mLoop;
		if ((loop == null) || !loop.mIsPackaged)
			return null;
		while ((loop.mParent != null) && loop.mParent.mIsPackaged)
			loop = loop.mParent;
		return loop;
	}

	/// The block that stands for a block.
	int Resolve(int node) => GetPackagedLoop(node)?.mNodes[0] ?? node;
	bool IsPackaged(int node) => Resolve(node) != node;

	ref uint64 Mass(int node)
	{
		if (!IsPackage(node))
			return ref mWorking[node].mMass;
		let loop = mWorking[node].mLoop;
		if (IsDoubleLoopHeader(node) && loop.mParent.mIsPackaged)
			return ref loop.mParent.mMass;
		return ref loop.mMass;
	}

	/// Returns false if the edge goes into an irreducible loop.
	bool AddEdge(Distribution distribution, LoopData outer, int pred, int succ, uint64 weight)
	{
		let weight = Math.Max(weight, 1);
		let resolved = Resolve(succ);
		if ((outer != null) && outer.IsHeader(resolved))
			distribution.Add(resolved, weight, .Backedge);
		else if (GetContainingLoop(resolved) != outer)
			distribution.Add(resolved, weight, .Exit);
		else
		{
			if ((resolved < pred) && ((outer == null) || !outer.IsHeader(pred)))
				return false;
			distribution.Add(resolved, weight, .Local);
		}
		return true;
	}

	bool Propagate(LoopData outer, int node)
	{
		let distribution = scope Distribution();
		let loop = GetPackagedLoop(node);
		if (loop != null)
		{
			for (let exit in loop.mExits)
			{
				if (!AddEdge(distribution, outer, loop.mNodes[0], exit.mNode, exit.mMass))
					return false;
			}
		}
		else
		{
			let block = mBlocks[node];
			let successors = block.GetSuccessors(.. scope .());
			for (int i < successors.Count)
			{
				if (!AddEdge(distribution, outer, node, mNodes[successors[i]], GetEdgeProbability(block, i).Numerator))
					return false;
			}
		}

		var distributer = Distributer(distribution, Mass(node));
		for (let weight in distribution.mWeights)
		{
			let mass = distributer.Take(weight.mWeight);
			switch (weight.mType)
			{
			case .Local:
				AddMass(ref Mass(weight.mNode), mass);
			case .Backedge:
				AddMass(ref outer.mBackedgeMass[outer.GetHeaderIndex(weight.mNode)], mass);
			case .Exit:
				outer.mExits.Add((weight.mNode, mass));
			}
		}
		return true;
	}

	static void AddMass(ref uint64 mass, uint64 added)
	{
		mass = (mass &+ added < mass) ? uint64.MaxValue : mass + added;
	}

	bool ComputeMassInLoop(LoopData loop)
	{
		if (loop.IsIrreducible)
			ComputeIrreducibleLoop(loop);
		else
		{
			Mass(loop.mNodes[0]) = uint64.MaxValue;
			for (let node in loop.mNodes)
			{
				if (!Propagate(loop, node))
					return false;
			}
		}
		// What does not come back leaves the loop, and its inverse is how often the loop is executed.
		uint64 total = 0;
		for (let mass in loop.mBackedgeMass)
			AddMass(ref total, mass);
		// Loops without exits are executed often.
		loop.mScale = (total == uint64.MaxValue) ? .(1, 12) : ToScaled(uint64.MaxValue - total).Inverse;
		for (let node in loop.mNodes)
			GetPackagedLoop(node)?.mExits.Clear();
		loop.mIsPackaged = true;
		return true;
	}

	void ComputeIrreducibleLoop(LoopData loop)
	{
		let distribution = scope Distribution();
		uint64? least = null;
		let unknown = scope List<int>();
		for (let node in loop.mNodes.GetRange(0, loop.mNumHeaders))
		{
			mIrreducibleHeaders.Add(mBlocks[node]);
			let weight = GetIrreducibleHeaderWeight(mBlocks[node]);
			if (!weight.HasValue)
			{
				unknown.Add(node);
				continue;
			}
			if (!least.HasValue || (weight.Value < least.Value))
				least = weight;
			if (weight.Value != 0)
				distribution.Add(node, weight.Value, .Local);
		}
		// Headers without information get the least of the others.
		let weight = least ?? 1;
		if (weight != 0)
		{
			for (let node in unknown)
				distribution.Add(node, weight, .Local);
		}
		SetHeaderMasses(distribution);
		for (let node in loop.mNodes)
		{
			if (!Propagate(loop, node))
				Runtime.FatalError("unhandled irreducible control flow");
		}
		if (least.HasValue)
			return;
		// Without any information, the mass that comes back to each header is a better estimate.
		let adjusted = scope Distribution();
		for (int i < loop.mNumHeaders)
		{
			if (loop.mBackedgeMass[i] > 0)
				adjusted.Add(loop.mNodes[i], loop.mBackedgeMass[i], .Local);
		}
		SetHeaderMasses(adjusted);
	}

	void SetHeaderMasses(Distribution distribution)
	{
		var distributer = Distributer(distribution, uint64.MaxValue);
		for (let weight in distribution.mWeights)
			Mass(weight.mNode) = distributer.Take(weight.mWeight);
	}

	bool ComputeMassInFunction()
	{
		Mass(0) = uint64.MaxValue;
		for (int i < mBlocks.Count)
		{
			if (!IsPackaged(i) && !Propagate(null, i))
				return false;
		}
		return true;
	}

	static ScaledNumber ToScaled(uint64 mass) => (mass == uint64.MaxValue) ? .(1, 0) : .(mass + 1, -64);

	void UnwrapLoops()
	{
		for (var working in ref mWorking)
			working.mFrequency = ToScaled(working.mMass);
		for (let loop in mLoops)
		{
			loop.mScale = loop.mScale * ToScaled(loop.mMass);
			loop.mIsPackaged = false;
			// Inner loops get the factor of the outer ones as well.
			for (let node in loop.mNodes)
			{
				if (IsPackage(node))
				{
					let inner = GetPackagedLoop(node);
					inner.mScale = loop.mScale * inner.mScale;
				}
				else
					mWorking[node].mFrequency = loop.mScale * mWorking[node].mFrequency;
			}
		}
	}

	// Irreducible loops

	/// Finds loops with several headers in a loop or in the function, and computes the masses in them.
	void ComputeIrreducibleMass(LoopData outer, int position)
	{
		// Get the blocks that are not in inner loops, and the edges between them.
		let nodes = scope List<int>();
		if (outer != null)
			nodes.AddRange(outer.mNodes);
		else
		{
			for (int i < mBlocks.Count)
			{
				if (!IsPackaged(i))
					nodes.Add(i);
			}
		}
		let lookup = scope Dictionary<int, int>();
		for (int i < nodes.Count)
		{
			lookup[nodes[i]] = i;
			Mass(nodes[i]) = 0;
		}
		let successors = scope List<int>[nodes.Count];
		let predecessors = scope List<int>[nodes.Count];
		for (int i < nodes.Count)
		{
			successors[i] = scope:: .();
			predecessors[i] = scope:: .();
		}
		for (int i < nodes.Count)
		{
			void AddEdge(int succ)
			{
				if (lookup.TryGetValue(succ, let index) && ((outer == null) || !outer.IsHeader(succ)))
				{
					successors[i].Add(index);
					predecessors[index].Add(i);
				}
			}
			if (IsPackage(nodes[i]))
			{
				for (let exit in mWorking[nodes[i]].mLoop.mExits)
					AddEdge(exit.mNode);
			}
			else
			{
				for (let succ in mBlocks[nodes[i]].GetSuccessors(.. scope .()))
					AddEdge(mNodes[succ]);
			}
		}

		let members = scope List<int>(), ends = scope List<int>();
		GraphUtils.GetComponents(lookup[(outer != null) ? outer.mNodes[0] : 0], successors, members, ends);
		var position;
		let first = position;
		int start = 0;
		for (let end in ends)
		{
			if (end - start >= 2)
				CreateIrreducibleLoop(outer, position++, nodes, members.GetRange(start, end - start), predecessors);
			start = end;
		}
		for (int i = first; i < position; i++)
			ComputeMassInLoop(mLoops[i]);
		if (outer == null)
			return;
		// Start again with the outer loop, in which the new loops are now like blocks.
		outer.mExits.Clear();
		for (var mass in ref outer.mBackedgeMass)
			mass = 0;
		int count = 1;
		for (int i = 1; i < outer.mNodes.Count; i++)
		{
			if (!IsPackaged(outer.mNodes[i]))
				outer.mNodes[count++] = outer.mNodes[i];
		}
		outer.mNodes.RemoveRange(count, outer.mNodes.Count - count);
	}

	void CreateIrreducibleLoop(LoopData outer, int position, List<int> nodes, Span<int> component, List<int>[] predecessors)
	{
		// Blocks with an edge from outside are headers.
		let isHeader = scope Dictionary<int, bool>();
		for (let index in component)
			isHeader[index] = false;
		let headers = scope List<int>();
		for (let index in component)
		{
			for (let pred in predecessors[index])
			{
				if (isHeader.ContainsKey(pred))
					continue;
				isHeader[index] = true;
				headers.Add(nodes[index]);
				break;
			}
		}
		// So are those with other edges back to them.
		let others = scope List<int>();
		for (let index in component)
		{
			if (isHeader[index])
				continue;
			bool isExtra = false;
			for (let pred in predecessors[index])
			{
				if ((nodes[pred] >= nodes[index]) && !isHeader[pred])
				{
					isExtra = true;
					break;
				}
			}
			(isExtra ? headers : others).Add(nodes[index]);
		}
		headers.Sort();
		others.Sort();

		let loop = new LoopData() { mParent = outer, mNumHeaders = headers.Count };
		loop.mNodes.AddRange(headers);
		loop.mNodes.AddRange(others);
		loop.mBackedgeMass.Resize(headers.Count);
		mLoops.Insert(position, loop);
		for (let node in loop.mNodes)
		{
			if (IsLoopHeader(node))
				mWorking[node].mLoop.mParent = loop;
			else
				mWorking[node].mLoop = loop;
		}
	}
}
