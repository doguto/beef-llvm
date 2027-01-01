// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/SampleProfileInference.cpp and llvm/include/llvm/Transforms/Utils/SampleProfileInference.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Utils;

/// An edge between blocks, and how often it was taken by the result. Upstream can start from known weights of edges as well,
/// which only other programs do.
class FlowJump
{
	public int mSource, mTarget;
	public bool mIsUnlikely;
	public uint64 mFlow;
}

class FlowBlock
{
	public int mIndex;
	/// The samples, if there are any for the block.
	public uint64 mWeight;
	public bool mHasUnknownWeight = true;
	public uint64 mFlow;
	public List<FlowJump> mSuccessors = new .() ~ delete _;
	public List<FlowJump> mPredecessors = new .() ~ delete _;

	public bool IsEntry => mPredecessors.IsEmpty;
	public bool IsExit => mSuccessors.IsEmpty;
}

/// A control flow graph without blocks that cannot be reached or do not lead to an exit. The first block is the entry.
/// Infer changes sample counts as little as possible so that as much flows into each block as out of it. ("profi")
class FlowFunction
{
	// The options -sample-profile-*
	public static bool sEvenFlowDistribution = true, sRebalanceUnknown = true, sJoinIslands = true;
	public static int64 sCostBlockInc = 10, sCostBlockDec = 20, sCostBlockEntryInc = 40, sCostBlockEntryDec = 10, sCostBlockZeroInc = 11,
		sCostBlockUnknownInc = 0;

	public const int64 cInfinite = 1L << 50;
	public const int64 cCostUnlikely = 1L << 30;

	public List<FlowBlock> mBlocks = new .() ~ DeleteContainerAndItems!(_);
	public List<FlowJump> mJumps = new .() ~ DeleteContainerAndItems!(_);

	public static bool ParseOption(StringView name, StringView value)
	{
		switch (name)
		{
		case "sample-profile-even-flow-distribution": sEvenFlowDistribution = IsTrue(value);
		case "sample-profile-rebalance-unknown": sRebalanceUnknown = IsTrue(value);
		case "sample-profile-join-islands": sJoinIslands = IsTrue(value);
		case "sample-profile-profi-cost-block-inc": return Parse(value, ref sCostBlockInc);
		case "sample-profile-profi-cost-block-dec": return Parse(value, ref sCostBlockDec);
		case "sample-profile-profi-cost-block-entry-inc": return Parse(value, ref sCostBlockEntryInc);
		case "sample-profile-profi-cost-block-entry-dec": return Parse(value, ref sCostBlockEntryDec);
		case "sample-profile-profi-cost-block-zero-inc": return Parse(value, ref sCostBlockZeroInc);
		case "sample-profile-profi-cost-block-unknown-inc": return Parse(value, ref sCostBlockUnknownInc);
		default: return false;
		}
		return true;
	}

	static bool IsTrue(StringView value) => (value != "0") && (value != "false");

	static bool Parse(StringView text, ref int64 value)
	{
		if (!(uint32.Parse(text) case .Ok(let number)))
			return false;
		value = number;
		return true;
	}

	public FlowBlock AddBlock(uint64? weight)
	{
		let block = new FlowBlock() { mIndex = mBlocks.Count, mWeight = weight.GetValueOrDefault(), mHasUnknownWeight = weight == null };
		mBlocks.Add(block);
		return block;
	}

	public FlowJump AddJump(int source, int target)
	{
		let jump = new FlowJump() { mSource = source, mTarget = target };
		mJumps.Add(jump);
		mBlocks[source].mSuccessors.Add(jump);
		mBlocks[target].mPredecessors.Add(jump);
		return jump;
	}

	public void Infer()
	{
		let entry = mBlocks[0];
		if ((entry.mWeight == 0) && !entry.mHasUnknownWeight)
			entry.mWeight = 1;
		bool hasSamples = false;
		for (let block in mBlocks)
		{
			hasSamples |= block.mWeight > 0;
			block.mFlow = block.mWeight;
		}
		if ((mBlocks.Count <= 1) || !hasSamples)
			return;
		let network = scope MinCostMaxFlow(mBlocks.Count * 2 + 4);
		AddEdges(network);
		network.Run();
		GetFlow(network);
		let adjuster = scope FlowAdjuster(this);
		if (sJoinIslands)
			adjuster.JoinIsolatedComponents();
		if (sRebalanceUnknown)
			adjuster.RebalanceUnknownSubgraphs();
	}

	/// Each block is an edge between two nodes. Flow through it costs as much as the change of its count, and there is flow that
	/// has to go back for the counts themselves.
	void AddEdges(MinCostMaxFlow network)
	{
		let source = mBlocks.Count * 2, sink = source + 1;
		let outerSource = network.Source, outerSink = network.Sink;
		for (let block in mBlocks)
		{
			let blockIn = block.mIndex * 2, blockOut = blockIn + 1;
			if (block.IsEntry)
				network.AddEdge(source, blockIn, 0);
			else if (block.IsExit)
				network.AddEdge(blockOut, sink, 0);
			var increase = sCostBlockInc, decrease = sCostBlockDec;
			if (block.mHasUnknownWeight)
			{
				increase = sCostBlockUnknownInc;
				decrease = 0;
			}
			else if (block.IsEntry)
			{
				increase = sCostBlockEntryInc;
				decrease = sCostBlockEntryDec;
			}
			else if (block.mWeight == 0)
				increase = sCostBlockZeroInc;
			network.AddEdge(blockIn, blockOut, increase);
			if (block.mWeight > 0)
			{
				network.AddEdge(blockOut, blockIn, decrease, (.)block.mWeight);
				network.AddEdge(outerSource, blockOut, 0, (.)block.mWeight);
				network.AddEdge(blockIn, outerSink, 0, (.)block.mWeight);
			}
		}
		for (let jump in mJumps)
			network.AddEdge(jump.mSource * 2 + 1, jump.mTarget * 2, jump.mIsUnlikely ? cCostUnlikely : 0);
		network.AddEdge(sink, source, 0);
	}

	void GetFlow(MinCostMaxFlow network)
	{
		let inFlow = scope uint64[mBlocks.Count], outFlow = scope uint64[mBlocks.Count];
		for (let jump in mJumps)
		{
			let flow = network.GetFlow(jump.mSource * 2 + 1, jump.mTarget * 2);
			jump.mFlow = (jump.mSource != jump.mTarget) ? (.)flow : (.)Math.Max(flow, 0);
			inFlow[jump.mTarget] += jump.mFlow;
			outFlow[jump.mSource] += jump.mFlow;
		}
		for (let block in mBlocks)
			block.mFlow = Math.Max(inFlow[block.mIndex], outFlow[block.mIndex]);
	}
}

/// Finds the greatest flow with the lowest cost by adding shortest paths.
class MinCostMaxFlow
{
	const int cMaxCalls = 10;

	struct Node
	{
		public int64 mDistance;
		public int mParent, mParentEdge;
		public bool mIsTaken;
		public double mFraction;
		public uint64 mFlow;
		public int mDiscovery, mFinish, mNumCalls;
	}

	struct Edge
	{
		public int64 mCost, mCapacity, mFlow;
		public int mTarget, mReverse;
		public bool mIsOnShortestPath;
		public uint64 mAddedFlow;
	}

	Node[] mNodes ~ delete _;
	List<Edge>[] mEdges ~ DeleteContainerAndItems!(_);
	/// Indices of the edges that are on shortest paths.
	List<int>[] mAugmenting ~ DeleteContainerAndItems!(_);

	public int Source => mNodes.Count - 2;
	public int Sink => mNodes.Count - 1;

	public this(int numNodes)
	{
		mNodes = new .[numNodes];
		mEdges = new .[numNodes];
		mAugmenting = new .[numNodes];
		for (int i < numNodes)
		{
			mEdges[i] = new .();
			mAugmenting[i] = new .();
		}
	}

	public void AddEdge(int source, int target, int64 cost, int64 capacity = FlowFunction.cInfinite)
	{
		let index = mEdges[source].Count, reverse = mEdges[target].Count;
		mEdges[source].Add(.() { mTarget = target, mCost = cost, mCapacity = capacity, mReverse = reverse });
		// A jump of a block to itself goes between its two nodes, so that the lists are never the same.
		mEdges[target].Add(.() { mTarget = source, mCost = -cost, mReverse = index });
	}

	public int64 GetFlow(int source, int target)
	{
		int64 flow = 0;
		for (let edge in mEdges[source])
		{
			if (edge.mTarget == target)
				flow += edge.mFlow;
		}
		return flow;
	}

	public void Run()
	{
		let order = scope List<int>();
		while (FindPath())
		{
			var capacity = GetPathCapacity();
			while (capacity > 0)
			{
				bool hasProgress = false;
				if (FlowFunction.sEvenFlowDistribution)
				{
					MarkShortestEdges(capacity);
					order.Clear();
					FindAugmentingDAG(order);
					hasProgress = AddAlongDAG(order);
					capacity = GetPathCapacity();
				}
				if (!hasProgress)
				{
					AddAlongPath((.)capacity);
					capacity = 0;
				}
			}
		}
	}

	uint64 GetPathCapacity()
	{
		var capacity = FlowFunction.cInfinite;
		for (int node = Sink; node != Source; node = mNodes[node].mParent)
		{
			let edge = ref mEdges[mNodes[node].mParent][mNodes[node].mParentEdge];
			capacity = Math.Min(capacity, edge.mCapacity - edge.mFlow);
		}
		return (.)capacity;
	}

	/// Bellman and Ford's algorithm with a queue
	bool FindPath()
	{
		for (var node in ref mNodes)
		{
			node.mDistance = FlowFunction.cInfinite;
			node.mParent = -1;
			node.mParentEdge = -1;
			node.mIsTaken = false;
		}
		let queue = scope List<int>() { Source };
		mNodes[Source].mDistance = 0;
		mNodes[Source].mIsTaken = true;
		for (int i = 0; i < queue.Count; i++)
		{
			let source = queue[i];
			mNodes[source].mIsTaken = false;
			if (!FlowFunction.sEvenFlowDistribution && (mNodes[Sink].mDistance == 0))
				break;
			if (mNodes[source].mDistance > mNodes[Sink].mDistance)
				continue;
			let edges = mEdges[source];
			for (int index < edges.Count)
			{
				let edge = ref edges[index];
				if (edge.mFlow >= edge.mCapacity)
					continue;
				let distance = mNodes[source].mDistance + edge.mCost;
				var target = ref mNodes[edge.mTarget];
				if (target.mDistance <= distance)
					continue;
				target.mDistance = distance;
				target.mParent = source;
				target.mParentEdge = index;
				if (!target.mIsTaken)
				{
					queue.Add(edge.mTarget);
					target.mIsTaken = true;
				}
			}
		}
		return mNodes[Sink].mDistance != FlowFunction.cInfinite;
	}

	void AddFlow(ref Edge edge, int64 flow)
	{
		edge.mFlow += flow;
		mEdges[edge.mTarget][edge.mReverse].mFlow -= flow;
	}

	void AddAlongPath(int64 capacity)
	{
		for (int node = Sink; node != Source; node = mNodes[node].mParent)
			AddFlow(ref mEdges[mNodes[node].mParent][mNodes[node].mParentEdge], capacity);
	}

	void MarkShortestEdges(uint64 capacity)
	{
		let minimum = Math.Max(capacity / 2, 1);
		let sinkDistance = mNodes[Sink].mDistance;
		for (int source < mNodes.Count)
		{
			if (mNodes[source].mDistance > sinkDistance)
				continue;
			for (var edge in ref mEdges[source])
			{
				let distance = mNodes[edge.mTarget].mDistance;
				edge.mIsOnShortestPath = (source != Sink) && (edge.mTarget != Source) && (distance <= sinkDistance) &&
					(distance == mNodes[source].mDistance + edge.mCost) && (edge.mCapacity > edge.mFlow) && ((uint64)(edge.mCapacity - edge.mFlow) >= minimum);
			}
		}
	}

	/// The nodes on shortest paths in topological order. Cycles of edges without cost are cut.
	void FindAugmentingDAG(List<int> order)
	{
		for (var node in ref mNodes)
		{
			node.mDiscovery = 0;
			node.mFinish = 0;
			node.mNumCalls = 0;
			node.mIsTaken = false;
		}
		int time = 0;
		mNodes[Sink].mIsTaken = true;
		let stack = scope List<(int node, int edge)>() { (Source, 0) };
		mNodes[Source].mDiscovery = ++time;
		while (!stack.IsEmpty)
		{
			let (node, index) = stack.Back;
			if (index < mEdges[node].Count)
			{
				stack.Back.edge++;
				let edge = ref mEdges[node][index];
				if (!edge.mIsOnShortestPath)
					continue;
				var target = ref mNodes[edge.mTarget];
				if ((target.mDiscovery == 0) && (target.mNumCalls < cMaxCalls))
				{
					target.mDiscovery = ++time;
					target.mNumCalls++;
					stack.Add((edge.mTarget, 0));
				}
				else if (target.mIsTaken && (target.mFinish != 0))
					mNodes[node].mIsTaken = true;
				continue;
			}
			stack.PopBack();
			if (!mNodes[node].mIsTaken)
			{
				// Another path may reach the sink from here.
				mNodes[node].mDiscovery = 0;
				continue;
			}
			mNodes[node].mFinish = ++time;
			if (node != Source)
				mNodes[stack.Back.node].mIsTaken = true;
			order.Add(node);
		}
		GraphUtils.Reverse(order);
		for (let source in order)
		{
			let edges = mAugmenting[source];
			edges.Clear();
			for (int i < mEdges[source].Count)
			{
				let edge = ref mEdges[source][i];
				let target = ref mNodes[edge.mTarget];
				if (edge.mIsOnShortestPath && mNodes[source].mIsTaken && target.mIsTaken && (target.mFinish < mNodes[source].mFinish))
					edges.Add(i);
			}
		}
	}

	/// Divides flow evenly among the shortest paths. Returns whether an edge is full now.
	bool AddAlongDAG(List<int> order)
	{
		for (let source in order)
		{
			mNodes[source].mFraction = 0;
			mNodes[source].mFlow = 0;
			for (let index in mAugmenting[source])
				mEdges[source][index].mAddedFlow = 0;
		}
		uint64 maxFlow = (.)FlowFunction.cInfinite;
		mNodes[Source].mFraction = 1;
		for (let source in order)
		{
			let degree = mAugmenting[source].Count;
			for (let index in mAugmenting[source])
			{
				let edge = ref mEdges[source][index];
				let fraction = mNodes[source].mFraction / degree;
				mNodes[edge.mTarget].mFraction += fraction;
				if (edge.mCapacity == FlowFunction.cInfinite)
					continue;
				let limit = (double)(edge.mCapacity - edge.mFlow) / fraction;
				if (limit < (double)maxFlow)
					maxFlow = (.)limit;
			}
		}
		if (maxFlow == 0)
			return false;
		mNodes[Source].mFlow = maxFlow;
		for (let source in order)
		{
			if (source == Sink)
				break;
			let degree = (uint64)mAugmenting[source].Count;
			let share = (mNodes[source].mFlow + degree - 1) / degree;
			for (let index in mAugmenting[source])
			{
				var edge = ref mEdges[source][index];
				let flow = Math.Min(Math.Min(mNodes[source].mFlow, share), (uint64)(edge.mCapacity - edge.mFlow));
				mNodes[edge.mTarget].mFlow += flow;
				mNodes[source].mFlow -= flow;
				edge.mAddedFlow += flow;
			}
		}
		// What could not go on because of rounding goes back.
		mNodes[Sink].mFlow = 0;
		for (int i = order.Count - 1; i > 0; i--)
		{
			let source = order[i - 1];
			for (let index in mAugmenting[source])
			{
				var edge = ref mEdges[source][index];
				let flow = Math.Min(mNodes[edge.mTarget].mFlow, edge.mAddedFlow);
				mNodes[edge.mTarget].mFlow -= flow;
				mNodes[source].mFlow += flow;
				edge.mAddedFlow -= flow;
			}
		}
		bool hasFullEdges = false;
		for (let source in order)
		{
			for (let index in mAugmenting[source])
			{
				var edge = ref mEdges[source][index];
				AddFlow(ref edge, (.)edge.mAddedFlow);
				hasFullEdges |= (edge.mCapacity == edge.mFlow) && (edge.mAddedFlow > 0);
			}
		}
		return hasFullEdges;
	}
}

/// Changes flows that are possible, but not likely.
class FlowAdjuster
{
	const int cAnyExit = -1;
	const int64 cMinBaseDistance = 10000;

	FlowFunction mFunc;

	List<FlowBlock> Blocks => mFunc.mBlocks;

	public this(FlowFunction func) { mFunc = func; }

	/// Sends something from the entry through each part that has flow only within itself.
	public void JoinIsolatedComponents()
	{
		let visited = scope bool[Blocks.Count];
		FindReachable(0, visited);
		let path = scope List<FlowJump>();
		for (let block in Blocks)
		{
			if ((block.mFlow == 0) || visited[block.mIndex])
				continue;
			path.Clear();
			FindShortestPath(0, block.mIndex, path);
			FindShortestPath(block.mIndex, cAnyExit, path);
			Blocks[0].mFlow++;
			for (let jump in path)
			{
				jump.mFlow++;
				Blocks[jump.mTarget].mFlow++;
				FindReachable(jump.mTarget, visited);
			}
		}
	}

	void FindReachable(int start, bool[] visited)
	{
		if (visited[start])
			return;
		let queue = scope List<int>() { start };
		visited[start] = true;
		while (!queue.IsEmpty)
		{
			for (let jump in Blocks[queue.PopBack()].mSuccessors)
			{
				if ((jump.mFlow > 0) && !visited[jump.mTarget])
				{
					visited[jump.mTarget] = true;
					queue.Add(jump.mTarget);
				}
			}
		}
	}

	/// Dijkstra's algorithm
	void FindShortestPath(int source, int target, List<FlowJump> path)
	{
		var target;
		if ((source == target) || (Blocks[source].IsExit && (target == cAnyExit)))
			return;
		let distances = scope int64[Blocks.Count];
		let parents = scope FlowJump[Blocks.Count];
		for (var distance in ref distances)
			distance = FlowFunction.cInfinite;
		distances[source] = 0;
		// The nearest one comes first, and that with the lowest index among those.
		let queue = scope SortedQueue();
		queue.Add(0, source);
		while (queue.TryPop(let distance, let index))
		{
			if (distance != distances[index])
				continue;
			if ((index == target) || (Blocks[index].IsExit && (target == cAnyExit)))
				break;
			for (let jump in Blocks[index].mSuccessors)
			{
				let next = distance + GetDistance(jump);
				if (distances[jump.mTarget] <= next)
					continue;
				distances[jump.mTarget] = next;
				parents[jump.mTarget] = jump;
				queue.Add(next, jump.mTarget);
			}
		}
		if (target == cAnyExit)
		{
			for (let block in Blocks)
			{
				if (block.IsExit && (parents[block.mIndex] != null) && ((target == cAnyExit) || (distances[target] > distances[block.mIndex])))
					target = block.mIndex;
			}
		}
		let start = path.Count;
		for (int index = target; index != source; index = parents[index].mSource)
			path.Add(parents[index]);
		for (int i = start, int j = path.Count - 1; i < j; i++, j--)
			Swap!(path[i], path[j]);
	}

	class SortedQueue
	{
		List<(int64 distance, int index)> mHeap = new .() ~ delete _;

		bool IsLess(int a, int b) => (mHeap[a].distance != mHeap[b].distance) ? mHeap[a].distance < mHeap[b].distance : mHeap[a].index < mHeap[b].index;

		public void Add(int64 distance, int index)
		{
			mHeap.Add((distance, index));
			for (int i = mHeap.Count - 1; (i > 0) && IsLess(i, (i - 1) / 2); i = (i - 1) / 2)
				Swap!(mHeap[i], mHeap[(i - 1) / 2]);
		}

		public bool TryPop(out int64 distance, out int index)
		{
			if (mHeap.IsEmpty)
			{
				distance = 0;
				index = 0;
				return false;
			}
			(distance, index) = mHeap[0];
			mHeap[0] = mHeap.Back;
			mHeap.PopBack();
			for (int i = 0;;)
			{
				var child = i * 2 + 1;
				if (child >= mHeap.Count)
					break;
				if ((child + 1 < mHeap.Count) && IsLess(child + 1, child))
					child++;
				if (!IsLess(child, i))
					break;
				Swap!(mHeap[i], mHeap[child]);
				i = child;
			}
			return true;
		}
	}

	/// Jumps that are taken often are short.
	int64 GetDistance(FlowJump jump)
	{
		if (jump.mIsUnlikely)
			return FlowFunction.cCostUnlikely;
		let distance = Math.Max(cMinBaseDistance, Math.Min((int64)Blocks[0].mFlow, FlowFunction.cCostUnlikely / (2 * (Blocks.Count + 1))));
		if (jump.mFlow > 0)
			return distance + distance / (int64)jump.mFlow;
		return 2 * distance * (Blocks.Count + 1);
	}

	/// Where the samples do not say how blocks divide the flow between two others, each way gets as much.
	public void RebalanceUnknownSubgraphs()
	{
		let unknown = scope List<FlowBlock>();
		for (let source in Blocks)
		{
			if (!CanStartAt(source))
				continue;
			unknown.Clear();
			FlowBlock target;
			if (FindUnknownSubgraph(source, unknown, out target) && SortAcyclic(source, target, unknown))
				Rebalance(source, target, unknown);
		}
	}

	bool CanStartAt(FlowBlock source)
	{
		if (source.mHasUnknownWeight || (source.mFlow == 0))
			return false;
		for (let jump in source.mSuccessors)
		{
			if (Blocks[jump.mTarget].mHasUnknownWeight)
				return true;
		}
		return false;
	}

	bool IsIgnored(FlowBlock source, FlowBlock target, FlowJump jump)
	{
		if (jump.mIsUnlikely && (jump.mFlow == 0))
			return true;
		let end = Blocks[jump.mTarget];
		if ((target != null) && (end == target))
			return false;
		return !end.mHasUnknownWeight && ((Blocks[jump.mSource] == source) || (end.mFlow == 0));
	}

	/// The blocks without samples that follow, which all have to lead to one target with samples or to none.
	bool FindUnknownSubgraph(FlowBlock source, List<FlowBlock> unknown, out FlowBlock target)
	{
		target = null;
		int numTargets = 0;
		let visited = scope bool[Blocks.Count];
		visited[source.mIndex] = true;
		for (int i = -1; i < unknown.Count; i++)
		{
			for (let jump in ((i < 0) ? source : unknown[i]).mSuccessors)
			{
				if (IsIgnored(source, null, jump) || visited[jump.mTarget])
					continue;
				visited[jump.mTarget] = true;
				let block = Blocks[jump.mTarget];
				if (block.mHasUnknownWeight)
					unknown.Add(block);
				else if (numTargets++ == 0)
					target = block;
			}
		}
		if (unknown.IsEmpty || (numTargets > 1))
			return false;
		for (let block in unknown)
		{
			if (block.IsExit)
			{
				if (target != null)
					return false;
				continue;
			}
			bool hasJump = false;
			for (let jump in block.mSuccessors)
				hasJump |= !IsIgnored(source, target, jump);
			if (!hasJump)
				return false;
		}
		return true;
	}

	/// Returns false if there is a cycle.
	bool SortAcyclic(FlowBlock source, FlowBlock target, List<FlowBlock> unknown)
	{
		let inDegree = scope int[Blocks.Count];
		for (int i = -1; i < unknown.Count; i++)
		{
			for (let jump in ((i < 0) ? source : unknown[i]).mSuccessors)
			{
				if (!IsIgnored(source, target, jump))
					inDegree[jump.mTarget]++;
			}
		}
		if (inDegree[source.mIndex] > 0)
			return false;
		let order = scope List<FlowBlock>();
		let queue = scope List<FlowBlock>() { source };
		for (int i = 0; i < queue.Count; i++)
		{
			let block = queue[i];
			if (block == target)
				break;
			if (block.mHasUnknownWeight && (block != source))
				order.Add(block);
			for (let jump in block.mSuccessors)
			{
				if (!IsIgnored(source, target, jump) && (--inDegree[jump.mTarget] == 0))
					queue.Add(Blocks[jump.mTarget]);
			}
		}
		if (unknown.Count != order.Count)
			return false;
		unknown.Clear();
		unknown.AddRange(order);
		return true;
	}

	void Rebalance(FlowBlock source, FlowBlock target, List<FlowBlock> unknown)
	{
		uint64 flow = 0;
		for (let jump in source.mSuccessors)
		{
			if (!IsIgnored(source, target, jump))
				flow += jump.mFlow;
		}
		Divide(source, target, source, flow);
		for (let block in unknown)
		{
			flow = 0;
			for (let jump in block.mPredecessors)
				flow += jump.mFlow;
			block.mFlow = flow;
			Divide(source, target, block, flow);
		}
	}

	void Divide(FlowBlock source, FlowBlock target, FlowBlock block, uint64 flow)
	{
		uint64 degree = 0;
		for (let jump in block.mSuccessors)
		{
			if (!IsIgnored(source, target, jump))
				degree++;
		}
		if (degree == 0)
			return;
		let share = (flow + degree - 1) / degree;
		var rest = flow;
		for (let jump in block.mSuccessors)
		{
			if (IsIgnored(source, target, jump))
				continue;
			jump.mFlow = Math.Min(share, rest);
			rest -= jump.mFlow;
		}
	}
}
