// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the ILP scheduler in llvm/lib/CodeGen/MachineScheduler.cpp and of SchedDFSResult in llvm/lib/CodeGen/ScheduleDAGInstrs.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Splits a graph into trees of data dependences, and measures how parallel the instructions above each unit are.
class ScheduleDFS
{
	const int32 cNone = -1;
	/// Larger trees do not join others.
	const int32 cMinSubtreeSize = 8;

	struct Root
	{
		/// In the tree that this one belongs to, or cNone.
		public int32 mParentNode = cNone;
		public int32 mSubCount;
	}

	/// By unit.
	List<(int32 mCount, int32 mTree)> mNodes = new .() ~ delete _;
	/// By tree: the tree above.
	List<int32> mParents = new .() ~ delete _;
	List<List<(int32 mTree, int32 mLevel)>> mConnections = new .() ~ DeleteContainerAndItems!(_);
	List<int32> mLevels = new .() ~ delete _;
	Dictionary<int32, Root> mRoots = new .() ~ delete _;
	List<(SUnit mPred, SUnit mSucc)> mCrossEdges = new .() ~ delete _;

	public int NumTrees => mLevels.Count;
	public int32 GetTree(SUnit unit) => mNodes[unit.mNodeNum].mTree;
	public int32 GetLevel(int32 tree) => mLevels[tree];

	/// Compares the instructions per cycle of the longest path.
	public int CompareILP(SUnit a, SUnit b) =>
		(int64)mNodes[a.mNodeNum].mCount * (1 + b.Depth) <=> (int64)(1 + a.Depth) * mNodes[b.mNodeNum].mCount;

	static bool HasDataSucc(SUnit unit)
	{
		for (let succ in unit.mSuccs)
		{
			if ((succ.mKind == .Data) && !succ.mUnit.IsBoundaryNode)
				return true;
		}
		return false;
	}

	static int32 GetSize(SUnit unit) => unit.mInstr.IsTransient ? 0 : 1;

	public void Compute(List<SUnit> units)
	{
		mNodes.Clear();
		mNodes.Resize(units.Count, (0, cNone));
		mRoots.Clear();
		mCrossEdges.Clear();
		let classes = scope IntEqClasses(units.Count);
		let stack = scope List<(SUnit mUnit, int mNext)>();
		void Visit(SUnit unit)
		{
			mNodes[unit.mNodeNum].mCount = GetSize(unit);
			stack.Add((unit, 0));
		}
		for (let start in units)
		{
			if ((GetTree(start) != cNone) || HasDataSucc(start))
				continue;
			Visit(start);
			while (!stack.IsEmpty)
			{
				let unit = stack.Back.mUnit;
				if (stack.Back.mNext < unit.mPreds.Count)
				{
					let edge = unit.mPreds[stack.Back.mNext++];
					if ((edge.mKind != .Data) || edge.mUnit.IsBoundaryNode)
						continue;
					if (GetTree(edge.mUnit) != cNone)
						mCrossEdges.Add((edge.mUnit, unit));
					else
						Visit(edge.mUnit);
					continue;
				}
				stack.PopBack();
				Finish(unit, classes);
				if (stack.IsEmpty)
					break;
				let user = stack.Back.mUnit;
				mNodes[user.mNodeNum].mCount += mNodes[unit.mNodeNum].mCount;
				Join(unit, user, classes, true);
			}
		}
		MakeTrees(classes);
	}

	/// All units above this one are done.
	void Finish(SUnit unit, IntEqClasses classes)
	{
		// It is the root of a tree until it joins another one.
		mNodes[unit.mNodeNum].mTree = unit.mNodeNum;
		var root = Root() { mSubCount = GetSize(unit) };
		let count = mNodes[unit.mNodeNum].mCount;
		for (let edge in unit.mPreds)
		{
			// Upstream takes the entry for a unit here as well, but nothing depends on data of it.
			if ((edge.mKind != .Data) || edge.mUnit.IsBoundaryNode)
				continue;
			let pred = edge.mUnit.mNodeNum;
			// If one tree has almost all of the instructions, it is better to keep the unit with it.
			if ((uint32)(count - mNodes[pred].mCount) < cMinSubtreeSize)
				Join(edge.mUnit, unit, classes, false);
			if (mNodes[pred].mTree == pred)
			{
				// A tree of its own. The first user is the parent.
				if (mRoots.TryGetRef(pred, ?, let other) && (other.mParentNode == cNone))
					other.mParentNode = unit.mNodeNum;
			}
			else if (mRoots.GetAndRemove(pred) case .Ok(let other))
				root.mSubCount += other.value.mSubCount;
		}
		mRoots[unit.mNodeNum] = root;
	}

	void Join(SUnit pred, SUnit succ, IntEqClasses classes, bool checksLimit)
	{
		if (GetTree(pred) != pred.mNodeNum)
			return;
		// Values with many uses are better left alone.
		int uses = 0;
		for (let edge in pred.mSuccs)
		{
			if ((edge.mKind == .Data) && (++uses >= 4))
				return;
		}
		if (checksLimit && (mNodes[pred.mNodeNum].mCount > cMinSubtreeSize))
			return;
		mNodes[pred.mNodeNum].mTree = succ.mNodeNum;
		classes.Join(succ.mNodeNum, pred.mNodeNum);
	}

	void MakeTrees(IntEqClasses classes)
	{
		classes.Compress();
		mParents.Clear();
		mParents.Resize(classes.mCount, cNone);
		mLevels.Clear();
		mLevels.Resize(classes.mCount);
		ClearAndDeleteItems!(mConnections);
		for (int i < classes.mCount)
			mConnections.Add(new .());
		for (let (node, root) in mRoots)
		{
			if (root.mParentNode != cNone)
				mParents[classes[node]] = (.)classes[root.mParentNode];
		}
		for (int i < mNodes.Count)
			mNodes[i].mTree = (.)classes[i];
		for (let (pred, succ) in mCrossEdges)
		{
			let from = GetTree(pred), to = GetTree(succ);
			if (from == to)
				continue;
			Connect(from, to, pred.Depth);
			Connect(to, from, pred.Depth);
		}
	}

	/// Also connects the trees above the first one.
	void Connect(int32 from, int32 to, int32 depth)
	{
		if (depth == 0)
			return;
		for (var tree = from; tree != cNone; tree = mParents[tree])
		{
			let connections = mConnections[tree];
			for (var connection in ref connections)
			{
				if (connection.mTree != to)
					continue;
				connection.mLevel = Math.Max(connection.mLevel, depth);
				return;
			}
			connections.Add((to, depth));
		}
	}

	/// Trees that are connected with one that has been started become more important.
	public void ScheduleTree(int32 tree)
	{
		for (let connection in mConnections[tree])
			mLevels[connection.mTree] = Math.Max(mLevels[connection.mTree], connection.mLevel);
	}
}

/// Schedules from the bottom, for as much or as little parallelism as possible.
class ILPScheduler : MachineSchedStrategy
{
	readonly bool mMaximizes;
	ScheduleDFS mTrees = new .() ~ delete _;
	BitVector mStarted = new .() ~ delete _;
	/// A heap with the best unit in front. The order of equal ones is that of the C++ library.
	List<SUnit> mQueue = new .() ~ delete _;

	public this(bool maximizes)
	{
		mMaximizes = maximizes;
	}

	public override bool WantsChangedGraph => false;

	public override void Initialize(ScheduleDAGMI graph)
	{
		mTrees.Compute(graph.mUnits);
		mStarted.Clear();
		mQueue.Clear();
	}

	/// Whether b is better.
	bool IsLess(SUnit a, SUnit b)
	{
		let treeA = mTrees.GetTree(a), treeB = mTrees.GetTree(b);
		if (treeA != treeB)
		{
			// Trees that have been started come first.
			if (mStarted[treeA] != mStarted[treeB])
				return mStarted[treeB];
			// Trees with connections to those are the next ones.
			if (mTrees.GetLevel(treeA) != mTrees.GetLevel(treeB))
				return mTrees.GetLevel(treeA) < mTrees.GetLevel(treeB);
		}
		let result = mTrees.CompareILP(a, b);
		return mMaximizes ? result < 0 : result > 0;
	}

	void SiftUp(int start, int top, SUnit unit)
	{
		var hole = start;
		while (hole > top)
		{
			let parent = (hole - 1) / 2;
			if (!IsLess(mQueue[parent], unit))
				break;
			mQueue[hole] = mQueue[parent];
			hole = parent;
		}
		mQueue[hole] = unit;
	}

	/// Moves the hole down to a leaf before the unit goes up from there.
	void Adjust(int top, int count, SUnit unit)
	{
		var hole = top;
		while (2 * hole + 2 < count)
		{
			var child = 2 * hole + 2;
			if (IsLess(mQueue[child], mQueue[child - 1]))
				child--;
			mQueue[hole] = mQueue[child];
			hole = child;
		}
		if (2 * hole + 2 == count)
		{
			mQueue[hole] = mQueue[count - 1];
			hole = count - 1;
		}
		SiftUp(hole, top, unit);
	}

	void MakeHeap()
	{
		for (int i = mQueue.Count / 2 - 1; i >= 0; i--)
			Adjust(i, mQueue.Count, mQueue[i]);
	}

	public override void RegisterRoots() => MakeHeap();

	public override void ReleaseBottom(SUnit unit)
	{
		mQueue.Add(unit);
		SiftUp(mQueue.Count - 1, 0, unit);
	}

	public override SUnit PickUnit(out bool isAtTop)
	{
		isAtTop = false;
		let result = mQueue[0];
		let last = mQueue.PopBack();
		if (!mQueue.IsEmpty)
			Adjust(0, mQueue.Count, last);
		return result;
	}

	public override void Scheduled(SUnit unit, bool isAtTop)
	{
		let tree = mTrees.GetTree(unit);
		if (mStarted[tree])
			return;
		mStarted.Add(tree);
		mTrees.ScheduleTree(tree);
		MakeHeap();
	}
}
