// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/ScheduleDAG.h and llvm/lib/CodeGen/ScheduleDAG.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// An edge of a ScheduleDAG: the instruction needs something of the other one, or just has to come after it.
struct SDep
{
	public enum Kind : uint8
	{
		/// Regular data dependence (aka true-dependence).
		case Data;
		/// A register anti-dependence (aka WAR).
		case Anti;
		/// A register output-dependence (aka WAW).
		case Output;
		/// Any other ordering dependency.
		case Order;
	}

	public enum OrderKind : uint32
	{
		/// An unknown scheduling barrier.
		case Barrier;
		/// Nonvolatile load/Store instructions that may alias.
		case MayAliasMem;
		/// Nonvolatile load/Store instructions that must alias.
		case MustAliasMem;
		/// Arbitrary strong DAG edge (no real dependence).
		case Artificial;
		/// Arbitrary weak DAG edge.
		case Weak;
		/// Weak DAG edge linking a chain of clustered instrs.
		case Cluster;
	}

	public SUnit mUnit;
	public Kind mKind;
	/// The register of a dependence of a physical register, or 0; the OrderKind for .Order.
	uint32 mContents;
	/// The minimal number of cycles between the instructions.
	public int32 mLatency;

	public this(SUnit unit, Kind kind, Register register)
	{
		Runtime.Assert((kind == .Data) || (register.IsValid && (kind != .Order)));
		mUnit = unit;
		mKind = kind;
		mContents = register.mID;
		mLatency = (kind == .Data) ? 1 : 0;
	}

	public this(SUnit unit, OrderKind kind)
	{
		mUnit = unit;
		mKind = .Order;
		mContents = (.)kind;
		mLatency = 0;
	}

	/// Whether the edges are the same but for the latency.
	public bool Overlaps(Self other) => (mUnit === other.mUnit) && (mKind == other.mKind) && (mContents == other.mContents);
	public static bool operator==(Self a, Self b) => a.Overlaps(b) && (a.mLatency == b.mLatency);
	public static bool operator!=(Self a, Self b) => !(a == b);

	public OrderKind Order => (.)mContents;
	public Register Register
	{
		get => .(mContents);
		set mut => mContents = value.mID;
	}

	/// Whether it is not an ordinary data dependence.
	public bool IsCtrl => mKind != .Data;
	bool IsOrder(OrderKind kind) => (mKind == .Order) && (Order == kind);
	public bool IsNormalMemory => IsOrder(.MayAliasMem) || IsOrder(.MustAliasMem);
	public bool IsBarrier => IsOrder(.Barrier);
	public bool IsNormalMemoryOrBarrier => IsNormalMemory || IsBarrier;
	public bool IsMustAlias => IsOrder(.MustAliasMem);
	/// Whether the edge may be ignored, as it is only a wish.
	public bool IsWeak => (mKind == .Order) && (Order >= .Weak);
	public bool IsArtificial => IsOrder(.Artificial);
	public bool IsCluster => IsOrder(.Cluster);
	/// Whether the value has to be in a certain physical register.
	public bool IsAssignedRegDep => (mKind == .Data) && (mContents != 0);
}

/// Scheduling unit: a node of the ScheduleDAG.
class SUnit
{
	const int32 cBoundaryID = -1;

	/// The last node of a group of glued ones. Null if the unit is an instruction or a copy of a physical register.
	public SDNode mNode;
	/// Null if the unit is a node.
	public MachineInstr mInstr;
	/// If not this, the node from which this node was cloned. (SD scheduling only)
	public SUnit mOrigNode;
	/// Is a special copy node if != null.
	public TargetRegisterClass mCopyDstRC;
	public TargetRegisterClass mCopySrcRC;

	public List<SDep> mPreds = new .() ~ delete _;
	public List<SDep> mSuccs = new .() ~ delete _;

	/// Index in ScheduleDAG.mUnits.
	public int32 mNodeNum = cBoundaryID;
	/// Queue id of node.
	public int32 mNodeQueueID;
	/// # of SDep.Data preds.
	public int32 mNumPreds;
	/// # of SDep.Data succs.
	public int32 mNumSuccs;
	/// # of preds not scheduled.
	public int32 mNumPredsLeft;
	/// # of succs not scheduled.
	public int32 mNumSuccsLeft;
	public int32 mWeakPredsLeft;
	public int32 mWeakSuccsLeft;
	/// Cycle relative to start when node is ready.
	public int32 mTopReadyCycle;
	/// Cycle relative to end when node is ready.
	public int32 mBotReadyCycle;
	int32 mDepth;
	int32 mHeight;
	/// # of reg defs with no scheduled use.
	public int32 mNumRegDefsLeft;
	public int32 mLatency;
	/// How the processor runs the instruction, or null if that is not known.
	public MCSchedClass mSchedClass;
	/// Whether it needs a resource without a buffer for a while.
	public bool mHasReservedResource;
	/// Whether it uses a resource whose instructions run in order.
	public bool mIsUnbuffered;

	/// May use and def the same vreg.
	public bool mIsVRegCycle;
	public bool mIsCall;
	/// Is a function call operand.
	public bool mIsCallOp;
	/// Is a two-address instruction.
	public bool mIsTwoAddress;
	public bool mIsCommutable;
	public bool mHasPhysRegUses;
	/// Has physreg defs that are being used.
	public bool mHasPhysRegDefs;
	/// Has any physreg defs, used or not.
	public bool mHasPhysRegClobbers;
	/// True once pending.
	public bool mIsPending;
	/// True once available.
	public bool mIsAvailable;
	/// True once scheduled.
	public bool mIsScheduled;
	/// True if preferable to schedule high.
	public bool mIsScheduleHigh;
	/// True if preferable to schedule low.
	public bool mIsScheduleLow;
	/// True if this node has been cloned.
	public bool mIsCloned;
	bool mIsDepthCurrent;
	bool mIsHeightCurrent;
	public SchedPreference mSchedulingPref = .None;

	/// For the region entry and exit.
	public this()
	{
	}

	public this(SDNode node, int nodeNum)
	{
		mNode = node;
		mNodeNum = (.)nodeNum;
	}

	public this(MachineInstr inst, int nodeNum)
	{
		mInstr = inst;
		mNodeNum = (.)nodeNum;
	}

	public int GetHashCode() => (int)Internal.UnsafeCastToPtr(this) >> 4;
	/// Boundary nodes are placeholders for the boundary of the scheduling region.
	public bool IsBoundaryNode => mNodeNum == cBoundaryID;
	public bool IsTopReady => mNumPredsLeft == 0;
	public bool IsBottomReady => mNumSuccsLeft == 0;

	/// Adds the edge if it is not there yet. Returns whether it was added.
	/// If it is not required, the edge is only added if there is none between the units.
	public bool AddPred(SDep dep, bool isRequired = true)
	{
		// If this node already has this dependence, don't add a redundant one.
		for (var pred in ref mPreds)
		{
			// Zero-latency weak edges may be added purely for heuristic ordering. Don't
			// add them if another kind of edge already exists.
			if (!isRequired && (pred.mUnit == dep.mUnit))
				return false;
			if (pred.Overlaps(dep))
			{
				// Extend the latency if needed. Equivalent to
				// removePred(PredDep) + addPred(D).
				if (pred.mLatency < dep.mLatency)
				{
					// Find the corresponding successor in N.
					var forward = pred;
					forward.mUnit = this;
					for (var succ in ref pred.mUnit.mSuccs)
					{
						if (succ == forward)
						{
							succ.mLatency = dep.mLatency;
							break;
						}
					}
					pred.mLatency = dep.mLatency;
					// Changing latency, dirty the involved SUnits.
					SetDepthDirty();
					dep.mUnit.SetHeightDirty();
				}
				return false;
			}
		}
		// Now add a corresponding succ to N.
		var succ = dep;
		succ.mUnit = this;
		UpdateCounts(dep, 1);
		mPreds.Add(dep);
		dep.mUnit.mSuccs.Add(succ);
		SetDepthDirty();
		dep.mUnit.SetHeightDirty();
		return true;
	}

	/// The bookkeeping for an edge that comes (1) or goes (-1).
	void UpdateCounts(SDep dep, int32 change)
	{
		let other = dep.mUnit;
		if (dep.mKind == .Data)
		{
			mNumPreds += change;
			other.mNumSuccs += change;
		}
		if (!other.mIsScheduled)
		{
			if (dep.IsWeak)
				mWeakPredsLeft += change;
			else
				mNumPredsLeft += change;
		}
		if (!mIsScheduled)
		{
			if (dep.IsWeak)
				other.mWeakSuccsLeft += change;
			else
				other.mNumSuccsLeft += change;
		}
	}

	/// Adds a barrier edge to a memory instruction.
	public bool AddPredBarrier(SUnit unit)
	{
		var dep = SDep(unit, SDep.OrderKind.Barrier);
		dep.mLatency = (unit.mInstr.MayStore && mInstr.MayLoad) ? 1 : 0;
		return AddPred(dep);
	}

	/// Removes the edge if it is there.
	public void RemovePred(SDep dep)
	{
		var dep;
		let index = mPreds.IndexOf(dep);
		if (index < 0)
			return;
		var succ = dep;
		succ.mUnit = this;
		let other = dep.mUnit;
		let succIndex = other.mSuccs.IndexOf(succ);
		Runtime.Assert(succIndex >= 0, "Mismatching preds / succs lists!");
		UpdateCounts(dep, -1);
		other.mSuccs.RemoveAt(succIndex);
		mPreds.RemoveAt(index);
		SetDepthDirty();
		other.SetHeightDirty();
	}

	/// The length of the longest path from the entry.
	public int32 Depth
	{
		get
		{
			if (!mIsDepthCurrent)
				ComputeDepth();
			return mDepth;
		}
	}

	/// The length of the longest path to the exit.
	public int32 Height
	{
		get
		{
			if (!mIsHeightCurrent)
				ComputeHeight();
			return mHeight;
		}
	}

	/// The depth of the unit and of all that depend on it has to be computed anew.
	public void SetDepthDirty()
	{
		if (!mIsDepthCurrent)
			return;
		let worklist = scope List<SUnit>();
		worklist.Add(this);
		while (!worklist.IsEmpty)
		{
			let unit = worklist.PopBack();
			unit.mIsDepthCurrent = false;
			for (let succ in unit.mSuccs)
			{
				if (succ.mUnit.mIsDepthCurrent)
					worklist.Add(succ.mUnit);
			}
		}
	}

	public void SetHeightDirty()
	{
		if (!mIsHeightCurrent)
			return;
		let worklist = scope List<SUnit>();
		worklist.Add(this);
		while (!worklist.IsEmpty)
		{
			let unit = worklist.PopBack();
			unit.mIsHeightCurrent = false;
			for (let pred in unit.mPreds)
			{
				if (pred.mUnit.mIsHeightCurrent)
					worklist.Add(pred.mUnit);
			}
		}
	}

	public void SetDepthToAtLeast(int32 depth)
	{
		if (depth <= Depth)
			return;
		SetDepthDirty();
		mDepth = depth;
		mIsDepthCurrent = true;
	}

	public void SetHeightToAtLeast(int32 height)
	{
		if (height <= Height)
			return;
		SetHeightDirty();
		mHeight = height;
		mIsHeightCurrent = true;
	}

	void ComputeDepth()
	{
		let worklist = scope List<SUnit>();
		worklist.Add(this);
		while (!worklist.IsEmpty)
		{
			let unit = worklist.Back;
			bool isDone = true;
			int32 depth = 0;
			for (let pred in unit.mPreds)
			{
				if (pred.mUnit.mIsDepthCurrent)
					depth = Math.Max(depth, pred.mUnit.mDepth + pred.mLatency);
				else
				{
					isDone = false;
					worklist.Add(pred.mUnit);
				}
			}
			if (isDone)
			{
				worklist.PopBack();
				if (depth != unit.mDepth)
				{
					unit.SetDepthDirty();
					unit.mDepth = depth;
				}
				unit.mIsDepthCurrent = true;
			}
		}
	}

	void ComputeHeight()
	{
		let worklist = scope List<SUnit>();
		worklist.Add(this);
		while (!worklist.IsEmpty)
		{
			let unit = worklist.Back;
			bool isDone = true;
			int32 height = 0;
			for (let succ in unit.mSuccs)
			{
				if (succ.mUnit.mIsHeightCurrent)
					height = Math.Max(height, succ.mUnit.mHeight + succ.mLatency);
				else
				{
					isDone = false;
					worklist.Add(succ.mUnit);
				}
			}
			if (isDone)
			{
				worklist.PopBack();
				if (height != unit.mHeight)
				{
					unit.SetHeightDirty();
					unit.mHeight = height;
				}
				unit.mIsHeightCurrent = true;
			}
		}
	}

	public bool IsPred(SUnit other)
	{
		for (let pred in mPreds)
		{
			if (pred.mUnit == other)
				return true;
		}
		return false;
	}

	public bool IsSucc(SUnit other)
	{
		for (let succ in mSuccs)
		{
			if (succ.mUnit == other)
				return true;
		}
		return false;
	}

	/// Moves the data dependence with the longest path to the front of the list.
	public void BiasCriticalPath()
	{
		if (mNumPreds < 2)
			return;
		int best = 0;
		var maxDepth = mPreds[0].mUnit.Depth;
		for (int i = 1; i < mPreds.Count; i++)
		{
			if ((mPreds[i].mKind == .Data) && (mPreds[i].mUnit.Depth > maxDepth))
			{
				maxDepth = mPreds[i].mUnit.Depth;
				best = i;
			}
		}
		if (best != 0)
			Swap!(mPreds[0], mPreds[best]);
	}
}

/// Decides which unit comes next. The scheduler tells it what happens.
abstract class SchedulingPriorityQueue
{
	public int32 mCurCycle;
	public readonly bool mHasReadyFilter;

	public this(bool hasReadyFilter = false)
	{
		mHasReadyFilter = hasReadyFilter;
	}

	public abstract bool IsBottomUp { get; }
	public abstract void InitNodes(List<SUnit> units);
	public abstract void AddNode(SUnit unit);
	public abstract void UpdateNode(SUnit unit);
	public abstract void ReleaseState();
	public abstract bool IsEmpty { get; }
	public virtual bool TracksRegPressure => false;
	public virtual bool IsReady(SUnit unit) => true;
	public abstract void Push(SUnit unit);
	public abstract SUnit Pop();
	public abstract void Remove(SUnit unit);
	/// As each node is scheduled, this method is invoked. This allows the priority function to adjust the priority of related
	/// unscheduled nodes, for example.
	public virtual void ScheduledNode(SUnit unit)
	{
	}
	public virtual void UnscheduledNode(SUnit unit)
	{
	}

	public void PushAll(List<SUnit> units)
	{
		for (let unit in units)
			Push(unit);
	}
}

/// The units of a region and what they depend on.
abstract class ScheduleDAG
{
	public readonly MachineFunction mMF;
	public readonly TargetInstrInfo mTII;
	public readonly TargetRegisterInfo mTRI;
	public readonly MachineRegisterInfo mRegInfo;
	public List<SUnit> mUnits = new .() ~ DeleteContainerAndItems!(_);
	/// Special node for the region entry.
	public SUnit mEntry = new .() ~ delete _;
	/// Special node for the region exit.
	public SUnit mExit = new .() ~ delete _;

	public this(MachineFunction func)
	{
		mMF = func;
		mTII = func.mInstrInfo;
		mTRI = func.mRegisterInfo;
		mRegInfo = func.mRegInfo;
	}

	public void ClearDAG()
	{
		ClearAndDeleteItems!(mUnits);
		delete mEntry;
		mEntry = new .();
		delete mExit;
		mExit = new .();
	}

	/// Null for a unit without an instruction.
	public MCInstrDesc GetInstrDesc(SUnit unit)
	{
		if (unit.mInstr != null)
			return unit.mInstr.mDesc;
		return ((unit.mNode != null) && unit.mNode.IsMachineOpcode) ? mTII.Get(unit.mNode.MachineOpcode) : null;
	}

	/// Whether all units are scheduled and their counts agree with that. Returns the number of units but for dead ones.
	public int VerifyScheduledDAG(bool isBottomUp)
	{
		int dead = 0;
		for (let unit in mUnits)
		{
			if (!unit.mIsScheduled)
			{
				if ((unit.mNumPreds == 0) && (unit.mNumSuccs == 0))
				{
					dead++;
					continue;
				}
				Runtime.FatalError(scope $"Scheduling failed: SU({unit.mNodeNum}) has not been scheduled!");
			}
			if ((isBottomUp ? unit.mNumSuccsLeft : unit.mNumPredsLeft) != 0)
				Runtime.FatalError(scope $"Scheduling failed: SU({unit.mNodeNum}) has {isBottomUp ? "successors" : "predecessors"} left!");
		}
		return mUnits.Count - dead;
	}
}

/// Keeps a topological order of the units while edges are added.
/// The algorithm is from "Online algorithms for managing the topological order of a directed acyclic graph" by David J. Pearce and Paul H.J.
/// Kelly; it is the MNR algorithm of A. Marchetti-Spaccamela, U. Nanni and H. Rohnert in "Maintaining a topological order under edge
/// insertions".
class ScheduleDAGTopologicalSort
{
	readonly List<SUnit> mUnits;
	/// Null if there is none.
	readonly SUnit mExit;
	/// Whether the order has to be computed anew.
	bool mIsDirty;
	/// Edges that are not in the order yet.
	List<(SUnit unit, SUnit pred)> mUpdates = new .() ~ delete _;
	List<int32> mIndexToNode = new .() ~ delete _;
	List<int32> mNodeToIndex = new .() ~ delete _;
	List<bool> mVisited = new .() ~ delete _;

	public this(List<SUnit> units, SUnit exit)
	{
		mUnits = units;
		mExit = exit;
	}

	public void MarkDirty() => mIsDirty = true;
	/// The numbers of the units in topological order.
	public List<int32> Order => mIndexToNode;

	void Allocate(int32 node, int index)
	{
		mNodeToIndex[node] = (.)index;
		mIndexToNode[index] = node;
	}

	void ClearVisited()
	{
		for (var visited in ref mVisited)
			visited = false;
	}

	public void InitDAGTopologicalSorting()
	{
		// Cancel pending updates, mark as valid.
		mIsDirty = false;
		mUpdates.Clear();

		let size = mUnits.Count;
		let worklist = scope List<SUnit>(size);
		mIndexToNode.Resize(size);
		mNodeToIndex.Resize(size);
		if (mExit != null)
			worklist.Add(mExit);
		for (let unit in mUnits)
		{
			// Temporarily use the Node2Index array as scratch space for degree counts.
			mNodeToIndex[unit.mNodeNum] = (.)unit.mSuccs.Count;
			if (unit.mSuccs.IsEmpty)
				worklist.Add(unit);
		}
		int index = size;
		while (!worklist.IsEmpty)
		{
			let unit = worklist.PopBack();
			if (!unit.IsBoundaryNode)
				Allocate(unit.mNodeNum, --index);
			for (let pred in unit.mPreds)
			{
				// If all dependencies of the node are processed already,
				// then the node can be computed now.
				if (!pred.mUnit.IsBoundaryNode && (--mNodeToIndex[pred.mUnit.mNodeNum] == 0))
					worklist.Add(pred.mUnit);
			}
		}
		mVisited.Resize(size);
		ClearVisited();
	}

	/// Takes the queued edges into account.
	void FixOrder()
	{
		if (mIsDirty)
		{
			InitDAGTopologicalSorting();
			return;
		}
		for (let update in mUpdates)
			AddPred(update.unit, update.pred);
		mUpdates.Clear();
	}

	/// Queues the edge from pred to unit, which is not added here.
	public void AddPredQueued(SUnit unit, SUnit pred)
	{
		// Recomputing the order from scratch is likely more efficient than applying
		// updates one-by-one for too many updates. The current cut-off is arbitrarily
		// chosen.
		mIsDirty = mIsDirty || (mUpdates.Count > 10);
		if (!mIsDirty)
			mUpdates.Add((unit, pred));
	}

	public void AddPred(SUnit unit, SUnit pred)
	{
		let lower = mNodeToIndex[unit.mNodeNum];
		let upper = mNodeToIndex[pred.mNodeNum];
		if (lower < upper)
		{
			// Update the topological order.
			ClearVisited();
			let hasLoop = Search(unit, upper);
			Runtime.Assert(!hasLoop, "Inserted edge creates a loop!");
			// Recompute topological indexes.
			Shift(lower, upper);
		}
	}

	public void RemovePred(SUnit unit, SUnit pred)
	{
	}

	/// Marks what can be reached from the unit up to the index. Returns whether the unit there can be.
	bool Search(SUnit unit, int32 upper)
	{
		let worklist = scope List<SUnit>();
		worklist.Add(unit);
		while (!worklist.IsEmpty)
		{
			let current = worklist.PopBack();
			mVisited[current.mNodeNum] = true;
			for (int i = current.mSuccs.Count - 1; i >= 0; i--)
			{
				let succ = current.mSuccs[i].mUnit;
				// Edges to non-SUnits are allowed but ignored (e.g. ExitSU).
				if (succ.IsBoundaryNode || (succ.mNodeNum >= mNodeToIndex.Count))
					continue;
				let index = mNodeToIndex[succ.mNodeNum];
				if (index == upper)
					return true;
				// Visit successors if not already and in affected region.
				if (!mVisited[succ.mNodeNum] && (index < upper))
					worklist.Add(succ);
			}
		}
		return false;
	}

	/// Moves the visited units behind the others in the range.
	void Shift(int32 lower, int32 upper)
	{
		let moved = scope List<int32>();
		int32 index = lower;
		for (; index <= upper; index++)
		{
			let node = mIndexToNode[index];
			if (mVisited[node])
			{
				mVisited[node] = false;
				moved.Add(node);
			}
			else
				Allocate(node, index - moved.Count);
		}
		let first = index - moved.Count;
		for (int i < moved.Count)
			Allocate(moved[i], first + i);
	}

	/// The numbers of the units between start and target. Returns whether there is a path.
	public bool GetSubGraph(SUnit start, SUnit target, List<int32> nodes)
	{
		let lower = mNodeToIndex[start.mNodeNum];
		let upper = mNodeToIndex[target.mNodeNum];
		if (lower > upper)
			return false;
		ClearVisited();
		bool isFound = false;
		// Starting from StartSU, visit all successors up
		// to UpperBound.
		let worklist = scope List<SUnit>();
		worklist.Add(start);
		while (!worklist.IsEmpty)
		{
			let unit = worklist.PopBack();
			for (int i = unit.mSuccs.Count - 1; i >= 0; i--)
			{
				let succ = unit.mSuccs[i].mUnit;
				if (succ.IsBoundaryNode)
					continue;
				let index = mNodeToIndex[succ.mNodeNum];
				if (index == upper)
				{
					isFound = true;
					continue;
				}
				if (!mVisited[succ.mNodeNum] && (index < upper))
				{
					mVisited[succ.mNodeNum] = true;
					worklist.Add(succ);
				}
			}
		}
		if (!isFound)
			return false;

		// Starting from TargetSU, visit all predecessors up
		// to LowerBound. SUs that are visited by the two
		// passes are added to Nodes.
		let visitedBack = scope HashSet<int32>();
		worklist.Add(target);
		while (!worklist.IsEmpty)
		{
			let unit = worklist.PopBack();
			for (int i = unit.mPreds.Count - 1; i >= 0; i--)
			{
				let pred = unit.mPreds[i].mUnit;
				if (pred.IsBoundaryNode || (mNodeToIndex[pred.mNodeNum] == lower))
					continue;
				if (mVisited[pred.mNodeNum] && visitedBack.Add(pred.mNodeNum))
				{
					worklist.Add(pred);
					nodes.Add(pred.mNodeNum);
				}
			}
		}
		return true;
	}

	/// Whether an edge from unit to target would make a cycle, also if target would be merged with what it needs in physical registers.
	public bool WillCreateCycle(SUnit target, SUnit unit)
	{
		FixOrder();
		// Is SU reachable from TargetSU via successor edges?
		if (IsReachable(unit, target))
			return true;
		for (let pred in target.mPreds)
		{
			if (pred.IsAssignedRegDep && IsReachable(unit, pred.mUnit))
				return true;
		}
		return false;
	}

	/// For a unit at the end of the list.
	public void AddSUnitWithoutPredecessors(SUnit unit)
	{
		Runtime.Assert(unit.mNodeNum == mIndexToNode.Count, "Node cannot be added at the end");
		Runtime.Assert(unit.mNumPreds == 0, "Can only add SU's with no predecessors");
		mNodeToIndex.Add((.)mIndexToNode.Count);
		mIndexToNode.Add(unit.mNodeNum);
		mVisited.Add(false);
	}

	/// Whether there is a path from target to unit.
	public bool IsReachable(SUnit unit, SUnit target)
	{
		FixOrder();
		let lower = mNodeToIndex[target.mNodeNum];
		let upper = mNodeToIndex[unit.mNodeNum];
		if (lower >= upper)
			return false;
		ClearVisited();
		return Search(target, upper);
	}
}
