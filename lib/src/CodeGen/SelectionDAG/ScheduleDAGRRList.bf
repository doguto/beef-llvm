// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/ScheduleDAGRRList.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// What a queue prefers.
enum RegReductionKind : uint8
{
	/// Few registers.
	case RegReduction;
	/// The order of the source. This is for targets that let the MachineScheduler do the real work, and for -O0.
	case Source;
	/// A balance of latency and pressure on registers.
	case Hybrid;
	/// A balance of parallel instructions and pressure on registers.
	case ILP;

	public bool NeedsLatency => (this == .Hybrid) || (this == .ILP);
}

/// Bottom-up list scheduling of the units of a basic block.
/// No target here has itineraries, so that there is no recognizer of hazards. As no kind of queue has a filter for units that are ready, there is no
/// queue of pending units either.
class ScheduleDAGRRList : ScheduleDAGSDNodes
{
	readonly RegReductionQueue mAvailable ~ delete _;
	readonly bool mNeedsLatency;
	/// The current scheduler state corresponds to this cycle.
	int32 mCurCycle;
	/// Set of physical registers which are being used, with the unit that defines each and the one that needs it. Another entry at the end
	/// stands for the resource of a calling sequence.
	int mNumLiveRegs;
	SUnit[] mLiveRegDefs ~ delete _;
	SUnit[] mLiveRegGens ~ delete _;
	/// Collect interferences between physical register use/defs. Each interference is an SUnit and set of physical registers.
	List<SUnit> mInterferences = new .() ~ delete _;
	Dictionary<SUnit, List<int>> mInterferenceRegs = new .() ~ DeleteDictionaryAndValues!(_);
	readonly ScheduleDAGTopologicalSort mOrder ~ delete _;
	/// Hack to keep track of the inverse of FindCallSeqStart without more crazy DAG crawling.
	Dictionary<SUnit, SUnit> mCallSeqEndForStart = new .() ~ delete _;

	public this(MachineFunction func, RegReductionKind kind = .Source) : base(func)
	{
		mNeedsLatency = kind.NeedsLatency;
		mAvailable = new .(this, kind);
		mOrder = new .(mUnits, null);
		mLiveRegDefs = new SUnit[mTRI.NumRegisters + 1];
		mLiveRegGens = new SUnit[mTRI.NumRegisters + 1];
	}

	protected override bool ForceUnitLatencies => !mNeedsLatency;
	/// The index that stands for the resource of a calling sequence.
	int CallResource => mTRI.NumRegisters;

	protected override void Schedule()
	{
		mCurCycle = 0;
		mNumLiveRegs = 0;
		mLiveRegDefs.SetAll(null);
		mLiveRegGens.SetAll(null);
		mCallSeqEndForStart.Clear();
		Runtime.Assert(mInterferences.IsEmpty && mInterferenceRegs.IsEmpty, "stale Interferences");

		BuildSchedGraph();
		mOrder.MarkDirty();
		mAvailable.InitNodes(mUnits);
		ListScheduleBottomUp();
		mAvailable.ReleaseState();
	}

	/// The edge is queued for the topological order.
	public void AddPredQueued(SUnit unit, SDep dep)
	{
		mOrder.AddPredQueued(unit, dep.mUnit);
		unit.AddPred(dep);
	}

	SUnit CreateNewSUnit(SDNode node)
	{
		let unit = NewSUnit(node);
		mOrder.AddSUnitWithoutPredecessors(unit);
		return unit;
	}

	SUnit CreateClone(SUnit old)
	{
		let unit = Clone(old);
		mOrder.AddSUnitWithoutPredecessors(unit);
		return unit;
	}

	void SetLive(int register, SUnit def, SUnit gen)
	{
		mNumLiveRegs++;
		mLiveRegDefs[register] = def;
		mLiveRegGens[register] = gen;
	}

	void SetDead(int register)
	{
		Runtime.Assert(mNumLiveRegs > 0, "NumLiveRegs is already zero!");
		mNumLiveRegs--;
		mLiveRegDefs[register] = null;
		mLiveRegGens[register] = null;
		ReleaseInterferences(register);
	}

	public bool IsReachable(SUnit unit, SUnit target) => mOrder.IsReachable(unit, target);

	/// The unit is scheduled, which is a successor of the predecessor. If it was the last one, the predecessor is available.
	void ReleasePred(SUnit unit, SDep edge)
	{
		let pred = edge.mUnit;
		Runtime.Assert(pred.mNumSuccsLeft > 0, "a unit has been released too many times!");
		pred.mNumSuccsLeft--;
		if (mNeedsLatency)
			// Updating predecessors' height. This is now the cycle when the predecessor can be scheduled without causing a pipeline stall.
			pred.SetHeightToAtLeast(unit.Height + edge.mLatency);
		// If all the node's successors are scheduled, this node is ready
		// to be scheduled. Ignore the special EntrySU node.
		if ((pred.mNumSuccsLeft == 0) && (pred != mEntry))
		{
			pred.mIsAvailable = true;
			mAvailable.Push(pred);
		}
	}

	bool IsFrameDestroy(SDNode node) => node.IsMachineOpcode && (node.MachineOpcode == mTII.mCallFrameDestroyOpcode);
	bool IsFrameSetup(SDNode node) => node.IsMachineOpcode && (node.MachineOpcode == mTII.mCallFrameSetupOpcode);

	/// The node that the first chain operand comes from, or null.
	static SDNode GetChain(SDNode node)
	{
		for (let operand in node.Operands)
		{
			if (operand.Type == MVT.Other)
				return (operand.Opcode == ISD.EntryToken) ? null : operand.mNode;
		}
		return null;
	}

	/// Test if Outer is reachable from Inner through chain dependencies.
	bool IsChainDependent(SDNode outer, SDNode inner, int nestLevel)
	{
		var nestLevel;
		for (var node = outer; node != null; node = GetChain(node))
		{
			if (node == inner)
				return true;
			// For a TokenFactor, examine each operand. There may be multiple ways
			// to get to the CALLSEQ_BEGIN, but we need to find the path with the
			// most nesting in order to ensure that we find the corresponding match.
			if (node.mOpcode == ISD.TokenFactor)
			{
				for (let operand in node.Operands)
				{
					if (IsChainDependent(operand.mNode, inner, nestLevel))
						return true;
				}
				return false;
			}
			// Check for a lowered CALLSEQ_BEGIN or CALLSEQ_END.
			if (IsFrameDestroy(node))
				nestLevel++;
			else if (IsFrameSetup(node))
			{
				if (nestLevel == 0)
					return false;
				nestLevel--;
			}
		}
		return false;
	}

	/// Starting from the (lowered) CALLSEQ_END node, locate the corresponding (lowered) CALLSEQ_BEGIN node.
	///
	/// NestLevel and MaxNested are used in recursion to indcate the current level of nesting of CALLSEQ_BEGIN and CALLSEQ_END pairs, as well
	/// as the maximum level seen so far.
	///
	/// TODO: It would be better to give CALLSEQ_END an explicit operand to point to the corresponding CALLSEQ_BEGIN to avoid needing to search
	/// for it.
	SDNode FindCallSeqStart(SDNode end, ref int nestLevel, ref int maxNest)
	{
		for (var node = end; node != null; node = GetChain(node))
		{
			// For a TokenFactor, examine each operand. There may be multiple ways
			// to get to the CALLSEQ_BEGIN, but we need to find the path with the
			// most nesting in order to ensure that we find the corresponding match.
			if (node.mOpcode == ISD.TokenFactor)
			{
				SDNode best = null;
				int bestMaxNest = maxNest;
				for (let operand in node.Operands)
				{
					int myNestLevel = nestLevel;
					int myMaxNest = maxNest;
					let start = FindCallSeqStart(operand.mNode, ref myNestLevel, ref myMaxNest);
					if ((start != null) && ((best == null) || (myMaxNest > bestMaxNest)))
					{
						best = start;
						bestMaxNest = myMaxNest;
					}
				}
				Runtime.Assert(best != null);
				maxNest = bestMaxNest;
				return best;
			}
			// Check for a lowered CALLSEQ_BEGIN or CALLSEQ_END.
			if (IsFrameDestroy(node))
			{
				nestLevel++;
				maxNest = Math.Max(maxNest, nestLevel);
			}
			else if (IsFrameSetup(node))
			{
				Runtime.Assert(nestLevel != 0);
				nestLevel--;
				if (nestLevel == 0)
					return node;
			}
		}
		return null;
	}

	/// Call ReleasePred for each predecessor, then update register live def/gen.
	/// Always update LiveRegDefs for a register dependence even if the current SU also defines the register. This effectively create one large
	/// live range across a sequence of two-address node. This is important because the entire chain must be scheduled together. Example:
	///
	/// flags = (3) add
	/// flags = (2) addc flags
	/// flags = (1) addc flags
	///
	/// results in
	///
	/// LiveRegDefs[flags] = 3
	/// LiveRegGens[flags] = 1
	///
	/// If (2) addc is unscheduled, then (1) addc must also be unscheduled to avoid interference on flags.
	void ReleasePredecessors(SUnit unit)
	{
		for (let pred in unit.mPreds)
		{
			ReleasePred(unit, pred);
			if (pred.IsAssignedRegDep)
			{
				// This is a physical register dependency and it's impossible or
				// expensive to copy the register. Make sure nothing that can
				// clobber the register is scheduled between the predecessor and
				// this node.
				let register = (int)pred.Register.mID;
				let known = mLiveRegDefs[register];
				Runtime.Assert((known == null) || (known == unit) || (known == pred.mUnit), "interference on register dependence");
				if (mLiveRegGens[register] == null)
					SetLive(register, pred.mUnit, unit);
				else
					mLiveRegDefs[register] = pred.mUnit;
			}
		}

		// If we're scheduling a lowered CALLSEQ_END, find the corresponding
		// CALLSEQ_BEGIN. Inject an artificial physical register dependence between
		// these nodes, to prevent other calls from being interscheduled with them.
		if (mLiveRegDefs[CallResource] != null)
			return;
		for (var node = unit.mNode; node != null; node = node.GluedNode)
		{
			if (!IsFrameDestroy(node))
				continue;
			int nestLevel = 0;
			int maxNest = 0;
			let start = FindCallSeqStart(node, ref nestLevel, ref maxNest);
			Runtime.Assert(start != null, "Must find call sequence start");
			let def = mUnits[start.mNodeID];
			mCallSeqEndForStart[def] = unit;
			SetLive(CallResource, def, unit);
			break;
		}
	}

	/// Move the scheduler state forward to the cycle.
	void AdvanceToCycle(int32 cycle)
	{
		if (cycle <= mCurCycle)
			return;
		mAvailable.mCurCycle = cycle;
		mCurCycle = cycle;
	}

	/// Add the node to the schedule. Decrement the pending count of its predecessors. If a predecessor pending count is zero, add it to
	/// the Available queue.
	void ScheduleNodeBottomUp(SUnit unit)
	{
		// FIXME: Do not modify node height. It may interfere with
		// backtracking. Instead add a "ready cycle" to SUnit. Before scheduling the
		// node its ready cycle can aid heuristics, and after scheduling it can
		// indicate the scheduled cycle.
		unit.SetHeightToAtLeast(mCurCycle);
		mSequence.Add(unit);
		mAvailable.ScheduledNode(unit);
		// Each inst counts as one cycle.
		AdvanceToCycle(mCurCycle + 1);

		// Update liveness of predecessors before successors to avoid treating a
		// two-address node as a live range def.
		ReleasePredecessors(unit);

		// Release all the implicit physical register defs that are live.
		for (let succ in unit.mSuccs)
		{
			// LiveRegDegs[Succ.getReg()] != SU when SU is a two-address node.
			if (succ.IsAssignedRegDep && (mLiveRegDefs[(int)succ.Register.mID] == unit))
				SetDead((int)succ.Register.mID);
		}
		// Release the special call resource dependence, if this is the beginning
		// of a call.
		if (mLiveRegDefs[CallResource] == unit)
		{
			for (var node = unit.mNode; node != null; node = node.GluedNode)
			{
				if (IsFrameSetup(node))
					SetDead(CallResource);
			}
		}
		RegReductionQueue.ResetVRegCycle(unit);
		unit.mIsScheduled = true;
	}

	/// This does the opposite of ReleasePred. Since SU is being unscheduled, increase the succ left count of its predecessors. Remove
	/// them from AvailableQueue if necessary.
	void CapturePred(SDep edge)
	{
		let pred = edge.mUnit;
		if (pred.mIsAvailable)
		{
			pred.mIsAvailable = false;
			if (!pred.mIsPending)
				mAvailable.Remove(pred);
		}
		pred.mNumSuccsLeft++;
	}

	/// Remove the node from the schedule, update its and its predecessor states to reflect the change.
	void UnscheduleNodeBottomUp(SUnit unit)
	{
		for (let pred in unit.mPreds)
		{
			CapturePred(pred);
			if (pred.IsAssignedRegDep && (unit == mLiveRegGens[(int)pred.Register.mID]))
			{
				Runtime.Assert(mLiveRegDefs[(int)pred.Register.mID] == pred.mUnit, "Physical register dependency violated?");
				SetDead((int)pred.Register.mID);
			}
		}

		// Reclaim the special call resource dependence, if this is the beginning
		// of a call.
		for (var node = unit.mNode; node != null; node = node.GluedNode)
		{
			if (IsFrameSetup(node))
			{
				Runtime.Assert((mLiveRegDefs[CallResource] == null) && (mLiveRegGens[CallResource] == null));
				SetLive(CallResource, unit, mCallSeqEndForStart[unit]);
			}
		}

		// Release the special call resource dependence, if this is the end
		// of a call.
		if (mLiveRegGens[CallResource] == unit)
		{
			for (var node = unit.mNode; node != null; node = node.GluedNode)
			{
				if (IsFrameDestroy(node))
					SetDead(CallResource);
			}
		}

		for (let succ in unit.mSuccs)
		{
			if (!succ.IsAssignedRegDep)
				continue;
			let register = (int)succ.Register.mID;
			if (mLiveRegDefs[register] == null)
				mNumLiveRegs++;
			// This becomes the nearest def. Note that an earlier def may still be
			// pending if this is a two-address node.
			mLiveRegDefs[register] = unit;

			// Update LiveRegGen only if was empty before this unscheduling.
			// This is to avoid incorrect updating LiveRegGen set in previous run.
			if (mLiveRegGens[register] == null)
			{
				// Find the successor with the lowest height.
				mLiveRegGens[register] = succ.mUnit;
				for (let other in unit.mSuccs)
				{
					if (other.IsAssignedRegDep && (other.Register == succ.Register) && (other.mUnit.Height < mLiveRegGens[register].Height))
						mLiveRegGens[register] = other.mUnit;
				}
			}
		}
		unit.SetHeightDirty();
		unit.mIsScheduled = false;
		unit.mIsAvailable = true;
		mAvailable.Push(unit);
		mAvailable.UnscheduledNode(unit);
	}

	/// Undoes the schedule back to a unit in order to schedule another one.
	void BacktrackBottomUp(SUnit unit, SUnit target)
	{
		SUnit old;
		repeat
		{
			old = mSequence.PopBack();
			// FIXME: use ready cycle instead of height
			mCurCycle = old.Height;
			UnscheduleNodeBottomUp(old);
			mAvailable.mCurCycle = mCurCycle;
		}
		while (old != target);
		Runtime.Assert(!unit.IsSucc(old), "Something is wrong!");
	}

	/// Whether the other node has a result of the unit as operand.
	static bool IsOperandOf(SUnit unit, SDNode other)
	{
		for (var node = unit.mNode; node != null; node = node.GluedNode)
		{
			for (let operand in other.Operands)
			{
				if (operand.mNode == node)
					return true;
			}
		}
		return false;
	}

	void InitUnfolded(SUnit unit, SDNode node)
	{
		node.mNodeID = unit.mNodeNum;
		for (let def in RegDefs(unit))
			unit.mNumRegDefsLeft++;
		ComputeLatency(unit);
	}

	/// Splits an instruction with a memory operand into a load and the rest. Returns the rest, the unit itself if there is no use in that, or
	/// null if it is not possible.
	SUnit TryUnfoldSU(SUnit unit)
	{
		let oldNode = unit.mNode;
		let newNodes = scope List<SDNode>();
		if (!mTII.UnfoldMemoryOperand(mDAG, oldNode, newNodes))
			return null;
		Runtime.Assert(newNodes.Count == 2, "Expected a load folding node!");
		let load = newNodes[0];
		let node = newNodes[1];

		// LoadNode may already exist. This can happen when there is another
		// load from the same location and producing the same type of value
		// but it has different alignment or volatileness.
		let isNewLoad = load.mNodeID == -1;
		SUnit loadUnit;
		if (!isNewLoad)
		{
			loadUnit = mUnits[load.mNodeID];
			// If LoadSU has already been scheduled, we should clone it but
			// this would negate the benefit to unfolding so just return SU.
			if (loadUnit.mIsScheduled)
				return unit;
		}
		else
		{
			loadUnit = CreateNewSUnit(load);
			InitUnfolded(loadUnit, load);
		}

		// This can only happen when isNewLoad is false.
		let isNewNode = node.mNodeID == -1;
		SUnit newUnit;
		if (!isNewNode)
		{
			newUnit = mUnits[node.mNodeID];
			// If NewSU has already been scheduled, we need to clone it, but this
			// negates the benefit to unfolding so just return SU.
			if (newUnit.mIsScheduled)
				return unit;
		}
		else
		{
			newUnit = CreateNewSUnit(node);
			let desc = mTII.Get(node.MachineOpcode);
			if (HasTiedInput(desc))
				newUnit.mIsTwoAddress = true;
			if (desc.IsCommutable)
				newUnit.mIsCommutable = true;
			InitUnfolded(newUnit, node);
		}

		// Now that we are committed to unfolding replace DAG Uses.
		for (int i < node.NumValues)
			mDAG.ReplaceAllUsesOfValueWith(.(oldNode, i), .(node, i));
		mDAG.ReplaceAllUsesOfValueWith(.(oldNode, oldNode.NumValues - 1), .(load, 1));

		// Record all the edges to and from the old SU, by category.
		let chainPreds = scope List<SDep>();
		let chainSuccs = scope List<SDep>();
		let loadPreds = scope List<SDep>();
		let nodePreds = scope List<SDep>();
		let nodeSuccs = scope List<SDep>();
		for (let pred in unit.mPreds)
		{
			if (pred.IsCtrl)
				chainPreds.Add(pred);
			else if (IsOperandOf(pred.mUnit, load))
				loadPreds.Add(pred);
			else
				nodePreds.Add(pred);
		}
		for (let succ in unit.mSuccs)
			(succ.IsCtrl ? chainSuccs : nodeSuccs).Add(succ);

		// Now assign edges to the newly-created nodes.
		for (let pred in chainPreds)
		{
			unit.RemovePred(pred);
			if (isNewLoad)
				AddPredQueued(loadUnit, pred);
		}
		for (let pred in loadPreds)
		{
			unit.RemovePred(pred);
			if (isNewLoad)
				AddPredQueued(loadUnit, pred);
		}
		for (let pred in nodePreds)
		{
			unit.RemovePred(pred);
			AddPredQueued(newUnit, pred);
		}
		for (var dep in nodeSuccs)
		{
			let succ = dep.mUnit;
			dep.mUnit = unit;
			succ.RemovePred(dep);
			dep.mUnit = newUnit;
			AddPredQueued(succ, dep);
		}
		for (var dep in chainSuccs)
		{
			let succ = dep.mUnit;
			dep.mUnit = unit;
			succ.RemovePred(dep);
			if (isNewLoad)
			{
				dep.mUnit = loadUnit;
				AddPredQueued(succ, dep);
			}
		}

		// Add a data dependency to reflect that NewSU reads the value defined
		// by LoadSU.
		var dep = SDep(loadUnit, .Data, .None);
		dep.mLatency = loadUnit.mLatency;
		AddPredQueued(newUnit, dep);
		if (isNewLoad)
			mAvailable.AddNode(loadUnit);
		if (isNewNode)
			mAvailable.AddNode(newUnit);
		if (newUnit.mNumSuccsLeft == 0)
			newUnit.mIsAvailable = true;
		return newUnit;
	}

	/// Clone the specified node and move its scheduled successors to the newly created node. Returns null if that is not possible.
	SUnit CopyAndMoveSuccessors(SUnit original)
	{
		var unit = original;
		let node = unit.mNode;
		if (node == null)
			return null;
		if ((node.GluedNode != null) && !mTII.CanCopyGluedNodeDuringSchedule(node))
			return null;
		bool tryUnfold = false;
		for (int i < node.NumValues)
		{
			let type = node.GetType(i);
			if (type == MVT.Glue)
				return null;
			if (type == MVT.Other)
				tryUnfold = true;
		}

		// If possible unfold instruction.
		if (tryUnfold)
		{
			unit = TryUnfoldSU(unit);
			if (unit == null)
				return null;
			// If this can be scheduled don't bother duplicating and just return
			if (unit.mNumSuccsLeft == 0)
				return unit;
		}

		let copy = CreateClone(unit);
		// New SUnit has the exact same predecessors.
		for (let pred in unit.mPreds)
		{
			if (!pred.IsArtificial)
				AddPredQueued(copy, pred);
		}
		// Make sure the clone comes after the original. (InstrEmitter assumes
		// this ordering.)
		AddPredQueued(copy, SDep(unit, SDep.OrderKind.Artificial));

		// Only copy scheduled successors. Cut them from old node's successor
		// list and move them over.
		let deleted = scope List<(SUnit unit, SDep dep)>();
		for (let succ in unit.mSuccs)
		{
			if (succ.IsArtificial || !succ.mUnit.mIsScheduled)
				continue;
			var dep = succ;
			dep.mUnit = copy;
			AddPredQueued(succ.mUnit, dep);
			dep.mUnit = unit;
			deleted.Add((succ.mUnit, dep));
		}
		for (let entry in deleted)
			entry.unit.RemovePred(entry.dep);
		mAvailable.UpdateNode(unit);
		mAvailable.AddNode(copy);
		return copy;
	}

	/// Insert register copies and move all scheduled successors of the given SUnit to the last copy.
	(SUnit from, SUnit to) InsertCopiesAndMoveSuccs(SUnit unit, int register, TargetRegisterClass destClass,
		TargetRegisterClass sourceClass)
	{
		let copyFrom = CreateNewSUnit(null);
		copyFrom.mCopySrcRC = sourceClass;
		copyFrom.mCopyDstRC = destClass;
		let copyTo = CreateNewSUnit(null);
		copyTo.mCopySrcRC = destClass;
		copyTo.mCopyDstRC = sourceClass;

		// Only copy scheduled successors. Cut them from old node's successor
		// list and move them over.
		let deleted = scope List<(SUnit unit, SDep dep)>();
		let succs = scope List<SDep>();
		succs.AddRange(unit.mSuccs);
		for (let succ in succs)
		{
			if (succ.IsArtificial)
				continue;
			if (succ.mUnit.mIsScheduled)
			{
				var dep = succ;
				dep.mUnit = copyTo;
				AddPredQueued(succ.mUnit, dep);
				dep.mUnit = unit;
				deleted.Add((succ.mUnit, dep));
			}
			else
			{
				// Avoid scheduling the def-side copy before other successors. Otherwise,
				// we could introduce another physreg interference on the copy and
				// continue inserting copies indefinitely.
				AddPredQueued(succ.mUnit, SDep(copyFrom, SDep.OrderKind.Artificial));
			}
		}
		for (let entry in deleted)
			entry.unit.RemovePred(entry.dep);

		var fromDep = SDep(unit, .Data, Register((uint32)register));
		fromDep.mLatency = unit.mLatency;
		AddPredQueued(copyFrom, fromDep);
		var toDep = SDep(copyFrom, .Data, .None);
		toDep.mLatency = copyFrom.mLatency;
		AddPredQueued(copyTo, toDep);
		mAvailable.UpdateNode(unit);
		mAvailable.AddNode(copyFrom);
		mAvailable.AddNode(copyTo);
		return (copyFrom, copyTo);
	}

	/// Finds the live registers that a definition of the register clobbers.
	void CheckForLiveRegDef(SUnit unit, MCRegister register, List<int> clobbered, SDNode node = null)
	{
		for (let alias in mTRI.Aliases(register))
		{
			let def = mLiveRegDefs[alias];
			// Allow multiple uses of the same def.
			if ((def == null) || (def == unit) || ((node != null) && (def.mNode == node)))
				continue;
			if (!clobbered.Contains(alias))
				clobbered.Add(alias);
		}
	}

	/// Whether it is necessary to delay scheduling of the given node to satisfy live physical register dependencies.
	/// The registers are added to the list.
	bool DelayForLiveRegsBottomUp(SUnit unit, List<int> clobbered)
	{
		if (mNumLiveRegs == 0)
			return false;
		// If this node would clobber any "live" register, then it's not ready.
		//
		// If SU is the currently live definition of the same register that it uses,
		// then we are free to schedule it.
		for (let pred in unit.mPreds)
		{
			if (pred.IsAssignedRegDep && (mLiveRegDefs[(int)pred.Register.mID] != unit))
				CheckForLiveRegDef(pred.mUnit, pred.Register.Physical, clobbered);
		}

		for (var node = unit.mNode; node != null; node = node.GluedNode)
		{
			if ((node.mOpcode == ISD.INLINEASM) || (node.mOpcode == ISD.INLINEASM_BR))
			{
				// Inline asm can clobber physical defs.
				for (let register in AssemblyDefs(node, .. scope .()))
					CheckForLiveRegDef(unit, register, clobbered);
				continue;
			}

			if (node.mOpcode == ISD.CopyToReg)
			{
				let register = ((RegisterSDNode)node[1].mNode).mRegister;
				if (register.IsPhysical)
					CheckForLiveRegDef(unit, register.Physical, clobbered, node[2].mNode);
			}
			if (!node.IsMachineOpcode)
				continue;
			// If we're in the middle of scheduling a call, don't begin scheduling
			// another call. Also, don't allow any physical registers to be live across
			// the call.
			if (IsFrameDestroy(node) && (mLiveRegDefs[CallResource] != null))
			{
				// Check the special calling-sequence resource.
				var gen = mLiveRegGens[CallResource].mNode;
				while (gen.GluedNode != null)
					gen = gen.GluedNode;
				if (!IsChainDependent(gen, node, 0) && !clobbered.Contains(CallResource))
					clobbered.Add(CallResource);
			}
			for (let operand in node.Operands)
			{
				let mask = operand.mNode as RegisterMaskSDNode;
				if (mask == null)
					continue;
				// Look at all live registers. Like upstream, this skips the last one.
				for (int i = 1; i < mTRI.NumRegisters - 1; i++)
				{
					if ((mLiveRegDefs[i] != null) && (mLiveRegDefs[i] != unit) && MachineOperand.Clobbers(mask.mMask, (.)i) && !clobbered.Contains(i))
						clobbered.Add(i);
				}
				break;
			}
			for (let register in mTII.Get(node.MachineOpcode).mImplicitDefs)
				CheckForLiveRegDef(unit, register, clobbered);
		}
		return !clobbered.IsEmpty;
	}

	/// Add the nodes that aren't ready back onto the available list.
	void ReleaseInterferences(int register)
	{
		for (int i = mInterferences.Count - 1; i >= 0; i--)
		{
			let unit = mInterferences[i];
			if (!mInterferenceRegs[unit].Contains(register))
				continue;
			unit.mIsPending = false;
			// The interfering node may no longer be available due to backtracking.
			// Furthermore, it may have been made available again, in which case it is
			// now already in the AvailableQueue.
			if (unit.mIsAvailable && (unit.mNodeQueueID == 0))
				mAvailable.Push(unit);
			mInterferences.RemoveAtFast(i);
			delete mInterferenceRegs.GetAndRemove(unit).Get().value;
		}
	}

	/// The first of the given unit and those in the queue that has no interferences, or null.
	SUnit FindAvailableNode(SUnit first)
	{
		var unit = first;
		while (unit != null)
		{
			let clobbered = new List<int>();
			if (!DelayForLiveRegsBottomUp(unit, clobbered))
			{
				delete clobbered;
				break;
			}
			if (mInterferenceRegs.TryAdd(unit, ?, let value))
			{
				// This SU is not in AvailableQueue right now.
				unit.mIsPending = true;
				mInterferences.Add(unit);
			}
			else
			{
				// Update the interference with current live regs.
				Runtime.Assert(unit.mIsPending, "Interferences are pending");
				delete *value;
			}
			*value = clobbered;
			unit = mAvailable.Pop();
		}
		return unit;
	}

	/// Return a node that can be scheduled in this cycle. May unschedule to break register interferences.
	SUnit PickNodeToScheduleBottomUp()
	{
		var unit = FindAvailableNode(mAvailable.Pop());
		if (unit != null)
			return unit;

		// All candidates are delayed due to live physical reg dependencies.
		// Try backtracking, code duplication, or inserting cross class copies
		// to resolve it.
		for (let tried in mInterferences)
		{
			// Try unscheduling up to the point where it's safe to schedule
			// this node.
			SUnit target = null;
			int32 liveCycle = int32.MaxValue;
			for (let register in mInterferenceRegs[tried])
			{
				if (mLiveRegGens[register].Height < liveCycle)
				{
					target = mLiveRegGens[register];
					liveCycle = target.Height;
				}
			}
			if (mOrder.WillCreateCycle(tried, target))
				continue;
			// BacktrackBottomUp mutates Interferences!
			BacktrackBottomUp(tried, target);

			// Force the current node to be scheduled before the node that
			// requires the physical reg dep.
			if (target.mIsAvailable)
			{
				target.mIsAvailable = false;
				if (!target.mIsPending)
					mAvailable.Remove(target);
			}
			AddPredQueued(tried, SDep(target, SDep.OrderKind.Artificial));

			// If one or more successors has been unscheduled, then the current
			// node is no longer available.
			if (!tried.mIsAvailable || (tried.mNodeQueueID == 0))
				unit = mAvailable.Pop();
			else
			{
				// Available and in AvailableQueue
				mAvailable.Remove(tried);
				unit = tried;
			}
			unit = FindAvailableNode(unit);
			// Interferences has been mutated. We must break.
			break;
		}
		if (unit != null)
			return unit;

		// Can't backtrack. If it's too expensive to copy the value, then try
		// duplicate the nodes that produces these "too expensive to copy"
		// values to break the dependency. In case even that doesn't work,
		// insert cross class copies.
		// If it's not too expensive, i.e. cost != -1, issue copies.
		let tried = mInterferences[0];
		Runtime.Assert(mInterferenceRegs[tried].Count == 1, "Can't handle this yet!");
		let register = mInterferenceRegs[tried][0];
		let def = mLiveRegDefs[register];
		let regClass = mTRI.GetMinimalClass((.)register, GetPhysicalRegisterVT(def.mNode, register));
		let destClass = mTRI.GetCrossCopyRegClass(regClass);

		// If cross copy register class is the same as RC, then it must be possible
		// copy the value directly. Do not try duplicate the def.
		// If cross copy register class is not the same as RC, then it's possible to
		// copy the value but it require cross register class copies and it is
		// expensive.
		// If cross copy register class is null, then it's not possible to copy
		// the value at all.
		SUnit newDef = null;
		if (destClass != regClass)
		{
			newDef = CopyAndMoveSuccessors(def);
			if ((destClass == null) && (newDef == null))
				CodeGenError.Fatal("Can't handle live physical register dependency!");
		}
		if (newDef == null)
		{
			// Issue copies, these can be expensive cross register class copies.
			let copies = InsertCopiesAndMoveSuccs(def, register, destClass, regClass);
			AddPredQueued(tried, SDep(copies.from, SDep.OrderKind.Artificial));
			newDef = copies.to;
		}
		mLiveRegDefs[register] = newDef;
		AddPredQueued(newDef, SDep(tried, SDep.OrderKind.Artificial));
		tried.mIsAvailable = false;
		return newDef;
	}

	/// The main loop of list scheduling for bottom-up schedulers.
	void ListScheduleBottomUp()
	{
		// Release any predecessors of the special Exit node.
		ReleasePredecessors(mExit);

		// Add root to Available queue.
		if (!mUnits.IsEmpty)
		{
			let root = mUnits[mDAG.Root.mNode.mNodeID];
			Runtime.Assert(root.mSuccs.IsEmpty, "Graph root shouldn't have successors!");
			root.mIsAvailable = true;
			mAvailable.Push(root);
		}

		// While Available queue is not empty, grab the node with the highest
		// priority. If it is not ready put it back.  Schedule the node.
		while (!mAvailable.IsEmpty || !mInterferences.IsEmpty)
		{
			// Pick the best node to schedule taking all constraints into
			// consideration.
			let unit = PickNodeToScheduleBottomUp();
			AdvanceToCycle(unit.Height);
			ScheduleNodeBottomUp(unit);
		}

		// Reverse the order if it is bottom up.
		for (int i < mSequence.Count / 2)
			Swap!(mSequence[i], mSequence[mSequence.Count - 1 - i]);
		VerifyScheduledSequence(true);
	}
}

/// Takes the best unit of a kind from the end of the block. Where the kind says nothing, it uses Sethi Ullman numbers to reduce register pressure.
class RegReductionQueue : SchedulingPriorityQueue
{
	readonly ScheduleDAGRRList mSchedule;
	List<SUnit> mQueue = new .() ~ delete _;
	int32 mCurQueueID;
	/// The SethiUllman number for each node.
	List<int32> mSethiUllmanNumbers = new .() ~ delete _;
	List<SUnit> mUnits;

	readonly RegReductionKind mKind;
	/// By class: how many registers are live, and how many may be. Null if the kind does not care.
	int[] mPressure ~ delete _;
	int[] mLimits ~ delete _;

	public this(ScheduleDAGRRList schedule, RegReductionKind kind)
	{
		mSchedule = schedule;
		mKind = kind;
		if (!kind.NeedsLatency)
			return;
		let registers = schedule.mTRI;
		mPressure = new .[registers.NumRegClasses];
		mLimits = new .[registers.NumRegClasses];
		for (int i < registers.NumRegClasses)
			mLimits[i] = registers.GetRegPressureLimit((.)registers.GetRegClass(i), schedule.mMF);
	}

	public override bool TracksRegPressure => mPressure != null;

	public override bool IsBottomUp => true;
	public override bool IsEmpty => mQueue.IsEmpty;

	public override void InitNodes(List<SUnit> units)
	{
		mUnits = units;
		if (mKind == .RegReduction)
			PrescheduleNodesWithMultipleUses();
		mSethiUllmanNumbers.Clear();
		mSethiUllmanNumbers.Resize(units.Count);
		for (let unit in units)
			CalcNodeSethiUllmanNumber(unit);
		// For single block loops, mark nodes that look like canonical IV increments.
		if (mSchedule.mBlock.IsSuccessor(mSchedule.mBlock))
		{
			for (let unit in units)
				InitVRegCycle(unit);
		}
	}

	public override void AddNode(SUnit unit)
	{
		if (mUnits.Count > mSethiUllmanNumbers.Count)
			mSethiUllmanNumbers.Resize(mUnits.Count * 2);
		CalcNodeSethiUllmanNumber(unit);
	}

	public override void UpdateNode(SUnit unit)
	{
		mSethiUllmanNumbers[unit.mNodeNum] = 0;
		CalcNodeSethiUllmanNumber(unit);
	}

	public override void ReleaseState()
	{
		mUnits = null;
		mSethiUllmanNumbers.Clear();
		if (mPressure != null)
			mPressure.SetAll(0);
	}

	public override void Push(SUnit unit)
	{
		Runtime.Assert(unit.mNodeQueueID == 0, "Node in the queue already");
		unit.mNodeQueueID = ++mCurQueueID;
		mQueue.Add(unit);
	}

	public override void Remove(SUnit unit)
	{
		Runtime.Assert(unit.mNodeQueueID != 0, "Not in queue!");
		mQueue.RemoveAtFast(mQueue.IndexOf(unit));
		unit.mNodeQueueID = 0;
	}

	public override SUnit Pop()
	{
		if (mQueue.IsEmpty)
			return null;
		int best = 0;
		// Only compute the cost for the first 1000 items in the queue, to avoid
		// excessive compile-times for very large queues.
		for (int i = 1; i < Math.Min(mQueue.Count, 1000); i++)
		{
			if (IsWorse(mQueue[best], mQueue[i]))
				best = i;
		}
		let unit = mQueue[best];
		mQueue.RemoveAtFast(best);
		unit.mNodeQueueID = 0;
		return unit;
	}

	/// Compute Sethi Ullman number. Smaller number is the higher priority.
	void CalcNodeSethiUllmanNumber(SUnit first)
	{
		if (mSethiUllmanNumbers[first.mNodeNum] != 0)
			return;
		// Use WorkList to avoid stack overflow on excessively large IRs.
		let worklist = scope List<(SUnit unit, int processed)>();
		worklist.Add((first, 0));
		while (!worklist.IsEmpty)
		{
			let index = worklist.Count - 1;
			let unit = worklist[index].unit;
			bool isReady = true;
			// Try to find a non-evaluated pred and push it into the processing stack.
			for (int i = worklist[index].processed; i < unit.mPreds.Count; i++)
			{
				let pred = unit.mPreds[i];
				if (!pred.IsCtrl && (mSethiUllmanNumbers[pred.mUnit.mNodeNum] == 0))
				{
					// Next time start processing this one starting from the next pred.
					worklist[index] = (unit, i + 1);
					worklist.Add((pred.mUnit, 0));
					isReady = false;
					break;
				}
			}
			if (!isReady)
				continue;

			// Once all preds are known, we can calculate the answer for this one.
			int32 number = 0;
			int32 extra = 0;
			for (let pred in unit.mPreds)
			{
				if (pred.IsCtrl)
					continue;
				let other = mSethiUllmanNumbers[pred.mUnit.mNodeNum];
				if (other > number)
				{
					number = other;
					extra = 0;
				}
				else if (other == number)
					extra++;
			}
			mSethiUllmanNumbers[unit.mNodeNum] = Math.Max(number + extra, 1);
			worklist.PopBack();
		}
	}

	/// Lower priority means schedule further down. For bottom-up scheduling, lower priority SUs are scheduled before higher priority SUs.
	int32 GetNodePriority(SUnit unit)
	{
		let opcode = (unit.mNode != null) ? unit.mNode.mOpcode : 0;
		// CopyToReg should be close to its uses to facilitate coalescing and
		// avoid spilling.
		// Upstream means to do the same for subregister nodes, but compares the opcode of the node with a machine opcode, which never fits.
		if ((opcode == ISD.TokenFactor) || (opcode == ISD.CopyToReg))
			return 0;
		// If SU does not have a register use, i.e. it doesn't produce a value
		// that would be consumed (e.g. store), then it terminates a chain of
		// computation.  Give it a large SethiUllman number so it will be
		// scheduled right before its predecessors that it doesn't lengthen
		// their live ranges.
		if ((unit.mNumSuccs == 0) && (unit.mNumPreds != 0))
			return 0xffff;
		// If SU does not have a register def, schedule it close to its uses
		// because it does not lengthen any live ranges.
		if ((unit.mNumPreds == 0) && (unit.mNumSuccs != 0))
			return 0;
		return mSethiUllmanNumbers[unit.mNodeNum];
	}

	static int32 GetNodeOrdering(SUnit unit) => (unit.mNode != null) ? unit.mNode.mIROrder : 0;

	/// The scheduled cycle of the successor which is closest to the current cycle.
	static int32 ClosestSucc(SUnit unit)
	{
		int32 result = 0;
		for (let succ in unit.mSuccs)
		{
			if (succ.IsCtrl)
				continue;
			var height = succ.mUnit.Height;
			// If there are bunch of CopyToRegs stacked up, they should be considered
			// to be at the same position.
			if ((succ.mUnit.mNode != null) && (succ.mUnit.mNode.mOpcode == ISD.CopyToReg))
				height = ClosestSucc(succ.mUnit) + 1;
			result = Math.Max(result, height);
		}
		return result;
	}

	/// An cost estimate of the worse case requirement for scratch registers, i.e. number of data dependencies.
	static int CalcMaxScratches(SUnit unit)
	{
		int count = 0;
		for (let pred in unit.mPreds)
		{
			if (!pred.IsCtrl)
				count++;
		}
		return count;
	}

	/// Whether all values on the edges are copied from (or to) virtual registers, and there is one.
	static bool HasOnlyLiveCopies(List<SDep> edges, int32 opcode)
	{
		bool result = false;
		for (let edge in edges)
		{
			if (edge.IsCtrl)
				continue;
			let node = edge.mUnit.mNode;
			if ((node == null) || (node.mOpcode != opcode) || !((RegisterSDNode)node[1].mNode).mRegister.IsVirtual)
				return false;
			result = true;
		}
		return result;
	}

	/// Set isVRegCycle for a node with only live in opers and live out uses. Also set isVRegCycle for its CopyFromReg operands.
	///
	/// This is only relevant for single-block loops, in which case the VRegCycle node is likely an induction variable in which the operand and
	/// target virtual registers should be coalesced (e.g. pre/post increment values). Setting the isVRegCycle flag helps the scheduler
	/// prioritize other uses of the same CopyFromReg so that this node becomes the virtual register "kill". This avoids interference between
	/// the values live in and out of the block and eliminates a copy inside the loop.
	static void InitVRegCycle(SUnit unit)
	{
		if (!HasOnlyLiveCopies(unit.mPreds, ISD.CopyFromReg) || !HasOnlyLiveCopies(unit.mSuccs, ISD.CopyToReg))
			return;
		unit.mIsVRegCycle = true;
		for (let pred in unit.mPreds)
		{
			if (!pred.IsCtrl)
				pred.mUnit.mIsVRegCycle = true;
		}
	}

	/// After scheduling the definition of a VRegCycle, clear the isVRegCycle flag of CopyFromReg operands. We should no longer penalize other
	/// uses of this VReg.
	public static void ResetVRegCycle(SUnit unit)
	{
		if (!unit.mIsVRegCycle)
			return;
		for (let pred in unit.mPreds)
		{
			if (!pred.IsCtrl)
				pred.mUnit.mIsVRegCycle = false;
		}
	}

	/// Return true if this SUnit uses a CopyFromReg node marked as a VRegCycle. This means a node that defines the VRegCycle has not been
	/// scheduled yet.
	static bool HasVRegCycleUse(SUnit unit)
	{
		// If this SU also defines the VReg, don't hoist it as a "use".
		if (unit.mIsVRegCycle)
			return false;
		for (let pred in unit.mPreds)
		{
			if (!pred.IsCtrl && pred.mUnit.mIsVRegCycle && (pred.mUnit.mNode.mOpcode == ISD.CopyFromReg))
				return true;
		}
		return false;
	}

	/// Negative if the first unit has higher priority, positive if the second one has. 0 if latency-based priority is equivalent.
	/// If checksPreference is set, only units count for which the target wants instructions in parallel.
	int CompareLatency(SUnit left, SUnit right, bool checksPreference = false)
	{
		let isLeftParallel = !checksPreference || (left.mSchedulingPref == .ILP);
		let isRightParallel = !checksPreference || (right.mSchedulingPref == .ILP);
		// Scheduling an instruction that uses a VReg whose postincrement has not yet
		// been scheduled will induce a copy. Model this as an extra cycle of latency.
		let leftPenalty = HasVRegCycleUse(left) ? 1 : 0;
		let rightPenalty = HasVRegCycleUse(right) ? 1 : 0;
		let leftHeight = left.Height + leftPenalty;
		let rightHeight = right.Height + rightPenalty;
		let isLeftStalled = isLeftParallel && (mCurCycle < leftHeight);
		let isRightStalled = isRightParallel && (mCurCycle < rightHeight);

		// If scheduling one of the node will cause a pipeline stall, delay it.
		// If scheduling either one of the node will cause a pipeline stall, sort
		// them according to their height.
		if (isLeftStalled != isRightStalled)
			return isLeftStalled ? 1 : -1;
		if (isLeftStalled && (leftHeight != rightHeight))
			return leftHeight - rightHeight;
		// If either node is scheduling for latency, sort them by height/depth and latency.
		if (!isLeftParallel && !isRightParallel)
			return 0;
		if (leftHeight != rightHeight)
			return leftHeight - rightHeight;
		let leftDepth = left.Depth - leftPenalty;
		let rightDepth = right.Depth - rightPenalty;
		if (leftDepth != rightDepth)
			return rightDepth - leftDepth;
		return left.mLatency - right.mLatency;
	}

	/// Null if there is no source order for the units, otherwise whether the second one comes later in it.
	static bool? CompareOrder(SUnit left, SUnit right)
	{
		let leftOrder = GetNodeOrdering(left);
		let rightOrder = GetNodeOrdering(right);
		// Prefer an ordering where the lower the non-zero order number, the higher
		// the preference.
		if (leftOrder == rightOrder)
			return null;
		return (leftOrder != 0) && ((leftOrder < rightOrder) || (rightOrder == 0));
	}

	/// Whether the second unit is to be scheduled first, which means behind the other one in the block.
	bool IsWorse(SUnit left, SUnit right)
	{
		// This pushes TokenFactor nodes down.
		if (left.mIsScheduleLow != right.mIsScheduleLow)
			return right.mIsScheduleLow;
		switch (mKind)
		{
		case .RegReduction: return CompareRegisters(left, right);
		case .Source: return CompareOrder(left, right) ?? CompareRegisters(left, right);
		case .Hybrid: return CompareHybrid(left, right);
		case .ILP: return CompareParallel(left, right);
		}
	}

	/// The order that reduces register pressure.
	bool CompareRegisters(SUnit left, SUnit right)
	{
		// Schedule physical register definitions close to their use. This is
		// motivated by microarchitectures that can fuse cmp+jump macro-ops. But as
		// long as shortening physreg live ranges is generally good, we can defer
		// creating a subtarget hook.
		if (left.mHasPhysRegDefs != right.mHasPhysRegDefs)
			return right.mHasPhysRegDefs;

		// Prioritize by Sethi-Ulmann number and push CopyToReg nodes down.
		var leftPriority = GetNodePriority(left);
		var rightPriority = GetNodePriority(right);
		// Be really careful about hoisting call operands above previous calls.
		// Only allows it if it would reduce register pressure.
		if (left.mIsCall && right.mIsCallOp)
			rightPriority = (.)Math.Max(rightPriority - right.mNode.NumValues, 0);
		if (right.mIsCall && left.mIsCallOp)
			leftPriority = (.)Math.Max(leftPriority - left.mNode.NumValues, 0);
		if (leftPriority != rightPriority)
			return leftPriority > rightPriority;

		// One or both of the nodes are calls and their sethi-ullman numbers are the
		// same, then keep source order.
		let hasCall = left.mIsCall || right.mIsCall;
		if (hasCall)
		{
			if (let result = CompareOrder(left, right))
				return result;
		}

		// Try schedule def + use closer when Sethi-Ullman numbers are the same.
		// e.g.
		// t1 = op t2, c1
		// t3 = op t4, c2
		//
		// and the following instructions are both ready.
		// t2 = op c3
		// t4 = op c4
		//
		// Then schedule t2 = op first.
		// i.e.
		// t4 = op c4
		// t2 = op c3
		// t1 = op t2, c1
		// t3 = op t4, c2
		//
		// This creates more short live intervals.
		let leftDistance = ClosestSucc(left);
		let rightDistance = ClosestSucc(right);
		if (leftDistance != rightDistance)
			return leftDistance < rightDistance;

		// How many registers becomes live when the node is scheduled.
		let leftScratches = CalcMaxScratches(left);
		let rightScratches = CalcMaxScratches(right);
		if (leftScratches != rightScratches)
			return leftScratches > rightScratches;

		// Comparing latency against a call makes little sense unless the node
		// is register pressure-neutral.
		if ((left.mIsCall && (rightPriority > 0)) || (right.mIsCall && (leftPriority > 0)))
			return left.mNodeQueueID > right.mNodeQueueID;

		// Do not compare latencies when one or both of the nodes are calls.
		if (!hasCall)
		{
			let result = CompareLatency(left, right);
			if (result != 0)
				return result > 0;
		}
		else
		{
			if (left.Height != right.Height)
				return left.Height > right.Height;
			if (left.Depth != right.Depth)
				return left.Depth < right.Depth;
		}
		return left.mNodeQueueID > right.mNodeQueueID;
	}
}
