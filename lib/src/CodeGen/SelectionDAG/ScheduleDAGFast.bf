// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/ScheduleDAGFast.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Schedules the units bottom-up in the order in which they get ready, without a look at the cost.
class ScheduleDAGFast : ScheduleDAGSDNodes
{
	List<SUnit> mAvailable = new .() ~ delete _;
	/// Set of physical registers which are being used, with the unit that defines each and the cycle of the first use.
	int mNumLiveRegs;
	SUnit[] mLiveRegDefs ~ delete _;
	int32[] mLiveRegCycles ~ delete _;

	public this(MachineFunction func) : base(func)
	{
		mLiveRegDefs = new .[mTRI.NumRegisters];
		mLiveRegCycles = new .[mTRI.NumRegisters];
	}

	protected override bool ForceUnitLatencies => true;

	SUnit Pop() => mAvailable.IsEmpty ? null : mAvailable.PopBack();

	void ReleasePredecessors(SUnit unit, int32 cycle)
	{
		for (let edge in unit.mPreds)
		{
			let pred = edge.mUnit;
			Runtime.Assert(pred.mNumSuccsLeft > 0, "a unit has been released too many times!");
			pred.mNumSuccsLeft--;
			// If all the node's successors are scheduled, this node is ready to be scheduled. Ignore the special EntrySU node.
			if ((pred.mNumSuccsLeft == 0) && (pred != mEntry))
			{
				pred.mIsAvailable = true;
				mAvailable.Add(pred);
			}
			if (!edge.IsAssignedRegDep)
				continue;
			// This is a physical register dependency and it's impossible or expensive to copy the register. Make sure nothing that can clobber the register is
			// scheduled between the predecessor and this node.
			let register = (int)edge.Register.mID;
			if (mLiveRegDefs[register] != null)
				continue;
			mNumLiveRegs++;
			mLiveRegDefs[register] = pred;
			mLiveRegCycles[register] = cycle;
		}
	}

	void ScheduleNode(SUnit unit, int32 cycle)
	{
		Runtime.Assert(cycle >= unit.Height, "Node scheduled below its height!");
		unit.SetHeightToAtLeast(cycle);
		mSequence.Add(unit);
		ReleasePredecessors(unit, cycle);
		// Release all the implicit physical register defs that are live.
		for (let succ in unit.mSuccs)
		{
			if (!succ.IsAssignedRegDep)
				continue;
			let register = (int)succ.Register.mID;
			if (mLiveRegCycles[register] != succ.mUnit.Height)
				continue;
			Runtime.Assert(mLiveRegDefs[register] == unit, "Physical register dependency violated?");
			mNumLiveRegs--;
			mLiveRegDefs[register] = null;
			mLiveRegCycles[register] = 0;
		}
		unit.mIsScheduled = true;
	}

	/// Splits an instruction with a memory operand into a load and the rest, which is returned. Null if it is not possible.
	SUnit Unfold(SUnit unit)
	{
		let oldNode = unit.mNode;
		let newNodes = scope List<SDNode>();
		if (!mTII.UnfoldMemoryOperand(mDAG, oldNode, newNodes))
			return null;
		Runtime.Assert(newNodes.Count == 2, "Expected a load folding node!");
		let load = newNodes[0];
		let node = newNodes[1];
		for (int i < node.NumValues)
			mDAG.ReplaceAllUsesOfValueWith(.(oldNode, i), .(node, i));
		mDAG.ReplaceAllUsesOfValueWith(.(oldNode, oldNode.NumValues - 1), .(load, 1));

		let newUnit = NewSUnit(node);
		Runtime.Assert(node.mNodeID == -1, "Node already inserted!");
		node.mNodeID = newUnit.mNodeNum;
		let desc = mTII.Get(node.MachineOpcode);
		newUnit.mIsTwoAddress = HasTiedInput(desc);
		newUnit.mIsCommutable = desc.IsCommutable;

		// LoadNode may already exist. This can happen when there is another load from the same location and producing the same type of value but it has
		// different alignment or volatileness.
		let isNewLoad = load.mNodeID == -1;
		let loadUnit = isNewLoad ? NewSUnit(load) : mUnits[load.mNodeID];
		load.mNodeID = loadUnit.mNodeNum;

		SDep? chainPred = null;
		let chainSuccs = scope List<SDep>();
		let loadPreds = scope List<SDep>();
		let nodePreds = scope List<SDep>();
		let nodeSuccs = scope List<SDep>();
		for (let pred in unit.mPreds)
		{
			if (pred.IsCtrl)
				chainPred = pred;
			else if ((pred.mUnit.mNode != null) && IsOperandOf(pred.mUnit.mNode, load))
				loadPreds.Add(pred);
			else
				nodePreds.Add(pred);
		}
		for (let succ in unit.mSuccs)
			(succ.IsCtrl ? chainSuccs : nodeSuccs).Add(succ);

		if (chainPred != null)
			loadPreds.Insert(0, chainPred.Value);
		for (let pred in loadPreds)
		{
			unit.RemovePred(pred);
			if (isNewLoad)
				loadUnit.AddPred(pred);
		}
		for (let pred in nodePreds)
		{
			unit.RemovePred(pred);
			newUnit.AddPred(pred);
		}
		for (var dep in nodeSuccs)
		{
			let succ = dep.mUnit;
			dep.mUnit = unit;
			succ.RemovePred(dep);
			dep.mUnit = newUnit;
			succ.AddPred(dep);
		}
		for (var dep in chainSuccs)
		{
			let succ = dep.mUnit;
			dep.mUnit = unit;
			succ.RemovePred(dep);
			if (isNewLoad)
			{
				dep.mUnit = loadUnit;
				succ.AddPred(dep);
			}
		}
		if (isNewLoad)
		{
			var dep = SDep(loadUnit, SDep.OrderKind.Barrier);
			dep.mLatency = loadUnit.mLatency;
			newUnit.AddPred(dep);
		}
		return newUnit;
	}

	static bool IsOperandOf(SDNode node, SDNode user)
	{
		for (let operand in user.Operands)
		{
			if (operand.mNode == node)
				return true;
		}
		return false;
	}

	/// Clone the specified node and move its scheduled successors to the newly created node. Returns null if that is not possible.
	SUnit CopyAndMoveSuccessors(SUnit original)
	{
		var unit = original;
		let node = unit.mNode;
		if ((node == null) || (node.GluedNode != null))
			return null;
		bool triesToUnfold = false;
		for (int i < node.NumValues)
		{
			let type = node.GetType(i);
			if (type == MVT.Glue)
				return null;
			if (type == MVT.Other)
				triesToUnfold = true;
		}
		if (triesToUnfold)
		{
			unit = Unfold(unit);
			if (unit == null)
				return null;
			if (unit.mNumSuccsLeft == 0)
			{
				unit.mIsAvailable = true;
				return unit;
			}
		}

		let copy = Clone(unit);
		// New SUnit has the exact same predecessors.
		for (let pred in unit.mPreds)
		{
			if (!pred.IsArtificial)
				copy.AddPred(pred);
		}
		MoveScheduledSuccessors(unit, copy, true);
		return copy;
	}

	/// Lets scheduled successors depend on another unit, too or instead.
	void MoveScheduledSuccessors(SUnit from, SUnit to, bool removesOld)
	{
		let moved = scope List<SDep>();
		for (let succ in from.mSuccs)
		{
			if (!succ.IsArtificial && succ.mUnit.mIsScheduled)
				moved.Add(succ);
		}
		for (var dep in moved)
		{
			let succ = dep.mUnit;
			dep.mUnit = to;
			succ.AddPred(dep);
		}
		if (!removesOld)
			return;
		for (var dep in moved)
		{
			let succ = dep.mUnit;
			dep.mUnit = from;
			succ.RemovePred(dep);
		}
	}

	/// Insert register copies and move all scheduled successors of the given unit to the last copy.
	(SUnit from, SUnit to) InsertCopies(SUnit unit, int register, TargetRegisterClass destClass, TargetRegisterClass sourceClass)
	{
		let copyFrom = NewSUnit(null);
		copyFrom.mCopySrcRC = sourceClass;
		copyFrom.mCopyDstRC = destClass;
		let copyTo = NewSUnit(null);
		copyTo.mCopySrcRC = destClass;
		copyTo.mCopyDstRC = sourceClass;
		// Upstream means to remove the old edges here too, but looks for them with the wrong unit.
		MoveScheduledSuccessors(unit, copyTo, false);
		var fromDep = SDep(unit, .Data, Register((uint32)register));
		fromDep.mLatency = unit.mLatency;
		copyFrom.AddPred(fromDep);
		var toDep = SDep(copyFrom, .Data, .None);
		toDep.mLatency = copyFrom.mLatency;
		copyTo.AddPred(toDep);
		return (copyFrom, copyTo);
	}

	/// Finds the live registers that a definition of the register clobbers.
	void CheckForLiveRegDef(SUnit unit, MCRegister register, List<int> clobbered, SDNode node = null)
	{
		for (let alias in mTRI.Aliases(register))
		{
			let def = mLiveRegDefs[alias];
			// Allow multiple uses of the same def.
			if ((def != null) && (def != unit) && ((node == null) || (def.mNode != node)) && !clobbered.Contains(alias))
				clobbered.Add(alias);
		}
	}

	/// Whether it is necessary to delay scheduling of the given node to satisfy live physical register dependencies. The registers are added to the list.
	bool IsDelayed(SUnit unit, List<int> clobbered)
	{
		if (mNumLiveRegs == 0)
			return false;
		// If this node would clobber any "live" register, then it's not ready.
		for (let pred in unit.mPreds)
		{
			if (pred.IsAssignedRegDep)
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
			for (let register in mTII.Get(node.MachineOpcode).mImplicitDefs)
				CheckForLiveRegDef(unit, register, clobbered);
		}
		return !clobbered.IsEmpty;
	}

	/// Breaks the dependency of a unit that waits for a live register: by a second definition, or by copies of the register to somewhere else.
	SUnit ResolveLiveRegister(SUnit unit)
	{
		let clobbered = scope List<int>();
		IsDelayed(unit, clobbered);
		Runtime.Assert(clobbered.Count == 1, "Can't handle this yet!");
		let register = clobbered[0];
		let def = mLiveRegDefs[register];
		let regClass = mTRI.GetMinimalClass((.)register, GetPhysicalRegisterVT(def.mNode, register));
		let destClass = mTRI.GetCrossCopyRegClass(regClass);
		// If cross copy register class is the same as RC, then it must be possible copy the value directly. Do not try duplicate the def. If it is not the same,
		// then it's possible to copy the value but it require cross register class copies and it is expensive. If it is null, then it's not possible to copy
		// the value at all.
		SUnit result = null;
		if (destClass != regClass)
		{
			result = CopyAndMoveSuccessors(def);
			if ((destClass == null) && (result == null))
				CodeGenError.Fatal("Can't handle live physical register dependency!");
		}
		if (result == null)
		{
			let copies = InsertCopies(def, register, destClass, regClass);
			unit.AddPred(SDep(copies.from, SDep.OrderKind.Artificial));
			result = copies.to;
		}
		mLiveRegDefs[register] = result;
		result.AddPred(SDep(unit, SDep.OrderKind.Artificial));
		unit.mIsAvailable = false;
		return result;
	}

	protected override void Schedule()
	{
		mNumLiveRegs = 0;
		mLiveRegDefs.SetAll(null);
		mLiveRegCycles.SetAll(0);
		BuildSchedGraph();

		int32 cycle = 0;
		// Release any predecessors of the special Exit node.
		ReleasePredecessors(mExit, cycle);
		if (!mUnits.IsEmpty)
		{
			let root = mUnits[mDAG.Root.mNode.mNodeID];
			Runtime.Assert(root.mSuccs.IsEmpty, "Graph root shouldn't have successors!");
			root.mIsAvailable = true;
			mAvailable.Add(root);
		}
		// While Available queue is not empty, grab the node with the highest priority. If it is not ready put it back.  Schedule the node.
		let delayed = scope List<SUnit>();
		let clobbered = scope List<int>();
		while (!mAvailable.IsEmpty)
		{
			var unit = Pop();
			while (unit != null)
			{
				clobbered.Clear();
				if (!IsDelayed(unit, clobbered))
					break;
				unit.mIsPending = true;
				delayed.Add(unit);
				unit = Pop();
			}
			// All candidates are delayed due to live physical reg dependencies.
			if (unit == null)
				unit = ResolveLiveRegister(delayed[0]);
			// Add the nodes that aren't ready back onto the available list.
			for (let other in delayed)
			{
				other.mIsPending = false;
				// May no longer be available due to backtracking.
				if (other.mIsAvailable)
					mAvailable.Add(other);
			}
			delayed.Clear();
			ScheduleNode(unit, cycle);
			cycle++;
		}
		// Reverse the order since it is bottom up.
		for (int i < mSequence.Count / 2)
			Swap!(mSequence[i], mSequence[mSequence.Count - 1 - i]);
		VerifyScheduledSequence(true);
	}
}

/// Linearize a DAG
class ScheduleDAGLinearize : ScheduleDAGSDNodes
{
	/// From the end of the block.
	List<SDNode> mNodes = new .() ~ delete _;
	/// The last user of the glue of a node.
	Dictionary<SDNode, SDNode> mGlued = new .() ~ delete _;

	public this(MachineFunction func) : base(func)
	{
	}

	/// The numbers of nodes tell how many users have to come first.
	void ScheduleNode(SDNode node)
	{
		Runtime.Assert(node.mNodeID == 0);
		// These nodes do not need to be translated into MIs.
		if (!node.IsMachineOpcode && IsPassiveNode(node))
			return;
		mNodes.Add(node);
		SDNode glue = null;
		for (int i = node.NumOperands - 1; i >= 0; i--)
		{
			var operand = node[i].mNode;
			if ((i == node.NumOperands - 1) && (node[i].Type == MVT.Glue))
			{
				glue = operand;
				Runtime.Assert(operand.mNodeID != 0, "Glue operand not ready?");
				operand.mNodeID = 0;
				ScheduleNode(operand);
				continue;
			}
			// Glue operand is already scheduled.
			if (operand == glue)
				continue;
			// Users of glues are counted against the glued users.
			if (mGlued.TryGetValue(operand, let user) && (user != node))
				operand = user;
			Runtime.Assert(operand.mNodeID > 0, "Predecessor over-released!");
			operand.mNodeID--;
			if (operand.mNodeID == 0)
				ScheduleNode(operand);
		}
	}

	static SDNode GetGluedUser(SDNode node)
	{
		for (let use in node.Uses)
		{
			if (use.mValue.Type == MVT.Glue)
				return use.mUser;
		}
		return null;
	}

	protected override void Schedule()
	{
		mNodes.Clear();
		mGlued.Clear();
		let glues = scope List<SDNode>();
		for (var node = mDAG.FirstNode; node != null; node = node.mNextNode)
		{
			// Use NodeId to record the number of users.
			node.mNodeID = (.)node.UseCount;
			let last = node.NumValues - 1;
			if ((last < 0) || (node.GetType(last) != MVT.Glue) || !node.HasAnyUseOfValue(last))
				continue;
			// For now, only look at glued nodes.
			var user = GetGluedUser(node);
			while (GetGluedUser(user) != null)
				user = GetGluedUser(user);
			glues.Add(node);
			mGlued[node] = user;
		}
		for (let glue in glues)
		{
			let user = mGlued[glue];
			let immediateUser = GetGluedUser(glue);
			var degree = glue.mNodeID;
			// Glue user must be scheduled together with the glue operand. So other users of the glue operand must be treated as its users.
			for (let other in glue.Users)
			{
				if (other == immediateUser)
					degree--;
			}
			user.mNodeID += degree;
			glue.mNodeID = 1;
		}
		ScheduleNode(mDAG.Root.mNode);
	}

	public override void EmitSchedule(MachineInstr insertPos)
	{
		let emitter = scope InstrEmitter(mDAG.mTLI, mBlock, insertPos);
		for (int i = mNodes.Count - 1; i >= 0; i--)
		{
			let node = mNodes[i];
			emitter.EmitNode(node, false, false);
			// Emit any debug values associated with the node.
			if (!node.HasDebugValue)
				continue;
			for (let value in mDAG.mDbgInfo.ValuesOf(node))
			{
				if (!value.mIsEmitted)
					mBlock.Insert(emitter.EmitDbgValue(value), emitter.mInsertPos);
			}
		}
	}
}
