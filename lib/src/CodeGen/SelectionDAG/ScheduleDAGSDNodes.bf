// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/ScheduleDAGSDNodes.h and ScheduleDAGSDNodes.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Puts the nodes of a selected SelectionDAG into an order and makes machine instructions of them.
/// The units are nodes together with those that are glued to them. There are no itineraries, as X86 has none.
abstract class ScheduleDAGSDNodes : ScheduleDAG
{
	/// Rough number of cycles for instructions with a long latency.
	const int32 cHighLatencyCycles = 10;

	public MachineBasicBlock mBlock;
	/// DAG of the current basic block
	public SelectionDAG mDAG;
	/// The schedule. Null SUnit*'s represent noop instructions.
	public List<SUnit> mSequence = new .() ~ delete _;

	public this(MachineFunction func) : base(func)
	{
	}

	/// Order nodes according to selected style, filling in the Sequence member.
	protected abstract void Schedule();
	/// Whether all instructions take one cycle.
	protected virtual bool ForceUnitLatencies => false;

	public void Run(SelectionDAG dag, MachineBasicBlock block)
	{
		mBlock = block;
		mDAG = dag;
		ClearDAG();
		mSequence.Clear();
		Schedule();
	}

	/// Whether the node is a passive scheduling dependency that is not scheduled itself, e.g. a constant.
	public static bool IsPassiveNode(SDNode node) => (node is ConstantSDNode) || (node is ConstantFPSDNode) || (node is RegisterSDNode) ||
		(node is RegisterMaskSDNode) || (node is GlobalAddressSDNode) || (node is BasicBlockSDNode) || (node is FrameIndexSDNode) ||
		(node is ConstantPoolSDNode) || (node is TargetIndexSDNode) || (node is JumpTableSDNode) || (node is ExternalSymbolSDNode) ||
		(node is MCSymbolSDNode) || (node is BlockAddressSDNode) || (node.mOpcode == ISD.EntryToken) || (node is MDNodeSDNode);

	public SUnit NewSUnit(SDNode node)
	{
		let unit = new SUnit(node, mUnits.Count);
		mUnits.Add(unit);
		unit.mOrigNode = unit;
		if ((node != null) && !(node.IsMachineOpcode && (node.MachineOpcode == TargetOpcode.IMPLICIT_DEF)))
			unit.mSchedulingPref = mDAG.mTLI.GetSchedulingPreference(node);
		return unit;
	}

	/// A new unit for the same nodes, without edges.
	public SUnit Clone(SUnit old)
	{
		let unit = NewSUnit(old.mNode);
		unit.mOrigNode = old.mOrigNode;
		unit.mLatency = old.mLatency;
		unit.mIsVRegCycle = old.mIsVRegCycle;
		unit.mIsCall = old.mIsCall;
		unit.mIsCallOp = old.mIsCallOp;
		unit.mIsTwoAddress = old.mIsTwoAddress;
		unit.mIsCommutable = old.mIsCommutable;
		unit.mHasPhysRegDefs = old.mHasPhysRegDefs;
		unit.mHasPhysRegClobbers = old.mHasPhysRegClobbers;
		unit.mIsScheduleHigh = old.mIsScheduleHigh;
		unit.mIsScheduleLow = old.mIsScheduleLow;
		unit.mSchedulingPref = old.mSchedulingPref;
		old.mIsCloned = true;
		return unit;
	}

	/// Check if the dependency between def and use of a specified operand is a physical register dependency. If so, returns the
	/// register and the cost of copying the register, which is negative if that is hardly possible.
	(MCRegister register, int cost) CheckForPhysRegDependency(SDNode def, SDNode user, int operandNo)
	{
		if ((operandNo != 2) || (user.mOpcode != ISD.CopyToReg))
			return (0, 1);
		let register = ((RegisterSDNode)user[1].mNode).mRegister;
		if (register.IsVirtual)
			return (0, 1);
		let resNo = user[2].mResNo;
		bool isDependent = false;
		if ((def.mOpcode == ISD.CopyFromReg) && (((RegisterSDNode)def[1].mNode).mRegister == register))
			isDependent = true;
		else if (def.IsMachineOpcode)
		{
			let desc = mTII.Get(def.MachineOpcode);
			isDependent = (resNo >= desc.mNumDefs) && HasImplicitDef(desc, register.Physical);
		}
		if (!isDependent)
			return (0, 1);
		return (register.Physical, mTRI.GetMinimalClass(register.Physical, def.GetSimpleType(resNo)).mCopyCost);
	}

	bool HasImplicitDef(MCInstrDesc desc, MCRegister register)
	{
		for (let def in desc.mImplicitDefs)
		{
			if ((def == register) || mTRI.IsSubRegister(def, register))
				return true;
		}
		return false;
	}

	/// Whether an operand of the instruction has to be the same register as a result.
	protected static bool HasTiedInput(MCInstrDesc desc)
	{
		for (int i < desc.NumOperands)
		{
			if (desc.GetTiedTo(i) != -1)
				return true;
		}
		return false;
	}

	// Loads that belong together

	void CloneNodeWithValues(SDNode node, Span<EVT> types, SDValue extraOperand = default)
	{
		let operands = scope List<SDValue>();
		for (let operand in node.Operands)
			operands.Add(operand);
		if (extraOperand.IsValid)
			operands.Add(extraOperand);
		let memory = node.mMemOperands;
		mDAG.MorphNodeTo(node, node.mOpcode, mDAG.GetVTList(types), operands);
		node.mMemOperands = memory;
	}

	bool AddGlue(SDNode node, SDValue glue, bool withResult)
	{
		// Don't add glue from a node to itself.
		if (glue.mNode == node)
			return false;
		// Don't add a glue operand to something that already uses glue.
		if (glue.IsValid && (node[node.NumOperands - 1].Type == MVT.Glue))
			return false;
		// Don't add glue to something that already has a glue value.
		if (node.GetType(node.NumValues - 1) == MVT.Glue)
			return false;
		let types = scope List<EVT>();
		for (int i < node.NumValues)
			types.Add(node.GetType(i));
		if (withResult)
			types.Add(MVT.Glue);
		CloneNodeWithValues(node, types, glue);
		return true;
	}

	/// Cleanup after unsuccessful AddGlue. Use the standard method of morphing the node even though simply shrinking the value list is
	/// sufficient.
	void RemoveUnusedGlue(SDNode node)
	{
		let types = scope List<EVT>();
		for (int i < node.NumValues - 1)
			types.Add(node.GetType(i));
		CloneNodeWithValues(node, types);
	}

	/// Force nearby loads together by "gluing" them.
	/// This function finds loads of the same base and different offsets. If the offsets are not far apart (target specific), it add MVT.Glue
	/// inputs and outputs to ensure they are scheduled together and in order. This optimization may benefit some targets by improving cache
	/// locality.
	void ClusterNeighboringLoads(SDNode node)
	{
		if ((node.NumOperands == 0) || (node[node.NumOperands - 1].Type != MVT.Other))
			return;
		let chain = node[node.NumOperands - 1];
		// Skip any load instruction that has a tied input. There may be an additional
		// dependency requiring a different order than by increasing offsets, and the
		// added glue may introduce a cycle.
		if (HasTiedInput(mTII.Get(node.MachineOpcode)))
			return;

		// Look for other loads of the same chain. Find loads that are loading from
		// the same base pointer and different offsets.
		let visited = scope HashSet<SDNode>();
		let offsets = scope List<int64>();
		let offsetToNode = scope Dictionary<int64, SDNode>();
		bool isCluster = false;
		var baseNode = node;
		// This algorithm requires a reasonably low use count before finding a match
		// to avoid uselessly blowing up compile time in large blocks.
		int useCount = 0;
		for (var use = chain.mNode.mUses; (use != null) && (useCount < 100); use = use.mNext, useCount++)
		{
			if (use.ResNo != chain.mResNo)
				continue;
			let user = use.mUser;
			if ((user == node) || !visited.Add(user))
				continue;
			// FIXME: Should be ok if they addresses are identical. But earlier
			// optimizations really should have eliminated one of the loads.
			if (!mTII.AreLoadsFromSameBasePtr(baseNode, user, let offset1, let offset2) || (offset1 == offset2) ||
				HasTiedInput(mTII.Get(user.MachineOpcode)))
				continue;
			if (offsetToNode.TryAdd(offset1, baseNode))
				offsets.Add(offset1);
			offsetToNode.TryAdd(offset2, user);
			offsets.Add(offset2);
			if (offset2 < offset1)
				baseNode = user;
			isCluster = true;
			// Reset UseCount to allow more matches.
			useCount = 0;
		}
		if (!isCluster)
			return;

		// Sort them in increasing order.
		offsets.Sort();

		// Check if the loads are close enough.
		let loads = scope List<SDNode>();
		let baseOffset = offsets[0];
		let baseLoad = offsetToNode[baseOffset];
		loads.Add(baseLoad);
		for (int i = 1; i < offsets.Count; i++)
		{
			let load = offsetToNode[offsets[i]];
			// Stop right here. Ignore loads that are further away.
			if (!mTII.ShouldScheduleLoadsNear(baseLoad, load, baseOffset, offsets[i], loads.Count - 1))
				break;
			loads.Add(load);
		}
		if (loads.Count == 1)
			return;

		// Cluster loads by adding MVT::Glue outputs and inputs. This also
		// ensure they are scheduled in order of increasing addresses.
		SDValue glue = default;
		if (AddGlue(loads[0], glue, true))
			glue = .(loads[0], loads[0].NumValues - 1);
		for (int i = 1; i < loads.Count; i++)
		{
			let load = loads[i];
			let isLast = i == loads.Count - 1;
			// If AddGlue fails, we could leave an unsused glue value. This should not
			// cause any
			if (AddGlue(load, glue, !isLast))
			{
				if (!isLast)
					glue = .(load, load.NumValues - 1);
			}
			else if (isLast && glue.IsValid)
				RemoveUnusedGlue(glue.mNode);
		}
	}

	/// Cluster certain nodes which should be scheduled together.
	void ClusterNodes()
	{
		for (var node = mDAG.FirstNode; node != null; node = node.mNextNode)
		{
			if (node.IsMachineOpcode && mTII.Get(node.MachineOpcode).MayLoad)
				ClusterNeighboringLoads(node);
		}
	}

	// The graph

	bool IsCallNode(SDNode node) => node.IsMachineOpcode && mTII.Get(node.MachineOpcode).IsCall;

	void BuildSchedUnits()
	{
		// During scheduling, the NodeId field of SDNode is used to map SDNodes
		// to their associated SUnits by holding SUnits table indices. A value
		// of -1 means the SDNode does not yet have an associated SUnit.
		for (var node = mDAG.FirstNode; node != null; node = node.mNextNode)
			node.mNodeID = -1;

		// Add all nodes in depth first order.
		let worklist = scope List<SDNode>();
		let visited = scope HashSet<SDNode>();
		worklist.Add(mDAG.Root.mNode);
		visited.Add(mDAG.Root.mNode);
		let calls = scope List<SUnit>();
		while (!worklist.IsEmpty)
		{
			let first = worklist.PopBack();
			// Add all operands to the worklist unless they've already been added.
			for (let operand in first.Operands)
			{
				if (visited.Add(operand.mNode))
					worklist.Add(operand.mNode);
			}
			// Leaf node, e.g. a TargetImmediate, or a node that has already been processed.
			if (IsPassiveNode(first) || (first.mNodeID != -1))
				continue;

			let unit = NewSUnit(first);
			// See if anything is glued to this node, if so, add them to glued
			// nodes.  Nodes can have at most one glue input and one glue output.  Glue
			// is required to be the last operand and result of a node.

			// Scan up to find glued preds.
			for (var node = first.GluedNode; node != null; node = node.GluedNode)
			{
				Runtime.Assert(node.mNodeID == -1, "Node already inserted!");
				node.mNodeID = unit.mNodeNum;
				if (IsCallNode(node))
					unit.mIsCall = true;
			}
			// Scan down to find any glued succs.
			var last = first;
			while (last.GetType(last.NumValues - 1) == MVT.Glue)
			{
				// There are either zero or one users of the Glue result.
				let user = last.GluedUser;
				if (user == null)
					break;
				Runtime.Assert(last.mNodeID == -1, "Node already inserted!");
				last.mNodeID = unit.mNodeNum;
				last = user;
				if (IsCallNode(last))
					unit.mIsCall = true;
			}
			if (unit.mIsCall)
				calls.Add(unit);

			// Schedule zero-latency TokenFactor below any nodes that may increase the
			// schedule height. Otherwise, ancestors of the TokenFactor may appear to
			// have false stalls.
			if (first.mOpcode == ISD.TokenFactor)
				unit.mIsScheduleLow = true;

			// If there are glue operands involved, N is now the bottom-most node
			// of the sequence of nodes that are glued together.
			// Update the SUnit.
			unit.mNode = last;
			Runtime.Assert(last.mNodeID == -1, "Node already inserted!");
			last.mNodeID = unit.mNodeNum;

			// Compute NumRegDefsLeft. This must be done before AddSchedEdges.
			for (let def in RegDefs(unit))
				unit.mNumRegDefsLeft++;
			ComputeLatency(unit);
		}

		// Find all call operands.
		while (!calls.IsEmpty)
		{
			for (var node = calls.PopBack().mNode; node != null; node = node.GluedNode)
			{
				if (node.mOpcode != ISD.CopyToReg)
					continue;
				let source = node[2].mNode;
				if (!IsPassiveNode(source))
					mUnits[source.mNodeID].mIsCallOp = true;
			}
		}
	}

	void AddSchedEdges()
	{
		for (let unit in mUnits)
		{
			let main = unit.mNode;
			if (main.IsMachineOpcode)
			{
				let desc = mTII.Get(main.MachineOpcode);
				if (HasTiedInput(desc))
					unit.mIsTwoAddress = true;
				if (desc.IsCommutable)
					unit.mIsCommutable = true;
			}

			// Find all predecessors and successors of the group.
			for (var node = main; node != null; node = node.GluedNode)
			{
				if (node.IsMachineOpcode && !mTII.Get(node.MachineOpcode).mImplicitDefs.IsEmpty)
				{
					unit.mHasPhysRegClobbers = true;
					int used = InstrEmitter.CountResults(node);
					// Skip over unused values at the end.
					while ((used != 0) && !node.HasAnyUseOfValue(used - 1))
						used--;
					if (used > mTII.Get(node.MachineOpcode).mNumDefs)
						unit.mHasPhysRegDefs = true;
				}

				for (int i < node.NumOperands)
				{
					let operand = node[i].mNode;
					if (IsPassiveNode(operand))
						continue;
					let other = mUnits[operand.mNodeID];
					// In the same group.
					if (other == unit)
						continue;
					let type = node[i].Type;
					Runtime.Assert(type != MVT.Glue, "Glued nodes should be in same sunit!");
					let isChain = type == MVT.Other;

					// Determine if this is a physical register dependency.
					var (register, cost) = CheckForPhysRegDependency(operand, node, i);
					// FIXME: See ScheduleDAGSDNodes::EmitCopyFromReg. For now, scheduler
					// emits a copy from the physical register to a virtual register unless
					// it requires a cross class copy (cost < 0). That means we are only
					// treating "expensive to copy" register dependency as physical register
					// dependency. This may change in the future though.
					if (cost >= 0)
						register = 0;

					// If this is a ctrl dep, latency is 1.
					int32 latency = isChain ? 1 : other.mLatency;
					// Special-case TokenFactor chains as zero-latency.
					if (isChain && (operand.mOpcode == ISD.TokenFactor))
						latency = 0;
					var dep = isChain ? SDep(other, SDep.OrderKind.Barrier) : SDep(other, .Data, Register(register));
					dep.mLatency = latency;

					if (!unit.AddPred(dep) && !dep.IsCtrl && (other.mNumRegDefsLeft > 1))
					{
						// Multiple register uses are combined in the same SUnit. For example,
						// we could have a set of glued nodes with all their defs consumed by
						// another set of glued nodes. Register pressure tracking sees this as
						// a single use, so to keep pressure balanced we reduce the defs.
						//
						// We can't tell (without more book-keeping) if this results from
						// glued nodes or duplicate operands. As long as we don't reduce
						// NumRegDefsLeft to zero, we handle the common cases well.
						other.mNumRegDefsLeft--;
					}
				}
			}
		}
	}

	/// Build the SUnit graph from the selection dag that we are input.  This SUnit graph is similar to the SelectionDAG, but
	/// excludes nodes that aren't interesting to scheduling, and represents glued together nodes with a single SUnit.
	public void BuildSchedGraph()
	{
		// Cluster certain nodes which should be scheduled together.
		ClusterNodes();
		// Populate the SUnits array.
		BuildSchedUnits();
		// Compute all the scheduling dependencies between nodes.
		AddSchedEdges();
	}

	/// The values that a unit defines in registers and that have a use.
	public struct RegDefEnumerator : IEnumerator<(SDNode node, int index, MVT type)>
	{
		readonly TargetInstrInfo mTII;
		SDNode mNode;
		int mIndex = 0;

		public this(TargetInstrInfo instrInfo, SUnit unit)
		{
			mTII = instrInfo;
			mNode = unit.mNode;
		}

		int NumDefs
		{
			get
			{
				if (!mNode.IsMachineOpcode)
					return (mNode.mOpcode == ISD.CopyFromReg) ? 1 : 0;
				let opcode = mNode.MachineOpcode;
				// No register need be allocated for this.
				if (opcode == TargetOpcode.IMPLICIT_DEF)
					return 0;
				// PATCHPOINT is defined to have one result, but it might really have none
				// if we're not using CallingConv::AnyReg. Don't mistake the chain for a
				// real definition.
				if ((opcode == TargetOpcode.PATCHPOINT) && (mNode.GetType(0) == MVT.Other))
					return 0;
				// Some instructions define regs that are not represented in the selection DAG
				// (e.g. unused flags). See tMOVi8. Make sure we don't access past NumValues.
				return Math.Min(mNode.NumValues, (int)mTII.Get(opcode).mNumDefs);
			}
		}

		public Self GetEnumerator() => this;

		public Result<(SDNode node, int index, MVT type)> GetNext() mut
		{
			// Visit all glued nodes.
			while (mNode != null)
			{
				let count = NumDefs;
				while (mIndex < count)
				{
					let index = mIndex++;
					if (mNode.HasAnyUseOfValue(index))
						return .Ok((mNode, index, mNode.GetSimpleType(index)));
				}
				mNode = mNode.GluedNode;
				mIndex = 0;
			}
			return .Err;
		}
	}

	public RegDefEnumerator RegDefs(SUnit unit) => .(mTII, unit);

	protected virtual void ComputeLatency(SUnit unit)
	{
		let node = unit.mNode;
		// TokenFactor operands are considered zero latency, and some schedulers
		// (e.g. Top-Down list) may rely on the fact that operand latency is nonzero
		// whenever node latency is nonzero.
		if ((node != null) && (node.mOpcode == ISD.TokenFactor))
			unit.mLatency = 0;
		else if (!ForceUnitLatencies && (node != null) && node.IsMachineOpcode && mTII.IsHighLatencyDef(node.MachineOpcode))
			unit.mLatency = cHighLatencyCycles;
		else
			unit.mLatency = 1;
	}

	/// Verify that all SUnits were scheduled and that their state is consistent with the nodes listed in Sequence.
	public void VerifyScheduledSequence(bool isBottomUp)
	{
		let expected = VerifyScheduledDAG(isBottomUp);
		int count = 0;
		for (let unit in mSequence)
		{
			if (unit != null)
				count++;
		}
		Runtime.Assert(count == expected, "The number of nodes scheduled doesn't match the expected number!");
	}

	/// The type of the physical register definition of the specified node.
	protected MVT GetPhysicalRegisterVT(SDNode node, int register)
	{
		int result;
		if (node.mOpcode == ISD.CopyFromReg)
		{
			// CopyFromReg has: "chain, Val, glue" so operand 1 gives the type.
			result = 1;
		}
		else
		{
			let desc = mTII.Get(node.MachineOpcode);
			Runtime.Assert(!desc.mImplicitDefs.IsEmpty, "Physical reg def must be in implicit def list!");
			result = desc.mNumDefs;
			for (let def in desc.mImplicitDefs)
			{
				if (def == register)
					break;
				result++;
			}
		}
		return node.GetSimpleType(result);
	}

	/// Adds the physical registers that inline assembly writes or destroys.
	protected static void AssemblyDefs(SDNode node, List<MCRegister> registers)
	{
		int count = node.NumOperands;
		if (node[count - 1].Type == MVT.Glue)
			count--;
		for (int i = 4; i < count;)
		{
			let flag = InlineAsmFlag((int64)node.GetConstantOperand(i));
			let end = i + 1 + flag.mCount;
			if (flag.IsRegDef || (flag.mKind == .Clobber))
			{
				// Check for def of register or earlyclobber register.
				for (int j = i + 1; j < end; j++)
				{
					let register = ((RegisterSDNode)node[j].mNode).mRegister;
					if (register.IsPhysical)
						registers.Add(register.Physical);
				}
			}
			i = end;
		}
	}

	// Instructions

	void EmitPhysRegCopy(SUnit unit, Dictionary<SUnit, Register> registers, MachineInstr insertPos)
	{
		for (let pred in unit.mPreds)
		{
			// ignore chain preds
			if (pred.IsCtrl)
				continue;
			let copy = new MachineInstr(mTII.Get(TargetOpcode.COPY), true);
			if (pred.mUnit.mCopyDstRC != null)
			{
				// Copy to physical register.
				let source = registers[pred.mUnit];
				// Find the destination physical register.
				Register dest = .None;
				for (let succ in unit.mSuccs)
				{
					if (!succ.IsCtrl && succ.Register.IsValid)
					{
						dest = succ.Register;
						break;
					}
				}
				copy.Def(dest).Use(source);
			}
			else
			{
				// Copy from physical register.
				Runtime.Assert(pred.Register.IsValid, "Unknown physical register!");
				let dest = mRegInfo.CreateVirtual(unit.mCopyDstRC);
				let isNew = registers.TryAdd(unit, dest);
				Runtime.Assert(isNew, "Node emitted out of order - early");
				copy.Def(dest).Use(pred.Register);
			}
			mBlock.Insert(copy, insertPos);
			break;
		}
	}

	/// Makes the instructions of a node and gives the first one what goes along with the node. Returns this one, or null.
	MachineInstr EmitNode(InstrEmitter emitter, SDNode node, bool isClone, bool isCloned)
	{
		// Zero, one, or multiple instructions can be created when emitting a node.
		let before = mBlock.GetPrevious(emitter.mInsertPos);
		emitter.EmitNode(node, isClone, isCloned);
		let after = mBlock.GetPrevious(emitter.mInsertPos);
		// If the iterator did not change, no instructions were inserted.
		if (before == after)
			return null;
		let first = (before == null) ? mBlock.mFirst : before.NextBundle;
		let info = mDAG.GetExtraInfo(node);
		if (first.IsCandidateForAdditionalCallInfo())
		{
			if (info.mCalledGlobal != null)
				CodeGenError.Fatal("information about the callee of an import call is not supported");
			if (mMF.TargetMachine.mOptions.mEmitCallSiteInfo && (info.mCallSite != null))
				mMF.AddCallSite(first, info.mCallSite);
		}
		if (info.mNoMerge)
			first.SetFlag(.NoMerge);
		if (info.mPCSections != null)
			first.PCSections = info.mPCSections;
		if (info.mMMRA != null)
		{
			// Set MMRAs on _all_ added instructions.
			for (let inst in MachineBasicBlock.Range(first, emitter.mInsertPos))
				inst.MMRA = info.mMMRA;
		}
		if ((info.mHeapAllocSite != null) && first.IsCall)
			first.HeapAllocMarker = info.mHeapAllocSite;
		return first;
	}

	/// Emits the debug values that need a node.
	void ProcessDbgValues(InstrEmitter emitter, SDNode node, List<(int32 order, MachineInstr inst)> orders, int32 order)
	{
		if (!node.HasDebugValue)
			return;
		// Opportunistically insert immediate dbg_value uses, i.e. those with the same source order number as the node.
		search: for (let value in mDAG.mDbgInfo.ValuesOf(node))
		{
			if (value.mIsEmitted || ((order != 0) && (value.mOrder != order)))
				continue;
			// If the value has any VReg location operands which haven't been mapped then either that node is no longer available or we just haven't visited the node
			// yet. In the former case we should emit an undef dbg_value, but we can do it later. And for the latter we'll want to wait until all dependent nodes have
			// been visited.
			if (!value.mIsInvalidated)
			{
				for (let location in value.mLocations)
				{
					if ((location.mKind == .Node) && !emitter.HasRegister(location.mValue))
						continue search;
				}
			}
			let inst = emitter.EmitDbgValue(value);
			orders.Add((value.mOrder, inst));
			mBlock.Insert(inst, emitter.mInsertPos);
		}
	}

	/// Remembers the source order of a new instruction, to know where to put debug values.
	void ProcessSourceNode(InstrEmitter emitter, SDNode node, List<(int32 order, MachineInstr inst)> orders, HashSet<int32> seen, MachineInstr added)
	{
		let order = node.mIROrder;
		if ((order == 0) || seen.Contains(order))
		{
			// Process any valid SDDbgValues even if node does not have any order assigned.
			ProcessDbgValues(emitter, node, orders, 0);
			return;
		}
		// If a new instruction was generated for this Order number, record it. Otherwise, leave this order number unseen: we will either find later instructions
		// for it, or leave it unseen if there were no instructions at all.
		if (added != null)
		{
			seen.Add(order);
			orders.Add((order, added));
		}
		// Even if no instruction was generated, a Value may have become defined via earlier nodes. Try to process them now.
		ProcessDbgValues(emitter, node, orders, order);
	}

	/// Inserts all the dbg_values which have not already been inserted in source order sequence.
	void EmitRemainingDbgValues(InstrEmitter emitter, List<(int32 order, MachineInstr inst)> orders)
	{
		let info = mDAG.mDbgInfo;
		let blockBegin = mBlock.FirstNonPHI;
		// Sort the source order instructions and use the order to insert debug values.
		StableSort.Sort(orders, scope (a, b) => a.order <=> b.order);
		StableSort.Sort(info.mValues, scope (a, b) => a.mOrder <=> b.mOrder);
		int next = 0;
		int32 lastOrder = 0;
		for (let (order, inst) in orders)
		{
			// Insert all SDDbgValue's whose order(s) are before "order".
			for (; next < info.mValues.Count; next++)
			{
				let value = info.mValues[next];
				if ((value.mOrder < lastOrder) || (value.mOrder >= order))
					break;
				if (value.mIsEmitted)
					continue;
				// Insert to start of the BB (after PHIs), or at the instruction.
				mBlock.Insert(emitter.EmitDbgValue(value), (lastOrder == 0) ? blockBegin : inst);
			}
			lastOrder = order;
		}
		// Add trailing DbgValue's before the terminator. FIXME: May want to add some of them before one or more conditional branches?
		let trailing = scope List<MachineInstr>();
		for (; next < info.mValues.Count; next++)
		{
			if (!info.mValues[next].mIsEmitted)
				trailing.Add(emitter.EmitDbgValue(info.mValues[next]));
		}
		let terminator = mBlock.FirstTerminator;
		for (let inst in trailing)
			mBlock.Insert(inst, terminator);

		next = 0;
		lastOrder = 0;
		for (let (order, inst) in orders)
		{
			// Insert all SDDbgLabel's whose order(s) are before "order".
			for (; (next < info.mLabels.Count) && (info.mLabels[next].mOrder >= lastOrder) && (info.mLabels[next].mOrder < order); next++)
				mBlock.Insert(emitter.EmitDbgLabel(info.mLabels[next]), (lastOrder == 0) ? blockBegin : inst);
			if (next == info.mLabels.Count)
				break;
			lastOrder = order;
		}
	}

	/// Makes the instructions in the order of the schedule in front of the given one.
	public virtual void EmitSchedule(MachineInstr insertPos)
	{
		let emitter = scope InstrEmitter(mDAG.mTLI, mBlock, insertPos);
		let copyRegisters = scope Dictionary<SUnit, Register>();
		let glued = scope List<SDNode>();
		let hasDbg = !mDAG.mDbgInfo.IsEmpty;
		let orders = scope List<(int32 order, MachineInstr inst)>();
		let seen = scope HashSet<int32>();
		// If this is the first BB, emit byval parameter dbg_value's.
		if (hasDbg && (mBlock == mMF.FirstBlock))
		{
			for (let value in mDAG.mDbgInfo.mByValParameters)
			{
				mBlock.Insert(emitter.EmitDbgValue(value), insertPos);
				// We re-emit the dbg_value closer to its use, too, after instructions are emitted to the BB.
				value.mIsEmitted = false;
			}
		}
		for (let unit in mSequence)
		{
			if (unit == null)
				CodeGenError.Fatal("the scheduler asked for a noop, which is not supported");
			// For pre-regalloc scheduling, create instructions corresponding to the
			// SDNode and any glued SDNodes and append them to the block.
			if (unit.mNode == null)
			{
				EmitPhysRegCopy(unit, copyRegisters, insertPos);
				continue;
			}
			glued.Clear();
			for (var node = unit.mNode; node != null; node = node.GluedNode)
				glued.Add(node);
			while (!glued.IsEmpty)
			{
				let node = glued.PopBack();
				let added = EmitNode(emitter, node, unit.mOrigNode != unit, unit.mIsCloned);
				// Remember the source order of the inserted instruction.
				if (hasDbg)
					ProcessSourceNode(emitter, node, orders, seen, added);
			}
		}
		if (hasDbg)
			EmitRemainingDbgValues(emitter, orders);

		// In some cases, DBG_VALUEs might be inserted after the first terminator, which results in an invalid MBB. If that happens, move the DBG_VALUEs before the
		// first terminator.
		let terminator = mBlock.FirstTerminator;
		if (terminator == null)
			return;
		for (var inst = terminator.NextBundle; (inst != null) && (inst != insertPos);)
		{
			let following = inst.NextBundle;
			if (inst.IsDebugValue)
			{
				// The DBG_VALUE was referencing a value produced by a terminator. By moving the DBG_VALUE, the referenced value also needs invalidating.
				inst[0].ChangeTo(.Use(.None));
				mBlock.Remove(inst);
				mBlock.Insert(inst, terminator);
			}
			inst = following;
		}
	}
}
