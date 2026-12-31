// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/ScheduleDAGRRList.cpp, for the kinds of queues that watch the pressure on registers
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

extension RegReductionQueue
{
	/// How far instructions may move away from the critical path.
	const int32 cMaxReorderWindow = 6;

	TargetInstrInfo InstrInfo => mSchedule.mTII;
	TargetLowering Lowering => mSchedule.mDAG.mTLI;

	/// The class that stands for all that share registers with those of the type, and how many of them a value needs.
	(int regClass, int cost) GetCost(MVT type)
	{
		let (regClass, cost) = Lowering.FindRepresentativeClass(type);
		return (regClass.mID, cost);
	}

	/// The same for a definition, whose type may tell nothing.
	(int regClass, int cost) GetCost(SDNode node, int index, MVT type)
	{
		if (type != .Untyped)
			return GetCost(type);
		// These values can only come from the expansion of custom DAG-to-DAG patterns.
		if (!node.IsMachineOpcode && (node.mOpcode == ISD.CopyFromReg))
			return (mSchedule.mMF.mRegInfo.GetClass(((RegisterSDNode)node[1].mNode).mRegister).mID, 1);
		if (node.MachineOpcode == TargetOpcode.REG_SEQUENCE)
			return ((.)node.GetConstantOperand(0), 1);
		return (InstrInfo.GetRegClass(InstrInfo.Get(node.MachineOpcode), index).mID, 1);
	}

	bool IsHigh(int regClass) => mPressure[regClass] >= mLimits[regClass];

	/// Whether scheduling the unit makes more registers live than there are.
	bool HasHighPressure(SUnit unit)
	{
		for (let pred in unit.mPreds)
		{
			// NumRegDefsLeft is zero when enough uses of this node have been scheduled to cover the number of registers defined (they are all live).
			if (pred.IsCtrl || (pred.mUnit.mNumRegDefsLeft == 0))
				continue;
			for (let def in mSchedule.RegDefs(pred.mUnit))
			{
				let (regClass, cost) = GetCost(def.node, def.index, def.type);
				if (mPressure[regClass] + cost >= mLimits[regClass])
					return true;
			}
		}
		return false;
	}

	/// Compute the register pressure contribution by this instruction by count up for uses that are not live and down for defs. Only count register classes
	/// that are already under high pressure. As a side effect, compute the number of uses of registers that are already live.
	int GetPressureDiff(SUnit unit)
	{
		int result = 0;
		for (let pred in unit.mPreds)
		{
			if (pred.IsCtrl || (pred.mUnit.mNumRegDefsLeft == 0))
				continue;
			for (let def in mSchedule.RegDefs(pred.mUnit))
			{
				if (IsHigh(GetCost(def.type).regClass))
					result++;
			}
		}
		let node = unit.mNode;
		if ((node == null) || !node.IsMachineOpcode || (unit.mNumSuccs == 0))
			return result;
		for (int i < InstrInfo.Get(node.MachineOpcode).mNumDefs)
		{
			if (node.HasAnyUseOfValue(i) && IsHigh(GetCost(node.GetSimpleType(i)).regClass))
				result--;
		}
		return result;
	}

	public override void ScheduledNode(SUnit unit)
	{
		if ((mPressure == null) || (unit.mNode == null))
			return;
		for (let pred in unit.mPreds)
		{
			// NumRegDefsLeft is zero when enough uses of this node have been scheduled to cover the number of registers defined (they are all live).
			if (pred.IsCtrl || (pred.mUnit.mNumRegDefsLeft == 0))
				continue;
			// FIXME: The ScheduleDAG currently loses information about which of a node's values is consumed by each dependence. Consequently, if the node
			// defines multiple register classes, we don't know which to pressurize here. Instead the following loop consumes the register defs in an
			// arbitrary order. At least it handles the common case of clustered loads to the same class. For precise liveness, each SDep needs to indicate
			// the result number. But that tightly couples the ScheduleDAG with the SelectionDAG making updates tricky. A simpler hack would be to attach a
			// value type or register class to SDep.
			//
			// The most important aspect of register tracking is balancing the increase here with the reduction further below. Note that this SU may use
			// multiple defs in PredSU. The can't be determined here, but we've already compensated by reducing NumRegDefsLeft in PredSU during
			// ScheduleDAGSDNodes::AddSchedEdges.
			pred.mUnit.mNumRegDefsLeft--;
			var skipped = pred.mUnit.mNumRegDefsLeft;
			for (let def in mSchedule.RegDefs(pred.mUnit))
			{
				if (skipped-- != 0)
					continue;
				let (regClass, cost) = GetCost(def.node, def.index, def.type);
				mPressure[regClass] += cost;
				break;
			}
		}

		// We should have this assert, but there may be dead SDNodes that never materialize as SUnits, so they don't appear to generate liveness.
		var skipped = unit.mNumRegDefsLeft;
		for (let def in mSchedule.RegDefs(unit))
		{
			if (skipped-- > 0)
				continue;
			let (regClass, cost) = GetCost(def.node, def.index, def.type);
			// Register pressure tracking is imprecise. This can happen. But we try hard not to let it happen because it likely results in poor scheduling.
			mPressure[regClass] = Math.Max(mPressure[regClass] - cost, 0);
		}
	}

	static bool IsSubregisterCopy(int opcode) =>
		(opcode == TargetOpcode.EXTRACT_SUBREG) || (opcode == TargetOpcode.INSERT_SUBREG) || (opcode == TargetOpcode.SUBREG_TO_REG);

	public override void UnscheduledNode(SUnit unit)
	{
		let node = unit.mNode;
		if ((mPressure == null) || (node == null))
			return;
		if (!node.IsMachineOpcode)
		{
			if (node.mOpcode != ISD.CopyToReg)
				return;
		}
		else if (IsSubregisterCopy(node.MachineOpcode) || (node.MachineOpcode == TargetOpcode.REG_SEQUENCE) || (node.MachineOpcode == TargetOpcode.IMPLICIT_DEF))
			return;
		void Raise(MVT type)
		{
			let (regClass, cost) = GetCost(type);
			mPressure[regClass] += cost;
		}
		for (let pred in unit.mPreds)
		{
			// NumSuccsLeft counts all deps. Don't compare it with NumSuccs which only counts data deps.
			if (pred.IsCtrl || (pred.mUnit.mNumSuccsLeft != pred.mUnit.mSuccs.Count))
				continue;
			let source = pred.mUnit.mNode;
			if (!source.IsMachineOpcode)
			{
				if (source.mOpcode == ISD.CopyFromReg)
					Raise(source.GetSimpleType(0));
				continue;
			}
			let opcode = source.MachineOpcode;
			if (opcode == TargetOpcode.IMPLICIT_DEF)
				continue;
			if (IsSubregisterCopy(opcode))
			{
				Raise(source.GetSimpleType(0));
				continue;
			}
			if (opcode == TargetOpcode.REG_SEQUENCE)
			{
				mPressure[(int)source.GetConstantOperand(0)]++;
				continue;
			}
			for (int i < InstrInfo.Get(opcode).mNumDefs)
			{
				if (!source.HasAnyUseOfValue(i))
					continue;
				let (regClass, cost) = GetCost(source.GetSimpleType(i));
				// Register pressure tracking is imprecise. This can happen.
				mPressure[regClass] = Math.Max(mPressure[regClass] - cost, 0);
			}
		}

		// Check for isMachineOpcode() as PrescheduleNodesWithMultipleUses() may transfer data dependencies to CopyToReg.
		if ((unit.mNumSuccs == 0) || !node.IsMachineOpcode)
			return;
		for (int i = InstrInfo.Get(node.MachineOpcode).mNumDefs; i < node.NumValues; i++)
		{
			let type = node.GetSimpleType(i);
			if ((type != .Glue) && (type != .Other) && node.HasAnyUseOfValue(i))
				Raise(type);
		}
	}

	/// Whether the second unit is better in a balance of latency and pressure.
	bool CompareHybrid(SUnit left, SUnit right)
	{
		// No way to compute latency of calls.
		if (left.mIsCall || right.mIsCall)
			return CompareRegisters(left, right);
		// Avoid causing spills. If register pressure is high, schedule for register pressure reduction.
		let isLeftHigh = HasHighPressure(left);
		let isRightHigh = HasHighPressure(right);
		if (isLeftHigh != isRightHigh)
			return isLeftHigh;
		if (!isLeftHigh)
		{
			let result = CompareLatency(left, right, true);
			if (result != 0)
				return result > 0;
		}
		return CompareRegisters(left, right);
	}

	static bool CanEnableCoalescing(SUnit unit)
	{
		let opcode = (unit.mNode != null) ? unit.mNode.mOpcode : 0;
		// CopyToReg should be close to its uses to facilitate coalescing and avoid spilling.
		if ((opcode == ISD.TokenFactor) || (opcode == ISD.CopyToReg))
			return true;
		// If SU does not have a register def, schedule it close to its uses because it does not lengthen any live ranges.
		return (unit.mNumPreds == 0) && (unit.mNumSuccs != 0);
	}

	/// Whether the second unit is better in a balance of parallel instructions and pressure.
	/// Upstream has more rules here, which are off unless an option turns them on.
	bool CompareParallel(SUnit left, SUnit right)
	{
		// No way to compute latency of calls.
		if (left.mIsCall || right.mIsCall)
			return CompareRegisters(left, right);
		let leftDiff = GetPressureDiff(left);
		let rightDiff = GetPressureDiff(right);
		if (leftDiff != rightDiff)
			return leftDiff > rightDiff;
		if (leftDiff > 0)
		{
			let isLeftFree = CanEnableCoalescing(left);
			if (isLeftFree != CanEnableCoalescing(right))
				return !isLeftFree;
		}
		if (Math.Abs(left.Depth - right.Depth) > cMaxReorderWindow)
			return left.Depth < right.Depth;
		if (Math.Abs(left.Height - right.Height) > cMaxReorderWindow)
			return left.Height > right.Height;
		return CompareRegisters(left, right);
	}

	static RegisterMaskSDNode GetRegisterMask(SDNode node)
	{
		for (let operand in node.Operands)
		{
			if (let mask = operand.mNode as RegisterMaskSDNode)
				return mask;
		}
		return null;
	}

	/// Whether the unit would clobber physical registers that the successor defines.
	bool CanClobberPhysRegDefs(SUnit successor, SUnit unit)
	{
		let node = successor.mNode;
		let desc = InstrInfo.Get(node.MachineOpcode);
		for (var other = unit.mNode; other != null; other = other.GluedNode)
		{
			if (!other.IsMachineOpcode)
				continue;
			let clobbered = InstrInfo.Get(other.MachineOpcode).mImplicitDefs;
			let mask = GetRegisterMask(other);
			for (int i = desc.mNumDefs; i < node.NumValues; i++)
			{
				let type = node.GetSimpleType(i);
				if ((type == .Glue) || (type == .Other) || !node.HasAnyUseOfValue(i))
					continue;
				let register = desc.mImplicitDefs[i - desc.mNumDefs];
				if ((mask != null) && MachineOperand.Clobbers(mask.mMask, register))
					return true;
				for (let def in clobbered)
				{
					if (mSchedule.mTRI.RegsOverlap(register, def))
						return true;
				}
			}
		}
		return false;
	}

	/// The unit whose value the given one uses, if it is better to make it right in front of that. Or null.
	SUnit GetPrescheduledPred(SUnit unit)
	{
		// For now, only look at nodes with no data successors, such as stores. These are especially important, due to the heuristics in getNodePriority for
		// nodes with no data successors. And one data predecessor.
		if ((unit.mNumSuccs != 0) || (unit.mNumPreds != 1))
			return null;
		bool IsVirtualCopy(int32 opcode) => (unit.mNode != null) && (unit.mNode.mOpcode == opcode) && ((RegisterSDNode)unit.mNode[1].mNode).mRegister.IsVirtual;
		// Avoid prescheduling copies to virtual registers, which don't behave like other nodes from the perspective of scheduling heuristics.
		if (IsVirtualCopy(ISD.CopyToReg))
			return null;
		// If there is a frame setup, the unit is an argument of a call that must stay behind it.
		SUnit source = null;
		for (let pred in unit.mPreds)
		{
			let node = pred.mUnit.mNode;
			if (!pred.IsCtrl)
				source = source ?? pred.mUnit;
			else if ((node != null) && node.IsMachineOpcode && (node.MachineOpcode == InstrInfo.mCallFrameSetupOpcode))
				return null;
		}
		// Don't rewrite edges that carry physregs, because that requires additional support infrastructure. Short-circuit the case where SU is PredSU's only
		// data successor. Avoid prescheduling to copies from virtual registers.
		if (source.mHasPhysRegDefs || (source.mNumSuccs == 1) || IsVirtualCopy(ISD.CopyFromReg))
			return null;
		// Perform checks on the successors of PredSU.
		for (let succ in source.mSuccs)
		{
			let other = succ.mUnit;
			if (other == unit)
				continue;
			// If PredSU has another successor with no data successors, for now don't attempt to choose either over the other.
			if (other.mNumSuccs == 0)
				return null;
			// Don't break physical register dependencies.
			if (unit.mHasPhysRegClobbers && other.mHasPhysRegDefs && CanClobberPhysRegDefs(other, unit))
				return null;
			// Don't introduce graph cycles.
			if (mSchedule.IsReachable(unit, other))
				return null;
		}
		return source;
	}

	/// Nodes with multiple uses are not handled as well as we might like by bottom-up register pressure scheduling. This attempts to put a store right behind
	/// what makes its value, by making the other users of the value depend on it.
	///
	/// This solves cases where a store of a value with other uses would be scheduled too late, so that the value has to stay in a register:
	///
	///     \  |            |
	///      \ |            |
	///       op    ->      op
	///      /  \           |
	///  store  user       store
	///                      |
	///                     user
	void PrescheduleNodesWithMultipleUses()
	{
		for (let unit in mUnits)
		{
			let source = GetPrescheduledPred(unit);
			if (source == null)
				continue;
			// Ok, the transformation is safe and the heuristics suggest it is profitable. Update the graph.
			for (int i = 0; i < source.mSuccs.Count; i++)
			{
				var edge = source.mSuccs[i];
				let succ = edge.mUnit;
				if (succ == unit)
					continue;
				edge.mUnit = source;
				succ.RemovePred(edge);
				mSchedule.AddPredQueued(unit, edge);
				edge.mUnit = unit;
				mSchedule.AddPredQueued(succ, edge);
				i--;
			}
		}
	}
}
