// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineTraceMetrics.cpp
// Port of llvm/include/llvm/CodeGen/MachineTraceMetrics.h
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Finds for a block the path through the function that is likely to run with it, and tells when each instruction on it can start and must have started. The
/// path is the one with the fewest instructions, which does not leave loops. Only the strategy that is limited to one block is left out.
class MachineTraceMetrics
{
	const uint32 cInvalid = uint32.MaxValue;

	/// The last user or definition of a register unit.
	public struct UnitState
	{
		public uint32 mCycle;
		public MachineInstr mInst;
		public int mOperand;
	}
	public typealias Units = Dictionary<uint16, UnitState>;

	struct Dependency : this(MachineInstr mDef, int mDefOperand, int mUseOperand)
	{
	}

	struct LiveIn
	{
		/// Invalid if this is a register unit.
		public Register mRegister;
		public uint16 mUnit;
		public uint32 mHeight;
	}

	class BlockInfo
	{
		/// Without instructions that do not do anything. Not updated when a trace gets invalid.
		public uint32 mInstrCount = cInvalid;
		/// By resource: how long the block needs it, scaled.
		public uint32[] mCycles ~ delete _;

		public MachineBasicBlock mPred;
		public MachineBasicBlock mSucc;
		/// The number of the first block of the trace.
		public int mHead;
		/// How many instructions are above the block, and in or below it.
		public uint32 mInstrDepth = cInvalid;
		public uint32 mInstrHeight = cInvalid;
		/// The same for the resources.
		public uint32[] mDepths ~ delete _;
		public uint32[] mHeights ~ delete _;
		public bool mHasDepths;
		public bool mHasHeights;
		public uint32 mCriticalPath;
		public List<LiveIn> mLiveIns = new .() ~ delete _;

		public bool HasDepth => mInstrDepth != cInvalid;
		public bool HasHeight => mInstrHeight != cInvalid;

		public void InvalidateDepth()
		{
			mInstrDepth = cInvalid;
			mHasDepths = false;
		}

		public void InvalidateHeight()
		{
			mInstrHeight = cInvalid;
			mHasHeights = false;
		}

		/// Whether the block is on the trace above another one, or the same, and its instructions have depths.
		public bool IsUsefulDominator(BlockInfo other) =>
			HasDepth && other.HasDepth && (mHead == other.mHead) && mHasDepths && (mInstrDepth <= other.mInstrDepth);
	}

	/// The cycle an instruction can start in, and how long it takes from its start to the end of the trace.
	public struct InstrCycles
	{
		public uint32 mDepth;
		public uint32 mHeight;
	}

	public readonly TargetSchedModel mModel;
	readonly MachineRegisterInfo mRegInfo;
	readonly TargetRegisterInfo mRegisterInfo;
	readonly MachineLoopInfo mLoops;
	/// By block number.
	readonly BlockInfo[] mInfos ~ DeleteContainerAndItems!(_);
	readonly Dictionary<MachineInstr, InstrCycles> mInstrCycles = new .() ~ delete _;

	public this(MachineFunction func, MachineLoopInfo loops, TargetSchedModel model)
	{
		mModel = model;
		mRegInfo = func.mRegInfo;
		mRegisterInfo = func.mRegisterInfo;
		mLoops = loops;
		mInfos = new .[func.NumBlockIDs];
		let count = model.mModel.mResources.Count;
		for (let block in func.Blocks)
			mInfos[block.mNumber] = new BlockInfo() { mCycles = new .[count], mDepths = new .[count], mHeights = new .[count] };
	}

	/// Computes what the instructions of the block alone need.
	BlockInfo GetResources(MachineBasicBlock block)
	{
		let info = mInfos[block.mNumber];
		if (info.mInstrCount != cInvalid)
			return info;
		uint32 count = 0;
		info.mCycles.SetAll(0);
		for (let inst in block.Instructions)
		{
			if (inst.IsTransient)
				continue;
			count++;
			let schedClass = mModel.GetClass(inst);
			if (schedClass == null)
				continue;
			for (let write in schedClass.mWrites)
				info.mCycles[write.mResource] += (.)(write.mRelease * mModel.mResourceFactors[write.mResource]);
		}
		info.mInstrCount = count;
		return info;
	}

	// Choice of the trace

	static bool IsExitingLoop(MachineLoop from, MachineLoop to) => (from != null) && ((to == null) || !from.Contains(to));

	MachineBasicBlock PickPred(MachineBasicBlock block)
	{
		// Not over back edges.
		if (block.mPredecessors.IsEmpty || (block == mLoops.GetLoop(block)?.Header))
			return null;
		// These are not updated when the block changes, so it matters that they are computed now.
		GetResources(block);
		MachineBasicBlock best = null;
		uint32 bestDepth = 0;
		for (let pred in block.mPredecessors)
		{
			let info = mInfos[pred.mNumber];
			if (info.HasDepth && ((best == null) || (info.mInstrDepth < bestDepth)))
			{
				best = pred;
				bestDepth = info.mInstrDepth;
			}
		}
		return best;
	}

	MachineBasicBlock PickSucc(MachineBasicBlock block)
	{
		let loop = mLoops.GetLoop(block);
		MachineBasicBlock best = null;
		uint32 bestHeight = 0;
		for (let succ in block.mSuccessors)
		{
			if ((succ == loop?.Header) || IsExitingLoop(loop, mLoops.GetLoop(succ)))
				continue;
			let info = mInfos[succ.mNumber];
			if (info.HasHeight && ((best == null) || (info.mInstrHeight < bestHeight)))
			{
				best = succ;
				bestHeight = info.mInstrHeight;
			}
		}
		return best;
	}

	/// Adds the blocks that a trace through the block can contain above or below it and that have no depth or height yet, each after what it depends on.
	void GetOrder(MachineBasicBlock block, bool isDownward, List<MachineBasicBlock> order)
	{
		let visited = scope HashSet<MachineBasicBlock>();
		let stack = scope List<(MachineBasicBlock mBlock, int mNext)>();
		bool Enters(MachineBasicBlock from, MachineBasicBlock to)
		{
			let info = mInfos[to.mNumber];
			if (isDownward ? info.HasHeight : info.HasDepth)
				return false;
			let loop = (from != null) ? mLoops.GetLoop(from) : null;
			if ((loop != null) && (((isDownward ? to : from) == loop.Header) || IsExitingLoop(loop, mLoops.GetLoop(to))))
				return false;
			return visited.Add(to);
		}
		if (Enters(null, block))
			stack.Add((block, 0));
		while (!stack.IsEmpty)
		{
			let (current, next) = stack.Back;
			let others = isDownward ? current.mSuccessors : current.mPredecessors;
			if (next == others.Count)
			{
				order.Add(current);
				stack.PopBack();
				continue;
			}
			stack.Back.mNext++;
			if (Enters(current, others[next]))
				stack.Add((others[next], 0));
		}
	}

	void ComputeTrace(MachineBasicBlock block)
	{
		let order = scope List<MachineBasicBlock>();
		GetOrder(block, false, order);
		for (let current in order)
		{
			let info = mInfos[current.mNumber];
			info.mPred = PickPred(current);
			if (info.mPred == null)
			{
				info.mInstrDepth = 0;
				info.mHead = current.mNumber;
				info.mDepths.SetAll(0);
				continue;
			}
			let pred = GetResources(info.mPred);
			info.mInstrDepth = pred.mInstrDepth + pred.mInstrCount;
			info.mHead = pred.mHead;
			for (int i < info.mDepths.Count)
				info.mDepths[i] = pred.mDepths[i] + pred.mCycles[i];
		}
		order.Clear();
		GetOrder(block, true, order);
		for (let current in order)
		{
			let info = GetResources(current);
			info.mSucc = PickSucc(current);
			info.mInstrHeight = info.mInstrCount;
			info.mCycles.CopyTo(info.mHeights);
			if (info.mSucc == null)
				continue;
			let succ = mInfos[info.mSucc.mNumber];
			info.mInstrHeight += succ.mInstrHeight;
			for (int i < info.mHeights.Count)
				info.mHeights[i] += succ.mHeights[i];
		}
	}

	/// Forgets the traces that contain a block, as its instructions have changed. The resources of the block itself stay, unless told otherwise.
	public void Invalidate(MachineBasicBlock block, bool withResources = false)
	{
		let work = scope List<MachineBasicBlock>();
		let changed = mInfos[block.mNumber];
		if (withResources)
			changed.mInstrCount = cInvalid;
		if (changed.HasHeight)
		{
			changed.InvalidateHeight();
			work.Add(block);
			while (!work.IsEmpty)
			{
				let current = work.PopBack();
				for (let pred in current.mPredecessors)
				{
					let info = mInfos[pred.mNumber];
					if (info.HasHeight && (info.mSucc == current))
					{
						info.InvalidateHeight();
						work.Add(pred);
					}
				}
			}
		}
		if (changed.HasDepth)
		{
			changed.InvalidateDepth();
			work.Add(block);
			while (!work.IsEmpty)
			{
				let current = work.PopBack();
				for (let succ in current.mSuccessors)
				{
					let info = mInfos[succ.mNumber];
					if (info.HasDepth && (info.mPred == current))
					{
						info.InvalidateDepth();
						work.Add(succ);
					}
				}
			}
		}
		for (let inst in block.Instructions)
			mInstrCycles.Remove(inst);
	}

	// Dependencies

	Dependency GetDependency(Register register, int useOperand)
	{
		let def = mRegInfo.GetOneDef(register);
		return .(def.mParent, def.mParent.IndexOf(def), useOperand);
	}

	/// Adds the definitions of the virtual registers that an instruction reads. Returns whether it has physical ones.
	bool GetDependencies(MachineInstr inst, List<Dependency> result)
	{
		if (inst.IsDebugInstr)
			return false;
		bool hasPhysical = false;
		for (int i < inst.NumOperands)
		{
			let operand = ref inst[i];
			if (!operand.IsReg || !operand.Reg.IsValid)
				continue;
			if (operand.Reg.IsPhysical)
				hasPhysical = true;
			else if (operand.ReadsReg)
				result.Add(GetDependency(operand.Reg, i));
		}
		return hasPhysical;
	}

	/// Adds the definition of the value that comes from a predecessor, which can be null.
	void GetPHIDependency(MachineInstr phi, MachineBasicBlock pred, List<Dependency> result)
	{
		if (pred == null)
			return;
		for (int i = 1; i < phi.NumOperands; i += 2)
		{
			if (phi[i + 1].Block == pred)
			{
				result.Add(GetDependency(phi[i].Reg, i));
				return;
			}
		}
	}

	uint32 GetLatency(Dependency dependency, MachineInstr user) =>
		dependency.mDef.IsTransient ? 0 : (.)mModel.GetOperandLatency(dependency.mDef, dependency.mDefOperand, user, dependency.mUseOperand);

	// Depths

	/// Adds the definitions of the physical registers that an instruction reads, and updates the units for the ones it defines or that end.
	void UpdateUnitsDownward(MachineInstr inst, List<Dependency> dependencies, Units units)
	{
		let ended = scope List<MCRegister>();
		let defined = scope List<int>();
		for (int i < inst.NumOperands)
		{
			let operand = ref inst[i];
			if (!operand.IsReg || !operand.Reg.IsPhysical)
				continue;
			let register = operand.Reg.Physical;
			if (operand.IsDef ? operand.IsDead : operand.IsKill)
				ended.Add(register);
			else if (operand.IsDef)
				defined.Add(i);
			if (!operand.ReadsReg)
				continue;
			for (let unit in mRegisterInfo.GetUnits(register))
			{
				if (units.TryGetValue(unit.mUnit, let state))
				{
					dependencies.Add(.(state.mInst, state.mOperand, i));
					break;
				}
			}
		}
		for (let register in ended)
		{
			for (let unit in mRegisterInfo.GetUnits(register))
				units.Remove(unit.mUnit);
		}
		for (let i in defined)
		{
			for (let unit in mRegisterInfo.GetUnits(inst[i].Reg.Physical))
				units[unit.mUnit] = .() { mInst = inst, mOperand = i };
		}
	}

	/// The longest path from above into the block and to its end or the end of the trace.
	uint32 GetCrossBlockPath(BlockInfo info)
	{
		uint32 result = 0;
		for (let liveIn in info.mLiveIns)
		{
			if (!liveIn.mRegister.IsValid)
				continue;
			let def = mRegInfo.GetVirtualDef(liveIn.mRegister);
			if (mInfos[def.mParent.mNumber].IsUsefulDominator(info))
				result = Math.Max(result, liveIn.mHeight + GetCycles(def).mDepth);
		}
		return result;
	}

	/// Computes the depth of an instruction from those of the ones it depends on. The units are for the place above the instruction.
	public void UpdateDepth(MachineBasicBlock block, MachineInstr inst, Units units)
	{
		let info = mInfos[block.mNumber];
		let dependencies = scope List<Dependency>(8);
		if (inst.IsPHI)
			GetPHIDependency(inst, info.mPred, dependencies);
		else if (GetDependencies(inst, dependencies))
			UpdateUnitsDownward(inst, dependencies, units);
		uint32 depth = 0;
		for (let dependency in dependencies)
		{
			if (mInfos[dependency.mDef.mParent.mNumber].IsUsefulDominator(info))
				depth = Math.Max(depth, GetCycles(dependency.mDef).mDepth + GetLatency(dependency, inst));
		}
		var cycles = GetCycles(inst);
		cycles.mDepth = depth;
		mInstrCycles[inst] = cycles;
		if (info.mHasHeights)
			info.mCriticalPath = Math.Max(info.mCriticalPath, depth + cycles.mHeight);
	}

	void ComputeDepths(MachineBasicBlock block)
	{
		// Down from the first block that has none.
		let stack = scope List<MachineBasicBlock>();
		for (var current = block; (current != null) && !mInfos[current.mNumber].mHasDepths; current = mInfos[current.mNumber].mPred)
			stack.Add(current);
		let units = scope Units();
		while (!stack.IsEmpty)
		{
			let current = stack.PopBack();
			let info = mInfos[current.mNumber];
			info.mHasDepths = true;
			info.mCriticalPath = info.mHasHeights ? GetCrossBlockPath(info) : 0;
			for (let inst in current.Instructions)
				UpdateDepth(current, inst, units);
		}
	}

	// Heights

	/// The height that the users of the physical registers which an instruction defines give it. Updates the units for the ones it reads.
	uint32 UpdateUnitsUpward(MachineInstr inst, uint32 startHeight, Units units)
	{
		var height = startHeight;
		let read = scope List<int>();
		for (int i < inst.NumOperands)
		{
			let operand = ref inst[i];
			if (!operand.IsReg || !operand.Reg.IsPhysical)
				continue;
			if (operand.ReadsReg)
				read.Add(i);
			if (!operand.IsDef)
				continue;
			for (let unit in mRegisterInfo.GetUnits(operand.Reg.Physical))
			{
				if (!units.TryGetValue(unit.mUnit, let state))
					continue;
				height = Math.Max(height, state.mCycle + GetLatency(.(inst, i, state.mOperand), state.mInst));
				units.Remove(unit.mUnit);
			}
		}
		for (let i in read)
		{
			for (let unit in mRegisterInfo.GetUnits(inst[i].Reg.Physical))
			{
				if (units.TryGetValue(unit.mUnit, let state) && ((state.mCycle > height) || (state.mInst == inst)))
					continue;
				units[unit.mUnit] = .() { mCycle = height, mInst = inst, mOperand = i };
			}
		}
		return height;
	}

	/// Raises the height of a definition for a user. One that has had none is live into the blocks of the trace between them, where the last one in the list is
	/// that of the user.
	void PushHeight(Dependency dependency, MachineInstr user, uint32 userHeight, Dictionary<MachineInstr, uint32> heights, List<MachineBasicBlock> trace)
	{
		let def = dependency.mDef;
		let height = userHeight + GetLatency(dependency, user);
		if (heights.TryGetValue(def, let old))
		{
			if (old < height)
				heights[def] = height;
			return;
		}
		heights[def] = height;
		for (int i = trace.Count - 1; (i >= 0) && (trace[i] != def.mParent); i--)
			mInfos[trace[i].mNumber].mLiveIns.Add(.() { mRegister = def[dependency.mDefOperand].Reg });
	}

	void ComputeHeights(MachineBasicBlock block)
	{
		// Up from the last block that has none.
		let stack = scope List<MachineBasicBlock>();
		var below = block;
		while ((below != null) && !mInfos[below.mNumber].mHasHeights)
		{
			stack.Add(below);
			let info = mInfos[below.mNumber];
			info.mLiveIns.Clear();
			below = info.mSucc;
		}
		let heights = scope Dictionary<MachineInstr, uint32>();
		let units = scope Units();
		if (below != null)
		{
			for (let liveIn in mInfos[below.mNumber].mLiveIns)
			{
				if (!liveIn.mRegister.IsValid)
				{
					units[liveIn.mUnit] = .() { mCycle = liveIn.mHeight };
					continue;
				}
				let def = mRegInfo.GetVirtualDef(liveIn.mRegister);
				heights[def] = Math.Max(liveIn.mHeight, heights.GetValueOrDefault(def));
			}
		}
		let dependencies = scope List<Dependency>();
		for (; !stack.IsEmpty; stack.PopBack())
		{
			let current = stack.Back;
			let info = mInfos[current.mNumber];
			info.mHasHeights = true;
			info.mCriticalPath = 0;

			// Values for the next round of a loop count as if they were used at its end.
			var succ = info.mSucc;
			let header = mLoops.GetLoop(current)?.Header;
			if ((succ == null) && (header != null) && current.mSuccessors.Contains(header))
				succ = header;
			if (succ != null)
			{
				for (let phi in succ.PHIs)
				{
					dependencies.Clear();
					GetPHIDependency(phi, current, dependencies);
					if (!dependencies.IsEmpty)
						PushHeight(dependencies[0], phi, (info.mSucc != null) ? GetCycles(phi).mHeight : 0, heights, stack);
				}
			}

			for (var inst = current.LastBundle; inst != null; inst = inst.PrevBundle)
			{
				uint32 height = 0;
				if (heights.TryGetValue(inst, let known))
				{
					height = known;
					heights.Remove(inst);
				}
				dependencies.Clear();
				// The values of PHIs are used at the ends of the predecessors.
				if (!inst.IsPHI && GetDependencies(inst, dependencies))
					height = UpdateUnitsUpward(inst, height, units);
				for (let dependency in dependencies)
					PushHeight(dependency, inst, height, heights, stack);
				var cycles = GetCycles(inst);
				cycles.mHeight = height;
				mInstrCycles[inst] = cycles;
				if (info.mHasDepths)
					info.mCriticalPath = Math.Max(info.mCriticalPath, height + cycles.mDepth);
			}

			for (var liveIn in ref info.mLiveIns)
				liveIn.mHeight = heights.GetValueOrDefault(mRegInfo.GetVirtualDef(liveIn.mRegister));
			for (let (unit, state) in units)
				info.mLiveIns.Add(.() { mUnit = unit, mHeight = state.mCycle });
			if (info.mHasDepths)
				info.mCriticalPath = Math.Max(info.mCriticalPath, GetCrossBlockPath(info));
		}
	}

	// Questions

	/// Brings the trace through a block up to date, which what follows needs.
	public void Compute(MachineBasicBlock block)
	{
		let info = mInfos[block.mNumber];
		if (!info.HasDepth || !info.HasHeight)
			ComputeTrace(block);
		if (!info.mHasDepths)
			ComputeDepths(block);
		if (!info.mHasHeights)
			ComputeHeights(block);
	}

	/// In cycles.
	public uint32 GetCriticalPath(MachineBasicBlock block) => mInfos[block.mNumber].mCriticalPath;

	/// When the value of a PHI is ready that comes from a block, for which the trace was computed.
	public uint32 GetPHIDepth(MachineInstr phi, MachineBasicBlock pred)
	{
		let dependencies = scope List<Dependency>();
		GetPHIDependency(phi, pred, dependencies);
		return GetCycles(dependencies[0].mDef).mDepth + GetLatency(dependencies[0], phi);
	}

	/// How long the trace through a block takes if only resources count, with the instructions of another block, which can be null.
	public uint32 GetResourceLengthWith(MachineBasicBlock block, MachineBasicBlock extra)
	{
		let info = mInfos[block.mNumber];
		let other = (extra != null) ? GetResources(extra) : null;
		uint32 result = 0;
		for (int i < info.mDepths.Count)
			result = Math.Max(result, info.mDepths[i] + info.mHeights[i] + (other?.mCycles[i] ?? 0));
		result = (result + (uint32)mModel.mLatencyFactor - 1) / (uint32)mModel.mLatencyFactor;
		let count = info.mInstrDepth + info.mInstrHeight + (other?.mInstrCount ?? 0);
		return Math.Max(result, count / (uint32)mModel.mModel.mIssueWidth);
	}

	public InstrCycles GetCycles(MachineInstr inst) => mInstrCycles.GetValueOrDefault(inst);

	/// How much later the instruction could start without making the trace longer. For one of the block that the trace was computed for.
	public uint32 GetSlack(MachineInstr inst)
	{
		let cycles = GetCycles(inst);
		return mInfos[inst.mParent.mNumber].mCriticalPath &- (cycles.mDepth + cycles.mHeight);
	}

	/// How long the trace takes if only resources count, with the instructions of the block twice, and with some opcodes added and others removed.
	public uint32 GetResourceLength(MachineBasicBlock block, Span<MachineInstr> added = default, Span<MachineInstr> removed = default)
	{
		let info = GetResources(block);
		let length = scope uint32[info.mCycles.Count];
		for (int i < length.Count)
			length[i] = info.mDepths[i] + info.mHeights[i] + info.mCycles[i];
		// As upstream, classes that depend on the operands count as nothing here.
		void Change(Span<MachineInstr> insts, uint32 sign)
		{
			for (let inst in insts)
			{
				let schedClass = mModel.mModel.GetClass(mModel.mModel.mOpcodeClasses[inst.Opcode]);
				if (schedClass?.mWrites == null)
					continue;
				for (let write in schedClass.mWrites)
					length[write.mResource] = length[write.mResource] &+ sign &* (uint32)(write.mRelease * mModel.mResourceFactors[write.mResource]);
			}
		}
		if (mModel.HasClasses)
		{
			Change(added, 1);
			Change(removed, uint32.MaxValue);
		}
		uint32 result = 0;
		for (let cycles in length)
			result = Math.Max(result, cycles);
		result = (result &+ (uint32)mModel.mLatencyFactor - 1) / (uint32)mModel.mLatencyFactor;
		let count = info.mInstrDepth + info.mInstrHeight + info.mInstrCount + (uint32)added.Length &- (uint32)removed.Length;
		return Math.Max(result, count / (uint32)mModel.mModel.mIssueWidth);
	}

	/// Brings the depths up to date after instructions of a block have changed, without the other blocks of the trace.
	public void UpdateDepths(MachineInstr first, MachineInstr end, Units units)
	{
		for (var inst = first; inst != end; inst = inst.NextBundle)
			UpdateDepth(inst.mParent, inst, units);
	}
}
