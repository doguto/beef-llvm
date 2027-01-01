// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/ScheduleDAGInstrs.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Finds out what the instructions of a region of a block depend on.
class ScheduleDAGInstrs : ScheduleDAG
{
	/// Regions with more memory operations than that lose some freedom, so that they do not take too long.
	const int cHugeRegion = 1000;
	const int cReductionSize = cHugeRegion / 2;

	/// Memory instructions by the object that they access, the latest ones first in each list.
	class MemoryUnits
	{
		Dictionary<void*, int> mPlaces = new .() ~ delete _;
		/// In the order in which the objects came. The objects are only for removing them.
		public List<(void* mObject, List<SUnit> mUnits)> mLists = new .() ~ { Clear(); delete _; };
		public int mCount;
		/// Of dependences on the instructions in here.
		public readonly int32 mLatency;

		public this(int32 latency = 0)
		{
			mLatency = latency;
		}

		public void Clear()
		{
			for (let list in mLists)
				delete list.mUnits;
			mLists.Clear();
			mPlaces.Clear();
			mCount = 0;
		}

		/// Null stands for an unknown object.
		public void Add(void* object, SUnit unit)
		{
			if (mPlaces.TryAdd(object, ?, let place))
			{
				*place = mLists.Count;
				mLists.Add((object, new .()));
			}
			mLists[*place].mUnits.Add(unit);
			mCount++;
		}

		public List<SUnit> Get(void* object) => mPlaces.TryGetValue(object, let place) ? mLists[place].mUnits : null;

		public void RemoveEmpty()
		{
			mPlaces.Clear();
			mCount = 0;
			int kept = 0;
			for (let list in mLists)
			{
				if (list.mUnits.IsEmpty)
				{
					delete list.mUnits;
					continue;
				}
				mPlaces[list.mObject] = kept;
				mLists[kept++] = list;
				mCount += list.mUnits.Count;
			}
			mLists.Resize(kept);
		}
	}

	public readonly TargetSchedModel mSchedModel ~ delete _;
	public MachineBasicBlock mBlock;
	/// The first instruction of the region, and the one behind it, which is null at the end of the block.
	public MachineInstr mRegionBegin, mRegionEnd;
	public int mNumRegionInstrs;
	/// Whether instructions lose their kill flags.
	readonly bool mRemovesKills;

	Dictionary<MachineInstr, SUnit> mUnitsByInstr = new .() ~ delete _;
	ScheduleDAGTopologicalSort mOrder ~ delete _;
	// While going up over the region: what is below.
	/// Operands with physical registers, by unit.
	SUnitMultiMap mDefs = new .() ~ delete _;
	SUnitMultiMap mUses = new .() ~ delete _;
	/// The next definition of each virtual register.
	Dictionary<Register, SUnit> mVirtualDefs = new .() ~ delete _;
	/// Uses of virtual registers without a definition between.
	SUnitMultiMap mVirtualUses = new .() ~ delete _;
	/// The next instruction that all others with memory operands depend on, or null.
	SUnit mBarrier;
	// Upstream tells objects that IR has no pointers to apart.
	MemoryUnits mStores = new .() ~ delete _;
	MemoryUnits mLoads = new .(1) ~ delete _;
	MemoryUnits mNonAliasStores = new .() ~ delete _;
	MemoryUnits mNonAliasLoads = new .(1) ~ delete _;
	MemoryUnits mFPExceptions = new .() ~ delete _;

	/// Debug values with the instruction in front of them, from the last to the first.
	protected List<(MachineInstr mValue, MachineInstr mPrevious)> mDebugValues = new .() ~ delete _;
	/// A debug value at the start of the region, or null.
	protected MachineInstr mFirstDebugValue;

	/// Null if only simple rules say what does not alias.
	AAQuery mAliases ~ delete _;

	public void UseAliases(AAResults results) => mAliases = new .(results);

	public this(MachineFunction func, bool removesKills = false) : base(func)
	{
		mSchedModel = new .(func.mSubtarget);
		mRemovesKills = removesKills;
	}

	public void SetRegion(MachineBasicBlock block, MachineInstr begin, MachineInstr end, int count)
	{
		mBlock = block;
		mRegionBegin = begin;
		mRegionEnd = end;
		mNumRegionInstrs = count;
	}

	/// Null if the instruction is not in the region.
	public SUnit GetUnit(MachineInstr inst) => mUnitsByInstr.TryGetValue(inst, let unit) ? unit : null;

	// Edges from outside

	public bool CanAddEdge(SUnit succ, SUnit pred) => (succ == mExit) || !mOrder.IsReachable(pred, succ);

	/// Returns whether that would not make a cycle.
	public bool AddEdge(SUnit succ, SDep dep)
	{
		if (succ != mExit)
		{
			if (mOrder.IsReachable(dep.mUnit, succ))
				return false;
			mOrder.AddPredQueued(succ, dep.mUnit);
		}
		succ.AddPred(dep, !dep.IsArtificial);
		return true;
	}

	// Registers

	static bool Contains(Span<MCRegister> registers, Register register)
	{
		for (let other in registers)
		{
			if (other == register.mID)
				return true;
		}
		return false;
	}

	/// Whether an instruction only has the operand because of some other register, or to keep something alive.
	static bool IsPseudoOperand(MachineInstr inst, int operand, bool isDef) =>
		(operand >= inst.mDesc.NumOperands) && !Contains(isDef ? inst.mDesc.mImplicitDefs : inst.mDesc.mImplicitUses, inst.mOperands[operand].Reg);

	/// Makes the end of the region depend on what the instruction there and later blocks need.
	void AddExitDeps()
	{
		let inst = mRegionEnd;
		mExit.mInstr = inst;
		if (inst != null)
		{
			for (int i < inst.mOperands.Count)
			{
				let operand = ref inst.mOperands[i];
				if (!operand.IsReg || !operand.IsUse)
					continue;
				if (operand.Reg.IsVirtual)
				{
					if (operand.ReadsReg)
						AddVirtualUse(mExit, i);
				}
				else if (operand.Reg.IsValid)
				{
					let index = IsPseudoOperand(inst, i, false) ? -1 : i;
					for (let part in mTRI.GetUnits(operand.Reg.Physical))
						mUses.Add(part.mUnit, mExit, index);
				}
			}
			if (inst.IsCall || inst.IsBarrier)
				return;
		}
		for (let succ in mBlock.mSuccessors)
		{
			for (let liveIn in succ.mLiveIns)
			{
				for (let part in mTRI.GetUnits(liveIn.mRegister))
				{
					if (((part.mLanes & liveIn.mLanes) != 0) && !mUses.Contains(part.mUnit))
						mUses.Add(part.mUnit, mExit, -1);
				}
			}
		}
	}

	void AddPhysicalDataDeps(SUnit unit, int index)
	{
		let register = unit.mInstr.mOperands[index].Reg.Physical;
		let isPseudoDef = IsPseudoOperand(unit.mInstr, index, true);
		for (let part in mTRI.GetUnits(register))
		{
			for (var place = mUses.First(part.mUnit); place >= 0; place = mUses[place].mNext)
			{
				let use = mUses[place];
				if (use.mUnit == unit)
					continue;
				SDep dep;
				bool isReal = !isPseudoDef;
				if (use.mOperand < 0)
					dep = .(unit, SDep.OrderKind.Artificial);
				else
				{
					unit.mHasPhysRegDefs = true;
					isReal &= !IsPseudoOperand(use.mUnit.mInstr, use.mOperand, false);
					dep = .(unit, .Data, use.mUnit.mInstr.mOperands[use.mOperand].Reg);
				}
				dep.mLatency = isReal ? mSchedModel.GetOperandLatency(unit.mInstr, index, (use.mOperand < 0) ? null : use.mUnit.mInstr, use.mOperand) : 0;
				use.mUnit.AddPred(dep);
			}
		}
	}

	void AddPhysicalDeps(SUnit unit, int index)
	{
		var operand = ref unit.mInstr.mOperands[index];
		let register = operand.Reg.Physical;
		if (mRegInfo.IsConstantPhysReg(register))
			return;
		let isUse = operand.IsUse;
		for (let part in mTRI.GetUnits(register))
		{
			for (var place = mDefs.First(part.mUnit); place >= 0; place = mDefs[place].mNext)
			{
				let def = mDefs[place];
				if ((def.mUnit == mExit) || (def.mUnit == unit))
					continue;
				let other = ref def.mUnit.mInstr.mOperands[def.mOperand];
				if (!isUse && operand.IsDead && other.IsDead)
					continue;
				var dep = SDep(unit, isUse ? .Anti : .Output, other.Reg);
				if (!isUse)
					dep.mLatency = mSchedModel.GetOutputLatency(unit.mInstr);
				def.mUnit.AddPred(dep);
			}
		}
		if (isUse)
		{
			unit.mHasPhysRegUses = true;
			for (let part in mTRI.GetUnits(register))
				mUses.Add(part.mUnit, unit, index);
			if (mRemovesKills)
				operand.IsKill = false;
			return;
		}
		AddPhysicalDataDeps(unit, index);
		for (let part in mTRI.GetUnits(register))
		{
			mUses.RemoveAll(part.mUnit);
			if (!operand.IsDead)
				mDefs.RemoveAll(part.mUnit);
			else if (unit.mIsCall)
			{
				// Calls cannot change places, so that others do not have to depend on more than one of them.
				var last = mDefs.Last(part.mUnit);
				while ((last >= 0) && mDefs[last].mUnit.mIsCall)
					last = mDefs.RemoveLast(part.mUnit);
			}
		}
		for (let part in mTRI.GetUnits(register))
			mDefs.Add(part.mUnit, unit, index);
	}

	void AddVirtualDef(SUnit unit, int index)
	{
		let operand = ref unit.mInstr.mOperands[index];
		let register = operand.Reg;
		if (!operand.IsDead)
		{
			for (var place = mVirtualUses.First(register.VirtualIndex); place >= 0; place = mVirtualUses[place].mNext)
			{
				let use = mVirtualUses[place];
				var dep = SDep(unit, .Data, register);
				dep.mLatency = mSchedModel.GetOperandLatency(unit.mInstr, index, use.mUnit.mInstr, use.mOperand);
				use.mUnit.AddPred(dep);
			}
			mVirtualUses.RemoveAll(register.VirtualIndex);
		}
		if (mRegInfo.HasOneDef(register))
			return;
		if (mVirtualDefs.TryGetValue(register, let def) && (def != unit))
		{
			var dep = SDep(unit, .Output, register);
			dep.mLatency = mSchedModel.GetOutputLatency(unit.mInstr);
			def.AddPred(dep);
		}
		mVirtualDefs[register] = unit;
	}

	void AddVirtualUse(SUnit unit, int index)
	{
		let register = unit.mInstr.mOperands[index].Reg;
		mVirtualUses.Add(register.VirtualIndex, unit, index);
		if (mVirtualDefs.TryGetValue(register, let def) && (def != unit))
			def.AddPred(.(unit, .Anti, register));
	}

	// Memory

	/// The objects that an instruction accesses, with whether IR may have pointers to them. False if they are not all known.
	bool GetObjects(MachineInstr inst, List<(void* mObject, bool mMayAlias)> objects)
	{
		let values = scope List<Value>();
		for (let memory in inst.MemOperands)
		{
			if (memory.IsVolatile || memory.IsAtomic)
				return false;
			if (let pseudo = memory.PseudoValue)
			{
				// Arguments of tail calls are in the place of incoming ones, which have other objects.
				if (mMF.mFrame.mHasTailCall || pseudo.IsAliased(mMF))
					return false;
				objects.Add((Internal.UnsafeCastToPtr(pseudo), pseudo.MayAlias(mMF)));
				continue;
			}
			if (memory.Value == null)
				return false;
			values.Clear();
			if (!ValueTracking.GetUnderlyingObjectsForCodeGen(memory.Value, values))
				return false;
			for (let value in values)
				objects.Add((Internal.UnsafeCastToPtr(value), true));
		}
		return true;
	}

	/// Makes units further down depend on one if they may access the same memory.
	void AddMemoryDeps(SUnit unit, List<SUnit> others, int32 latency)
	{
		if (others == null)
			return;
		for (let other in others)
		{
			if (!unit.mInstr.MayAlias(mAliases, other.mInstr, true))
				continue;
			var dep = SDep(unit, SDep.OrderKind.MayAliasMem);
			dep.mLatency = latency;
			other.AddPred(dep);
		}
	}

	void AddMemoryDeps(SUnit unit, MemoryUnits map)
	{
		for (let list in map.mLists)
			AddMemoryDeps(unit, list.mUnits, map.mLatency);
	}

	/// Makes all units in the map depend on the barrier, and empties it.
	void AddBarrier(MemoryUnits map)
	{
		for (let list in map.mLists)
		{
			for (let unit in list.mUnits)
				unit.AddPredBarrier(mBarrier);
		}
		map.Clear();
	}

	/// Replaces the units below the barrier by it.
	void InsertBarrier(MemoryUnits map)
	{
		for (let list in map.mLists)
		{
			let units = list.mUnits;
			int count = 0;
			for (; (count < units.Count) && (units[count].mNodeNum > mBarrier.mNodeNum); count++)
				units[count].AddPredBarrier(mBarrier);
			if ((count < units.Count) && (units[count] == mBarrier))
				count++;
			units.RemoveRange(0, count);
		}
		map.RemoveEmpty();
	}

	/// Makes one of the units in the maps a barrier.
	void Reduce(MemoryUnits stores, MemoryUnits loads)
	{
		let numbers = scope List<int32>();
		for (let map in MemoryUnits[2](stores, loads))
		{
			if (map == null)
				continue;
			for (let list in map.mLists)
			{
				for (let unit in list.mUnits)
					numbers.Add(unit.mNodeNum);
			}
		}
		numbers.Sort();
		let barrier = mUnits[numbers[numbers.Count - cReductionSize]];
		if (mBarrier == null)
			mBarrier = barrier;
		else if (barrier.mNodeNum < mBarrier.mNodeNum)
		{
			mBarrier.AddPredBarrier(barrier);
			mBarrier = barrier;
		}
		InsertBarrier(stores);
		if (loads != null)
			InsertBarrier(loads);
	}

	void AddMemoryAccess(SUnit unit)
	{
		let inst = unit.mInstr;
		if (inst.IsCall || inst.HasUnmodeledSideEffects || (inst.HasOrderedMemoryRef && !inst.IsDereferenceableInvariantLoad))
		{
			mBarrier?.AddPredBarrier(unit);
			mBarrier = unit;
			AddBarrier(mStores);
			AddBarrier(mLoads);
			AddBarrier(mNonAliasStores);
			AddBarrier(mNonAliasLoads);
			AddBarrier(mFPExceptions);
			return;
		}
		if (inst.MayRaiseFPException)
		{
			mBarrier?.AddPredBarrier(unit);
			mFPExceptions.Add(null, unit);
			if (mFPExceptions.mCount >= cHugeRegion)
				Reduce(mFPExceptions, null);
		}
		if (!inst.MayStore && (!inst.MayLoad || inst.IsDereferenceableInvariantLoad))
			return;
		mBarrier?.AddPredBarrier(unit);
		let objects = scope List<(void* mObject, bool mMayAlias)>();
		let isStore = inst.MayStore;
		if (!GetObjects(inst, objects))
		{
			AddMemoryDeps(unit, mStores);
			AddMemoryDeps(unit, mNonAliasStores);
			if (isStore)
			{
				AddMemoryDeps(unit, mLoads);
				AddMemoryDeps(unit, mNonAliasLoads);
			}
			(isStore ? mStores : mLoads).Add(null, unit);
		}
		else
		{
			for (let (object, mayAlias) in objects)
			{
				let stores = mayAlias ? mStores : mNonAliasStores;
				AddMemoryDeps(unit, stores.Get(object), stores.mLatency);
				let loads = mayAlias ? mLoads : mNonAliasLoads;
				if (isStore)
					AddMemoryDeps(unit, loads.Get(object), loads.mLatency);
				else
					loads.Add(object, unit);
			}
			if (isStore)
			{
				// Not before, as objects may be there more than once.
				for (let (object, mayAlias) in objects)
					(mayAlias ? mStores : mNonAliasStores).Add(object, unit);
				AddMemoryDeps(unit, mLoads.Get(null), mLoads.mLatency);
			}
			AddMemoryDeps(unit, mStores.Get(null), mStores.mLatency);
		}
		if (mStores.mCount + mLoads.mCount >= cHugeRegion)
			Reduce(mStores, mLoads);
		if (mNonAliasStores.mCount + mNonAliasLoads.mCount >= cHugeRegion)
			Reduce(mNonAliasStores, mNonAliasLoads);
	}

	// Graph

	void CreateUnits()
	{
		for (var inst = mRegionBegin; inst != mRegionEnd; inst = inst.NextBundle)
		{
			if (inst.IsDebugOrPseudoInstr)
				continue;
			let unit = new SUnit(inst, mUnits.Count);
			mUnits.Add(unit);
			mUnitsByInstr[inst] = unit;
			unit.mIsCall = inst.IsCall;
			unit.mIsCommutable = inst.IsCommutable;
			unit.mLatency = mSchedModel.GetLatency(inst);
			unit.mSchedClass = mSchedModel.GetClass(inst);
			if (unit.mSchedClass == null)
				continue;
			for (let write in unit.mSchedClass.mWrites)
			{
				let size = mSchedModel.mModel.mResources[write.mResource].mBufferSize;
				unit.mHasReservedResource |= size == 0;
				unit.mIsUnbuffered |= size == 1;
			}
		}
	}

	/// Builds the graph for the region. If there is a tracker, it goes over the region too, and diffs gets the changes of the pressure by unit.
	public void Build(RegPressureTracker tracker = null, List<PressureDiff> diffs = null)
	{
		mUnitsByInstr.Clear();
		ClearDAG();
		CreateUnits();
		delete mOrder;
		mOrder = new .(mUnits, mExit);
		diffs?.Resize(mUnits.Count);
		mDebugValues.Clear();
		mFirstDebugValue = null;
		mDefs.Init(mTRI.NumRegUnits);
		mUses.Init(mTRI.NumRegUnits);
		mVirtualUses.Init(mRegInfo.NumVirtual);
		mBarrier = null;
		AddExitDeps();

		MachineInstr debugValue = null;
		let operands = scope RegisterOperands();
		for (var next = mRegionEnd; next != mRegionBegin;)
		{
			let inst = mBlock.GetPrevious(next);
			next = inst;
			if (debugValue != null)
			{
				mDebugValues.Add((debugValue, inst));
				debugValue = null;
			}
			if (inst.IsDebugValue || inst.IsDebugPHI)
			{
				debugValue = inst;
				continue;
			}
			if (inst.IsDebugOrPseudoInstr)
				continue;
			let unit = mUnitsByInstr[inst];
			if (tracker != null)
			{
				operands.Clear();
				operands.Collect(inst, mRegInfo);
				diffs[unit.mNodeNum] = .(operands, mRegInfo);
				if ((tracker.mPos == mRegionEnd) || (tracker.mPos != inst))
					tracker.RecedeSkipDebugValues();
				tracker.Recede(operands);
			}

			bool hasVirtualDef = false;
			// Definitions first, so that uses do not depend on them.
			for (int i < inst.mOperands.Count)
			{
				let operand = ref inst.mOperands[i];
				if (!operand.IsReg || !operand.IsDef || !operand.Reg.IsValid)
					continue;
				if (operand.Reg.IsVirtual)
				{
					hasVirtualDef = true;
					AddVirtualDef(unit, i);
				}
				else
					AddPhysicalDeps(unit, i);
			}
			for (int i < inst.mOperands.Count)
			{
				let operand = ref inst.mOperands[i];
				if (!operand.IsReg || !operand.IsUse || !operand.Reg.IsValid)
					continue;
				if (!operand.Reg.IsVirtual)
					AddPhysicalDeps(unit, i);
				else if (operand.ReadsReg)
					AddVirtualUse(unit, i);
			}
			// The region should not end before the results are there, even if nothing in it needs them.
			if ((unit.mNumSuccs == 0) && (unit.mLatency > 1) && (hasVirtualDef || inst.MayLoad))
			{
				var dep = SDep(unit, SDep.OrderKind.Artificial);
				dep.mLatency = unit.mLatency - 1;
				mExit.AddPred(dep);
			}
			AddMemoryAccess(unit);
		}
		mFirstDebugValue = debugValue;

		mStores.Clear();
		mLoads.Clear();
		mNonAliasStores.Clear();
		mNonAliasLoads.Clear();
		mFPExceptions.Clear();
		mDefs.Clear();
		mUses.Clear();
		mVirtualDefs.Clear();
		mVirtualUses.Clear();
		mOrder.MarkDirty();
	}

	/// Kill flags may be on the wrong instruction after a move.
	public void FixKills(MachineBasicBlock block, LiveRegUnits live)
	{
		live.Clear();
		live.AddLiveOuts(block);
		for (var inst = block.LastBundle; inst != null; inst = inst.PrevBundle)
		{
			if (inst.IsDebugOrPseudoInstr)
				continue;
			for (let member in inst.Bundle)
			{
				for (let operand in ref member.mOperands)
				{
					if (operand.IsRegMask)
						live.RemoveClobbered(operand.Mask);
					else if (operand.IsReg && operand.IsDef && operand.Reg.IsValid)
						live.Remove(operand.Reg.Physical);
				}
			}
			if (!inst.IsBundled)
			{
				MarkKills(inst, live, true);
				continue;
			}
			if (inst.IsBundle)
				MarkKills(inst, live, false);
			// Only the last use in a bundle ends the life of a register.
			var member = inst;
			while (member.IsBundledWithSucc)
				member = member.mNext;
			for (; member != inst; member = member.mPrev)
			{
				if (!member.IsDebugOrPseudoInstr)
					MarkKills(member, live, true);
			}
		}
	}

	/// live has the registers behind inst that something still reads. addsUses makes those that inst reads live.
	void MarkKills(MachineInstr inst, LiveRegUnits live, bool addsUses)
	{
		for (var operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.ReadsReg || !operand.Reg.IsValid)
				continue;
			let register = operand.Reg.Physical;
			operand.IsKill = live.IsAvailable(register) && !mRegInfo.IsReserved(register);
			if (addsUses)
				live.Add(register);
		}
	}
}
