// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/RegAllocGreedy.cpp, llvm/lib/CodeGen/RegAllocBase.cpp, and the default advisors in
// llvm/lib/CodeGen/RegAllocEvictionAdvisor.cpp and llvm/lib/CodeGen/RegAllocPriorityAdvisor.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// What an allocator found out. It is needed until the registers have been replaced.
class RegAllocation
{
	public VirtRegMap mMap ~ delete _;
	public LiveRegMatrix mMatrix ~ delete _;
	/// The debug instructions while registers are allocated.
	public LiveDebugVariables mDebugVariables ~ delete _;

	public this(MachineFunction func, LiveIntervals intervals)
	{
		mMap = new .(func);
		mMatrix = new .(func, intervals, mMap);
	}
}

/// Assigns physical registers, large intervals first. An interval can take the register of others that cost less to spill, and it is split where that
/// is better than spilling it. Splitting is in RegAllocGreedySplit.bf.
class RegAllocGreedy : ILiveRangeEditOwner
{
	/// What can still be done with an interval. It never goes back, so that this comes to an end.
	enum Stage
	{
		case New;
		/// Only assign it or take a register from others.
		case Assign;
		/// Try to split it.
		case Split;
		/// The same, but the parts must be smaller than the whole.
		case Split2;
		case Spill;
		/// Nothing can be done any more.
		case Done;
	}

	struct Info
	{
		public Stage mStage = .New;
		/// An interval can only take a register from others with a lower number. It passes its number on to them.
		public uint32 mCascade;
	}

	struct EvictionCost
	{
		/// How much more copies would cost.
		public uint32 mBrokenHints;
		/// The largest weight of the intervals that lose their register.
		public float mMaxWeight;

		public bool IsMax => mBrokenHints == uint32.MaxValue;
		public static bool operator<(Self a, Self b) =>
			(a.mBrokenHints != b.mBrokenHints) ? (a.mBrokenHints < b.mBrokenHints) : (a.mMaxWeight < b.mMaxWeight);
	}

	/// An interval that had a register before recoloring.
	typealias Recolored = (LiveInterval mInterval, MCRegister mPhysical);

	/// No register was found, and the interval cannot be spilled.
	const MCRegister cFailed = MCRegister.MaxValue;
	/// Registers with more intervals than this in the way are not considered.
	const int cEvictionCutoff = 10;
	const int cRecoloringDepth = 5;
	const int cRecoloringCutoff = 8;

	MachineFunction mFunc;
	/// Null if all registers are to be allocated.
	TargetRegisterClass mOnlyClass;
	MachineRegisterInfo mRegInfo;
	TargetInstrInfo mInstrInfo;
	TargetRegisterInfo mRegisterInfo;
	VirtRegMap mMap;
	LiveRegMatrix mMatrix;
	LiveIntervals mIntervals;
	SlotIndexes mIndexes;
	MachineBlockFrequencyInfo mFrequencies;
	MachineLoopInfo mLoops;
	RegisterClassInfo mClasses ~ delete _;
	VirtRegAuxInfo mWeights ~ delete _;
	InlineSpiller mSpiller ~ delete _;

	/// By virtual register. Registers that are made later are added when needed.
	List<Info> mInfos = new .() ~ delete _;
	uint32 mNextCascade = 1;
	/// Registers without an assignment. The key has the priority, and the lower register number comes first.
	MaxHeap<Register> mQueue = new .() ~ delete _;
	/// Follows the debug values of registers that are split.
	LiveDebugVariables mDebugVariables;
	/// Intervals that did not get the register of their hint.
	SetVector<LiveInterval> mBrokenHints = new .() ~ delete _;
	/// Definitions that are only kept so that they can be executed again elsewhere.
	HashSet<MachineInstr> mDeadRemats = new .() ~ delete _;

	/// Runs the allocator. The registers stay virtual, and the map says where they belong.
	public static void Run(MachineFunction func, MachinePassManager manager) => Run(func, manager, null);

	public static void CheckSupported(MachineFunction func)
	{
		if (func.mRegInfo.mTracksSubRegLiveness)
			CodeGenError.Fatal("allocating registers whose parts are live separately is not supported yet");
		for (let block in func.Blocks)
		{
			for (let inst in block.AllInstructions)
			{
				if (inst.IsBundled)
					CodeGenError.Fatal("allocating registers in bundles is not supported yet");
			}
		}
	}

	public static void ReportFailure(MachineFunction func, LiveInterval interval, String error)
	{
		bool isAsm = false;
		for (let inst in func.mRegInfo.Instructions(interval.mRegister))
			isAsm |= inst.IsInlineAsm;
		error.Append(isAsm ? "inline assembly requires more registers than available" : "ran out of registers during register allocation");
		error.AppendF($" in function '{func.mSource.mName}'");
	}

	/// Leaves registers of other classes alone if there is a class.
	public static void Run(MachineFunction func, MachinePassManager manager, TargetRegisterClass onlyClass)
	{
		CheckSupported(func);
		func.mProperties &= ~.IsSSA;
		func.mProperties |= .TracksDebugUserValues;
		// Allocating some of the registers first leaves the variables collected.
		if (manager.Allocation.mDebugVariables == null)
			manager.Allocation.mDebugVariables = new .(func, manager.Intervals);
		let allocator = scope RegAllocGreedy(func, manager);
		allocator.mOnlyClass = onlyClass;
		// The expansion of instructions after selection can have reserved some more.
		func.mRegInfo.FreezeReservedRegs();
		allocator.Allocate(manager);
	}

	this(MachineFunction func, MachinePassManager manager)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mInstrInfo = func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mIntervals = manager.Intervals;
		mIndexes = manager.Indexes;
		mFrequencies = manager.Frequencies;
		mLoops = manager.Loops;
		let allocation = manager.Allocation;
		mMap = allocation.mMap;
		mMatrix = allocation.mMatrix;
		mDebugVariables = allocation.mDebugVariables;
		mClasses = new .(func);
		mWeights = new .(func, mIntervals, mMap, mLoops, mFrequencies);
		mSpiller = new .(func, mIntervals, manager.Stacks, manager.Dominators, mFrequencies, mMap, mWeights, mMatrix);
	}

	void Allocate(MachinePassManager manager)
	{
		bool isEmpty = true;
		for (int i < mRegInfo.NumVirtual)
			isEmpty &= mRegInfo.IsUnusedNoDebug(Register.Virtual(i)) || !IsAllocated(Register.Virtual(i));
		if (isEmpty)
			return;
		// The distances between instructions influence the weights.
		mIndexes.Pack();
		mWeights.CalculateAll();
		InitSplitting(manager);
		if (!AllocateAll(manager.mError))
			return;
		for (let interval in mBrokenHints)
		{
			if (mMap.HasPhysical(interval.mRegister))
				RecolorHints(interval);
		}
		mSpiller.PostOptimize();
		for (let inst in mDeadRemats)
		{
			mIndexes.Remove(inst);
			inst.Erase();
		}
	}

	bool IsAllocated(Register register) => (mOnlyClass == null) || mOnlyClass.HasSubClassEq(mRegInfo.GetClass(register));

	/// Gives all registers a place. Returns false if there are not enough registers.
	bool AllocateAll(String error)
	{
		for (int i < mRegInfo.NumVirtual)
		{
			let register = Register.Virtual(i);
			if (!mRegInfo.IsUnusedNoDebug(register))
				Enqueue(mIntervals[register]);
		}
		let created = scope List<Register>();
		while (!mQueue.IsEmpty)
		{
			let interval = mIntervals[mQueue.Pop()];
			if (mRegInfo.IsUnusedNoDebug(interval.mRegister))
			{
				RemoveInterval(interval);
				continue;
			}
			// The intervals may have changed since the last one.
			mMatrix.InvalidateRanges();
			created.Clear();
			let physical = SelectOrSplit(interval, created, scope .(), scope .(), 0);
			if (physical == cFailed)
			{
				ReportFailure(mFunc, interval, error);
				return false;
			}
			if (physical != 0)
				mMatrix.Assign(interval, physical);
			for (let register in created)
			{
				let part = mIntervals[register];
				if (mRegInfo.IsUnusedNoDebug(register))
					RemoveInterval(part);
				else
					Enqueue(part);
			}
		}
		return true;
	}

	void RemoveInterval(LiveInterval interval)
	{
		mBrokenHints.Remove(interval);
		mIntervals.Remove(interval.mRegister);
	}

	// What is known about registers

	ref Info GetInfo(Register register)
	{
		while (mInfos.Count <= register.VirtualIndex)
			mInfos.Add(.());
		return ref mInfos[register.VirtualIndex];
	}
	ref Info GetInfo(LiveInterval interval) => ref GetInfo(interval.mRegister);

	// Changes by the spiller and by splitting

	void ILiveRangeEditOwner.WillErase(MachineInstr inst)
	{
	}

	bool ILiveRangeEditOwner.CanEraseRegister(Register register)
	{
		let interval = mIntervals[register];
		if (mMap.HasPhysical(register))
		{
			mMatrix.Unassign(interval);
			mBrokenHints.Remove(interval);
			return true;
		}
		// The register is still in the queue. It is dropped when it is its turn.
		interval.Clear();
		return false;
	}

	void ILiveRangeEditOwner.WillShrink(Register register)
	{
		if (!mMap.HasPhysical(register))
			return;
		// It may get a better register after this.
		let interval = mIntervals[register];
		mMatrix.Unassign(interval);
		Enqueue(interval);
	}

	void ILiveRangeEditOwner.DidClone(Register register, Register original)
	{
		if (original.VirtualIndex >= mInfos.Count)
			return;
		// Both can be assigned again since they are smaller than the original.
		GetInfo(original).mStage = .Assign;
		let info = GetInfo(original);
		GetInfo(register) = info;
	}

	// The queue

	void Enqueue(LiveInterval interval)
	{
		if (!mMap.HasPhysical(interval.mRegister) && IsAllocated(interval.mRegister))
			Enqueue(mQueue, interval);
	}

	void Enqueue(MaxHeap<Register> queue, LiveInterval interval)
	{
		var info = ref GetInfo(interval);
		if (info.mStage == .New)
			info.mStage = .Assign;
		queue.Push(((int64)GetPriority(interval, info.mStage) << 31) | (int64)(~interval.mRegister.mID & 0x7FFFFFFF), interval.mRegister);
	}

	uint32 GetPriority(LiveInterval interval, Stage stage)
	{
		let size = (uint32)interval.GetSize();
		// Intervals that could not get a register come after all others. The largest are first again.
		if (stage == .Split)
			return size;
		let regClass = mRegInfo.GetClass(interval.mRegister);
		let isGlobal = regClass.mGlobalPriority || (size / SlotIndex.cInstrDistance > 2 * mClasses.GetNumAllocatable(regClass));
		uint32 priority;
		if ((stage == .Assign) && !isGlobal && !interval.IsEmpty && (mIntervals.GetSingleBlock(interval) != null))
			// Assign the intervals inside blocks in linear order, which is optimal without other constraints.
			priority = Math.Min((uint32)interval.Start.GetApproxInstrDistance(mIndexes.LastIndex), 0xFFFFFF);
		else
			priority = Math.Min(size, 0xFFFFFF) | (1 << 29);
		priority |= ((uint32)regClass.mAllocationPriority << 24) | 0x80000000;
		if (mMap.HasKnownPreference(interval.mRegister))
			priority |= 1 << 30;
		return priority;
	}

	// Assignment

	/// Finds a free register, or one that is worth taking from others because it costs less.
	MCRegister TryAssign(LiveInterval interval, AllocationOrder order, List<Register> created, HashSet<Register> fixedRegisters)
	{
		MCRegister result = 0;
		var place = order.GetEnumerator();
		while ((result == 0) && (place.GetNext() case .Ok(let physical)))
		{
			if (mMatrix.Check(interval, physical) != .None)
				continue;
			if (place.IsHint)
				return physical;
			result = physical;
		}
		if (result == 0)
			return 0;
		let hint = mRegInfo.GetSimpleHint(interval.mRegister);
		if (hint.IsValid && order.IsHint(hint))
		{
			// Only take the hint's register if that does not break as many hints of others.
			var maxCost = EvictionCost() { mBrokenHints = GetCopyCost(interval.mRegister) };
			if (CanEvict(interval, hint.Physical, true, ref maxCost, fixedRegisters))
			{
				Evict(interval, hint.Physical, created);
				return hint.Physical;
			}
			if (SplitAroundHint(hint.Physical, interval, created, order))
				return 0;
			mBrokenHints.Add(interval);
		}
		let cost = mRegisterInfo.GetCostPerUse(result);
		if (cost == 0)
			return result;
		let cheaper = TryEvict(interval, order, created, cost, fixedRegisters);
		return (cheaper != 0) ? cheaper : result;
	}

	uint32 GetCopyCost(Register register) => (uint32)(int32)mRegInfo.GetClass(register).mCopyCost;

	/// Takes a register from the intervals that have it.
	void Evict(LiveInterval interval, MCRegister physical, List<Register> created)
	{
		var info = ref GetInfo(interval);
		if (info.mCascade == 0)
			info.mCascade = mNextCascade++;
		let cascade = info.mCascade;
		let others = scope List<LiveInterval>();
		for (let unit in mRegisterInfo.GetUnits(physical))
			others.AddRange(mMatrix.GetQuery(interval, unit.mUnit).GetInterfering());
		for (let other in others)
		{
			// It is listed for each of its units.
			if (!mMap.HasPhysical(other.mRegister))
				continue;
			mMatrix.Unassign(other);
			GetInfo(other).mCascade = cascade;
			created.Add(other.mRegister);
		}
	}

	/// Whether an interval should take the register of another one.
	bool ShouldEvict(LiveInterval interval, bool isHint, LiveInterval other, bool breaksHint)
	{
		// The other one can be split around this one, which costs less than a copy here.
		if ((GetInfo(other).mStage < .Spill) && isHint && !breaksHint)
			return true;
		return interval.mWeight > other.mWeight;
	}

	/// Whether no virtual register is in the way in another register than the one that an interval has.
	bool CanReassign(LiveInterval interval, MCRegister old)
	{
		for (let physical in scope AllocationOrder(interval.mRegister, mMap, mClasses, mMatrix))
		{
			if (physical == old)
				continue;
			bool isFree = true;
			for (let unit in mRegisterInfo.GetUnits(physical))
			{
				// The queries of the matrix are in use.
				let query = scope LiveIntervalUnion.Query();
				query.Set(0, interval, mMatrix.GetUnion(unit.mUnit));
				if (query.Interferes)
				{
					isFree = false;
					break;
				}
			}
			if (isFree)
				return true;
		}
		return false;
	}

	/// Whether all others can lose a register for less than a cost, which is replaced by the new one then.
	bool CanEvict(LiveInterval interval, MCRegister physical, bool isHint, ref EvictionCost maxCost, HashSet<Register> fixedRegisters)
	{
		if (mMatrix.Check(interval, physical) > .VirtualRegister)
			return false;
		let isLocal = interval.IsEmpty || (mIntervals.GetSingleBlock(interval) != null);
		var cascade = GetInfo(interval).mCascade;
		if (cascade == 0)
			cascade = mNextCascade;
		let regClass = mRegInfo.GetClass(interval.mRegister);
		EvictionCost cost = default;
		for (let unit in mRegisterInfo.GetUnits(physical))
		{
			let others = mMatrix.GetQuery(interval, unit.mUnit).GetInterfering(cEvictionCutoff);
			if (others.Length >= cEvictionCutoff)
				return false;
			// The last one is most likely to be too heavy.
			for (int i = others.Length - 1; i >= 0; i--)
			{
				let other = others[i];
				let otherInfo = GetInfo(other);
				if (fixedRegisters.Contains(other.mRegister) || (otherInfo.mStage == .Done))
					return false;
				let otherClass = mRegInfo.GetClass(other.mRegister);
				// An interval that cannot be spilled must get a register from one that can be, or that has more choice.
				let isUrgent = !interval.IsSpillable &&
					(other.IsSpillable || (mClasses.GetNumAllocatable(regClass) < mClasses.GetNumAllocatable(otherClass)));
				if (cascade == otherInfo.mCascade)
					return false;
				if (cascade < otherInfo.mCascade)
				{
					if (!isUrgent)
						return false;
					// This is only for when there is nothing else.
					cost.mBrokenHints = cost.mBrokenHints &+ (uint32)(10 * (int)otherClass.mCopyCost);
				}
				let breaksHint = mMap.HasPreferredPhysical(other.mRegister);
				if (breaksHint)
					cost.mBrokenHints = cost.mBrokenHints &+ (uint32)(int)otherClass.mCopyCost;
				cost.mMaxWeight = Math.Max(cost.mMaxWeight, other.mWeight);
				if (!(cost < maxCost))
					return false;
				if (isUrgent)
					continue;
				if (!ShouldEvict(interval, isHint, other, breaksHint))
					return false;
				// Another order of assignment does not help inside of a block, unless the other interval can have another register.
				if (!maxCost.IsMax && isLocal && (mIntervals.GetSingleBlock(other) != null) && !CanReassign(other, physical))
					return false;
			}
		}
		maxCost = cost;
		return true;
	}

	/// Whether using a register would make it necessary to save it.
	bool IsUnusedCalleeSaved(MCRegister physical) => (mClasses.GetLastCalleeSavedAlias(physical) != 0) && !mMatrix.IsUsed(physical);

	/// Takes the register from others that costs least. Registers with a higher cost per use than the limit are not considered.
	MCRegister TryEvict(LiveInterval interval, AllocationOrder order, List<Register> created, int costLimit, HashSet<Register> fixedRegisters)
	{
		var limit = order.mOrder.Length;
		var bestCost = EvictionCost() { mBrokenHints = uint32.MaxValue };
		if (costLimit < uint8.MaxValue)
		{
			// This is only for saving code size, so do not break hints or evict heavier intervals.
			bestCost = .() { mMaxWeight = interval.mWeight };
			let regClass = mRegInfo.GetClass(interval.mRegister);
			if (mClasses.GetMinCost(regClass) >= costLimit)
				return 0;
			if (mRegisterInfo.GetCostPerUse(order.mOrder[limit - 1]) >= costLimit)
				limit = mClasses.GetLastCostChange(regClass);
		}
		MCRegister best = 0;
		var place = order.Take(limit);
		while (place.GetNext() case .Ok(let physical))
		{
			// The first use of a callee-saved register costs more than the longer instructions.
			if ((mRegisterInfo.GetCostPerUse(physical) >= costLimit) || ((costLimit == 1) && IsUnusedCalleeSaved(physical)))
				continue;
			if (!CanEvict(interval, physical, false, ref bestCost, fixedRegisters))
				continue;
			best = physical;
			if (place.IsHint)
				break;
		}
		if (best != 0)
			Evict(interval, best, created);
		return best;
	}

	// The last way out

	bool HasTiedDef(Register register)
	{
		for (let operand in mRegInfo.Defs(register))
		{
			if (operand.IsTied)
				return true;
		}
		return false;
	}

	/// Whether all intervals that have a register could get another one. They are added to a set.
	bool MayRecolor(MCRegister physical, LiveInterval interval, SetVector<LiveInterval> candidates, HashSet<Register> fixedRegisters)
	{
		let regClass = mRegInfo.GetClass(interval.mRegister);
		for (let unit in mRegisterInfo.GetUnits(physical))
		{
			let others = mMatrix.GetQuery(interval, unit.mUnit).GetInterfering(cRecoloringCutoff);
			if (others.Length >= cRecoloringCutoff)
				return false;
			for (int i = others.Length - 1; i >= 0; i--)
			{
				let other = others[i];
				let assigned = mMap.GetPhysical(other.mRegister);
				// One of the same class that is done has the same problem, unless it has a larger register or this one is harder to assign.
				if ((GetInfo(other).mStage == .Done) && (mRegInfo.GetClass(other.mRegister) == regClass) &&
					((assigned == physical) || !mRegisterInfo.Overlap(physical, assigned)) &&
					!(HasTiedDef(interval.mRegister) && !HasTiedDef(other.mRegister)))
					return false;
				if (fixedRegisters.Contains(other.mRegister))
					return false;
				candidates.Add(other);
			}
		}
		return true;
	}

	/// Tries to give all intervals that have a register another one. The set has the registers that must stay as they are, and the stack what to restore
	/// if this fails.
	MCRegister Recolor(LiveInterval interval, AllocationOrder order, List<Register> created, HashSet<Register> fixedRegisters, List<Recolored> stack,
		int depth)
	{
		if (depth >= cRecoloringDepth)
			return cFailed;
		let register = interval.mRegister;
		let stackStart = stack.Count;
		fixedRegisters.Add(register);
		let candidates = scope SetVector<LiveInterval>();
		let newRegisters = scope List<Register>();
		let queue = scope MaxHeap<Register>();
		let oldFixed = scope HashSet<Register>();
		for (let physical in order)
		{
			candidates.Clear();
			newRegisters.Clear();
			if ((mMatrix.Check(interval, physical) > .VirtualRegister) || !MayRecolor(physical, interval, candidates, fixedRegisters))
				continue;
			// Assume that it works.
			while (!queue.IsEmpty)
				queue.Pop();
			for (let other in candidates)
			{
				Enqueue(queue, other);
				stack.Add((other, mMap.GetPhysical(other.mRegister)));
				mMatrix.Unassign(other);
			}
			mMatrix.Assign(interval, physical);
			oldFixed.Clear();
			for (let known in fixedRegisters)
				oldFixed.Add(known);
			if (RecolorCandidates(queue, newRegisters, fixedRegisters, stack, depth))
			{
				created.AddRange(newRegisters);
				// The caller assigns it. It can have lost the register if spilling others changed it.
				if (mMap.HasPhysical(register))
				{
					mMatrix.Unassign(interval);
					return physical;
				}
				fixedRegisters.Remove(register);
				return 0;
			}
			fixedRegisters.Clear();
			for (let known in oldFixed)
				fixedRegisters.Add(known);
			mMatrix.Unassign(interval);
			// The registers that were made on the way must be assigned as well.
			for (let added in newRegisters)
			{
				if (!candidates.Contains(mIntervals[added]))
					created.Add(added);
			}
			for (int i = stack.Count - 1; i >= stackStart; i--)
			{
				if (mMap.HasPhysical(stack[i].mInterval.mRegister))
					mMatrix.Unassign(stack[i].mInterval);
			}
			for (int i = stackStart; i < stack.Count; i++)
			{
				let (other, old) = stack[i];
				if (!other.IsEmpty && !mRegInfo.IsUnusedNoDebug(other.mRegister))
					mMatrix.Assign(other, old);
			}
			stack.Resize(stackStart);
		}
		return cFailed;
	}

	bool RecolorCandidates(MaxHeap<Register> queue, List<Register> created, HashSet<Register> fixedRegisters, List<Recolored> stack, int depth)
	{
		while (!queue.IsEmpty)
		{
			let interval = mIntervals[queue.Pop()];
			let physical = SelectOrSplit(interval, created, fixedRegisters, stack, depth + 1);
			// Splitting makes registers that are not assigned.
			if ((physical == cFailed) || ((physical == 0) && !interval.IsEmpty))
				return false;
			if (physical == 0)
				continue;
			mMatrix.Assign(interval, physical);
			fixedRegisters.Add(interval.mRegister);
		}
		return true;
	}

	// Hints that were not followed

	/// A copy between a register and another one.
	struct HintCopy
	{
		public BlockFrequency mFrequency;
		public Register mRegister;
		/// The place of the other register.
		public MCRegister mPhysical;
	}

	void CollectHints(Register register, List<HintCopy> result)
	{
		let regClass = mRegInfo.GetClass(register);
		for (let operand in mRegInfo.OperandsNoDebug(register))
		{
			let inst = operand.mParent;
			if (!inst.IsCopy || operand.IsImplicit)
				continue;
			let otherOperand = inst[operand.IsDef ? 1 : 0];
			let other = otherOperand.Reg;
			if (other == register)
				continue;
			let subReg = operand.SubReg, otherSub = otherOperand.SubReg;
			MCRegister physical;
			if (other.IsPhysical)
			{
				let index = (otherSub != 0) ? otherSub : subReg;
				physical = (index != 0) ? mRegisterInfo.GetMatchingSuperReg(other.Physical, index, regClass) : other.Physical;
			}
			else
			{
				physical = mMap.GetPhysical(other);
				if ((subReg != 0) && (otherSub != 0) && (subReg != otherSub))
					continue;
			}
			if (physical != 0)
				result.Add(.() { mFrequency = mFrequencies[inst.mParent], mRegister = other, mPhysical = physical });
		}
	}

	static BlockFrequency GetBrokenCost(List<HintCopy> copies, MCRegister physical)
	{
		BlockFrequency cost = default;
		for (let copy in ref copies)
		{
			if (copy.mPhysical != physical)
				cost += copy.mFrequency;
		}
		return cost;
	}

	/// Gives registers that are connected to one by copies the same place, if that saves copies.
	void RecolorHints(LiveInterval interval)
	{
		let physical = mMap.GetPhysical(interval.mRegister);
		let copies = scope List<HintCopy>();
		let visited = scope HashSet<Register>();
		let todo = scope List<Register>();
		visited.Add(interval.mRegister);
		todo.Add(interval.mRegister);
		while (!todo.IsEmpty)
		{
			let register = todo.PopBack();
			let current = mMap.GetPhysical(register);
			if (current == 0)
				continue;
			let other = mIntervals[register];
			if ((current != physical) && (!mRegInfo.GetClass(register).Contains(physical) || (mMatrix.Check(other, physical) != .None)))
				continue;
			copies.Clear();
			CollectHints(register, copies);
			if (current != physical)
			{
				if (GetBrokenCost(copies, current) < GetBrokenCost(copies, physical))
					continue;
				mMatrix.Unassign(other);
				mMatrix.Assign(other, physical);
			}
			for (let copy in ref copies)
			{
				if (copy.mRegister.IsVirtual && visited.Add(copy.mRegister))
					todo.Add(copy.mRegister);
			}
		}
	}

	// The main step

	/// Finds a register for an interval, or replaces it by others that are added to a list, and which can include the interval itself. Returns 0 then.
	MCRegister SelectOrSplit(LiveInterval interval, List<Register> created, HashSet<Register> fixedRegisters, List<Recolored> stack, int depth)
	{
		let register = interval.mRegister;
		let order = scope AllocationOrder(register, mMap, mClasses, mMatrix);
		let assigned = TryAssign(interval, order, created, fixedRegisters);
		if (assigned != 0)
			return assigned;
		if (!created.IsEmpty)
			return 0;
		let stage = GetInfo(interval).mStage;
		// Intervals that wait for splitting have tried this.
		if (stage != .Split)
		{
			let evicted = TryEvict(interval, order, created, uint8.MaxValue, fixedRegisters);
			if (evicted != 0)
			{
				let hint = mRegInfo.GetSimpleHint(register);
				if (hint.IsValid && (hint != evicted))
					mBrokenHints.Add(interval);
				return evicted;
			}
		}
		// Wait until all smaller ones have been assigned.
		if (stage < .Split)
		{
			GetInfo(interval).mStage = .Split;
			created.Add(register);
			return 0;
		}
		if ((stage < .Spill) && !interval.IsEmpty)
		{
			let count = created.Count;
			Split(interval, order, created);
			if (created.Count > count)
				return 0;
		}
		if ((stage >= .Done) || !interval.IsSpillable)
			return Recolor(interval, order, created, fixedRegisters, stack, depth);
		{
			let edit = scope LiveRangeEdit(interval, created, mFunc, mIntervals, mMap, this, mDeadRemats);
			mSpiller.Spill(edit, order);
			// Where the new registers are not live, the values stay with the old one, which is in memory.
			for (let register in mSpiller.Spilled)
				mDebugVariables.SplitRegister(register, edit.Registers);
			for (let register in mSpiller.Replaced)
				mDebugVariables.SplitRegister(register, edit.Registers);
		}
		// All that the list has by now is as small as possible.
		SetNewStage(created, .Done);
		return 0;
	}

	void SetNewStage(Span<Register> registers, Stage stage)
	{
		for (let register in registers)
		{
			var info = ref GetInfo(register);
			if (info.mStage == .New)
				info.mStage = stage;
		}
	}
}
