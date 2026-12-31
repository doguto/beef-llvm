// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineLICM.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Moves instructions that compute the same in each iteration out of outermost loops, or out of inner ones where that fails.
class MachineLICM
{
	enum HoistResult
	{
		case NotHoisted, Hoisted;
		/// The value is available outside, and the instruction is gone.
		case Erased;
	}

	typealias InstrsByOpcode = Dictionary<int, List<MachineInstr>>;

	/// With a profile, how much hotter than the block of an instruction the target may be.
	const int cMaxFrequencyRatio = 100;
	/// Below blocks with so many successors nothing is hoisted, as the values would live long and be of use on few paths.
	const int cManySuccessors = 25;

	MachineFunction mFunc;
	MachinePassManager mManager;
	TargetInstrInfo mInstrInfo;
	TargetRegisterInfo mRegisterInfo;
	MachineRegisterInfo mRegInfo;
	MachineLoop mLoop;
	Dictionary<MachineLoop, bool> mCanHoistLoads = new .() ~ delete _;

	// For virtual registers only

	HashSet<Register> mSeen = new .() ~ delete _;
	/// By pressure set, at the current place.
	int32[] mPressure ~ delete _;
	/// The pressure at the entry of the block and of its dominators in the loop.
	List<int32[]> mEntryPressures = new .() ~ DeleteContainerAndItems!(_);
	/// What has been moved to preheaders, for common subexpressions. Also has what was in the first of them before.
	List<(MachineBasicBlock mBlock, InstrsByOpcode mInstrs)> mAvailable = new .() ~ { ClearAvailable(); delete _; };
	/// Whether the block runs in each iteration, once that is known.
	bool? mIsGuaranteed;

	this(MachineFunction func, MachinePassManager manager)
	{
		mFunc = func;
		mManager = manager;
		mInstrInfo = func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mRegInfo = func.mRegInfo;
	}

	/// Before register allocation.
	public static void RunEarly(MachineFunction func, MachinePassManager manager) => Run(func, manager, true);
	/// After it. Only takes physical registers that nothing else in the loop needs.
	public static void RunLate(MachineFunction func, MachinePassManager manager) => Run(func, manager, false);

	static void Run(MachineFunction func, MachinePassManager manager, bool isEarly)
	{
		if (func.SkipsOptimizations)
			return;
		let pass = scope Self(func, manager);
		let loops = manager.Loops;
		pass.FindLoopsWithoutStores(loops);
		if (isEarly)
			pass.mPressure = new int32[func.mRegisterInfo.NumPressureSets];
		for (int i = loops.mTopLevel.Count - 1; i >= 0; i--)
		{
			pass.mLoop = loops.mTopLevel[i];
			if (isEarly)
				pass.HoistVirtual();
			else
				pass.HoistPhysical();
		}
	}

	void FindLoopsWithoutStores(MachineLoopInfo loops)
	{
		let preorder = scope List<MachineLoop>();
		let work = scope List<MachineLoop>()..AddRange(loops.mTopLevel);
		while (!work.IsEmpty)
		{
			let loop = work.PopBack();
			mCanHoistLoads[loop] = true;
			preorder.Add(loop);
			for (let inner in loop.mSubLoops)
				work.Add((.)inner);
		}
		// Inner loops first. What is in one is in all around it.
		for (int i = preorder.Count - 1; i >= 0; i--)
		{
			let loop = preorder[i];
			if (!mCanHoistLoads[loop] || !HasBarrier(loop))
				continue;
			for (var outer = loop; outer != null; outer = outer.Parent)
				mCanHoistLoads[outer] = false;
		}
	}

	static bool HasBarrier(MachineLoop loop)
	{
		for (let block in loop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.IsLoadFoldBarrier || inst.MayStore || inst.IsCall || (inst.MayLoad && inst.HasOrderedMemoryRef))
					return true;
			}
		}
		return false;
	}

	MachineBasicBlock GetOrCreatePreheader()
	{
		if (mLoop.Preheader != null)
			return mLoop.Preheader;
		return mLoop.Predecessor?.SplitCriticalEdge(mLoop.Header, mManager);
	}

	bool IsInLandingPadLoop(MachineBasicBlock block)
	{
		let loop = mManager.Loops.GetLoop(block);
		return (loop != null) && loop.Header.mIsEHPad;
	}

	// Physical registers

	/// Units of registers that are defined once in the loop or live into a block, and of those that are defined more often.
	struct RegUnits
	{
		public BitVector mDefined, mClobbered;

		public bool IsClobbered(MCRegUnit unit) => mClobbered[unit];
		public bool IsChanged(MCRegUnit unit) => mDefined[unit] || mClobbered[unit];
	}

	void HoistPhysical()
	{
		let preheader = GetOrCreatePreheader();
		if (preheader == null)
			return;
		RegUnits units = .() { mDefined = scope .(), mClobbered = scope .() };
		units.mDefined.Resize(mRegisterInfo.NumRegUnits);
		units.mClobbered.Resize(mRegisterInfo.NumRegUnits);
		let candidates = scope List<(MachineInstr mInst, MCRegister mDef, int? mReload)>();
		let storedSlots = scope HashSet<int>();
		for (let block in mLoop.mBlocks)
		{
			if (IsInLandingPadLoop(block))
				continue;
			for (let liveIn in block.mLiveIns)
				AddUnits(units.mDefined, liveIn.mRegister);
			// Funclet entry blocks will clobber all registers
			if (block.mIsEHFuncletEntry && (mRegisterInfo.NoPreservedMask != null))
				units.mClobbered.AddAll();
			if (block.mIsEHPad)
			{
				AddUnits(units.mClobbered, mRegisterInfo.GetExceptionPointer(mFunc.mSource));
				AddUnits(units.mClobbered, mRegisterInfo.GetExceptionSelector(mFunc.mSource));
			}
			mIsGuaranteed = null;
			for (let inst in block.Instructions)
			{
				if (FindCandidate(inst, units, storedSlots, let def, let reload))
					candidates.Add((inst, def, reload));
			}
		}

		// What the branch to the loop uses must not change in front of it.
		let ofTerminator = scope BitVector();
		ofTerminator.Resize(mRegisterInfo.NumRegUnits);
		if (preheader.FirstTerminator != null)
		{
			for (let operand in ref preheader.FirstTerminator.mOperands)
			{
				if (operand.IsReg)
					AddUnits(ofTerminator, operand.Reg.PhysicalOrNone);
			}
		}
		// Now all definitions in the loop are known.
		for (let (inst, def, reload) in candidates)
		{
			if (((reload != null) && storedSlots.Contains(reload.Value)) || !IsSafe(inst, def, units, ofTerminator))
				continue;
			preheader.Splice(preheader.FirstTerminator, inst.mParent, inst, inst.NextBundle);
			inst.mDebugLoc = null;
			KeepAliveInLoop(def);
		}
	}

	void AddUnits(BitVector units, MCRegister register)
	{
		if (register == 0)
			return;
		for (let part in mRegisterInfo.GetUnits(register))
			units.Add(part.mUnit);
	}

	void AddClobbered(BitVector units, uint8* mask)
	{
		for (int register = 1; register < mRegisterInfo.NumRegisters; register++)
		{
			if (MachineOperand.Clobbers(mask, (.)register))
				AddUnits(units, (.)register);
		}
	}

	static bool StoresToSlot(MachineInstr inst, int slot)
	{
		if (!inst.MayStore)
			return false;
		if (inst.MemOperands.IsEmpty)
			return true;
		for (let memory in inst.MemOperands)
		{
			if (memory.IsStore && (memory.PseudoValue?.mKind == .FixedStack) && (memory.PseudoValue.mFrameIndex == slot))
				return true;
		}
		return false;
	}

	/// Takes note of what an instruction defines, and says whether it may move as far as is known by now. reload is the slot of a spilled register.
	bool FindCandidate(MachineInstr inst, RegUnits units, HashSet<int> storedSlots, out MCRegister def, out int? reload)
	{
		def = 0;
		reload = null;
		bool isRuledOut = false, variesInLoop = false;
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsFrameIndex)
			{
				if (mFunc.mFrame[operand.Index].mIsSpillSlot && StoresToSlot(inst, operand.Index))
					storedSlots.Add(operand.Index);
				variesInLoop = true;
			}
			else if (operand.IsRegMask)
				AddClobbered(units.mClobbered, operand.Mask);
			else if (operand.IsReg && operand.Reg.IsValid)
			{
				let register = operand.Reg.Physical;
				if (!operand.IsDef)
				{
					// Also looks at definitions further up, which may be dead. A second look at the end covers those further down.
					for (let part in mRegisterInfo.GetUnits(register))
						variesInLoop |= units.IsChanged(part.mUnit);
					continue;
				}
				if (!operand.IsDead)
				{
					// More than one result is too much to look after.
					isRuledOut |= def != 0;
					if (def == 0)
						def = register;
				}
				for (let part in mRegisterInfo.GetUnits(register))
				{
					if (units.mDefined[part.mUnit])
						units.mClobbered.Add(part.mUnit);
					isRuledOut |= units.IsClobbered(part.mUnit);
					units.mDefined.Add(part.mUnit);
				}
			}
		}
		if ((def == 0) || isRuledOut)
			return false;
		if (!variesInLoop && IsMovable(inst, mLoop))
			return true;
		if (!mInstrInfo.IsLoadFromStackSlot(inst, let slot).IsValid || !mFunc.mFrame[slot].mIsSpillSlot)
			return false;
		reload = slot;
		return true;
	}

	bool IsSafe(MachineInstr inst, MCRegister def, RegUnits units, BitVector ofTerminator)
	{
		for (let part in mRegisterInfo.GetUnits(def))
		{
			if (units.IsClobbered(part.mUnit) || ofTerminator[part.mUnit])
				return false;
		}
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.IsUse || !operand.Reg.IsValid)
				continue;
			for (let part in mRegisterInfo.GetUnits(operand.Reg.Physical))
			{
				if (units.IsChanged(part.mUnit))
					return false;
			}
		}
		return true;
	}

	void KeepAliveInLoop(MCRegister register)
	{
		for (let block in mLoop.mBlocks)
		{
			if (!block.IsLiveIn(register))
				block.AddLiveIn(register);
			for (let inst in block.Instructions)
			{
				for (var operand in ref inst.mOperands)
				{
					if (operand.IsReg && operand.IsUse && operand.Reg.IsValid && mRegisterInfo.Overlap(register, operand.Reg.Physical))
						operand.IsKill = false;
				}
			}
		}
	}

	// Virtual registers

	void HoistVirtual()
	{
		let preheader = GetOrCreatePreheader();
		if (preheader == null)
			return;
		// Dominators come first.
		let scopes = scope List<MachineDomTreeNode>();
		let work = scope List<MachineDomTreeNode>();
		work.Add(mManager.Dominators.GetNode(mLoop.Header));
		while (!work.IsEmpty)
		{
			let node = work.PopBack();
			if (IsInLandingPadLoop(node.mBlock) || !mLoop.Contains(node.mBlock))
				continue;
			scopes.Add(node);
			if (node.mBlock.mSuccessors.Count >= cManySuccessors)
				continue;
			for (int i = node.mChildren.Count - 1; i >= 0; i--)
				work.Add(node.mChildren[i]);
		}
		if (scopes.IsEmpty)
			return;
		// The children that are still to be done, also those outside the loop. Scopes of blocks with such children stay open, as in upstream.
		let openChildren = scope Dictionary<MachineDomTreeNode, int>();
		for (let node in scopes)
			openChildren[node] = (node.mBlock.mSuccessors.Count >= cManySuccessors) ? 0 : node.mChildren.Count;
		mSeen.Clear();
		ClearAndDeleteItems!(mEntryPressures);
		InitPressure(preheader);
		for (let node in scopes)
		{
			let entry = new int32[mPressure.Count];
			mPressure.CopyTo(entry);
			mEntryPressures.Add(entry);
			mIsGuaranteed = null;
			for (let inst in node.mBlock.Instructions)
			{
				var result = Hoist(inst, preheader, mLoop);
				if (result == .NotHoisted)
					result = HoistFromInnerLoop(inst);
				if (result != .Erased)
					UpdatePressure(inst);
			}
			// Leaves the block, and its dominators if this was their last child.
			for (var done = node; openChildren[done] == 0;)
			{
				delete mEntryPressures.PopBack();
				if ((done == scopes[0]) || (--openChildren[done.mIDom] != 0))
					break;
				done = done.mIDom;
			}
		}
		ClearAvailable();
	}

	void ClearAvailable()
	{
		for (let (_, instrs) in mAvailable)
			DeleteDictionaryAndValues!(instrs);
		mAvailable.Clear();
	}

	/// Tries the loops between mLoop and the instruction, outer ones first.
	HoistResult HoistFromInnerLoop(MachineInstr inst)
	{
		let inner = scope List<MachineLoop>();
		for (var loop = mManager.Loops.GetLoop(inst.mParent); loop != mLoop; loop = loop.Parent)
			inner.Add(loop);
		while (!inner.IsEmpty)
		{
			let loop = inner.PopBack();
			if (loop.Preheader == null)
				continue;
			let result = Hoist(inst, loop.Preheader, loop);
			if (result != .NotHoisted)
				return result;
		}
		return .NotHoisted;
	}

	HoistResult Hoist(MachineInstr original, MachineBasicBlock preheader, MachineLoop loop)
	{
		var inst = original;
		if ((mFunc.mSource.EntryCount != null) && IsMuchHotter(preheader, inst.mParent))
			return .NotHoisted;
		if (!IsInvariant(inst, loop) || !IsProfitable(inst, loop))
		{
			inst = ExtractLoad(inst, loop);
			if (inst == null)
				return .NotHoisted;
		}
		if (mAvailable.IsEmpty)
		{
			let instrs = AddAvailable(preheader);
			for (let known in preheader.Instructions)
				AddInstr(instrs, known);
		}
		for (let (block, instrs) in mAvailable)
		{
			if (mManager.Dominators.Dominates(block, inst.mParent) && instrs.TryGetValue(inst.Opcode, let same) && UseAvailable(inst, same))
				return .Erased;
		}
		preheader.Splice(preheader.FirstTerminator, inst.mParent, inst, inst.NextBundle);
		inst.mDebugLoc = null;
		// Its registers are now live in the blocks that lead here.
		let cost = GetCost(inst, false, false, .. scope .());
		for (let pressure in mEntryPressures)
		{
			for (let (set, weight) in cost)
				pressure[set] += weight;
		}
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.IsDef && !operand.IsDead)
				mRegInfo.ClearKillFlags(operand.Reg);
		}
		InstrsByOpcode target = null;
		for (let (block, instrs) in mAvailable)
		{
			if (block == preheader)
				target = instrs;
		}
		AddInstr(target ?? AddAvailable(preheader), inst);
		return (inst == original) ? .Hoisted : .Erased;
	}

	InstrsByOpcode AddAvailable(MachineBasicBlock block)
	{
		let instrs = new InstrsByOpcode();
		mAvailable.Add((block, instrs));
		return instrs;
	}

	static void AddInstr(InstrsByOpcode instrs, MachineInstr inst)
	{
		if (instrs.TryAdd(inst.Opcode, ?, let list))
			*list = new .();
		(*list).Add(inst);
	}

	bool IsMuchHotter(MachineBasicBlock block, MachineBasicBlock source)
	{
		let frequency = mManager.Frequencies[source].mValue;
		return (frequency == 0) || ((double)mManager.Frequencies[block].mValue / (double)frequency > cMaxFrequencyRatio);
	}

	// What may move

	bool IsMovable(MachineInstr inst, MachineLoop loop)
	{
		bool crossesStore = !mCanHoistLoads[loop];
		if (!inst.IsSafeToMove(ref crossesStore) && !IsInvariantStore(inst))
			return false;
		// A load that may not run in each iteration could trap in front of the loop.
		if (inst.MayLoad && !MayLoadFromGOTOrConstantPool(inst) && !IsGuaranteedToExecute(inst.mParent, loop))
			return false;
		return !inst.IsConvergent;
	}

	bool IsInvariant(MachineInstr inst, MachineLoop loop) => IsMovable(inst, loop) && loop.IsInvariant(inst);

	static bool MayLoadFromGOTOrConstantPool(MachineInstr inst)
	{
		if (inst.MemOperands.IsEmpty)
			return true;
		for (let memory in inst.MemOperands)
		{
			let value = memory.PseudoValue;
			if ((value != null) && ((value.mKind == .GOT) || (value.mKind == .ConstantPool)))
				return true;
		}
		return false;
	}

	/// Whether a store only uses registers that keep their values over calls.
	bool IsInvariantStore(MachineInstr inst)
	{
		if (!inst.MayStore || inst.HasUnmodeledSideEffects)
			return false;
		bool hasRegister = false;
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg)
			{
				let register = mRegInfo.LookThroughCopies(operand.Reg);
				if (!register.IsPhysical || !mRegisterInfo.IsCallerPreservedPhysReg(register.Physical, mFunc))
					return false;
				hasRegister = true;
			}
			else if (!operand.IsImm)
				return false;
		}
		return hasRegister;
	}

	bool IsCopyForInvariantStore(MachineInstr inst)
	{
		if (!inst.IsCopy || !inst[1].Reg.IsPhysical || !mRegisterInfo.IsCallerPreservedPhysReg(inst[1].Reg.Physical, mFunc))
			return false;
		for (let user in mRegInfo.UseInstructions(inst[0].Reg))
		{
			if (IsInvariantStore(user))
				return true;
		}
		return false;
	}

	/// Whether a block runs in each iteration.
	bool IsGuaranteedToExecute(MachineBasicBlock block, MachineLoop loop)
	{
		// The answer for the first loop that asks holds for the block, as in upstream.
		if (mIsGuaranteed.HasValue)
			return mIsGuaranteed.Value;
		bool result = true;
		if (block != loop.Header)
		{
			for (let exiting in loop.GetExitingBlocks(.. scope .()))
				result &= mManager.Dominators.Dominates(block, exiting);
		}
		mIsGuaranteed = result;
		return result;
	}

	// What should move

	void InitPressure(MachineBasicBlock block)
	{
		mPressure.SetAll(0);
		AddPressure(block);
	}

	/// Registers that are used but not defined in the blocks that lead to the loop count as live.
	void AddPressure(MachineBasicBlock block)
	{
		if (block.mPredecessors.Count == 1)
		{
			let condition = scope List<MachineOperand>();
			if (!mInstrInfo.AnalyzeBranch(block, ?, ?, condition) && condition.IsEmpty)
				AddPressure(block.mPredecessors[0]);
		}
		for (let inst in block.Instructions)
			UpdatePressure(inst, true);
	}

	void UpdatePressure(MachineInstr inst, bool countsUnseen = false)
	{
		for (let (set, weight) in GetCost(inst, true, countsUnseen, .. scope .()))
			mPressure[set] = Math.Max(mPressure[set] + weight, 0);
	}

	/// By how much an instruction changes the pressure, by pressure set. marksSeen says to keep track of the registers at the current place.
	void GetCost(MachineInstr inst, bool marksSeen, bool countsUnseen, Dictionary<int, int32> cost)
	{
		if (inst.IsImplicitDef)
			return;
		for (int i < inst.mDesc.NumOperands)
		{
			if (!inst[i].IsReg || inst[i].IsImplicit || !inst[i].Reg.IsVirtual)
				continue;
			let register = inst[i].Reg;
			let isNew = marksSeen && mSeen.Add(register);
			let regClass = mRegInfo.GetClass(register);
			int32 weight = 0;
			if (inst[i].IsDef)
				weight = regClass.mPressureWeight;
			else
			{
				let isKill = inst[i].IsKill || mRegInfo.HasOneUseNoDebug(register);
				if (isNew && !isKill && countsUnseen)
					weight = regClass.mPressureWeight;
				else if (!isNew && isKill)
					weight = -regClass.mPressureWeight;
			}
			if (weight == 0)
				continue;
			for (let set in regClass.mPressureSets)
			{
				if (cost.TryAdd(set, ?, let sum))
					*sum = 0;
				*sum += weight;
			}
		}
	}

	bool CausesHighPressure(Dictionary<int, int32> cost, bool isCheap)
	{
		for (let (set, weight) in cost)
		{
			if (weight <= 0)
				continue;
			// It is not worth a register if computing it is as good as a copy.
			if (isCheap)
				return true;
			let limit = mRegisterInfo.GetPressureSetLimit(set);
			for (let pressure in mEntryPressures)
			{
				if (pressure[set] + weight >= limit)
					return true;
			}
		}
		return false;
	}

	/// Whether a value ends up in a PHI in the loop or behind it, for which it would need a copy.
	bool HasPHIUse(MachineInstr inst, MachineLoop loop)
	{
		let work = scope List<MachineInstr>();
		work.Add(inst);
		while (!work.IsEmpty)
		{
			for (let operand in ref work.PopBack().mOperands)
			{
				if (!operand.IsReg || !operand.IsDef || !operand.Reg.IsVirtual)
					continue;
				for (let user in mRegInfo.UseInstructions(operand.Reg))
				{
					if (user.IsPHI)
					{
						if (loop.Contains(user) || IsExit(user.mParent, loop))
							return true;
					}
					else if (user.IsCopy && loop.Contains(user))
						work.Add(user);
				}
			}
		}
		return false;
	}

	static bool IsExit(MachineBasicBlock block, MachineLoop loop)
	{
		for (let pred in block.mPredecessors)
		{
			if (loop.Contains(pred))
				return true;
		}
		return false;
	}

	/// Whether something in the loop has to wait long for a register.
	bool IsWaitedFor(MachineInstr inst, Register register, MachineLoop loop)
	{
		if (!mInstrInfo.IsHighLatencyDef(inst.Opcode))
			return false;
		for (let user in mRegInfo.UseInstructionsNoDebug(register))
		{
			if (!user.IsCopyLike && loop.Contains(user))
				return true;
		}
		return false;
	}

	bool IsProfitable(MachineInstr inst, MachineLoop loop)
	{
		if (inst.IsImplicitDef || IsCopyForInvariantStore(inst))
			return true;
		// Upstream also asks the itineraries of old scheduling models for latencies, which X86 has none of.
		let isCheap = mInstrInfo.IsAsCheapAsAMove(inst) || inst.IsSubregToReg;
		let needsCopy = HasPHIUse(inst, loop);
		if (isCheap && needsCopy)
			return false;
		// The register allocator can compute it again where that is better.
		if (mInstrInfo.IsTriviallyReMaterializable(inst))
			return true;
		for (int i < inst.mDesc.NumOperands)
		{
			if (inst[i].IsReg && inst[i].IsDef && !inst[i].IsImplicit && inst[i].Reg.IsVirtual && IsWaitedFor(inst, inst[i].Reg, loop))
				return true;
		}
		let cost = GetCost(inst, false, false, .. scope .());
		if (!CausesHighPressure(cost, isCheap))
			return true;
		// The rest costs registers.
		if (needsCopy || (!IsGuaranteedToExecute(inst.mParent, loop) && !IsAvailable(inst)))
			return false;
		if ((inst.IsCopy || inst.IsRegSequence) && inst[0].Reg.IsVirtual && !UsesVaryingPhysReg(inst) && IsInvariant(inst, loop))
		{
			// Users that can follow make up for it.
			let isHigh = CausesHighPressure(cost, false);
			for (let user in mRegInfo.UseInstructionsNoDebug(inst[0].Reg))
			{
				if (loop.Contains(user) && (!isHigh || loop.IsInvariant(user, inst[0].Reg)))
					return true;
			}
		}
		return inst.IsDereferenceableInvariantLoad;
	}

	bool UsesVaryingPhysReg(MachineInstr inst)
	{
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg && !operand.IsDef && operand.Reg.IsPhysical && !mRegInfo.IsConstantPhysReg(operand.Reg.Physical))
				return true;
		}
		return false;
	}

	/// Splits an instruction that folds a load, if the load can be hoisted. Returns the load.
	MachineInstr ExtractLoad(MachineInstr inst, MachineLoop loop)
	{
		if (inst.CanFoldAsLoad || !inst.IsDereferenceableInvariantLoad)
			return null;
		let opcode = mInstrInfo.GetOpcodeAfterMemoryUnfold(inst.Opcode, true, false, let index);
		if (opcode == 0)
			return null;
		let register = mRegInfo.CreateVirtual(mInstrInfo.GetRegClass(mInstrInfo.Get(opcode), index));
		let added = scope List<MachineInstr>();
		if (!mInstrInfo.UnfoldMemoryOperand(mFunc, inst, register, true, false, added))
			Runtime.FatalError("an instruction with a known form without memory operand cannot be unfolded");
		for (let part in added)
			inst.mParent.Insert(part, inst);
		if (!IsInvariant(added[0], loop) || !IsProfitable(added[0], loop))
		{
			for (let part in added)
				part.Erase();
			return null;
		}
		UpdatePressure(added[1]);
		inst.Erase();
		return added[0];
	}

	// Common subexpressions

	MachineInstr FindSame(MachineInstr inst, List<MachineInstr> known)
	{
		for (let other in known)
		{
			if (mInstrInfo.ProduceSameValue(inst, other, mRegInfo))
				return other;
		}
		return null;
	}

	static bool CanBeShared(MachineInstr inst) => !inst.IsImplicitDef && (!inst.MayLoad || inst.IsDereferenceableInvariantLoad);

	/// Whether a dominating preheader has the value already.
	bool IsAvailable(MachineInstr inst)
	{
		if (!CanBeShared(inst))
			return false;
		for (let (block, instrs) in mAvailable)
		{
			if (mManager.Dominators.Dominates(block, inst.mParent) && instrs.TryGetValue(inst.Opcode, let same) && (FindSame(inst, same) != null))
				return true;
		}
		return false;
	}

	/// Replaces an instruction by one of those that are given, if possible.
	bool UseAvailable(MachineInstr inst, List<MachineInstr> known)
	{
		if (!CanBeShared(inst))
			return false;
		let same = FindSame(inst, known);
		if (same == null)
			return false;
		let defs = scope List<int>();
		for (int i < inst.NumOperands)
		{
			if (inst[i].IsReg && inst[i].IsDef && !inst[i].Reg.IsPhysical)
				defs.Add(i);
		}
		let oldClasses = scope List<TargetRegisterClass>();
		for (let i in defs)
		{
			let register = same[i].Reg;
			oldClasses.Add(mRegInfo.GetClass(register));
			if (mRegInfo.ConstrainClass(register, mRegInfo.GetClass(inst[i].Reg)) != null)
				continue;
			for (int j < oldClasses.Count - 1)
				mRegInfo.SetClass(same[defs[j]].Reg, oldClasses[j]);
			return false;
		}
		for (let i in defs)
		{
			let register = same[i].Reg;
			mRegInfo.ReplaceRegister(inst[i].Reg, register);
			mRegInfo.ClearKillFlags(register);
			if (!mRegInfo.HasNoUsesNoDebug(register))
				same[i].IsDead = false;
		}
		inst.Erase();
		return true;
	}
}
