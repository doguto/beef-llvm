// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/RegAllocFast.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Assigns ascending numbers to the instructions of a block, which tell quickly which of two comes first.
class InstrPosIndexes
{
	const uint64 cDistance = 1024;

	MachineBasicBlock mBlock;
	Dictionary<MachineInstr, uint64> mIndices = new .() ~ delete _;
	bool mIsInitialized;

	public void Reset() => mIsInitialized = false;

	void Init(MachineBasicBlock block)
	{
		mBlock = block;
		mIndices.Clear();
		uint64 last = 0;
		for (var inst = block.mFirst; inst != null; inst = inst.NextBundle)
		{
			last += cDistance;
			mIndices[inst] = last;
		}
	}

	/// If the instruction is new, it tries to assign a number without affecting those of the others. Returns whether all have changed.
	bool GetIndex(MachineInstr inst, out uint64 index)
	{
		if (!mIsInitialized)
		{
			Init(inst.mParent);
			mIsInitialized = true;
			index = mIndices[inst];
			return true;
		}
		if (mIndices.TryGetValue(inst, out index))
			return false;
		// The number of consecutive instructions without a number around this one, from start up to end.
		uint64 distance = 1;
		var start = inst, end = inst.NextBundle;
		while ((start != mBlock.mFirst) && !mIndices.ContainsKey(start.PrevBundle))
		{
			start = start.PrevBundle;
			distance++;
		}
		while ((end != null) && !mIndices.ContainsKey(end))
		{
			end = end.NextBundle;
			distance++;
		}
		uint64 last = (start == mBlock.mFirst) ? 0 : mIndices[start.PrevBundle];
		// We want the gaps between two adjacent instructions to be as large as possible.
		let step = (end == null) ? cDistance : (mIndices[end] - last) / (distance + 1);
		// Start again if there is no room or if all instructions are new.
		if ((step == 0) || ((last == 0) && (step == cDistance)))
		{
			Init(mBlock);
			index = mIndices[inst];
			return true;
		}
		for (var added = start; added != end; added = added.NextBundle)
		{
			last += step;
			mIndices[added] = last;
		}
		index = mIndices[inst];
		return false;
	}

	public bool Dominates(MachineInstr a, MachineInstr b)
	{
		GetIndex(a, var indexA);
		if (GetIndex(b, let indexB))
			GetIndex(a, out indexA);
		return indexA < indexB;
	}
}

/// Allocates registers block by block from the end, and keeps values that live in several blocks in memory. This is for code without optimization.
class RegAllocFast
{
	/// What we know about a live virtual register.
	class LiveReg
	{
		/// The last instruction that uses it, in the order of the program.
		public MachineInstr mLastUse;
		public Register mVirtual;
		/// Where it is at this point, or 0.
		public MCRegister mPhysical;
		public bool mIsLiveOut;
		public bool mIsReloaded;
		/// It could not be allocated.
		public bool mHasError;

		public this(Register register)
		{
			mVirtual = register;
		}
	}

	// What a register unit has: one of these states, or the number of a virtual register, for which mLive has the other direction.
	const uint32 cFree = 0;
	/// Assigned before register allocation, for example for a parameter.
	const uint32 cPreAssigned = 1;
	const uint32 cLiveIn = 2;

	const uint32 cSpillClean = 50;
	const uint32 cSpillDirty = 100;
	const uint32 cSpillPreferenceBonus = 20;
	const uint32 cSpillImpossible = uint32.MaxValue;

	MachineFunction mFunc;
	MachineRegisterInfo mRegInfo;
	TargetRegisterInfo mRegisterInfo;
	TargetInstrInfo mInstrInfo;
	RegisterClassInfo mClasses ~ delete _;
	MachineBasicBlock mBlock;
	/// By virtual register the stack slot, or -1.
	int32[] mSlots ~ delete _;
	/// In the order in which they were added, and by virtual register.
	List<LiveReg> mLive = new .() ~ DeleteContainerAndItems!(_);
	LiveReg[] mLiveByIndex ~ delete _;
	/// The registers of the operands of a bundle.
	Dictionary<Register, LiveReg> mBundleRegisters = new .() ~ delete _;
	bool[] mMayLiveAcrossBlocks ~ delete _;
	uint32[] mUnitStates ~ delete _;
	List<MachineInstr> mCoalesced = new .() ~ delete _;
	/// Tracks register units that the current instruction uses, and so cannot be allocated. A value is the generation of the instruction, plus 1 if
	/// it is not solely a use of a physical register. Older generations mean that the unit is unused.
	uint32[] mUsedInInstr ~ delete _;
	uint32 mGeneration;
	List<int> mDefOperands = new .() ~ delete _;
	List<uint8*> mMasks = new .() ~ delete _;
	InstrPosIndexes mPositions = new .() ~ delete _;
	/// The debug values that refer to a register, and get its stack slot if it is spilled.
	Dictionary<Register, List<MachineInstr>> mLiveDebugValues = new .() ~ DeleteDictionaryAndValues!(_);
	/// Those in the current block that came before the register had a physical one.
	Dictionary<Register, List<MachineInstr>> mDanglingValues = new .() ~ DeleteDictionaryAndValues!(_);
	String mError;

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let allocator = scope RegAllocFast(func, manager.mError);
		for (let block in func.Blocks)
			allocator.AllocateBlock(block);
		func.mRegInfo.ClearVirtual();
		func.mProperties |= .NoVRegs;
		func.mProperties &= ~.IsSSA;
	}

	this(MachineFunction func, String error)
	{
		mFunc = func;
		mError = error;
		mRegInfo = func.mRegInfo;
		mRegisterInfo = func.mRegisterInfo;
		mInstrInfo = func.mInstrInfo;
		mRegInfo.FreezeReservedRegs();
		mClasses = new .(func);
		mUnitStates = new .[mRegisterInfo.NumRegUnits];
		mUsedInInstr = new .[mRegisterInfo.NumRegUnits];
		let count = mRegInfo.NumVirtual;
		mSlots = new .[count];
		for (int i < count)
			mSlots[i] = -1;
		mLiveByIndex = new .[count];
		mMayLiveAcrossBlocks = new .[count];
	}

	// Register units

	void SetState(MCRegister register, uint32 state)
	{
		for (let unit in mRegisterInfo.GetUnits(register))
			mUnitStates[unit.mUnit] = state;
	}

	uint32 GetFirstState(MCRegister register) => mUnitStates[mRegisterInfo.GetUnits(register)[0].mUnit];

	bool IsFree(MCRegister register)
	{
		for (let unit in mRegisterInfo.GetUnits(register))
		{
			if (mUnitStates[unit.mUnit] != cFree)
				return false;
		}
		return true;
	}

	LiveReg Find(uint32 id) => mLiveByIndex[Register(id).VirtualIndex];

	void SetUsed(MCRegister register, uint32 value)
	{
		for (let unit in mRegisterInfo.GetUnits(register))
			mUsedInInstr[unit.mUnit] = value;
	}

	void MarkUsed(MCRegister register) => SetUsed(register, mGeneration | 1);

	bool IsClobberedByMasks(MCRegister register)
	{
		for (let mask in mMasks)
		{
			if (MachineOperand.Clobbers(mask, register))
				return true;
		}
		return false;
	}

	/// Whether the current instruction uses the register or an alias of it.
	bool IsUsed(MCRegister register, bool looksAtPhysical)
	{
		if (looksAtPhysical && IsClobberedByMasks(register))
			return true;
		for (let unit in mRegisterInfo.GetUnits(register))
		{
			if (mUsedInInstr[unit.mUnit] >= (mGeneration | (looksAtPhysical ? 0 : 1)))
				return true;
		}
		return false;
	}

	// Stack slots

	int GetSlot(Register register)
	{
		var slot = ref mSlots[register.VirtualIndex];
		if (slot != -1)
			return slot;
		let regClass = mRegInfo.GetClass(register);
		var align = (uint64)regClass.mSpillAlignment / 8;
		let current = mFunc.mSubtarget.FrameLowering.mStackAlign;
		if ((align > current) && !mRegisterInfo.CanRealignStack(mFunc))
			align = current;
		slot = (.)mFunc.mFrame.CreateSpillObject(regClass.mSpillSize / 8, align);
		return slot;
	}

	void Spill(MachineInstr before, Register register, MCRegister physical, bool isKill) =>
		mInstrInfo.StoreRegToStackSlot(mBlock, before, physical, isKill, GetSlot(register), mRegInfo.GetClass(register), register);

	void Reload(MachineInstr before, Register register, MCRegister physical) =>
		mInstrInfo.LoadRegFromStackSlot(mBlock, before, physical, GetSlot(register), mRegInfo.GetClass(register), register);

	/// Whether it stores a live-in register in a block that is the target of an inline asm goto. That must stay in front of the reloads, so that we do
	/// not read a stack slot that has no value.
	bool MayBeSpillFromInlineAsmBr(MachineInstr inst)
	{
		if ((inst == null) || !inst.mParent.mIsInlineAsmBrIndirectTarget)
			return false;
		if (!mInstrInfo.IsStoreToStackSlot(inst, let slot).IsValid || !mFunc.mFrame[slot].mIsSpillSlot)
			return false;
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.Reg.IsValid && inst.mParent.IsLiveIn(operand.Reg.Physical))
				return true;
		}
		return false;
	}

	/// How many uses or definitions we look at.
	const int cLimit = 8;

	/// Returns false if the register does certainly not live out of the current block.
	bool MayLiveOut(Register register)
	{
		var acrossBlocks = ref mMayLiveAcrossBlocks[register.VirtualIndex];
		if (acrossBlocks)
			return !mBlock.mSuccessors.IsEmpty;
		MachineInstr loopDef = null;
		// If this block loops back to itself, it is necessary to check whether the use comes after the definition.
		if (mBlock.IsSuccessor(mBlock))
		{
			for (let def in mRegInfo.DefInstructions(register))
			{
				if (def.mParent != mBlock)
				{
					acrossBlocks = true;
					return true;
				}
				if ((loopDef == null) || mPositions.Dominates(def, loopDef))
					loopDef = def;
			}
			if (loopDef == null)
			{
				acrossBlocks = true;
				return true;
			}
		}
		int count = 0;
		for (let use in mRegInfo.UseInstructionsNoDebug(register))
		{
			if ((use.mParent != mBlock) || (++count >= cLimit))
			{
				acrossBlocks = true;
				// It cannot be live-out if there are no successors.
				return !mBlock.mSuccessors.IsEmpty;
			}
			// Try to handle some simple cases to avoid spilling and reloading every value inside a self looping block.
			if ((loopDef != null) && ((loopDef == use) || !mPositions.Dominates(loopDef, use)))
			{
				acrossBlocks = true;
				return true;
			}
		}
		return false;
	}

	/// Notes registers that may be live into the current block.
	void CheckLiveIn(Register register)
	{
		var acrossBlocks = ref mMayLiveAcrossBlocks[register.VirtualIndex];
		if (acrossBlocks)
			return;
		int count = 0;
		for (let def in mRegInfo.DefInstructions(register))
		{
			if ((def.mParent != mBlock) || (++count >= cLimit))
			{
				acrossBlocks = true;
				return;
			}
		}
	}

	/// Where reloads go: behind labels, and behind the prologue of the block, whose registers go to prologRegisters.
	MachineInstr FindBeginInsertionPoint(MachineBasicBlock block, HashSet<Register> prologRegisters)
	{
		var inst = block.mFirst;
		for (; inst != null; inst = inst.NextBundle)
		{
			if (inst.IsLabel)
				continue;
			if (!mInstrInfo.IsBasicBlockPrologue(inst) && !MayBeSpillFromInlineAsmBr(inst))
				break;
			// If a prologue instruction reads a register that needs to be reloaded, the reload should be inserted before the prologue.
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsReg)
					prologRegisters.Add(operand.Reg);
			}
		}
		return inst;
	}

	/// Reloads all currently assigned virtual registers.
	void ReloadAtBegin(MachineBasicBlock block)
	{
		if (mLive.IsEmpty)
			return;
		// This possibly overrides virtual registers but we don't care anymore at this point.
		for (let liveIn in block.mLiveIns)
			SetState(liveIn.mRegister, cLiveIn);
		let prologRegisters = scope HashSet<Register>();
		let before = FindBeginInsertionPoint(block, prologRegisters);
		for (let live in mLive)
		{
			if ((live.mPhysical == 0) || live.mHasError || (GetFirstState(live.mPhysical) == cLiveIn))
				continue;
			Runtime.Assert(!block.IsEntry, "a virtual register has no definition");
			Reload(prologRegisters.Contains(.(live.mPhysical)) ? block.mFirst : before, live.mVirtual, live.mPhysical);
		}
		ClearLive();
	}

	void ClearLive()
	{
		for (let live in mLive)
			mLiveByIndex[live.mVirtual.VirtualIndex] = null;
		ClearAndDeleteItems!(mLive);
	}

	// Physical registers

	bool UsePhysical(MachineInstr inst, MCRegister register)
	{
		let hasDisplaced = Displace(inst, register);
		SetState(register, cPreAssigned);
		MarkUsed(register);
		return hasDisplaced;
	}

	bool DefinePhysical(MachineInstr inst, MCRegister register)
	{
		let hasDisplaced = Displace(inst, register);
		SetState(register, cPreAssigned);
		return hasDisplaced;
	}

	/// Frees the register, and reloads the virtual registers that are in it behind the instruction.
	bool Displace(MachineInstr inst, MCRegister register)
	{
		bool hasDisplaced = false;
		for (let unit in mRegisterInfo.GetUnits(register))
		{
			let state = mUnitStates[unit.mUnit];
			switch (state)
			{
			case cFree:
			case cPreAssigned:
				mUnitStates[unit.mUnit] = cFree;
				hasDisplaced = true;
			default:
				let live = Find(state);
				var before = inst.NextBundle;
				while (MayBeSpillFromInlineAsmBr(before))
					before = before.NextBundle;
				Reload(before, live.mVirtual, live.mPhysical);
				SetState(live.mPhysical, cFree);
				live.mPhysical = 0;
				live.mIsReloaded = true;
				hasDisplaced = true;
			}
		}
		return hasDisplaced;
	}

	void Free(MCRegister register)
	{
		let state = GetFirstState(register);
		switch (state)
		{
		case cFree:
		case cPreAssigned: SetState(register, cFree);
		default:
			let live = Find(state);
			SetState(live.mPhysical, cFree);
			live.mPhysical = 0;
		}
	}

	/// The cost of clearing out the register and its aliases, or 0 when it is free.
	uint32 GetSpillCost(MCRegister register)
	{
		for (let unit in mRegisterInfo.GetUnits(register))
		{
			let state = mUnitStates[unit.mUnit];
			switch (state)
			{
			case cFree:
			case cPreAssigned: return cSpillImpossible;
			default:
				let live = Find(state);
				return ((mSlots[live.mVirtual.VirtualIndex] != -1) || live.mIsLiveOut) ? cSpillClean : cSpillDirty;
			}
		}
		return 0;
	}

	// Virtual registers

	void Assign(MachineInstr inst, LiveReg live, MCRegister register)
	{
		live.mPhysical = register;
		SetState(register, live.mVirtual.mID);
		AssignDanglingDebugValues(inst, live.mVirtual, register);
	}

	// Debug values. They must not affect the code of the other instructions in any way.

	/// Gives debug values behind the definition of a register, which had none at that point, the physical one if that survives up to there.
	void AssignDanglingDebugValues(MachineInstr definition, Register register, MCRegister physical)
	{
		if (!mDanglingValues.TryGetValue(register, let dangling))
			return;
		for (let value in dangling)
		{
			if (!value.HasDebugOperandForReg(register))
				continue;
			bool survives = true;
			int limit = 20;
			for (var inst = definition.NextBundle; inst != value; inst = inst.NextBundle)
			{
				if (inst.ModifiesRegister(physical, mRegisterInfo) || (--limit == 0))
				{
					survives = false;
					break;
				}
			}
			let (first, end) = value.DebugOperandRange;
			for (int i = first; i < end; i++)
			{
				if (!value[i].IsReg || (value[i].Reg != register))
					continue;
				value[i].Reg = survives ? (Register)physical : .None;
				if (survives)
					value[i].IsRenamable = true;
			}
		}
		dangling.Clear();
	}

	/// The expression for a debug value whose operands with the register, or all if it is null, become a stack slot.
	static MDNode GetExpressionForSpill(MachineInstr value, Register? register)
	{
		var expression = (MDNode)value.DebugExpression.Metadata;
		if (value.IsIndirectDebugValue)
			return DIExpr.Prepend(expression, scope List<uint64>()..Add(DIExpr.cDeref), false);
		if (value.IsDebugValueList)
		{
			let (first, end) = value.DebugOperandRange;
			for (int i = first; i < end; i++)
			{
				if (value[i].IsReg && (!register.HasValue || (value[i].Reg == register.Value)))
					expression = DIExpr.AppendOpsToArg(expression, scope List<uint64>()..Add(DIExpr.cDeref), (.)(i - first), false);
			}
		}
		return expression;
	}

	/// Replaces a register in a debug value by the slot that it was spilled to.
	static void UpdateDebugValueForSpill(MachineInstr value, int slot, Register register)
	{
		let expression = GetExpressionForSpill(value, register);
		if (value.IsNonListDebugValue)
			value[1].ChangeToImmediate(0);
		let (first, end) = value.DebugOperandRange;
		for (int i = first; i < end; i++)
		{
			if (value[i].IsReg && (value[i].Reg == register))
				value[i].ChangeTo(.Frame(slot));
		}
		value.DebugExpression = .Metadata(expression);
	}

	/// Once a register is in its slot, the debug values that used the register use the slot.
	void SpillDebugValues(MachineInstr before, Register register, bool isLiveOut)
	{
		if (!mLiveDebugValues.TryGetValue(register, let values))
			return;
		let slot = GetSlot(register);
		let terminator = mBlock.FirstTerminator;
		for (let value in values)
		{
			// We don't have enough support for tracking operands of DBG_VALUE_LISTs.
			if (value.IsDebugValueList)
				continue;
			MachineInstr CreateSpilled() => mFunc.CreateDebugValue(value.mDebugLoc, true, .Frame(slot), (MDNode)value.DebugVariable.Metadata,
				GetExpressionForSpill(value, null));
			mBlock.Insert(CreateSpilled(), before);
			// We need to insert a DBG_VALUE at the end of the block if the spill slot is live out, but there is another use of the value after the spill. This will
			// allow LiveDebugValues to see the correct live out value to propagate to the successors.
			if (isLiveOut)
				mBlock.Insert(CreateSpilled(), terminator);
			// Rewrite unassigned dbg_values to use the stack slot.
			if (value[0].IsReg && !value[0].Reg.IsValid)
				UpdateDebugValueForSpill(value, slot, .None);
		}
		values.Clear();
	}

	void HandleDebugValue(MachineInstr inst)
	{
		let (first, end) = inst.DebugOperandRange;
		for (int i = first; i < end; i++)
		{
			// Constants and frame indices stay.
			if (!inst[i].IsReg || !inst[i].Reg.IsVirtual)
				continue;
			let register = inst[i].Reg;
			// Already spilled to a stackslot?
			let slot = mSlots[register.VirtualIndex];
			if (slot != -1)
			{
				UpdateDebugValueForSpill(inst, slot, register);
				continue;
			}
			let live = mLiveByIndex[register.VirtualIndex];
			if ((live != null) && (live.mPhysical != 0))
			{
				for (int j = i; j < end; j++)
				{
					if (inst[j].IsReg && (inst[j].Reg == register))
						SetPhysical(inst, ref inst[j], live);
				}
			}
			else
				Append(mDanglingValues, register, inst);
			// Future spills of the register will have DBG_VALUEs.
			Append(mLiveDebugValues, register, inst);
		}
	}

	static void Append(Dictionary<Register, List<MachineInstr>> map, Register register, MachineInstr inst)
	{
		if (!map.TryGetValue(register, var list))
			map.Add(register, list = new .());
		if (list.IsEmpty || (list.Back != inst))
			list.Add(inst);
	}

	/// The physical register at the end of a chain of copies, or none.
	Register TraceCopyChain(Register start)
	{
		var register = start;
		for (int i < 4)
		{
			if (!register.IsVirtual)
				return register;
			let def = mRegInfo.GetUniqueDef(register);
			if ((def == null) || !def.IsFullCopy)
				return .None;
			register = def[1].Reg;
		}
		return .None;
	}

	Register TraceCopies(Register register)
	{
		int count = 0;
		for (let def in mRegInfo.DefInstructions(register))
		{
			if (def.IsFullCopy)
			{
				let source = TraceCopyChain(def[1].Reg);
				if (source.IsValid)
					return source;
			}
			if (++count >= 3)
				break;
		}
		return .None;
	}

	/// Whether the hint can be used, maybe after freeing it.
	bool IsUsableHint(Register hint, TargetRegisterClass regClass, bool looksAtPhysical) => hint.IsPhysical &&
		mRegInfo.IsAllocatable(hint.Physical) && regClass.Contains(hint.Physical) && !IsUsed(hint.Physical, looksAtPhysical);

	void Allocate(MachineInstr inst, LiveReg live, Register copyHint, bool looksAtPhysical)
	{
		let regClass = mRegInfo.GetClass(live.mVirtual);
		MCRegister[2] hints = default;
		for (int i < 2)
		{
			let hint = (i == 0) ? copyHint : TraceCopies(live.mVirtual);
			if (!IsUsableHint(hint, regClass, looksAtPhysical))
				continue;
			hints[i] = hint.Physical;
			if (IsFree(hints[i]))
			{
				Assign(inst, live, hints[i]);
				return;
			}
		}
		MCRegister best = 0;
		uint32 bestCost = cSpillImpossible;
		for (let register in mClasses.GetOrder(regClass))
		{
			if (IsUsed(register, looksAtPhysical))
				continue;
			var cost = GetSpillCost(register);
			if (cost == 0)
			{
				Assign(inst, live, register);
				return;
			}
			if ((register == hints[0]) || (register == hints[1]))
				cost &-= cSpillPreferenceBonus;
			if (cost < bestCost)
			{
				best = register;
				bestCost = cost;
			}
		}
		if (best == 0)
		{
			live.mPhysical = GetErrorAssignment(live, inst, regClass);
			live.mHasError = true;
			return;
		}
		Displace(inst, best);
		Assign(inst, live, best);
	}

	/// The register of an operand whose value does not matter.
	void AllocateUndef(MachineInstr inst, ref MachineOperand operand)
	{
		let live = mLiveByIndex[operand.Reg.VirtualIndex];
		MCRegister register;
		var isRenamable = true;
		if ((live != null) && (live.mPhysical != 0))
			register = live.mPhysical;
		else
		{
			let regClass = mRegInfo.GetClass(operand.Reg);
			let order = mClasses.GetOrder(regClass);
			if (order.IsEmpty)
			{
				register = GetErrorAssignment(live, inst, regClass);
				isRenamable = false;
			}
			else
				register = order[0];
		}
		if (operand.SubReg != 0)
		{
			register = mRegisterInfo.GetSubReg(register, operand.SubReg);
			operand.SubReg = 0;
		}
		operand.Reg = register;
		operand.IsRenamable = isRenamable;
	}

	/// Like Define, for registers whose value lives through the instruction, which may interfere with registers that it uses.
	bool DefineLiveThrough(MachineInstr inst, int index)
	{
		let live = mLiveByIndex[inst[index].Reg.VirtualIndex];
		if (live != null)
		{
			let previous = live.mPhysical;
			if ((previous != 0) && IsUsed(previous, true))
			{
				// It needs another register, and a copy behind the instruction.
				Free(previous);
				live.mPhysical = 0;
				Allocate(inst, live, .None, true);
				mFunc.Build(mBlock, inst.NextBundle, TargetOpcode.COPY, inst.mDebugLoc).Def(previous).Reg(live.mPhysical, .Kill);
			}
			if ((inst[index].SubReg != 0) && !inst[index].IsUndef)
				live.mLastUse = inst;
		}
		return Define(inst, index, true);
	}

	LiveReg GetOrAdd(Register register, out bool isNew)
	{
		var live = ref mLiveByIndex[register.VirtualIndex];
		isNew = live == null;
		if (isNew)
		{
			live = new .(register);
			mLive.Add(live);
		}
		return live;
	}

	/// Allocates a register for a definition. Typically the register is already assigned from a use, however we still need to perform an allocation if
	/// it is a dead definition without any uses, or if the value is live out and all uses are in different blocks.
	/// Returns true if the operands of the instruction are no longer where they were.
	bool Define(MachineInstr inst, int index, bool looksAtPhysical)
	{
		let register = inst[index].Reg;
		let live = GetOrAdd(register, let isNew);
		if (isNew && !inst[index].IsDead)
		{
			if (MayLiveOut(register))
				live.mIsLiveOut = true;
			else
				// It is a dead definition without the dead flag; add the flag now.
				inst[index].IsDead = true;
		}
		if (live.mPhysical == 0)
			Allocate(inst, live, .None, looksAtPhysical);
		let physical = live.mPhysical;
		if (live.mIsReloaded || live.mIsLiveOut)
		{
			if (!inst.IsImplicitDef)
			{
				let isKill = live.mLastUse == null;
				let before = inst.NextBundle;
				Spill(before, register, physical, isKill);
				SpillDebugValues(before, register, live.mIsLiveOut);
				// We need to place additional spills for each indirect destination of an inline asm goto.
				if (inst.Opcode == TargetOpcode.INLINEASM_BR)
				{
					for (let operand in ref inst.mOperands)
					{
						if (!operand.IsBlock)
							continue;
						let successor = operand.Block;
						mInstrInfo.StoreRegToStackSlot(successor, successor.mFirst, physical, isKill, GetSlot(register), mRegInfo.GetClass(register), register);
						successor.AddLiveIn(physical);
					}
				}
				live.mLastUse = null;
			}
			live.mIsLiveOut = false;
			live.mIsReloaded = false;
		}
		if (inst.Opcode == TargetOpcode.BUNDLE)
			mBundleRegisters[register] = live;
		MarkUsed(physical);
		return SetPhysical(inst, ref inst[index], live);
	}

	/// Allocates a register for a use. Returns true if the operands of the instruction are no longer where they were.
	bool Use(MachineInstr inst, ref MachineOperand operand)
	{
		let register = operand.Reg;
		let live = GetOrAdd(register, let isNew);
		if (isNew && !operand.IsKill)
		{
			if (MayLiveOut(register))
				live.mIsLiveOut = true;
			else
				// It is a last (killing) use without the kill flag; add the flag now.
				operand.IsKill = true;
		}
		if (live.mPhysical == 0)
		{
			Register hint = .None;
			if (inst.IsCopy && (inst[1].SubReg == 0) && inst[0].Reg.IsPhysical)
				hint = inst[0].Reg;
			Allocate(inst, live, hint, false);
		}
		live.mLastUse = inst;
		if (inst.Opcode == TargetOpcode.BUNDLE)
			mBundleRegisters[register] = live;
		MarkUsed(live.mPhysical);
		return SetPhysical(inst, ref operand, live);
	}

	/// Reports that the allocation has failed, and returns some register to go on with.
	MCRegister GetErrorAssignment(LiveReg live, MachineInstr inst, TargetRegisterClass regClass)
	{
		// Avoid repeating the error every time a register is used.
		let reports = !mFunc.Has(.FailedRegAlloc);
		mFunc.mProperties |= .FailedRegAlloc;
		let order = mClasses.GetOrder(regClass);
		// If the allocation order was empty, all registers in the class were probably reserved.
		if (order.IsEmpty)
		{
			if (reports)
				mError.AppendF($"no registers from class available to allocate in function '{mFunc.mSource.mName}'");
			return regClass.mRegisters[0];
		}
		if (reports && !live.mHasError)
			mError.AppendF($"{inst.IsInlineAsm ? "inline assembly requires more registers than available" : "ran out of registers during register allocation"} in function '{mFunc.mSource.mName}'");
		return order[0];
	}

	/// Puts the physical register into the operand. Returns true if the operands of the instruction are no longer where they were.
	bool SetPhysical(MachineInstr inst, ref MachineOperand operand, LiveReg live)
	{
		let physical = live.mPhysical;
		// The register may be reserved.
		if (live.mHasError && operand.IsUse)
			operand.IsUndef = true;
		if (operand.SubReg == 0)
		{
			operand.Reg = physical;
			operand.IsRenamable = !live.mHasError;
			return false;
		}
		operand.Reg = mRegisterInfo.GetSubReg(physical, operand.SubReg);
		operand.IsRenamable = !live.mHasError;
		// Definitions keep the number a little longer, so that AllocateInstruction can recognize them.
		if (!operand.IsDef)
			operand.SubReg = 0;
		// A kill flag implies killing the full register.
		if (operand.IsKill)
		{
			inst.AddRegisterKilled(physical, mRegisterInfo, true);
			return true;
		}
		// A definition of a part, where the rest has no value, requires an implicit definition of the full register.
		if (operand.IsDef && operand.IsUndef)
		{
			if (operand.IsDead)
				inst.AddRegisterDead(physical, mRegisterInfo, true);
			else
				inst.AddRegisterDefined(physical, mRegisterInfo);
			return true;
		}
		return false;
	}

	// Instructions

	void CountDefClasses(Span<uint32> counts, Register register)
	{
		if (register.IsVirtual)
		{
			let own = mRegInfo.GetClass(register);
			for (int i < counts.Length)
			{
				if (own.HasSubClassEq(mRegisterInfo.GetRegClass(i)))
					counts[i]++;
			}
			return;
		}
		if (!register.IsValid)
			return;
		for (int i < counts.Length)
		{
			let regClass = mRegisterInfo.GetRegClass(i);
			for (let alias in mRegisterInfo.Aliases(register.Physical))
			{
				if (regClass.Contains(alias))
				{
					counts[i]++;
					break;
				}
			}
		}
	}

	static bool IsTiedToNotUndef(MachineInstr inst, int index) => inst[index].IsTied && !inst[inst.FindTiedOperand(index)].IsUndef;

	/// Collects the definitions of virtual registers, those of small classes, early clobbers and values that live through the instruction first.
	void SortDefOperands(MachineInstr inst)
	{
		mDefOperands.Clear();
		for (int i < inst.NumOperands)
		{
			let operand = ref inst.mOperands[i];
			if (!operand.IsReg)
				continue;
			if (operand.ReadsReg && operand.Reg.IsPhysical)
				SetUsed(operand.Reg.Physical, mGeneration);
			if (operand.IsDef && operand.Reg.IsVirtual)
				mDefOperands.Add(i);
		}
		// Most instructions only have one, so there's no point in computing the possible number for every register class.
		if (mDefOperands.Count <= 1)
			return;
		// The number of definitions which may consume a register from the class. This is used to assign registers of possibly too small classes first.
		let counts = scope uint32[mRegisterInfo.NumRegClasses];
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.IsDef)
				CountDefClasses(counts, operand.Reg);
		}
		mDefOperands.Sort(scope [&] (a, b) =>
			{
				int GetRank(int index)
				{
					let operand = ref inst.mOperands[index];
					let regClass = mRegInfo.GetClass(operand.Reg);
					let isSmall = mClasses.GetOrder(regClass).Length < counts[regClass.mID];
					let isLiveThrough = operand.IsEarlyClobber || operand.IsTied || ((operand.SubReg == 0) && !operand.IsUndef);
					return (isSmall ? 0 : 2) + (isLiveThrough ? 0 : 1);
				}
				let order = GetRank(a) <=> GetRank(b);
				return (order != 0) ? order : (a <=> b);
			});
	}

	void AllocateDefs(MachineInstr inst, bool needsLiveThroughs)
	{
		// Implicit operands can get rearranged, so loop multiple times to ensure no operand is missed.
		bool isRearranged = true;
		while (isRearranged)
		{
			isRearranged = false;
			// Compared to normal definitions, early clobbers, tied operands and definitions of parts must not use a register that is assigned to a use.
			if (needsLiveThroughs)
			{
				SortDefOperands(inst);
				for (let index in mDefOperands)
				{
					let operand = ref inst.mOperands[index];
					if (operand.IsEarlyClobber || IsTiedToNotUndef(inst, index) || ((operand.SubReg != 0) && !operand.IsUndef))
						isRearranged = DefineLiveThrough(inst, index);
					else
						isRearranged = Define(inst, index, false);
					if (isRearranged)
						break;
				}
				continue;
			}
			for (int i < inst.NumOperands)
			{
				if (!inst[i].IsReg || !inst[i].IsDef || !inst[i].Reg.IsVirtual)
					continue;
				isRearranged = Define(inst, i, false);
				if (isRearranged)
					break;
			}
		}
	}

	/// First marks registers of definitions as free, then allocates registers for uses, and places reloads for registers displaced by the allocation.
	/// Registers that are assigned before come first in both steps. Tied operands and early clobbers are freed last instead of first.
	void AllocateInstruction(MachineInstr inst)
	{
		mGeneration += 2;
		mMasks.Clear();
		mBundleRegisters.Clear();
		bool usesPhysical = false, definesVirtual = false, defines = false, hasEarlyClobber = false, needsLiveThroughs = false;
		for (int i < inst.NumOperands)
		{
			let operand = ref inst.mOperands[i];
			if (operand.IsRegMask)
				mMasks.Add(operand.Mask);
			if (!operand.IsReg)
				continue;
			if (operand.Reg.IsVirtual)
			{
				if (!operand.IsDef)
					continue;
				defines = true;
				definesVirtual = true;
				hasEarlyClobber |= operand.IsEarlyClobber;
				needsLiveThroughs |= operand.IsEarlyClobber || IsTiedToNotUndef(inst, i) || ((operand.SubReg != 0) && !operand.IsUndef);
			}
			else if (operand.Reg.IsValid && !mRegInfo.IsReserved(operand.Reg))
			{
				if (operand.IsDef)
				{
					defines = true;
					let hasDisplaced = DefinePhysical(inst, operand.Reg.Physical);
					hasEarlyClobber |= operand.IsEarlyClobber;
					if (!hasDisplaced)
						inst[i].IsDead = true;
				}
				usesPhysical |= inst[i].ReadsReg;
			}
		}

		if (definesVirtual)
			AllocateDefs(inst, needsLiveThroughs);
		if (defines)
		{
			// Free registers occupied by definitions, in reverse order, so we see the implicit definitions of full registers first.
			for (int i = inst.NumOperands - 1; i >= 0; i--)
			{
				var operand = ref inst[i];
				if (!operand.IsReg || !operand.IsDef)
					continue;
				let register = operand.Reg;
				// Definitions of parts don't free the full register.
				if (register.IsPhysical && (operand.SubReg != 0))
				{
					operand.SubReg = 0;
					continue;
				}
				if (IsTiedToNotUndef(inst, i) || operand.IsEarlyClobber || !register.IsValid || mRegInfo.IsReserved(register))
					continue;
				Free(register.Physical);
				SetUsed(register.Physical, 0);
			}
		}

		if (!mMasks.IsEmpty)
		{
			for (let mask in mMasks)
				mRegInfo.AddPhysRegsUsedFromMask(mask);
			for (let live in mLive)
			{
				if ((live.mPhysical != 0) && IsClobberedByMasks(live.mPhysical))
					Displace(inst, live.mPhysical);
			}
		}

		if (usesPhysical)
		{
			for (var operand in ref inst.mOperands)
			{
				if (!operand.IsReg || !operand.ReadsReg || !operand.Reg.IsPhysical || mRegInfo.IsReserved(operand.Reg))
					continue;
				if (!UsePhysical(inst, operand.Reg.Physical))
					operand.IsKill = true;
			}
		}

		bool hasUndefUse = false;
		bool isRearranged = true;
		while (isRearranged)
		{
			isRearranged = false;
			for (int i < inst.NumOperands)
			{
				if (!inst[i].IsUse || !inst[i].Reg.IsVirtual)
					continue;
				if (inst[i].IsUndef)
				{
					hasUndefUse = true;
					continue;
				}
				// Look at the definitions in case the block of a use is allocated before that of the definition, which removes the uses.
				CheckLiveIn(inst[i].Reg);
				isRearranged = Use(inst, ref inst[i]);
				if (isRearranged)
					break;
			}
		}
		// This is a separate step because other operands with the same register need the same assignment.
		if (hasUndefUse)
		{
			for (int i < inst.NumOperands)
			{
				if (inst[i].IsUse && inst[i].Reg.IsVirtual)
					AllocateUndef(inst, ref inst[i]);
			}
		}

		if (hasEarlyClobber)
		{
			for (int i = inst.NumOperands - 1; i >= 0; i--)
			{
				let operand = ref inst.mOperands[i];
				if (!operand.IsEarlyClobber || !operand.IsDef || !operand.Reg.IsValid)
					continue;
				// If the instruction also reads the register, we consider the use to happen before the early clobber.
				if (!inst.ReadsRegister(operand.Reg, mRegisterInfo))
					Free(operand.Reg.Physical);
			}
		}

		if (inst.IsCopy && (inst[0].Reg == inst[1].Reg) && (inst.NumOperands == 2))
			mCoalesced.Add(inst);
	}

	/// Puts the registers of a bundle into its instructions.
	void HandleBundle(MachineInstr bundle)
	{
		for (var inst = bundle.mNext; (inst != null) && inst.IsBundledWithPred; inst = inst.mNext)
		{
			for (int i < inst.NumOperands)
			{
				if (inst[i].IsReg && inst[i].Reg.IsVirtual)
					SetPhysical(bundle, ref inst[i], mBundleRegisters[inst[i].Reg]);
			}
		}
	}

	void AllocateBlock(MachineBasicBlock block)
	{
		mBlock = block;
		mPositions.Reset();
		for (var state in ref mUnitStates)
			state = cFree;
		block.ForEachLiveOut(scope (liveOut) => SetState(liveOut.mRegister, cPreAssigned));
		mCoalesced.Clear();
		MachineInstr previous;
		for (var inst = block.LastBundle; inst != null; inst = previous)
		{
			previous = (inst == block.mFirst) ? null : inst.PrevBundle;
			if (inst.IsDebugValue)
			{
				HandleDebugValue(inst);
				continue;
			}
			AllocateInstruction(inst);
			if (inst.Opcode == TargetOpcode.BUNDLE)
				HandleBundle(inst);
		}
		ReloadAtBegin(block);
		for (let inst in mCoalesced)
			inst.Erase();
		for (let (register, values) in mDanglingValues)
		{
			for (let value in values)
			{
				// Nothing to do if the vreg was spilled in the meantime.
				if (value.HasDebugOperandForReg(register))
					value.SetDebugValueUndef();
			}
			values.Clear();
		}
	}
}
