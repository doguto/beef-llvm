// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LiveDebugValues/InstrRefBasedImpl.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen.LiveDebugValues;

/// Finds the places of variables from the numbers of the instructions that define their values. It first computes which value is in each register and stack slot
/// at the ends of the blocks, as if these were in SSA form, then which value each variable has there, and last where that value is.
class InstrRefBasedLDV
{
	typealias TransferMap = Dictionary<int32, ValueIDNum>;

	/// A DBG_PHI: a value that was read from a location, or nothing if the location wasn't known.
	struct DebugPHIRecord
	{
		public int32 mInstNum;
		public MachineBasicBlock mBlock;
		public ValueIDNum? mValue;
		public int32 mLoc;
	}

	/// What the instructions of one block do to variables.
	class VLocTracker
	{
		public Dictionary<int32, DbgValue> mVars = new .() ~ delete _;
		public Dictionary<int32, MDNode> mScopes = new .() ~ delete _;

		public void Clear()
		{
			mVars.Clear();
			mScopes.Clear();
		}
	}

	struct FragmentKey : IHashable
	{
		public MDNode mVariable;
		/// Without a fragment, a value that overlaps all others.
		public DIFragment mFragment;

		public this(MDNode variable, DIFragment fragment)
		{
			mVariable = variable;
			mFragment = fragment;
		}

		public int GetHashCode() => (int)mVariable.mId &* 31 &+ mFragment.GetHashCode();
		[Commutable]
		public static bool operator==(Self a, Self b) => (a.mVariable == b.mVariable) && (a.mFragment == b.mFragment);
	}

	/// The variables of a scope that change, and the blocks where they do.
	class ScopeInfo
	{
		public MDNode mLocation;
		public List<int32> mVariables = new .() ~ delete _;
		public HashSet<MachineBasicBlock> mAssignBlocks = new .() ~ delete _;
	}

	MachineFunction mFunc;
	MachineDominatorTree mDomTree;
	TargetRegisterInfo mTRI;
	TargetInstrInfo mTII;
	BitVector mCalleeSaved ~ delete _;
	LexicalScopes mScopes = new .() ~ delete _;
	MDNode mEmptyExpression;

	/// The locations while the instructions of a block are looked at. These are the number of the block, and that of the instruction in it, from 1.
	MLocTracker mMTracker ~ delete _;
	int mCurBlock;
	int mCurInst;
	/// Collects variables, in the second walk.
	VLocTracker mVTracker;
	/// Makes DBG_VALUEs, in the last walk.
	TransferTracker mTTracker ~ delete _;

	/// Blocks of instructions without a line number, which belong to no scope.
	HashSet<MachineBasicBlock> mArtificialBlocks = new .() ~ delete _;
	List<MachineBasicBlock> mOrder = new .() ~ delete _;
	Dictionary<MachineBasicBlock, int> mBlockToOrder = new .() ~ delete _;
	/// Instructions with a number that debug instructions refer to, and their positions in their blocks.
	Dictionary<int32, (MachineInstr inst, int32 position)> mNumberToInst = new .() ~ delete _;
	List<DebugPHIRecord> mDebugPHIs = new .() ~ delete _;
	Dictionary<int64, DebugSubstitution> mSubstitutions = new .() ~ delete _;
	Dictionary<FragmentKey, List<DIFragment>> mOverlaps = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<MDNode, List<DIFragment>> mSeenFragments = new .() ~ DeleteDictionaryAndValues!(_);
	/// Results of ResolveDbgPHIs.
	Dictionary<MachineInstr, Dictionary<int32, ValueIDNum?>> mSeenDbgPHIs = new .() ~ DeleteDictionaryAndValues!(_);
	DbgOpIDMap mOps = new .() ~ delete _;
	DebugVariableMap mVariables = new .() ~ delete _;

	// Machine instructions

	bool IsCalleeSaved(MCRegister register)
	{
		for (let alias_ in mTRI.Aliases(register))
		{
			if (mCalleeSaved[alias_])
				return true;
		}
		return false;
	}

	static int64 SubstitutionKey(int32 inst, int32 operand) => ((int64)inst << 32) | (uint32)operand;

	bool HasFoldedStackStore(MachineInstr inst)
	{
		if (!inst.HasOneMemOperand)
			return false;
		let memory = inst.MemOperands[0];
		return memory.IsStore && (memory.PseudoValue != null) && (memory.PseudoValue.mKind == .FixedStack) && !memory.PseudoValue.IsAliased(mFunc);
	}

	/// The tracked stack slot that an instruction accesses, or 0.
	int GetSpillSlot(MachineInstr inst)
	{
		let index = inst.MemOperands[0].PseudoValue.mFrameIndex;
		let offset = mFunc.mFrameLowering.GetFrameIndexReference(mFunc, index, let register);
		return mMTracker.GetSpillSlot(register, offset);
	}

	/// The location in memory that an instruction defines, or -1.
	int FindLocationForMemOperand(MachineInstr inst)
	{
		let slot = GetSpillSlot(inst);
		if (slot == 0)
			return -1;
		// Find the size of the store. There should always be an index for the size, unless it's a strange one that no register has.
		if (!mMTracker.mSlotIndices.TryGetValue(.((.)inst.MemOperands[0].mType.Bits, 0), let index))
			return -1;
		return mMTracker.mIDToLoc[mMTracker.GetSpillID(slot, index)];
	}

	bool TransferDebugValue(MachineInstr inst)
	{
		if (!inst.IsDebugValue)
			return false;
		// If there are no instructions in this lexical scope, do no location tracking at all, this variable shouldn't get a legitimate location range.
		if (mScopes.FindScope(inst.mDebugLoc) == null)
			return true;
		// MTracker needs to know that this register is read, even if it's only read by a debug inst.
		let (first, end) = inst.DebugOperandRange;
		for (int i = first; i < end; i++)
		{
			if (inst[i].IsReg && inst[i].Reg.IsValid)
				mMTracker.ReadReg(inst[i].Reg.Physical);
		}
		// If we're preparing for the second analysis (variables), the machine value locations are already solved, and we report this DBG_VALUE and the value it
		// refers to to VLocTracker.
		if (mVTracker != null)
		{
			let ops = scope List<uint32>();
			// Feed defVar the new variable location, or if this is a DBG_VALUE $noreg, feed defVar None.
			if (!inst.IsUndefDebugValue)
			{
				for (int i = first; i < end; i++)
				{
					// There should be no undef registers here, as we've screened for undef debug values.
					if (inst[i].IsReg)
						ops.Add(mOps.Insert(.(mMTracker.ReadReg(inst[i].Reg.Physical))));
					else if (inst[i].IsImm || inst[i].IsFPImm || inst[i].IsCImm)
						ops.Add(mOps.Insert(.(inst[i])));
					else
						Runtime.FatalError("unexpected operand of a debug value");
				}
			}
			DefVar(inst, .(inst), ops);
		}
		// If performing final tracking of transfers, report this variable definition to the TransferTracker too.
		mTTracker?.RedefVar(inst);
		return true;
	}

	void DefVar(MachineInstr inst, DbgValueProperties properties, List<uint32> ops)
	{
		let variable = inst.DescribedVariable;
		let id = mVariables.Insert(variable, inst.mDebugLoc);
		mVTracker.mVars[id] = ops.IsEmpty ? DbgValue(0, properties, .Undef) : DbgValue(ops, properties);
		mVTracker.mScopes[id] = inst.mDebugLoc;
		// Terminate any overlapped variable locations.
		if (!mOverlaps.TryGetValue(.(variable.mVariable, FragmentOf(variable)), let overlaps))
			return;
		for (let fragment in overlaps)
		{
			let overlapped = mVariables.Insert(.(variable.mVariable, (fragment == cWhole) ? (DIFragment?)null : (DIFragment?)fragment, variable.mInlinedAt), inst.mDebugLoc);
			mVTracker.mVars[overlapped] = DbgValue(0, .(mEmptyExpression, false, false), .Undef);
			mVTracker.mScopes[overlapped] = inst.mDebugLoc;
		}
	}

	/// Stands for the whole variable.
	static readonly DIFragment cWhole = .(uint32.MaxValue, 0);
	static DIFragment FragmentOf(DebugVariable variable) => variable.mFragment ?? cWhole;

	/// The value that a debug instruction refers to by the number of an instruction and an operand of it.
	ValueIDNum? GetValueForInstrRef(int32 instNumber, int32 operandNumber, MachineInstr inst, FuncValueTable liveOuts, FuncValueTable liveIns)
	{
		// Various optimizations may have happened to the value during codegen, recorded in the value substitution table. Apply any substitutions to the instruction
		// / operand number in this DBG_INSTR_REF, and collect any subregister extractions performed during optimization.
		var number = instNumber, operand = operandNumber;
		let subRegs = scope List<int>();
		while (mSubstitutions.TryGetValue(SubstitutionKey(number, operand), let substitution))
		{
			number = substitution.mDestInst;
			operand = substitution.mDestOperand;
			if (substitution.mSubReg != 0)
				subRegs.Add((.)substitution.mSubReg);
		}
		// Default machine value number is <None> -- if no instruction defines the corresponding value, it must have been optimized out.
		ValueIDNum? result = null;
		// Try to lookup the instruction number, and find the machine value number that it defines. It could be an instruction, or a PHI.
		if (mNumberToInst.TryGetValue(number, let target))
		{
			let block = target.inst.mParent.mNumber;
			// Pick out the designated operand. It might be a memory reference, if a register def was folded into a stack store.
			if ((operand == MachineFunction.cDebugOperandMemNumber) && target.inst.HasOneMemOperand)
			{
				let loc = FindLocationForMemOperand(target.inst);
				if (loc >= 0)
					result = ValueIDNum(block, target.position, loc);
			}
			else if (operand != MachineFunction.cDebugOperandMemNumber)
			{
				// Return an empty value if the operand number is out of range or not a register def: an optimization failed to update it.
				if ((operand < target.inst.NumOperands) && target.inst[operand].IsReg && target.inst[operand].IsDef && target.inst[operand].Reg.IsValid)
					result = ValueIDNum(block, target.position, mMTracker.mIDToLoc[target.inst[operand].Reg.Physical]);
			}
		}
		else if (FindDbgPHI(number) >= 0)
		{
			// It's actually a PHI value. Which value it is might not be obvious, use the resolver helper to find out.
			result = ResolveDbgPHIs(liveOuts, liveIns, inst, number);
		}
		// Apply any subregister extractions, in reverse. We might have seen code like this:
		//    CALL64 @foo, implicit-def $rax
		//    %0:gr64 = COPY $rax
		//    %1:gr32 = COPY %0.sub_32bit
		//    %2:gr16 = COPY %1.sub_16bit
		//    %3:gr8  = COPY %2.sub_8bit
		// In which case each copy would have been recorded as a substitution with a subregister qualifier. Apply those qualifiers now.
		if (!result.HasValue || subRegs.IsEmpty)
			return result;
		int offset = 0, size = 0;
		// Look at each subregister that we passed through, and progressively narrow in, accumulating any offsets that occur. Substitutions should only ever be the
		// same or narrower width than what they read from; iterate in reverse order so that we go from wide to small.
		for (int i = subRegs.Count - 1; i >= 0; i--)
		{
			let info = mTRI.GetSubRegIndexInfo(subRegs[i]);
			offset += info.mOffset;
			size = (size == 0) ? info.mSize : Math.Min(size, info.mSize);
		}
		// If that value is a register, extract the relevant piece of it. Values in memory aren't dealt with.
		let loc = result.Value.Loc;
		if (mMTracker.IsSpill(loc))
			return null;
		let register = mMTracker.RegisterOf(loc);
		MCRegisterClass regClass = null;
		for (int i < mTRI.NumRegClasses)
		{
			if (mTRI.GetRegClass(i).Contains(register))
				regClass = mTRI.GetRegClass(i);
		}
		// If the register we have isn't the right size or in the right place, Try to find a subregister inside it.
		if ((size == regClass.mRegSize) && (offset == 0))
			return result;
		for (let part in mTRI.GetSubRegs(register))
		{
			let info = mTRI.GetSubRegIndexInfo(part.mIndex);
			if ((info.mSize == size) && (info.mOffset == offset))
				return ValueIDNum(result.Value.Block, result.Value.Inst, mMTracker.TrackIfNeeded(part.mRegister));
		}
		// If we didn't find anything: there's no way to express our value.
		return null;
	}

	bool TransferDebugInstrRef(MachineInstr inst, FuncValueTable liveOuts, FuncValueTable liveIns)
	{
		if (!inst.IsDebugRef)
			return false;
		// Only handle this instruction when we are building the variable value transfer function.
		if ((mVTracker == null) && (mTTracker == null))
			return false;
		if (mScopes.FindScope(inst.mDebugLoc) == null)
			return true;
		let ids = scope List<uint32>();
		let (first, end) = inst.DebugOperandRange;
		for (int i = first; i < end; i++)
		{
			if (inst[i].mKind != .DbgInstrRef)
			{
				Runtime.Assert(!inst[i].IsReg, "DBG_INSTR_REF should not contain registers");
				ids.Add(mOps.Insert(.(inst[i])));
				continue;
			}
			let value = GetValueForInstrRef((.)inst[i].InstrRef.inst, (.)inst[i].InstrRef.operand, inst, liveOuts, liveIns);
			// We have a DBG_INSTR_REF whose value isn't known. If one operand of the location has no value, the whole is undefined.
			if (!value.HasValue)
			{
				ids.Clear();
				break;
			}
			ids.Add(mOps.Insert(.(value.Value)));
		}
		// We have a value number or not. If the latter, it's an undef debug value. Report it to the variable tracker.
		DbgValueProperties properties = .((.)inst.DebugExpression.Metadata, false, true);
		if (mVTracker != null)
			DefVar(inst, properties, ids);
		// If we're on the final pass through the function, decompose this INSTR_REF into a plain DBG_VALUE.
		if (mTTracker == null)
			return true;
		let ops = scope List<DbgOp>();
		for (let id in ids)
			ops.Add(mOps.Find(id));
		// Pick a location for the machine value number, if such a location exists. (This information could be stored in TransferTracker to make it faster).
		let found = scope Dictionary<ValueIDNum, TransferTracker.LocationAndQuality>();
		int missing = 0;
		for (let op in ref ops)
		{
			if (!op.mIsConst && found.TryAdd(op.mID, .()))
				missing++;
		}
		for (int i = 0; (i < mMTracker.NumLocs) && (missing != 0); i++)
		{
			if (!found.TryGetRef(mMTracker.mValues[i], let key, var previous))
				continue;
			if (let quality = mTTracker.GetQualityIfBetter(i, previous.mQuality))
			{
				*previous = .(i, quality);
				if (quality == .SpillSlot)
					missing--;
			}
		}
		let locations = scope List<ResolvedDbgOp>();
		for (let op in ref ops)
		{
			if (op.mIsConst)
			{
				locations.Add(.(op.mOperand));
				continue;
			}
			let place = found[op.mID];
			if (place.mQuality == .Illegal)
			{
				locations.Clear();
				break;
			}
			locations.Add(.(place.mLoc));
		}
		// Tell transfer tracker that the variable value has changed.
		mTTracker.RedefVar(inst, properties, locations);
		// If there were values with no location, but all such values are defined in later instructions in this block, this is a block-local use-before-def.
		if (!ops.IsEmpty && locations.IsEmpty)
		{
			bool isValid = true;
			int lastUse = 0;
			for (let (value, place) in found)
			{
				if (place.mQuality != .Illegal)
					continue;
				// If we have a value with no location that is not defined later in this block, then this block has no valid def for this variable.
				if ((value.Block != mCurBlock) || (value.Inst <= mCurInst))
				{
					isValid = false;
					break;
				}
				lastUse = Math.Max(lastUse, value.Inst);
			}
			if (isValid)
				mTTracker.AddUseBeforeDef(mVariables.Insert(inst.DescribedVariable, inst.mDebugLoc), properties, ops, lastUse);
		}
		// Produce a DBG_VALUE representing what this DBG_INSTR_REF meant. This DBG_VALUE is potentially a $noreg / undefined location, if FoundLoc is illegal. (XXX,
		// it's morally equivalent to the DBG_INSTR_REF).
		let variable = inst.DescribedVariable;
		mTTracker.mPending.Add((mVariables.GetID(variable), mMTracker.EmitLoc(locations, variable, inst.mDebugLoc, properties)));
		mTTracker.Flush(inst);
		return true;
	}

	bool TransferDebugPHI(MachineInstr inst)
	{
		if (!inst.IsDebugPHI)
			return false;
		// Analyse these only when solving the machine value location problem.
		if ((mVTracker != null) || (mTTracker != null))
			return true;
		DebugPHIRecord record = .() { mInstNum = (.)inst[1].Imm, mBlock = inst.mParent, mValue = null, mLoc = -1 };
		if (inst[0].IsReg && inst[0].Reg.IsValid)
		{
			// The value is whatever's currently in the register. Read and record it, to be analysed later.
			let register = inst[0].Reg.Physical;
			record.mValue = mMTracker.ReadReg(register);
			record.mLoc = (.)mMTracker.GetRegLoc(register);
			// Ensure this register is tracked.
			for (let alias_ in mTRI.Aliases(register))
				mMTracker.TrackIfNeeded(alias_);
		}
		else if (inst[0].IsFrameIndex && !mFunc.mFrame[inst[0].Index].IsDead)
		{
			// The value is whatever's in this stack slot.
			let offset = mFunc.mFrameLowering.GetFrameIndexReference(mFunc, inst[0].Index, let base_);
			let slot = mMTracker.GetSpillSlot(base_, offset);
			// We might be able to find a value, but have chosen not to, to avoid tracking too much stack information.
			if (slot != 0)
			{
				// Problem: what value should we extract from the stack? LLVM does not record what size the last store to the slot was, and it would become
				// sketchy after stack slot colouring anyway. Take a look at what values are stored on the stack, and pick the largest one that wasn't def'd by a
				// spill (i.e., the value most likely to have been def'd in a register and then spilt.
				Runtime.Assert(inst.NumOperands == 3, "a DBG_PHI of a stack slot has no size");
				let loc = mMTracker.mIDToLoc[mMTracker.GetSpillID(slot, MLocTracker.SlotPos((.)inst[2].Imm, 0))];
				record.mValue = mMTracker.mValues[loc];
				record.mLoc = loc;
			}
		}
		// Otherwise the operand is neither a register nor a frame index, or there is no value: a DBG_PHI without a value.
		mDebugPHIs.Add(record);
		return true;
	}

	void TransferRegisterDef(MachineInstr inst)
	{
		// Meta Instructions do not affect the debug liveness of any register they define.
		if (inst.IsImplicitDef)
		{
			// Except when there's an implicit def, and the location it's defining has no value number. The whole point of an implicit def is to announce that the
			// register is live, without be specific about it's value. So define a value if there isn't one already.
			let value = mMTracker.ReadReg(inst[0].Reg.Physical);
			// Has a legitimate value -> ignore the implicit def.
			if (value.Loc != 0)
				return;
			// Otherwise, def it here.
		}
		else if (inst.IsMetaInstruction)
			return;
		// Upstream looks here for calls of stack probes that change the stack pointer, which only 32-bit Windows has.
		bool IsIgnored(MCRegister register) => inst.IsCall && mMTracker.mSPAliases.Contains(register);
		// Find the regs killed by MI, and find regmasks of preserved regs. Max out the number of statically allocated elements in `DeadRegs`, as this prevents
		// fallback to std::set::count() operations.
		let dead = scope List<MCRegister>();
		let isDead = scope HashSet<MCRegister>();
		let masks = scope List<uint8*>();
		for (int i < inst.NumOperands)
		{
			let operand = ref inst[i];
			if (operand.IsReg && operand.IsDef && operand.Reg.IsPhysical && !IsIgnored(operand.Reg.Physical))
			{
				// Remove ranges of all aliased registers.
				for (let alias_ in mTRI.Aliases(operand.Reg.Physical))
				{
					// FIXME: Can we break out of this loop early if no insertion occurs?
					if (isDead.Add(alias_))
						dead.Add(alias_);
				}
			}
			else if (operand.IsRegMask)
				masks.Add(operand.Mask);
		}
		// A SmallSet of 32 elements keeps the order of insertion up to this number, and is sorted beyond.
		if (dead.Count > 32)
			dead.Sort();
		// Tell MLocTracker about all definitions, of regmasks and otherwise.
		for (let register in dead)
			mMTracker.DefReg(register, mCurBlock, mCurInst);
		for (let mask in masks)
			mMTracker.WriteRegMask(mask, mCurBlock, mCurInst);
		// If this instruction writes to a spill slot, def that slot.
		int slot = 0;
		if (HasFoldedStackStore(inst))
		{
			slot = GetSpillSlot(inst);
			if (slot != 0)
				DefSlot(slot);
		}
		if (mTTracker == null)
			return;
		// When committing variable values to locations: tell transfer tracker that we've clobbered things. It may be able to recover the variable from a different
		// location. Inform TTracker about any direct clobbers.
		for (let register in dead)
			mTTracker.ClobberMloc(mMTracker.TrackIfNeeded(register), inst, false);
		// Look for any clobbers performed by a register mask. Only test locations that are actually being tracked.
		if (!masks.IsEmpty)
		{
			for (int i < mMTracker.NumLocs)
			{
				// Stack locations can't be clobbered by regmasks.
				if (mMTracker.IsSpill(i))
					continue;
				let register = mMTracker.RegisterOf(i);
				if (IsIgnored(register))
					continue;
				for (let mask in masks)
				{
					if (MachineOperand.Clobbers(mask, register))
						mTTracker.ClobberMloc(i, inst, false);
				}
			}
		}
		// Tell TTracker about any folded stack store.
		if (slot != 0)
		{
			for (int i < mMTracker.mNumSlotIndices)
				mTTracker.ClobberMloc(mMTracker.mIDToLoc[mMTracker.GetSpillID(slot, i)], inst, true);
		}
	}

	/// All parts of a slot have new values.
	void DefSlot(int slot)
	{
		for (int i < mMTracker.mNumSlotIndices)
		{
			let loc = mMTracker.mIDToLoc[mMTracker.GetSpillID(slot, i)];
			mMTracker.mValues[loc] = .(mCurBlock, mCurInst, loc);
		}
	}

	void PerformCopy(MCRegister source, MCRegister dest)
	{
		// In all circumstances, re-def all aliases. It's definitely a new value now.
		for (let alias_ in mTRI.Aliases(dest))
			mMTracker.DefReg(alias_, mCurBlock, mCurInst);
		// Preserve the value in the register.
		mMTracker.SetReg(dest, mMTracker.ReadReg(source));
		// Copy subregisters from one location to another.
		for (let part in mTRI.GetSubRegs(source))
		{
			let destPart = mTRI.GetSubReg(dest, part.mIndex);
			if (destPart == 0)
				continue;
			// Do copy. There are two matching subregisters, the source value should have been def'd when the super-reg was, the latter might not be tracked yet.
			mMTracker.TrackIfNeeded(part.mRegister);
			mMTracker.TrackIfNeeded(destPart);
			mMTracker.SetReg(destPart, mMTracker.ReadReg(part.mRegister));
		}
	}

	bool IsSpillSlot(MachineMemOperand memory) => (memory.PseudoValue?.mKind == .FixedStack) && mFunc.mFrame[memory.PseudoValue.mFrameIndex].mIsSpillSlot;

	/// The slot that a spill or a restore accesses; IsStoreToStackSlotPostFE or IsLoadFromStackSlotPostFE is true.
	int GetSlotOfSpill(MachineInstr inst)
	{
		// TODO: Handle multiple stores folded into one.
		if (!inst.HasOneMemOperand)
			return 0;
		// To identify a spill instruction, use the same criteria as in AsmPrinter.
		let memory = inst.MemOperands[0];
		if ((memory.PseudoValue == null) || memory.PseudoValue.IsAliased(mFunc))
			return 0;
		let isSpill = mTII.IsStoreToStackSlotPostFE(inst, let index).IsValid && mFunc.mFrame[index].mIsSpillSlot;
		// This is not a spill instruction, since no valid size was returned from either function.
		if (!isSpill && !(memory.IsStore && (memory.PseudoValue.mKind == .FixedStack)))
			return 0;
		return GetSpillSlot(inst);
	}

	bool TransferSpillOrRestore(MachineInstr inst)
	{
		// Strictly limit ourselves to plain loads and stores, not all instructions that can access the stack.
		let stored = mTII.IsStoreToStackSlotPostFE(inst, ?);
		if (!stored.IsValid && !mTII.IsLoadFromStackSlotPostFE(inst, ?).IsValid)
			return false;
		// First, if there are any DBG_VALUEs pointing at a spill slot that is written to, terminate that variable location. The value in memory will have changed.
		// DbgEntityHistoryCalculator doesn't try to detect this.
		let slot = GetSlotOfSpill(inst);
		if (slot != 0)
		{
			// Un-set this location and clobber, so that earlier locations don't continue past this store.
			for (int i < mMTracker.mNumSlotIndices)
			{
				let loc = mMTracker.mIDToLoc[mMTracker.GetSpillID(slot, i)];
				// We need to over-write the stack slot with something (here, a def at this instruction) to ensure no values are preserved in this stack slot after
				// the spill. It also prevents TTracker from trying to recover the location and re-installing it in the same place.
				mMTracker.mValues[loc] = .(mCurBlock, mCurInst, loc);
				mTTracker?.ClobberMloc(loc, inst);
			}
		}
		// Try to recognise spill and restore instructions that may transfer a value.
		if ((slot != 0) && stored.IsValid)
		{
			let register = stored.Physical;
			void Store(MCRegister source, int id)
			{
				// Reading value from the register, writing it to the stack.
				let value = mMTracker.ReadReg(source);
				let loc = mMTracker.mIDToLoc[id];
				mMTracker.mValues[loc] = value;
				mTTracker?.TransferMlocs(mMTracker.GetRegLoc(source), loc, inst);
			}
			// Then, transfer subreg bits.
			for (let part in mTRI.GetSubRegs(register))
			{
				// Ensure this reg is tracked,
				mMTracker.TrackIfNeeded(part.mRegister);
				Store(part.mRegister, mMTracker.GetSubRegSpillID(slot, part.mIndex));
			}
			// Directly lookup size of main source reg, and transfer.
			Store(register, mMTracker.GetSpillID(slot, MLocTracker.SlotPos(mTRI.GetRegSizeInBits(register, mFunc.mRegInfo), 0)));
			return true;
		}
		// FIXME: Handle folded restore instructions with more than one memory operand.
		if (!inst.HasOneMemOperand)
			return false;
		if (!mTII.IsLoadFromStackSlotPostFE(inst, let index).IsValid)
			return false;
		if (!mFunc.mFrame[index].mIsSpillSlot)
			return false;
		let from = GetSpillSlot(inst);
		if (from == 0)
			return false;
		// Assumption: we're reading from the base of the stack slot, not some offset into it. It seems very unlikely LLVM would ever generate restores where this
		// wasn't true. This then becomes a question of what subregisters in the destination register line up with positions in the stack slot.
		let register = inst[0].Reg.Physical;
		// Def all registers that alias the destination.
		for (let alias_ in mTRI.Aliases(register))
			mMTracker.DefReg(alias_, mCurBlock, mCurInst);
		// Now find subregisters within the destination register, and load values from stack slot positions.
		for (let part in mTRI.GetSubRegs(register))
			mMTracker.SetReg(part.mRegister, mMTracker.mValues[mMTracker.mIDToLoc[mMTracker.GetSubRegSpillID(from, part.mIndex)]]);
		// Directly look up this registers slot idx by size, and transfer.
		let id = mMTracker.GetSpillID(from, MLocTracker.SlotPos(mTRI.GetRegSizeInBits(register, mFunc.mRegInfo), 0));
		mMTracker.SetReg(register, mMTracker.mValues[mMTracker.mIDToLoc[id]]);
		return true;
	}

	bool TransferRegisterCopy(MachineInstr inst)
	{
		if (!mTII.IsCopyInstr(inst))
			return false;
		let dest = inst[0].Reg.Physical, source = inst[1].Reg.Physical;
		// Ignore identity copies. Yep, these make it as far as LiveDebugValues.
		if (dest == source)
			return true;
		// Before we update MTracker, remember which values were present in each of the locations about to be overwritten, so that we can recover any potentially
		// clobbered variables.
		let clobbered = scope List<(int32 loc, ValueIDNum value)>();
		if (mTTracker != null)
		{
			for (let alias_ in mTRI.Aliases(dest))
			{
				let loc = mMTracker.GetRegLoc(alias_);
				// If ActiveMLocs isn't tracking this location or there are no variables using it, don't bother remembering.
				if (mTTracker.HasActive(loc))
					clobbered.Add(((.)loc, mMTracker.ReadReg(alias_)));
			}
		}
		// Copy MTracker info, including subregs if available.
		PerformCopy(source, dest);
		if (mTTracker == null)
			return true;
		// The copy might have clobbered variables based on the destination register. Tell TTracker about it, passing the old ValueIDNum to search for alternative
		// locations (or else terminating those variables). Upstream does it in the order of a DenseMap with 64 buckets.
		int32[64] buckets = default;
		for (let entry in clobbered)
		{
			int bucket = entry.loc & 63;
			for (int probe = 1; buckets[bucket] != 0; probe++)
				bucket = (bucket + probe) & 63;
			buckets[bucket] = (.)@entry.Index + 1;
		}
		for (int i < 64)
		{
			if (buckets[i] != 0)
				mTTracker.ClobberMloc(clobbered[buckets[i] - 1].loc, clobbered[buckets[i] - 1].value, inst, false);
		}
		// Only produce a transfer of DBG_VALUE within a block where old LDV would have. We might make use of the additional value tracking in some other way, later.
		if (IsCalleeSaved(dest) && inst[1].IsKill)
			mTTracker.TransferMlocs(mMTracker.GetRegLoc(source), mMTracker.GetRegLoc(dest), inst);
		return true;
	}

	/// Collects which fragments of a variable overlap.
	void AccumulateFragments(MachineInstr inst)
	{
		let variable = inst.DescribedVariable;
		let fragment = FragmentOf(variable);
		if (!mSeenFragments.TryGetValue(variable.mVariable, var seen))
			mSeenFragments.Add(variable.mVariable, seen = new .());
		// If this variable hasn't been seen before, or an overlap map for this fragment was computed already, there is nothing to do.
		if (!mOverlaps.TryAdd(.(variable.mVariable, fragment), let key, let overlaps))
			return;
		*overlaps = new .();
		let list = *overlaps;
		// Examine all other seen fragments for this variable, with "this" fragment being a previously unseen fragment. Record any pair of overlapping fragments.
		for (let other in seen)
		{
			if (((int64)other.mOffset < (int64)fragment.mOffset + (int64)fragment.mSize) && ((int64)fragment.mOffset < (int64)other.mOffset + (int64)other.mSize))
			{
				list.Add(other);
				mOverlaps[.(variable.mVariable, other)].Add(fragment);
			}
		}
		seen.Add(fragment);
	}

	void Process(MachineInstr inst, FuncValueTable liveOuts, FuncValueTable liveIns)
	{
		// Try to interpret an MI as a debug or transfer instruction. Only if it's none of these should we interpret it's register defs as new value definitions.
		if (TransferDebugValue(inst) || TransferDebugInstrRef(inst, liveOuts, liveIns) || TransferDebugPHI(inst) || TransferRegisterCopy(inst) ||
			TransferSpillOrRestore(inst))
			return;
		TransferRegisterDef(inst);
	}

	// Values in machine locations

	void ProduceMLocTransferFunction(TransferMap[] transfers)
	{
		// The function-live-in values and those of each block start as PHIs. Step through the instructions of each block and note what is different at its end.
		let blockMasks = scope List<List<uint8*>>();
		defer { ClearAndDeleteItems!(blockMasks); }
		for (int _ < transfers.Count)
			blockMasks.Add(new .());
		for (let block in mFunc.Blocks)
		{
			mCurBlock = block.mNumber;
			mCurInst = 1;
			// Set all machine locations to a PHI value. For transfer function production only, this signifies the live-in value to the block.
			mMTracker.Reset();
			mMTracker.SetMPhis(mCurBlock);
			// Step through each instruction in this block.
			for (let inst in block.Instructions)
			{
				// Pass in an empty unique_ptr for the value tables when accumulating the machine transfer function.
				Process(inst, null, null);
				// Also accumulate fragment map.
				if (inst.IsDebugValueLike)
					AccumulateFragments(inst);
				// Create a map from the instruction number (if present) to the MachineInstr and its position.
				if (inst.mDebugInstrNum != 0)
					mNumberToInst.Add(inst.mDebugInstrNum, (inst, (.)mCurInst));
				mCurInst++;
			}
			// Produce the transfer function, a map of machine location to new value. If any machine location has the live-in phi value from the start of the block,
			// it's live-through and doesn't need recording in the transfer function.
			for (int i < mMTracker.NumLocs)
			{
				let value = mMTracker.mValues[i];
				if (!value.IsPHI || (value.Loc != i))
					transfers[mCurBlock][(.)i] = value;
			}
			// Accumulate any bitmask operands into the clobbered reg mask for this block.
			for (let entry in mMTracker.mMasks)
				blockMasks[mCurBlock].Add(entry.mask);
		}
		// Check that any regmask-clobber of a register that gets tracked, is not live-through in the transfer function. It needs to be clobbered at the very least.
		for (int block < transfers.Count)
		{
			for (int i < mMTracker.NumLocs)
			{
				// Ignore stack slots, and aliases of the stack pointer.
				if (mMTracker.IsSpill(i) || mMTracker.mSPAliases.Contains(mMTracker.RegisterOf(i)))
					continue;
				for (let mask in blockMasks[block])
				{
					if (!MachineOperand.Clobbers(mask, mMTracker.RegisterOf(i)))
						continue;
					// Install a value representing the fact that this location is effectively written to in this block. As there's no reserved value, instead use a
					// value number that is never generated. Pick the value number for the first instruction in the block, def'ing this location, which we know this
					// block never used anyway.
					ValueIDNum notGenerated = .(block, 1, i);
					if (transfers[block].TryAdd((.)i, let key, let value) || ((value.Block == block) && value.IsPHI))
						*value = notGenerated;
					break;
				}
			}
		}
	}

	/// Joins the values of the predecessors into the live-in values of a block. PHI values are removed where they turn out to be needless.
	bool JoinMLocs(MachineBasicBlock block, FuncValueTable outs, ValueIDNum[] ins)
	{
		bool changed = false;
		// Handle value-propagation when control flow merges on entry to a block. For any location without a PHI already placed, the location has the same value as
		// its predecessors. If a PHI is placed, test to see whether it's now a redundant PHI that we can eliminate.
		let preds = SortedPreds(block, .. scope .());
		// Skip entry block.
		if (preds.IsEmpty)
			return false;
		// Step through all machine locations, look at each predecessor and test whether we can eliminate redundant PHIs.
		let firstOuts = outs[preds[0]];
		for (int i < mMTracker.NumLocs)
		{
			// Pick out the first predecessors live-out value for this location. It's guaranteed to not be a backedge, as we order by RPO.
			let first = firstOuts[i];
			ValueIDNum phi = .(block.mNumber, 0, i);
			// If we've already eliminated a PHI here, do no further checking, just propagate the first live-in value into this block.
			if (ins[i] != phi)
			{
				if (ins[i] != first)
				{
					ins[i] = first;
					changed = true;
				}
				continue;
			}
			// We're now examining a PHI to see whether it's un-necessary. Loop around the other live-in values and test whether they're all the same.
			bool disagree = false;
			for (int j = 1; j < preds.Count; j++)
			{
				let value = outs[preds[j]][i];
				// Incoming values agree, or this is a PHI value: continue trying to eliminate this PHI. An unmodified PHI on a backedge is not a disagreement.
				if ((value != first) && (value != phi))
				{
					disagree = true;
					break;
				}
			}
			// No disagreement? No PHI value.
			if (!disagree)
			{
				ins[i] = first;
				changed = true;
			}
		}
		return changed;
	}

	void SortedPreds(MachineBasicBlock block, List<MachineBasicBlock> result)
	{
		result.AddRange(block.mPredecessors);
		result.Sort(scope (a, b) => mBlockToOrder[a] <=> mBlockToOrder[b]);
	}

	void PlacePHIs(HashSet<MachineBasicBlock> all, HashSet<MachineBasicBlock> defs, List<MachineBasicBlock> result) =>
		// Apply IDF calculator to the designated set of location defs, storing required PHIs into PHIBlocks. Uses the dominator tree stored in the
		// InstrRefBasedLDV object.
		IteratedDominanceFrontier.Calculate(mDomTree, defs, all, result);

	void PlaceMLocPHIs(HashSet<MachineBasicBlock> all, FuncValueTable ins, TransferMap[] transfers)
	{
		let phiBlocks = scope List<MachineBasicBlock>();
		let defs = scope HashSet<MachineBasicBlock>();
		void Collect(int loc)
		{
			// Collect the set of defs.
			defs.Clear();
			for (let block in mOrder)
			{
				if (transfers[block.mNumber].ContainsKey((.)loc))
					defs.Add(block);
			}
			// The entry block defs the location too: it's the live-in / argument value. Only insert if there are other defs though; everything is trivially live
			// through otherwise.
			if (!defs.IsEmpty)
				defs.Add(mFunc.FirstBlock);
			// Ask the IDF where to place PHIs.
			phiBlocks.Clear();
			PlacePHIs(all, defs, phiBlocks);
		}
		void Install(int loc)
		{
			for (let block in phiBlocks)
				ins[block][loc] = .(block.mNumber, 0, loc);
		}
		// To avoid repeatedly running the PHI placement algorithm, leverage the fact that a def of register MUST also def its register units. Find the units for
		// registers, place PHIs for them, and then replicate them for aliasing registers. Some inputs that are never def'd (DBG_PHIs of arguments) don't lead to
		// register units being tracked, just place PHIs for those registers directly. Stack slots have their own form of "unit", store them to one side.
		let units = scope List<MCRegister>();
		let unitSet = scope HashSet<MCRegister>();
		let normal = scope List<int>();
		let slots = scope List<int>();
		let slotSet = scope HashSet<int>();
		for (int i < mMTracker.NumLocs)
		{
			if (mMTracker.IsSpill(i))
			{
				let slot = mMTracker.SlotOfID(mMTracker.mLocToID[i]);
				if (slotSet.Add(slot))
					slots.Add(slot);
				continue;
			}
			bool isIllegal = false;
			for (let unit in mTRI.GetUnits(mMTracker.RegisterOf(i)))
			{
				for (let root in mTRI.GetUnitRoots(unit.mUnit))
					isIllegal |= !mMTracker.IsTracked(root);
			}
			if (isIllegal)
			{
				normal.Add(i);
				continue;
			}
			for (let unit in mTRI.GetUnits(mMTracker.RegisterOf(i)))
			{
				for (let root in mTRI.GetUnitRoots(unit.mUnit))
				{
					if (unitSet.Add(root))
						units.Add(root);
				}
			}
		}
		// For locations with no reg units, just place PHIs.
		for (let loc in normal)
		{
			Collect(loc);
			// Install those PHI values into the live-in value array.
			Install(loc);
		}
		// For stack slots, calculate PHIs for the equivalent of the units, then install for each index.
		for (let slot in slots)
		{
			for (int i < mMTracker.mNumSlotIndices)
			{
				// The units of a slot are its first byte and everything that doesn't start at its beginning.
				let position = mMTracker.mSlotPositions[i];
				if ((position != .(8, 0)) && (position.mOffset == 0))
					continue;
				let loc = mMTracker.mIDToLoc[mMTracker.GetSpillID(slot, i)];
				Collect(loc);
				Install(loc);
				// Find anything that aliases this stack index, install PHIs for it too.
				for (int j < mMTracker.mNumSlotIndices)
				{
					let other = mMTracker.mSlotPositions[j];
					if ((other.mSize + other.mOffset > position.mOffset) && (position.mSize + position.mOffset > other.mOffset))
						Install(mMTracker.mIDToLoc[mMTracker.GetSpillID(slot, j)]);
				}
			}
		}
		// For reg units, place PHIs, and then place them for any aliasing registers.
		for (let register in units)
		{
			let loc = mMTracker.TrackIfNeeded(register);
			Collect(loc);
			// Install those PHI values into the live-in value array.
			Install(loc);
			// Now find aliases and install PHIs for those.
			for (let alias_ in mTRI.Aliases(register))
			{
				// Super-registers that are "above" the largest register read/written by the function will alias, but will not be tracked.
				if (mMTracker.IsTracked(alias_))
					Install(mMTracker.GetRegLoc(alias_));
			}
		}
	}

	/// Calls a function for blocks in reverse postorder until it returns false for all, each time a predecessor changed. Successors that come earlier in the
	/// order wait for the next round.
	class Worklist
	{
		BitVector mWork ~ delete _;
		BitVector mPending ~ delete _;

		public this(int count)
		{
			mWork = new .(count);
			mPending = new .(count);
		}

		public void Add(int order) => mWork.Add(order);
		public void AddLater(int order) => mPending.Add(order);

		/// The first block of this round, or -1 at its end.
		public int Next()
		{
			let order = mWork.First;
			if (order >= 0)
				mWork.Remove(order);
			return order;
		}

		/// Whether there is one more round.
		public bool NextRound()
		{
			Swap!(mWork, mPending);
			return mWork.First >= 0;
		}
	}

	void BuildMLocValueMap(FuncValueTable ins, FuncValueTable outs, TransferMap[] transfers)
	{
		let worklist = scope Worklist(mOrder.Count);
		let all = scope HashSet<MachineBasicBlock>();
		for (let block in mOrder)
		{
			worklist.Add(@block.Index);
			all.Add(block);
		}
		// Initialize entry block to PHIs. These represent arguments.
		for (int i < mMTracker.NumLocs)
			ins[0][i] = .(0, 0, i);
		mMTracker.Reset();
		// Start by placing PHIs, using the usual SSA constructor algorithm. Consider any machine-location that isn't live-through a block to be def'd in that
		// block.
		PlaceMLocPHIs(all, ins, transfers);
		// Propagate values to eliminate redundant PHIs. At the same time, this produces the table of Block x Location => Value for the entry to each block. The
		// kind of PHIs we can eliminate are, for example, where one path in a conditional spills and restores a register, and the register still has the same
		// value once control flow joins, unbeknowns to the PHI placement code. Propagating values allows us to identify such un-necessary PHIs and remove them.
		let visited = scope HashSet<MachineBasicBlock>();
		let remap = scope List<(int32 loc, ValueIDNum value)>();
		repeat
		{
			while (true)
			{
				let order = worklist.Next();
				if (order < 0)
					break;
				let block = mOrder[order];
				mCurBlock = block.mNumber;
				// Join the values in all predecessor blocks.
				var changed = JoinMLocs(block, outs, ins[block]);
				changed |= visited.Add(block);
				// Don't examine transfer function if we've visited this loc at least once, and inlocs haven't changed.
				if (!changed)
					continue;
				// Load the current set of live-ins into MLocTracker.
				mMTracker.Load(ins[block], mCurBlock);
				// Each element of the transfer function can be a new def, or a read of a live-in value. Evaluate each element, and store to "ToRemap".
				remap.Clear();
				for (let (loc, value) in transfers[mCurBlock])
				{
					// A def of a live-in value: read it from the live-ins.
					remap.Add((loc, value.IsPHI ? mMTracker.mValues[value.Loc] : value));
				}
				// Commit the transfer function changes into mloc tracker, which transforms the contents of the MLocTracker into the live-outs.
				for (let (loc, value) in remap)
					mMTracker.mValues[loc] = value;
				// Now copy out-locs from mloc tracker into out-loc vector, checking whether changes have occurred. These changes can have come from both the
				// transfer function, and mlocJoin.
				bool outsChanged = false;
				let blockOuts = outs[block];
				for (int i < mMTracker.NumLocs)
				{
					outsChanged |= blockOuts[i] != mMTracker.mValues[i];
					blockOuts[i] = mMTracker.mValues[i];
				}
				mMTracker.Reset();
				// No need to examine successors again if out-locs didn't change.
				if (!outsChanged)
					continue;
				// All successors should be visited: put any back-edges on the pending list for the next pass-through, and any other successors to be visited this
				// pass, if they're not going to be already.
				for (let succ in block.mSuccessors)
				{
					// Does branching to this successor represent a back-edge?
					let next = mBlockToOrder[succ];
					if (next > order)
						worklist.Add(next);
					else
						worklist.AddLater(next);
				}
			}
		}
		while (worklist.NextRound());
		// Once the live-ins don't change on mlocJoin(), we've eliminated all redundant PHIs.
	}

	// Values of variables

	/// Tries to find a location in which all predecessors have the values that a variable needs, and which has a PHI value then.
	bool PickVPHILoc(List<uint32> result, MachineBasicBlock block, Dictionary<MachineBasicBlock, int> indices, DbgValue[] liveOuts, FuncValueTable outs)
	{
		// No predecessors means no PHIs.
		if (block.mPredecessors.IsEmpty)
			return false;
		// All the location operands that do not already agree need to be joined, track the indices of each such location operand here.
		uint32 toJoin = 0;
		if (!indices.TryGetValue(block.mPredecessors[0], let firstIndex))
			return false;
		let first = ref liveOuts[firstIndex];
		let count = first.LocationOpCount;
		for (let pred in block.mPredecessors)
		{
			// If we have a predecessor not in scope, we'll never find a PHI position.
			if (!indices.TryGetValue(pred, let index))
				return false;
			let value = ref liveOuts[index];
			// No-values cannot have locations we can join on.
			if (value.mKind == .NoVal)
				return false;
			// For unjoined VPHIs where we don't know the location, we definitely can't find a join loc unless the VPHI is a backedge.
			if (value.IsUnjoinedPHI && (value.mBlock != block.mNumber))
				return false;
			if (!first.mProperties.IsJoinable(value.mProperties))
				return false;
			for (int i < count)
			{
				// An unjoined PHI has no defined locations, and so a shared location must be found for every operand.
				if (value.IsUnjoinedPHI)
				{
					toJoin |= 1 << (uint32)i;
					continue;
				}
				if (first[i] != value[i])
				{
					// We can never join constant ops with other ops, as constant ops never occupy MLocs.
					if (DbgOpIDMap.IsConst(first[i]) || DbgOpIDMap.IsConst(value[i]))
						return false;
					toJoin |= 1 << (uint32)i;
				}
			}
		}
		let ops = scope List<uint32>();
		for (int i < count)
		{
			// If this op doesn't need to be joined because the values agree, use that already-agreed value.
			if ((toJoin & (1 << (uint32)i)) == 0)
			{
				ops.Add(first[i]);
				continue;
			}
			let loc = PickOperandPHILoc(i, block, indices, liveOuts, outs);
			if (loc < 0)
				return false;
			ops.Add(mOps.Insert(.(ValueIDNum(block.mNumber, 0, loc))));
		}
		result.AddRange(ops);
		return true;
	}

	/// The first location that has the wanted value at the end of each predecessor, or -1.
	int PickOperandPHILoc(int operand, MachineBasicBlock block, Dictionary<MachineBasicBlock, int> indices, DbgValue[] liveOuts, FuncValueTable outs)
	{
		// Collect the set of locations of the live-out machine value from each predecessor.
		let candidates = scope BitVector(outs[block].Count);
		candidates.AddAll();
		for (let pred in block.mPredecessors)
		{
			let value = ref liveOuts[indices[pred]];
			let op = mOps.Find(value[operand]);
			let predOuts = outs[pred];
			// Create new empty vector of locations.
			if ((value.mKind == .Def) || ((value.mKind == .VPHI) && (value.mBlock != block.mNumber) && (op.mID != .cEmpty)))
			{
				// If the live-in value is a def, find the locations where that value is present. Do the same for VPHIs where we know the VPHI value.
				for (int i < predOuts.Count)
				{
					if (predOuts[i] != op.mID)
						candidates.Remove(i);
				}
			}
			else
			{
				// Otherwise: this is a VPHI on a backedge feeding back into itself, i.e. a value that's live-through the whole loop. (It has to be a backedge,
				// because a block can't dominate itself). We can accept as a PHI location any location where the other predecessors agree, _and_ the machine
				// locations feed back into themselves. Therefore, add all self-looping machine-value PHI locations.
				for (int i < predOuts.Count)
				{
					if (predOuts[i] != ValueIDNum(block.mNumber, 0, i))
						candidates.Remove(i);
				}
			}
		}
		// We now have a set of LocIdxes with the right output value in for each of the predecessors. If this is non-empty, we have a loc that merges everything.
		return candidates.First;
	}

	bool JoinVLocs(MachineBasicBlock block, Dictionary<MachineBasicBlock, int> indices, DbgValue[] liveOuts, ref DbgValue liveIn)
	{
		// Order predecessors by RPOT order, for exploring them in that order.
		let preds = SortedPreds(block, .. scope .());
		let current = mBlockToOrder[block];
		// Collect all the incoming DbgValues for this variable, from predecessor live-out values.
		int backEdgesStart = 0;
		for (let pred in preds)
		{
			// If the predecessor isn't in scope / to be explored, we'll never be able to join any locations.
			if (!indices.ContainsKey(pred))
				return false;
			// Keep an index of where we first see a backedge.
			if (mBlockToOrder[pred] < current)
				backEdgesStart++;
		}
		// If there were no values, or one of the predecessors couldn't have a value, then give up immediately. It's not safe to produce a live-in value. Leave as
		// whatever it was before.
		if (preds.IsEmpty)
			return false;
		// All (non-entry) blocks have at least one non-backedge predecessor. Pick the variable value from the first of these, to compare against all others.
		let first = liveOuts[indices[preds[0]]];
		// If the old live-in value is not a PHI then either a) no PHI is needed here, or b) we eliminated the PHI that was here. If so, we can just propagate in the
		// first parent's incoming value.
		bool Assign(ref DbgValue place, DbgValue value)
		{
			if (place == value)
				return false;
			place = value;
			return true;
		}
		if ((liveIn.mKind != .VPHI) || (liveIn.mBlock != block.mNumber))
			return Assign(ref liveIn, first);
		// Scan for variable values that can never be resolved: if they have different DIExpressions, different indirectness, or are mixed constants / non-constants.
		for (let pred in preds)
		{
			let value = ref liveOuts[indices[pred]];
			if (!value.mProperties.IsJoinable(first.mProperties) || (value.mKind == .NoVal) || !value.HasJoinableOps(first))
				return false;
		}
		// Try to eliminate this PHI. Do the incoming values all agree?
		bool disagree = false;
		for (let pred in preds)
		{
			let value = ref liveOuts[indices[pred]];
			// No disagreement.
			if ((value == first) || value.HasIdenticalValidOps(first))
				continue;
			// Eliminate if a backedge feeds a VPHI back into itself.
			if ((value.mKind == .VPHI) && (value.mBlock == block.mNumber) && (@pred.Index >= backEdgesStart))
				continue;
			disagree = true;
		}
		// No disagreement -> live-through value. Otherwise use a VPHI.
		return Assign(ref liveIn, disagree ? DbgValue(block.mNumber, first.mProperties, .VPHI) : first);
	}

	/// The blocks of a scope, those where its variables are assigned, and the artificial ones that follow.
	void GetBlocksForScope(ScopeInfo info, HashSet<MachineBasicBlock> blocks)
	{
		// Get the set of "normal" in-lexical-scope blocks.
		mScopes.GetBlocks(info.mLocation, blocks);
		// VarLoc LiveDebugValues tracks variable locations that are defined in blocks not in scope. This is something we could legitimately ignore, but lets allow
		// it for now for the sake of coverage.
		for (let block in info.mAssignBlocks)
			blocks.Add(block);
		// Accumulate artificial blocks that follow, whole chains of them.
		let work = scope List<MachineBasicBlock>(blocks.GetEnumerator());
		while (!work.IsEmpty)
		{
			for (let succ in work.PopBack().mSuccessors)
			{
				if (!mArtificialBlocks.Contains(succ) || !blocks.Add(succ))
					continue;
				work.Add(succ);
			}
		}
	}

	/// Finds the values that the variables of a scope have at the starts of its blocks.
	void BuildVLocValueMap(ScopeInfo info, List<(int32 variable, DbgValue value)>[] output, FuncValueTable outs, VLocTracker[] locs)
	{
		let blocks = GetBlocksForScope(info, .. scope HashSet<MachineBasicBlock>());
		// Single block scope: not interesting! No propagation at all. Note that this could probably go above ArtificialBlocks without damage, but that then
		// produces output differences from original-live-debug-values, which propagates from a single block into many artificial ones.
		if (blocks.Count == 1)
			return;
		// Picks out relevants blocks RPO order and sort them. Sort their order-numbers and map back to MBB pointers later, to avoid repeated DenseMap queries during
		// comparisons.
		let order = scope List<MachineBasicBlock>(blocks.GetEnumerator());
		order.Sort(scope (a, b) => mBlockToOrder[a] <=> mBlockToOrder[b]);
		let indices = scope Dictionary<MachineBasicBlock, int>();
		for (let block in order)
			indices[block] = @block.Index;
		let liveIns = scope DbgValue[order.Count];
		let liveOuts = scope DbgValue[order.Count];
		DbgValueProperties empty = .(mEmptyExpression, false, false);
		let defs = scope HashSet<MachineBasicBlock>();
		let phiBlocks = scope List<MachineBasicBlock>();
		let worklist = scope Worklist(mOrder.Count);
		let joined = scope List<uint32>();
		// Loop over each variable and examine each block's locations.
		for (let variable in info.mVariables)
		{
			// Re-initialize live-ins and live-outs through the empty value. The initial number of a block is its index, as upstream has it.
			for (int i < order.Count)
			{
				liveIns[i] = .(i, empty, .NoVal);
				liveOuts[i] = .(i, empty, .NoVal);
			}
			// Place PHIs for variable values, using the LLVM IDF calculator. Collect the set of blocks where variables are def'd.
			defs.Clear();
			for (let block in order)
			{
				if (locs[block.mNumber].mVars.ContainsKey(variable))
					defs.Add(block);
			}
			// Request the set of PHIs we should insert for this variable. If there's only one value definition, things are very simple.
			if (defs.Count == 1)
			{
				PlacePHIsForSingleDef(blocks, defs, locs, variable, output);
				continue;
			}
			// Otherwise: we need to place PHIs through SSA and propagate values.
			phiBlocks.Clear();
			PlacePHIs(blocks, defs, phiBlocks);
			// Insert PHIs into the per-block live-in tables for this variable.
			for (let block in phiBlocks)
				liveIns[indices[block]] = .(block.mNumber, empty, .VPHI);
			for (let block in order)
				worklist.Add(mBlockToOrder[block]);
			// Iterate over all the blocks we selected, propagating the variables value. This loop does two things:
			//  * Eliminates un-necessary VPHIs in vlocJoin,
			//  * Evaluates the blocks transfer function (i.e. variable assignments) and stores the result to the blocks live-outs.
			// Always evaluate the transfer function on the first iteration, and when the live-ins change thereafter.
			bool isFirstTrip = true;
			repeat
			{
				while (true)
				{
					let number = worklist.Next();
					if (number < 0)
						break;
					let block = mOrder[number];
					mCurBlock = block.mNumber;
					let index = indices[block];
					var liveIn = ref liveIns[index];
					// Join values from predecessors. Updates LiveInIdx, and writes output into JoinedInLocs.
					var changed = JoinVLocs(block, indices, liveOuts, ref liveIn);
					// If this block's live-in value is a VPHI, try to pick a machine-value for it. This makes the machine-value available and propagated through all
					// blocks by the time value propagation finishes. We can't do this any earlier as it needs to read the block live-outs.
					if ((liveIn.mKind == .VPHI) && (liveIn.mBlock == mCurBlock))
					{
						// There's a small possibility that on a preceeding path, a VPHI is eliminated and transitions from VPHI-with-location to live-through-value.
						// As a result, the selected location of any VPHI might change, so we need to re-compute it on each iteration.
						joined.Clear();
						if (PickVPHILoc(joined, block, indices, liveOuts, outs) && !liveIn.HasOps(joined))
						{
							liveIn.SetOps(joined);
							changed = true;
						}
					}
					if (!changed && !isFirstTrip)
						continue;
					// Do transfer function.
					DbgValue result = liveIn;
					if (locs[block.mNumber].mVars.TryGetValue(variable, let transfer))
					{
						// Erase on empty transfer (DBG_VALUE $noreg).
						result = (transfer.mKind == .Undef) ? DbgValue(block.mNumber, empty, .NoVal) : transfer;
					}
					// Commit any live-out changes and queue up the successors.
					if (liveOuts[index] == result)
						continue;
					liveOuts[index] = result;
					for (let succ in block.mSuccessors)
					{
						// Ignore out of scope successors.
						if (!indices.ContainsKey(succ))
							continue;
						// Might be able to be added to the current round, otherwise wait for the next one.
						let next = mBlockToOrder[succ];
						if (next > number)
							worklist.Add(next);
						else
							worklist.AddLater(next);
					}
				}
				isFirstTrip = false;
			}
			while (worklist.NextRound());
			// Save live-ins to output vector. Ignore any that are still marked as being VPHIs with no location -- those are variables that we know the value of, but
			// are not actually available in the register file.
			for (let block in order)
			{
				var value = liveIns[@block.Index];
				if ((value.mKind == .NoVal) || value.IsUnjoinedPHI)
					continue;
				if (value.mKind == .VPHI)
					value.mKind = .Def;
				output[block.mNumber].Add((variable, value));
			}
		}
	}

	void PlacePHIsForSingleDef(HashSet<MachineBasicBlock> blocks, HashSet<MachineBasicBlock> defs, VLocTracker[] locs, int32 variable,
		List<(int32 variable, DbgValue value)>[] output)
	{
		// If there is a single definition of the variable, then working out it's value everywhere is very simple: it's every block dominated by the definition. At
		// the dominance frontier, the usual algorithm would:
		//  * Place PHIs,
		//  * Propagate values into them,
		//  * Find there's no incoming variable value from the other incoming branches of the dominance frontier,
		//  * Specify there's no variable value in blocks past the frontier.
		// This is a common case, hence it's worth special-casing it.
		var enumerator = defs.GetEnumerator();
		let assigned = enumerator.GetNext().Get();
		let value = locs[assigned.mNumber].mVars[variable];
		// If it's an explicit assignment of "undef", that means there is no location anyway, anywhere.
		if (value.mKind == .Undef)
			return;
		// Assign the variable value to entry to each dominated block that's in scope. Skip the definition block -- it's assigned the variable value in the middle of
		// the block somewhere.
		for (let block in blocks)
		{
			if (mDomTree.IsReachable(block) && mDomTree.IsReachable(assigned) && mDomTree.ProperlyDominates(assigned, block))
				output[block.mNumber].Add((variable, value));
		}
		// All blocks that aren't dominated have no live-in value, thus no variable value will be given to them.
	}

	// DBG_PHI

	/// The first DBG_PHI with a number, or -1. They are sorted by now.
	int FindDbgPHI(int32 number)
	{
		int low = 0, high = mDebugPHIs.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (mDebugPHIs[middle].mInstNum < number)
				low = middle + 1;
			else
				high = middle;
		}
		return ((low < mDebugPHIs.Count) && (mDebugPHIs[low].mInstNum == number)) ? low : -1;
	}

	ValueIDNum? ResolveDbgPHIs(FuncValueTable liveOuts, FuncValueTable liveIns, MachineInstr here, int32 number)
	{
		// This function will be called twice per DBG_INSTR_REF, and might end up computing lots of SSA information: memoize it.
		if (!mSeenDbgPHIs.TryGetValue(here, var results))
			mSeenDbgPHIs.Add(here, results = new .());
		if (results.TryGetValue(number, let known))
			return known;
		let result = ResolveDbgPHIsImpl(liveOuts, liveIns, here, number);
		results.Add(number, result);
		return result;
	}

	/// The value at an instruction that comes from some DBG_PHI instructions with the same number, by which one PHI was replaced.
	ValueIDNum? ResolveDbgPHIsImpl(FuncValueTable liveOuts, FuncValueTable liveIns, MachineInstr here, int32 number)
	{
		// Pick out records of DBG_PHI instructions that have been observed. If there are none, then we cannot compute a value number.
		let first = FindDbgPHI(number);
		var end = first;
		while ((end < mDebugPHIs.Count) && (mDebugPHIs[end].mInstNum == number))
		{
			// If any DBG_PHIs referred to a location we didn't understand, don't try to compute a value. There might be scenarios where we could recover a value for
			// some range of DBG_INSTR_REFs, but at this point we can have high confidence that we've seen a bug.
			if (!mDebugPHIs[end].mValue.HasValue)
				return null;
			end++;
		}
		// If there's only one DBG_PHI, then that is our value number.
		if (end - first == 1)
			return mDebugPHIs[first].mValue;
		// Pick out the location (physreg, slot) where any PHIs must occur. It's technically possible for us to merge values in different registers in each block, but
		// highly unlikely that LLVM will generate such code after register allocation.
		let loc = (int)mDebugPHIs[first].mLoc;
		// We have several DBG_PHIs, and a use position (the Here inst). All each DBG_PHI does is identify a value at a program position. We can view each DBG_PHI as a
		// def, and the Here position as a use, and find the values that reach by constructing SSA form over the blocks.
		let available = scope Dictionary<MachineBasicBlock, ValueIDNum>();
		for (int i = first; i < end; i++)
			available.TryAdd(mDebugPHIs[i].mBlock, mDebugPHIs[i].mValue.Value);
		let hereBlock = here.mParent;
		// If the block already has a DBG_PHI value, use that value.
		if (available.TryGetValue(hereBlock, let own))
			return own;

		// The blocks from where a definition may come to this one. In blocks without predecessors nothing is defined.
		let walked = scope HashSet<MachineBasicBlock>()..Add(hereBlock);
		let undefined = scope HashSet<MachineBasicBlock>();
		let defs = scope HashSet<MachineBasicBlock>();
		let work = scope List<MachineBasicBlock>()..Add(hereBlock);
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			if (block.mPredecessors.IsEmpty)
			{
				undefined.Add(block);
				defs.Add(block);
			}
			for (let pred in block.mPredecessors)
			{
				if (available.ContainsKey(pred))
					defs.Add(pred);
				else if (!mDomTree.IsReachable(pred))
				{
					undefined.Add(pred);
					defs.Add(pred);
				}
				else if (walked.Add(pred))
					work.Add(pred);
			}
		}
		if (!mDomTree.IsReachable(hereBlock))
			return null;
		let needed = scope HashSet<MachineBasicBlock>();
		for (let block in walked)
			needed.Add(block);
		for (let block in undefined)
			needed.Remove(block);
		let phis = PlacePHIs(needed, defs, .. scope List<MachineBasicBlock>());
		/// The PHI or definition that reaches the end of a block, which was walked or has a value.
		MachineBasicBlock ReachingDef(MachineBasicBlock from)
		{
			var node = mDomTree.GetNode(from);
			while ((node != null) && !available.ContainsKey(node.mBlock) && !phis.Contains(node.mBlock) && !undefined.Contains(node.mBlock))
				node = node.mIDom;
			return node?.mBlock;
		}
		ValueIDNum ValueOfDef(MachineBasicBlock def)
		{
			if (available.TryGetValue(def, let value))
				return value;
			return undefined.Contains(def) ? ValueIDNum(def.mNumber, 0, loc) : liveIns[def][loc];
		}
		let reaching = ReachingDef(hereBlock);
		if (reaching == null)
			return null;
		let result = ValueOfDef(reaching);
		// We have the number for a PHI, or possibly live-through value, to be used at this Here position. There are a number of things we have to check about it
		// though:
		//  * Does any PHI use an 'Undef' (like an IMPLICIT_DEF) value? If so, this variable was not completely initialized and we should abort.
		//  * Are the "true" machine PHI values described by the PHI we've placed?
		// Map all of the values that DBG_PHIs define. Sort PHIs to validate into RPO-order, as some may depend on others.
		let validated = scope Dictionary<MachineBasicBlock, ValueIDNum>(available.GetEnumerator());
		// Upstream makes only those PHIs that the wanted value depends on, which are all of those in blocks from which control flow comes here.
		phis.Sort(scope (a, b) => mBlockToOrder[a] <=> mBlockToOrder[b]);
		for (let phi in phis)
		{
			let thisValue = liveIns[phi][loc];
			for (let pred in phi.mPredecessors)
			{
				// If the source is poison, or it isn't defined, there is no value.
				if (undefined.Contains(pred))
					return null;
				// The incoming value must be the one that the machine location has at the end of the block. If nothing was validated there, then the PHI's own value
				// must be live through, which is only so on a backedge.
				if (liveOuts[pred][loc] != (validated.TryGetValue(pred, let value) ? value : thisValue))
					return null;
			}
			validated[phi] = thisValue;
		}
		// All the PHIs are valid: we can return what the SSAUpdater said our value number was.
		return result;
	}

	// The whole function

	void InitialSetup()
	{
		mEmptyExpression = DIExpr.Get(mFunc.mSource.mModule.mContext, .());
		for (let block in mFunc.Blocks)
		{
			bool isArtificial = true;
			for (let inst in block.AllInstructions)
				isArtificial &= (inst.mDebugLoc == null) || (inst.mDebugLoc.Line == 0);
			if (isArtificial)
				mArtificialBlocks.Add(block);
		}
		// Compute mappings of block <=> RPO order. Unreachable blocks come last.
		GraphUtils.GetReversePostOrder(mFunc.FirstBlock, mOrder);
		for (let block in mOrder)
			mBlockToOrder[block] = @block.Index;
		for (let block in mFunc.Blocks)
		{
			if (mBlockToOrder.TryAdd(block, mOrder.Count))
				mOrder.Add(block);
		}
		for (let substitution in mFunc.mDebugSubstitutions)
			mSubstitutions.TryAdd(SubstitutionKey(substitution.mSourceInst, substitution.mSourceOperand), substitution);
	}

	/// For each block, the end of the last scope that needs it. When this scope is done, the block can be written.
	void MakeEjectionMap(int[] ejection, Dictionary<LexicalScope, ScopeInfo> infos)
	{
		let blocks = scope HashSet<MachineBasicBlock>();
		void Visit(LexicalScope current)
		{
			// Explore the scopes in reverse, so that the last one that uses a block is seen first.
			for (int i = current.mChildren.Count - 1; i >= 0; i--)
				Visit(current.mChildren[i]);
			if (!infos.TryGetValue(current, let info))
				return;
			GetBlocksForScope(info, blocks);
			for (let block in blocks)
			{
				if (ejection[block.mNumber] == 0)
					ejection[block.mNumber] = current.mDFSOut;
			}
		}
		Visit(mScopes.mFunctionScope);
	}

	bool DepthFirstVLocAndEmit(Dictionary<LexicalScope, ScopeInfo> infos, List<(int32 variable, DbgValue value)>[] output, FuncValueTable outs,
		FuncValueTable ins, VLocTracker[] locs, bool emitsEntryValues)
	{
		mTTracker = new .(mMTracker, mVariables, mCalleeSaved, emitsEntryValues);
		mVTracker = null;
		// No scopes? No variable locations.
		if (mScopes.mFunctionScope == null)
			return false;
		// Build map from block number to the last scope that uses the block.
		let ejection = scope int[output.Count];
		MakeEjectionMap(ejection, infos);
		// Helper lambda for ejecting a block -- if nothing is going to use the block, we can translate the variable location information into DBG_VALUEs and then
		// free all of InstrRefBasedLDV's data structures.
		void Eject(MachineBasicBlock block)
		{
			let number = block.mNumber;
			locs[number].Clear();
			// Prime the transfer-tracker, and then step through all the block instructions, installing transfers.
			mMTracker.Reset();
			mMTracker.Load(ins[block], number);
			mTTracker.LoadInlocs(block, mOps, output[number]);
			mCurBlock = number;
			mCurInst = 1;
			for (let inst in block.Instructions)
			{
				Process(inst, outs, ins);
				mTTracker.CheckInstForNewValues(mCurInst, inst);
				mCurInst++;
			}
			// Free machine-location tables for this block. A later DBG_PHI may still need them, so upstream's freeing is left out.
			output[number].Clear();
		}
		let ejected = scope HashSet<MachineBasicBlock>();
		let blocks = scope HashSet<MachineBasicBlock>();
		// Upstream frees the tables of a block when it is written, so that ones which are resolved later can't depend on them.
		void Visit(LexicalScope current)
		{
			// If this scope has variables, compute their values. This is done before the children.
			infos.TryGetValue(current, let info);
			if (info != null)
				BuildVLocValueMap(info, output, outs, locs);
			for (let child in current.mChildren)
				Visit(child);
			if (info == null)
				return;
			// We've finished all children: blocks that no later scope uses can be written.
			GetBlocksForScope(info, blocks);
			let ready = scope List<MachineBasicBlock>();
			for (let block in blocks)
			{
				if ((ejection[block.mNumber] == current.mDFSOut) && ejected.Add(block))
					ready.Add(block);
			}
			ready.Sort(scope (a, b) => a.mNumber <=> b.mNumber);
			for (let block in ready)
				Eject(block);
		}
		Visit(mScopes.mFunctionScope);
		// Some artificial blocks may not have been ejected, meaning they're not connected to an actual legitimate scope. This can technically happen with things like
		// the entry block. In theory, we shouldn't need to do anything for such out-of-scope blocks, but for the sake of being similar to VarLocBasedLDV, eject
		// these too.
		for (let block in mFunc.Blocks)
		{
			if (mArtificialBlocks.Contains(block) && ejected.Add(block))
				Eject(block);
		}
		return EmitTransfers();
	}

	bool EmitTransfers()
	{
		// Go through all the transfers recorded in the TransferTracker -- this is both the live-ins to a block, and any movements of values that happen in the
		// middle.
		for (let transfer in mTTracker.mTransfers)
		{
			// We have to sort these by variable, as otherwise the order depends on that of hash tables.
			StableSort.Sort(transfer.mInsts, scope (a, b) => a.variable <=> b.variable);
			if (transfer.mBlock != null)
			{
				for (let (variable, inst) in transfer.mInsts)
					transfer.mBlock.Insert(inst, transfer.mPos);
				continue;
			}
			// Terminators, like tail calls, can clobber things. Don't try and place transfers after them.
			if (transfer.mPos.IsTerminator)
				continue;
			for (let (variable, inst) in transfer.mInsts)
				transfer.mPos.mParent.InsertAfter(inst, transfer.mPos);
		}
		return !mTTracker.mTransfers.IsEmpty;
	}

	/// Replaces the instruction references of a function by DBG_VALUEs, wherever the value of a variable is in a new place.
	public bool ExtendRanges(MachineFunction func, bool emitsEntryValues, int blockLimit, int valueLimit)
	{
		// No subprogram means this function contains no debuginfo.
		if (func.mSource.Subprogram == null)
			return false;
		mFunc = func;
		mTRI = func.mRegisterInfo;
		mTII = func.mInstrInfo;
		mDomTree = scope MachineDominatorTree(func);
		defer { mDomTree = null; }
		mCalleeSaved = new .(mTRI.NumRegisters);
		for (let info in func.mFrame.mCalleeSaved)
			mCalleeSaved.Add(info.mRegister);
		mScopes.ScanFunction(func);
		mMTracker = new .(func);

		int count = 0;
		for (let block in func.Blocks)
			count = Math.Max(count, block.mNumber + 1);
		InitialSetup();
		let transfers = scope TransferMap[count];
		let locs = scope VLocTracker[count];
		let liveIns = scope List<(int32 variable, DbgValue value)>[count];
		for (int i < count)
		{
			transfers[i] = new .();
			locs[i] = new .();
			liveIns[i] = new .();
		}
		defer
		{
			for (int i < count)
			{
				delete transfers[i];
				delete locs[i];
				delete liveIns[i];
			}
		}
		ProduceMLocTransferFunction(transfers);
		// Allocate and initialize two array-of-arrays for the live-in and live-out machine values. The outer dimension is the block number; while the inner dimension
		// is a LocIdx from MLocTracker.
		let outs = scope FuncValueTable(count, mMTracker.NumLocs);
		let ins = scope FuncValueTable(count, mMTracker.NumLocs);
		// Solve the machine value dataflow problem using the MLocTransfer function, storing the computed live-ins / live-outs into the array-of-arrays. We use both
		// live-ins and live-outs for decision making in the variable value dataflow problem.
		BuildMLocValueMap(ins, outs, transfers);
		// Patch up debug phi numbers, turning unknown block-live-in values into either live-through machine values, or PHIs.
		for (var record in ref mDebugPHIs)
		{
			// Identify unresolved block-live-ins.
			if (!record.mValue.HasValue || !record.mValue.Value.IsPHI)
				continue;
			let resolved = ins[record.mValue.Value.Block][record.mValue.Value.Loc];
			if (resolved != .cEmpty)
				record.mValue = resolved;
		}
		// Later, we'll be looking up ranges of instruction numbers.
		StableSort.Sort(mDebugPHIs, scope (a, b) => a.mInstNum <=> b.mInstNum);

		// Walk back through each block / instruction, collecting DBG_VALUE instructions and recording what machine value their operands refer to.
		for (let block in mOrder)
		{
			mCurBlock = block.mNumber;
			mVTracker = locs[mCurBlock];
			mMTracker.Load(ins[block], mCurBlock);
			mCurInst = 1;
			for (let inst in block.Instructions)
			{
				Process(inst, outs, ins);
				mCurInst++;
			}
			// Reset machine value tracker for the next block.
			mMTracker.Reset();
		}

		// Number all variables in the order that they appear, to be used as a stable insertion order later. Map from one LexicalScope to all the variables in that
		// scope, and to one DILocation of it, which lets us find the blocks of the scope.
		let infos = scope Dictionary<LexicalScope, ScopeInfo>();
		defer { for (let info in infos.Values) delete info; }
		int assignCount = 0;
		for (let block in mOrder)
		{
			let tracker = locs[block.mNumber];
			// Collect each variable with a DBG_VALUE in this block.
			for (let variable in tracker.mVars.Keys)
			{
				let location = tracker.mScopes[variable];
				let found = mScopes.FindScope(location);
				if (!infos.TryGetValue(found, var info))
					infos.Add(found, info = new .());
				if (!info.mVariables.Contains(variable))
					info.mVariables.Add(variable);
				info.mAssignBlocks.Add(block);
				info.mLocation = location;
				assignCount++;
			}
		}
		// If we have an extremely large number of variable assignments and blocks, bail out at this point. We've burnt some time doing analysis already, however we
		// should cut our losses.
		bool changed = false;
		if ((count <= blockLimit) || (assignCount <= valueLimit))
		{
			// Optionally, solve the variable value problem and emit to blocks by using a lexical-scope-depth search. It should be functionally identical to the
			// "else" block of this condition.
			changed = DepthFirstVLocAndEmit(infos, liveIns, outs, ins, locs, emitsEntryValues);
		}
		return changed;
	}
}
