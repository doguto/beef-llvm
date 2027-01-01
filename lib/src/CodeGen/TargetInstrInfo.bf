// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/TargetInstrInfo.h and llvm/lib/CodeGen/TargetInstrInfo.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// A condition that decides where a block goes, as analyses of loops want it.
struct MachineBranchPredicate
{
	public enum Comparison : uint8
	{
		case Invalid, Equal, NotEqual;
	}

	public Comparison mPredicate;
	public MachineOperand mLeft;
	public MachineOperand mRight;
	public MachineBasicBlock mTrue;
	public MachineBasicBlock mFalse;
	public MachineInstr mConditionDef;
	/// Whether only the branch uses the condition.
	public bool mIsSingleUse;
}

/// BaseReg + ScaledReg * Scale + Displacement
struct ExtAddrMode
{
	public Register mBase;
	public Register mScaled;
	public int64 mScale;
	public int64 mDisplacement;
}

/// The instructions of a target and what they mean. The code of a pass asks here for anything that depends on the target.
abstract class TargetInstrInfo
{
	/// Stands for any operand in commuting.
	public const int cAnyOperand = -1;

	public readonly MCInstrInfo mInstructions;
	public readonly TargetRegisterInfo mRegisterInfo;
	public readonly int mCallFrameSetupOpcode;
	public readonly int mCallFrameDestroyOpcode;
	public readonly int mCatchReturnOpcode;
	public readonly int mReturnOpcode;

	public this(MCInstrInfo instructions, TargetRegisterInfo registerInfo, int callFrameSetup, int callFrameDestroy, int catchReturn, int returnOpcode)
	{
		mInstructions = instructions;
		mRegisterInfo = registerInfo;
		mCallFrameSetupOpcode = callFrameSetup;
		mCallFrameDestroyOpcode = callFrameDestroy;
		mCatchReturnOpcode = catchReturn;
		mReturnOpcode = returnOpcode;
	}

	public MCInstrDesc Get(int opcode) => mInstructions.Get(opcode);
	public StringView GetName(int opcode) => mInstructions.GetName(opcode);

	/// The class that an operand must have, or null.
	public virtual TargetRegisterClass GetRegClass(MCInstrDesc desc, int operand)
	{
		if ((operand >= desc.mOperands.Length) || (desc.mOperands[operand].mRegClass < 0))
			return null;
		return mRegisterInfo.GetRegClass(desc.mOperands[operand].mRegClass);
	}

	// Call frames

	public bool IsFrameSetup(MachineInstr inst) => inst.Opcode == mCallFrameSetupOpcode;
	public bool IsFrameInstr(MachineInstr inst) => (inst.Opcode == mCallFrameSetupOpcode) || (inst.Opcode == mCallFrameDestroyOpcode);
	/// The bytes for the arguments that the instruction makes room for or gives back.
	public int64 GetFrameSize(MachineInstr inst) => inst[0].Imm;
	/// What pushes for the arguments, or the callee's pops, have already done.
	public int64 GetFrameAdjustment(MachineInstr inst) => inst[IsFrameSetup(inst) ? 2 : 1].Imm;
	/// With the arguments that were pushed before the setup.
	public int64 GetFrameTotalSize(MachineInstr inst) => IsFrameSetup(inst) ? GetFrameSize(inst) + inst[1].Imm : GetFrameSize(inst);

	/// By how much the instruction lowers the stack pointer.
	public virtual int64 GetSPAdjust(MachineInstr inst)
	{
		if (!IsFrameInstr(inst))
			return 0;
		let size = (int64)MathExtras.AlignTo((.)GetFrameSize(inst), inst.Func.mFrameLowering.mStackAlign);
		return IsFrameSetup(inst) ? size : -size;
	}

	/// Room for arguments that is in use at an instruction.
	public int64 GetCallFrameSizeAt(MachineInstr inst)
	{
		for (var current = inst; current != null; current = current.mPrev)
		{
			if (IsFrameSetup(current))
				return GetFrameTotalSize(current);
			if (current.Opcode == mCallFrameDestroyOpcode)
				return 0;
		}
		return inst.mParent.mCallFrameSize;
	}

	// Rematerialization

	/// Whether the instruction can be executed again elsewhere, provided that its operands are the same there.
	public bool IsReMaterializable(MachineInstr inst) =>
		((inst.Opcode == TargetOpcode.IMPLICIT_DEF) && (inst.NumOperands == 1)) || (inst.mDesc.Has(.Rematerializable) && IsReMaterializableImpl(inst));

	/// Whether it can be executed again anywhere.
	public bool IsTriviallyReMaterializable(MachineInstr inst)
	{
		if (!IsReMaterializable(inst))
			return false;
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsUse && operand.Reg.IsVirtual)
				return false;
		}
		return true;
	}

	protected virtual bool IsReMaterializableImpl(MachineInstr inst)
	{
		if ((inst.NumOperands == 0) || !inst[0].IsReg)
			return false;
		let func = inst.Func;
		let register = inst[0].Reg;
		// A definition of a part keeps the rest of the register.
		if (register.IsVirtual && (inst[0].SubReg != 0) && inst.ReadsVirtual(register))
			return false;
		if (IsLoadFromStackSlot(inst, let slot).IsValid && func.mFrame.IsImmutable(slot))
			return true;
		if (inst.IsNotDuplicable || inst.MayStore || inst.MayRaiseFPException || inst.HasUnmodeledSideEffects || inst.IsInlineAsm)
			return false;
		if (inst.MayLoad && !inst.IsDereferenceableInvariantLoad)
			return false;
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsValid)
				continue;
			if (operand.Reg.IsPhysical)
			{
				if (operand.IsDef || !func.mRegInfo.IsConstantPhysReg(operand.Reg.Physical))
					return false;
			}
			else if (operand.IsDef && (operand.Reg != register))
				return false;
		}
		return true;
	}

	/// Executes an instruction again in front of another one, with a new destination.
	public virtual void ReMaterialize(MachineBasicBlock block, MachineInstr before, Register dest, int subIndex, MachineInstr original)
	{
		let copy = original.Clone();
		copy.SubstituteRegister(copy[0].Reg, dest, subIndex, mRegisterInfo);
		block.Insert(copy, before);
	}

	public virtual MachineInstr Duplicate(MachineBasicBlock block, MachineInstr before, MachineInstr original) =>
		block.mFunc.CloneBundle(block, before, original);

	public virtual bool ProduceSameValue(MachineInstr a, MachineInstr b, MachineRegisterInfo regInfo = null) => a.IsIdenticalTo(b, .IgnoreVirtualDefs);

	// Commuting

	/// Finds two operands that can change places. The indices are cAnyOperand or an operand that must be one of them.
	public virtual bool FindCommutedOperands(MachineInstr inst, ref int first, ref int second)
	{
		if (!inst.mDesc.Has(.Commutable))
			return false;
		let start = inst.mDesc.mNumDefs;
		return FixCommutedOperands(ref first, ref second, start, start + 1) && inst[first].IsReg && inst[second].IsReg;
	}

	/// Fills in what is cAnyOperand, given the operands that can change places. Returns whether the rest fits.
	protected static bool FixCommutedOperands(ref int first, ref int second, int commutable1, int commutable2)
	{
		if ((first == cAnyOperand) && (second == cAnyOperand))
		{
			first = commutable1;
			second = commutable2;
			return true;
		}
		if (first == cAnyOperand)
		{
			if ((second != commutable1) && (second != commutable2))
				return false;
			first = (second == commutable1) ? commutable2 : commutable1;
			return true;
		}
		if (second == cAnyOperand)
		{
			if ((first != commutable1) && (first != commutable2))
				return false;
			second = (first == commutable1) ? commutable2 : commutable1;
			return true;
		}
		return ((first == commutable1) && (second == commutable2)) || ((first == commutable2) && (second == commutable1));
	}

	/// Exchanges two operands without a change of the result. Makes a new instruction, which is not in a block, or changes inst.
	/// Returns null if that is impossible.
	public MachineInstr Commute(MachineInstr inst, bool makeNew = false, int first = cAnyOperand, int second = cAnyOperand)
	{
		var (a, b) = (first, second);
		if (((a == cAnyOperand) || (b == cAnyOperand)) && !FindCommutedOperands(inst, ref a, ref b))
			return null;
		return CommuteImpl(inst, makeNew, a, b);
	}

	protected virtual MachineInstr CommuteImpl(MachineInstr inst, bool makeNew, int first, int second)
	{
		let hasDef = inst.mDesc.mNumDefs != 0;
		if (hasDef && !inst[0].IsReg)
			return null;
		var dest = hasDef ? inst[0].Reg : Register.None;
		var destSub = hasDef ? inst[0].SubReg : 0;
		let register1 = inst[first].Reg;
		let register2 = inst[second].Reg;
		let sub1 = inst[first].SubReg;
		let sub2 = inst[second].SubReg;
		const RegState cMoved = .Undef | .InternalRead | .Renamable;
		let state1 = inst[first].State & cMoved;
		let state2 = inst[second].State & cMoved;
		bool isKill1 = inst[first].IsKill;
		bool isKill2 = inst[second].IsKill;
		// Implicit definitions of the destination or of a register around it.
		let implicitDefs = scope List<int>();
		if (hasDef)
		{
			for (int i = inst.NumExplicitOperands; i < inst.NumOperands; i++)
			{
				let operand = ref inst[i];
				if (!operand.IsReg || !operand.IsDef)
					continue;
				if (operand.Reg.IsVirtual ? (operand.Reg == dest) :
					(operand.Reg.IsPhysical && dest.IsPhysical && mRegisterInfo.IsSubRegisterEq(operand.Reg.Physical, dest.Physical)))
					implicitDefs.Add(i);
			}
		}
		bool IsTiedToDest(int operand) => (operand < inst.mDesc.mOperands.Length) && (inst.mDesc.mOperands[operand].mTiedTo == 0);
		// The destination follows the operand it is tied to.
		if (hasDef && (dest == register1) && IsTiedToDest(first))
		{
			isKill2 = false;
			dest = register2;
			destSub = sub2;
		}
		else if (hasDef && (dest == register2) && IsTiedToDest(second))
		{
			isKill1 = false;
			dest = register1;
			destSub = sub1;
		}
		let result = makeNew ? inst.Clone() : inst;
		if (hasDef)
		{
			result[0].Reg = dest;
			result[0].SubReg = destSub;
			for (let index in implicitDefs)
				result[index].Reg = dest;
		}
		void Set(int index, Register register, int sub, RegState state, bool isKill)
		{
			var operand = ref result[index];
			operand.Reg = register;
			operand.SubReg = sub;
			operand.IsKill = isKill;
			operand.IsUndef = state.HasFlag(.Undef);
			operand.IsInternalRead = state.HasFlag(.InternalRead);
			if (register.IsPhysical)
				operand.IsRenamable = state.HasFlag(.Renamable);
		}
		Set(second, register1, sub1, state1, isKill1);
		Set(first, register2, sub2, state2, isKill2);
		return result;
	}

	/// Whether it is better for the next steps to commute or not to. Returns false if it does not matter.
	public virtual bool HasCommutePreference(MachineInstr inst, out bool commute)
	{
		commute = false;
		return false;
	}

	/// Replaces an instruction whose result has to be in the register of an operand by one that can put it anywhere. The new instructions are in front
	/// of the old one, which stays. Returns null if there is no such instruction.
	public virtual MachineInstr ConvertToThreeAddress(MachineInstr inst, LiveVariables liveVariables) => null;

	// Memory operands

	/// The opcode that is left after a load or store inside of an instruction becomes one of its own, or 0. loadIndex is the operand that gets the loaded value.
	public virtual int GetOpcodeAfterMemoryUnfold(int opcode, bool unfoldsLoad, bool unfoldsStore, out int loadIndex)
	{
		loadIndex = 0;
		return 0;
	}

	/// Splits off a load or store, of which register gets the value, and lists the new instructions. They are not in a block yet.
	public virtual bool UnfoldMemoryOperand(MachineFunction func, MachineInstr inst, Register register, bool unfoldLoad, bool unfoldStore, List<MachineInstr> added) =>
		false;

	/// Cycles until the result can be used.
	public virtual int GetInstrLatency(MachineInstr inst) => inst.MayLoad ? 2 : 1;

	// Branches

	/// Finds out where a block goes. Without a condition there is an unconditional branch to target, or none if that is null. With one, the block
	/// goes to target if it holds, and to otherwise if not, where null means the next block. Returns true if the block does not fit this.
	public virtual bool AnalyzeBranch(MachineBasicBlock block, out MachineBasicBlock target, out MachineBasicBlock otherwise, List<MachineOperand> condition,
		bool allowModify = false)
	{
		target = otherwise = null;
		return true;
	}
	public virtual bool AnalyzeBranchPredicate(MachineBasicBlock block, out MachineBranchPredicate predicate, bool allowModify = false)
	{
		predicate = .();
		return true;
	}
	/// The parts baseReg + scaled * scale + displacement of the address that a load or store uses. Returns false if it has another form.
	public virtual bool GetAddressOfMemoryOp(MachineInstr inst, out Register baseReg, out Register scaled, out int64 scale, out int64 displacement)
	{
		baseReg = scaled = .None;
		scale = displacement = 0;
		return false;
	}
	/// Whether inst puts a constant into the register.
	public virtual bool GetConstantDefinedInRegister(MachineInstr inst, Register register, out int64 value)
	{
		value = 0;
		return false;
	}
	/// Whether the register is still zero after inst if it was before. False if that is not known.
	public virtual bool PreservesZeroValueInRegister(MachineInstr inst, Register register, TargetRegisterInfo registerInfo) => false;
	/// Removes the branches that AnalyzeBranch understands and returns their number.
	public abstract int RemoveBranch(MachineBasicBlock block);
	/// Adds branches in the terms of AnalyzeBranch and returns their number.
	public abstract int InsertBranch(MachineBasicBlock block, MachineBasicBlock target, MachineBasicBlock otherwise, Span<MachineOperand> condition, MDNode debugLoc);
	/// Returns true if that is not possible.
	public virtual bool ReverseBranchCondition(List<MachineOperand> condition) => true;

	/// Replaces an instruction and all behind it with a branch.
	public virtual void ReplaceTailWithBranchTo(MachineInstr tail, MachineBasicBlock dest)
	{
		let block = tail.mParent;
		while (!block.mSuccessors.IsEmpty)
			block.RemoveSuccessor(0);
		let location = tail.mDebugLoc;
		// Erasing also removes what is known about the calls.
		block.Erase(tail, null);
		if (!block.IsLayoutSuccessor(dest))
			InsertBranch(block, dest, null, .(), location);
		block.AddSuccessor(dest);
	}
	public virtual bool IsLegalToSplitBlockAt(MachineBasicBlock block, MachineInstr inst) => true;

	public virtual bool IsPredicated(MachineInstr inst) => false;

	// Outlining

	public virtual bool ShouldOutlineByDefault(MachineFunction func) => false;
	public virtual bool IsSafeToOutlineFrom(MachineFunction func, bool withLinkOnceODR) => false;

	/// Fills in the costs and how the function is called, or returns false if it is not possible. Can remove candidates.
	public virtual bool GetOutliningInfo(OutlinedFunction outlined) => Runtime.FatalError("the target has no outlining");
	/// For instructions that have nothing against it for all targets.
	protected virtual OutliningType GetTargetOutliningType(MachineInstr inst) => Runtime.FatalError("the target has no outlining");
	/// Adds what the new function needs besides the instructions.
	public virtual void BuildOutlinedFrame(MachineBasicBlock block, OutlinedFunction outlined) => Runtime.FatalError("the target has no outlining");
	public virtual MachineInstr InsertOutlinedCall(MachineBasicBlock block, MachineInstr before, MachineFunction outlined, OutliningCandidate candidate) =>
		Runtime.FatalError("the target has no outlining");

	public OutliningType GetOutliningType(MachineInstr inst)
	{
		if (inst.IsCFIInstruction)
			return GetTargetOutliningType(inst);
		if (inst.IsInlineAsm || inst.IsLabel)
			return .Illegal;
		if (inst.IsDebugInstr)
			return .Invisible;
		switch (inst.Opcode)
		{
		case TargetOpcode.IMPLICIT_DEF, TargetOpcode.KILL, TargetOpcode.LIFETIME_START, TargetOpcode.LIFETIME_END: return .Invisible;
		default:
		}
		// Only what leaves the function.
		if (inst.IsTerminator && (!inst.mParent.mSuccessors.IsEmpty || IsPredicated(inst)))
			return .Illegal;
		for (let operand in ref inst.mOperands)
		{
			// These belong to the function.
			if (operand.IsBlock || operand.IsBlockAddress || operand.IsConstantPool || operand.IsJumpTable)
				return .Illegal;
		}
		return GetTargetOutliningType(inst);
	}

	/// Whether the block has no pseudo instructions that have to be at its start or end.
	public bool IsSafeToOutlineFrom(MachineBasicBlock block)
	{
		let first = block.FirstNonDebug;
		if (first == null)
			return true;
		if ((first.Opcode == TargetOpcode.FENTRY_CALL) || (first.Opcode == TargetOpcode.PATCHABLE_FUNCTION_ENTER))
			return false;
		let last = block.LastNonDebug;
		if ((last.Opcode == TargetOpcode.PATCHABLE_RET) || (last.Opcode == TargetOpcode.PATCHABLE_TAIL_CALL))
			return false;
		if ((last == first) || !last.IsReturn)
			return true;
		let previous = last.PrevBundle;
		return (previous.Opcode != TargetOpcode.PATCHABLE_FUNCTION_EXIT) && (previous.Opcode != TargetOpcode.PATCHABLE_TAIL_CALL);
	}

	/// Whether InsertSelect works for the condition of a branch, and how long it takes from the condition and the values to the result.
	public virtual bool CanInsertSelect(MachineBasicBlock block, Span<MachineOperand> condition, Register dest, Register ifTrue, Register ifFalse, out int32 conditionCycles,
		out int32 trueCycles, out int32 falseCycles)
	{
		conditionCycles = trueCycles = falseCycles = 0;
		return false;
	}

	/// Sets a register to one of two others.
	public virtual void InsertSelect(MachineBasicBlock block, MachineInstr before, MDNode debugLoc, Register dest, Span<MachineOperand> condition, Register ifTrue, Register ifFalse) =>
		Runtime.FatalError("the target has no selects");

	/// Whether two instructions that differ in their results give the same values.
	public virtual bool ProduceSameValue(MachineInstr a, MachineInstr b) => a.IsIdenticalTo(b, .IgnoreVirtualDefs);
	public bool IsUnpredicatedTerminator(MachineInstr inst)
	{
		if (!inst.IsTerminator)
			return false;
		return (inst.IsBranch && !inst.IsBarrier) || !inst.IsPredicable || !IsPredicated(inst);
	}
	public virtual bool IsUnconditionalTailCall(MachineInstr inst) => false;
	public virtual bool CanMakeTailCallConditional(List<MachineOperand> condition, MachineInstr tailCall) => false;
	public virtual void ReplaceBranchWithTailCall(MachineBasicBlock block, List<MachineOperand> condition, MachineInstr tailCall) =>
		Runtime.FatalError("the target has no conditional tail calls");
	public virtual bool IsTailCall(MachineInstr inst) => inst.IsReturn && inst.IsCall;
	/// The jump table that an indirect branch uses, or -1.
	public virtual int GetJumpTableIndex(MachineInstr inst) => -1;

	// Copies

	/// Copies between physical registers.
	public abstract void CopyPhysReg(MachineBasicBlock block, MachineInstr before, MDNode debugLoc, MCRegister dest, MCRegister source, bool isKill,
		bool isDestRenamable = false, bool isSourceRenamable = false);
	/// Copies that are instructions of the target.
	protected virtual bool IsCopyInstrImpl(MachineInstr inst) => false;
	/// Whether the first operand gets the value of the second one.
	public bool IsCopyInstr(MachineInstr inst) => inst.IsCopy || IsCopyInstrImpl(inst);
	/// Whether an instruction extends source so that dest has it as the part with the given index.
	public virtual bool IsCoalescableExtInstr(MachineInstr inst, out Register source, out Register dest, out int subIndex)
	{
		source = dest = .None;
		subIndex = 0;
		return false;
	}

	/// Replaces a COPY between physical registers with real instructions.
	public void LowerCopy(MachineInstr inst)
	{
		// Others may still need to know that the registers are defined.
		if (inst.AllDefsAreDead)
		{
			inst.mDesc = Get(TargetOpcode.KILL);
			return;
		}
		let dest = inst[0];
		let source = inst[1];
		if ((source.Reg == dest.Reg) || source.IsUndef)
		{
			if (source.IsUndef || (inst.NumOperands > 2))
				inst.mDesc = Get(TargetOpcode.KILL);
			else
				inst.Erase();
			return;
		}
		let block = inst.mParent;
		CopyPhysReg(block, inst, inst.mDebugLoc, dest.Reg.Physical, source.Reg.Physical, source.IsKill, dest.IsRenamable, source.IsRenamable);
		if (inst.NumOperands > 2)
		{
			let copy = inst.PrevBundle;
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsReg && operand.IsImplicit)
				{
					copy.Add(operand);
					if (operand.IsUse && operand.IsKill && copy[0].IsReg && mRegisterInfo.Overlap(copy[0].Reg, operand.Reg))
						copy[copy.NumOperands - 1].IsKill = false;
				}
			}
		}
		inst.Erase();
	}

	// Stack slots

	/// The register that the instruction loads from a stack slot without doing anything else, or none.
	public virtual Register IsLoadFromStackSlot(MachineInstr inst, out int slot) => IsLoadFromStackSlot(inst, out slot, ?);
	public virtual Register IsLoadFromStackSlot(MachineInstr inst, out int slot, out int bytes)
	{
		slot = 0;
		bytes = 0;
		return .None;
	}
	public virtual Register IsStoreToStackSlot(MachineInstr inst, out int slot) => IsStoreToStackSlot(inst, out slot, ?);
	public virtual Register IsStoreToStackSlot(MachineInstr inst, out int slot, out int bytes)
	{
		slot = 0;
		bytes = 0;
		return .None;
	}
	/// The same when frame indices are gone.
	public virtual Register IsLoadFromStackSlotPostFE(MachineInstr inst, out int slot)
	{
		slot = 0;
		return .None;
	}
	public virtual Register IsStoreToStackSlotPostFE(MachineInstr inst, out int slot)
	{
		slot = 0;
		return .None;
	}

	/// The first memory operand that is a load from a stack slot, or null.
	public static MachineMemOperand FindLoadFromStackSlot(MachineInstr inst)
	{
		for (let memory in inst.MemOperands)
		{
			if (memory.IsLoad && (memory.mPointer.mPseudo?.mKind == .FixedStack))
				return memory;
		}
		return null;
	}
	public static MachineMemOperand FindStoreToStackSlot(MachineInstr inst)
	{
		for (let memory in inst.MemOperands)
		{
			if (memory.IsStore && (memory.mPointer.mPseudo?.mKind == .FixedStack))
				return memory;
		}
		return null;
	}

	/// The bytes of a spill slot that a part of a register takes. Returns false if they are not whole bytes.
	public virtual bool GetStackSlotRange(TargetRegisterClass regClass, int subIndex, out int size, out int offset)
	{
		size = regClass.mSpillSize / 8;
		offset = 0;
		if (subIndex == 0)
			return true;
		let info = mRegisterInfo.GetSubRegIndexInfo(subIndex);
		if ((info.mSize % 8 != 0) || (info.mOffset < 0) || (info.mOffset % 8 != 0))
			return false;
		size = info.mSize / 8;
		offset = info.mOffset / 8;
		return true;
	}

	/// original is the virtual register that is spilled, if that is known.
	public abstract void StoreRegToStackSlot(MachineBasicBlock block, MachineInstr before, Register source, bool isKill, int slot, TargetRegisterClass regClass,
		Register original = .None, MachineInstr.Flags flags = .None);
	public abstract void LoadRegFromStackSlot(MachineBasicBlock block, MachineInstr before, Register dest, int slot, TargetRegisterClass regClass,
		Register original = .None, int subReg = 0, MachineInstr.Flags flags = .None);

	/// Replaces a pseudo instruction whose registers are known. Returns whether inst was one.
	public virtual bool ExpandPostRAPseudo(MachineInstr inst) => false;

	// Properties of instructions

	public virtual bool IsAsCheapAsAMove(MachineInstr inst) => inst.IsAsCheapAsAMove;
	/// Whether an instruction only gives a register a known value.
	public virtual bool GetConstantInRegister(MachineInstr inst, Register register, out int64 value)
	{
		value = 0;
		return false;
	}
	/// Uses the value that def gives the register as an immediate instead. Erases def if nothing else uses it.
	public virtual bool FoldImmediate(MachineInstr user, MachineInstr def, Register register, MachineRegisterInfo regInfo) => false;

	/// Takes a comparison of a register with another one, or with an immediate if there is none. A mask of 0 means that the value is not known.
	public virtual bool AnalyzeCompare(MachineInstr inst, out Register left, out Register right, out int64 mask, out int64 value)
	{
		left = right = .None;
		mask = value = 0;
		return false;
	}
	/// Removes a comparison if an earlier instruction sets the flags the same way.
	public virtual bool OptimizeCompare(MachineInstr compare, Register left, Register right, int64 mask, int64 value, MachineRegisterInfo regInfo) => false;

	/// Finds the base registers or frame indices of a memory access, with the constant that is added to them and the size of the access.
	public virtual bool GetMemOperandsWithOffsetWidth(MachineInstr inst, List<MachineOperand> bases, out int64 offset, out bool isScalable, out LocationSize width)
	{
		offset = 0;
		isScalable = false;
		width = .Precise(0);
		return false;
	}
	/// The same for accesses with one base.
	public bool GetMemOperandWithOffset(MachineInstr inst, out MachineOperand base_, out int64 offset)
	{
		let bases = scope List<MachineOperand>();
		base_ = default;
		if (!GetMemOperandsWithOffsetWidth(inst, bases, out offset, ?, ?) || (bases.Count != 1))
			return false;
		base_ = bases[0];
		return true;
	}
	public virtual bool ShouldSink(MachineInstr inst) => true;
	public virtual bool ShouldPostRASink(MachineInstr inst) => true;
	public virtual bool IsSafeToSink(MachineInstr inst, MachineBasicBlock target) => true;
	public virtual bool ShouldBreakCriticalEdgeToSink(MachineInstr inst) => false;
	public virtual bool IsIgnorableUse(MachineOperand operand) => false;
	/// Whether an instruction must stay at the start of its block, together with the PHIs.
	public virtual bool IsBasicBlockPrologue(MachineInstr inst, Register register = .None) => false;
	public virtual bool IsSafeToMoveRegClassDefs(TargetRegisterClass regClass) => true;
	public virtual bool IsHighLatencyDef(int opcode) => false;

	// For the scheduler of selected nodes

	/// Whether both nodes load from the same base pointer. If so, gives the offsets of the addresses.
	public virtual bool AreLoadsFromSameBasePtr(SDNode load1, SDNode load2, out int64 offset1, out int64 offset2)
	{
		offset1 = 0;
		offset2 = 0;
		return false;
	}
	/// Whether to keep the two loads together. Offset2 is higher than offset1, and there are count loads between them already.
	public virtual bool ShouldScheduleLoadsNear(SDNode load1, SDNode load2, int64 offset1, int64 offset2, int count) => false;
	/// Splits a node that folds a load or a store into nodes for each. Returns false if that is not possible.
	public virtual bool UnfoldMemoryOperand(SelectionDAG dag, SDNode node, List<SDNode> newNodes) => false;
	public virtual bool CanCopyGluedNodeDuringSchedule(SDNode node) => false;

	public virtual bool AreMemAccessesTriviallyDisjoint(MachineInstr a, MachineInstr b) => false;
	/// Above this number of pairs of memory operands nobody asks alias analysis.
	public virtual int MemOperandAACheckLimit => 16;
	public virtual int MachineCSELookAheadLimit => 5;
	public virtual int GetTailDuplicateSize(CodeGenOptLevel level) => (level >= .Aggressive) ? 4 : 2;
	public virtual int GetTailMergeSize(MachineFunction func) => 3;
	/// Whether no instruction may be moved across this one.
	public virtual bool IsSchedulingBoundary(MachineInstr inst, MachineBasicBlock block) =>
		inst.IsTerminator || inst.IsPosition || (inst.Opcode == TargetOpcode.INLINEASM_BR) || inst.ModifiesRegister(StackPointer, mRegisterInfo);
	public abstract MCRegister StackPointer { get; }
	/// Checks what the generic verifier cannot know. Appends a text if something is wrong.
	public virtual bool VerifyInstruction(MachineInstr inst, String error) => true;
	/// Whether a block can be far away from the rest of the function.
	public virtual bool IsSafeToSplitToCold(MachineBasicBlock block) => true;
	public virtual void InsertNoop(MachineBasicBlock block, MachineInstr before) => Runtime.FatalError("the target has no noop");

	// Execution domains and dependencies

	/// The domain in which the instruction is executed, 0 for no matter, and a bit mask of those in which there are instructions that do the same.
	public virtual (int, uint32) GetExecutionDomain(MachineInstr inst) => (0, 0);
	/// Changes the instruction to the one for a domain from that mask.
	public virtual void SetExecutionDomain(MachineInstr inst, int domain) => Runtime.FatalError("the target has no execution domains");
	/// How many instructions before this one the register of an undefined operand should not have been written, or 0 if that does not matter.
	public virtual int GetUndefRegClearance(MachineInstr inst, int operand) => 0;
	/// The same for a result of which the instruction writes only a part.
	public virtual int GetPartialRegUpdateClearance(MachineInstr inst, int operand) => 0;
	/// Clears the register in front of the instruction.
	public virtual void BreakPartialRegDependency(MachineInstr inst, int operand)
	{
	}

	// Names in MIR

	/// Flags that exclude each other in mask, and others of which each is a bit.
	public virtual Span<(uint16 mFlag, StringView mName)> DirectTargetFlags => .();
	public virtual uint16 DirectTargetFlagMask => 0;
	public virtual Span<(uint16 mFlag, StringView mName)> BitmaskTargetFlags => .();
	public virtual Span<(int mIndex, StringView mName)> TargetIndices => .();
}
