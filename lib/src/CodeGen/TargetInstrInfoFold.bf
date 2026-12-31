// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of what puts memory operands in place of registers in llvm/lib/CodeGen/TargetInstrInfo.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

extension TargetInstrInfo
{
	/// An instruction in front of another that does the same with a stack slot in place of the operands, or null. The original may be changed even then.
	protected virtual MachineInstr FoldMemoryOperandImpl(MachineInstr inst, Span<int> operands, int slot) => null;

	/// The same with the result of a load.
	protected virtual MachineInstr FoldMemoryOperandImpl(MachineInstr inst, Span<int> operands, MachineInstr load) => null;

	/// The operands of the address of a stack slot in an INLINEASM instruction.
	protected virtual void GetFrameIndexOperands(int slot, List<MachineOperand> operands) =>
		Runtime.FatalError("inline assembly with registers in memory is not supported for this target");

	/// The number of results, and where the operands start that can be in memory.
	static (int defs, int start) GetPatchpointUnfoldableRange(MachineInstr inst)
	{
		switch (inst.Opcode)
		{
		case TargetOpcode.STACKMAP: return (0, StackMapOpers.cVariables);
		// For PatchPoint, the call args are not foldable (even if reported in the stackmap e.g. via anyregcc).
		case TargetOpcode.PATCHPOINT: return (0, PatchPointOpers(inst).VariableIndex);
		// For statepoints, fold deopt and gc arguments, but not call arguments.
		default: return (inst.NumExplicitDefs, StatepointOpers(inst).VariableIndex);
		}
	}

	/// Replaces registers by stack slots in what is recorded, and leaves out a definition. Returns null if that is not possible.
	MachineInstr FoldPatchpoint(MachineInstr inst, Span<int> operands, int slot)
	{
		let (numDefs, start) = GetPatchpointUnfoldableRange(inst);
		let count = inst.NumOperands;
		var foldedDef = count;
		for (let i in operands)
		{
			if (i < numDefs)
				foldedDef = i;
			else if (i < start)
				return null;
			if (inst[i].IsTied)
				return null;
		}
		let func = inst.Func;
		let result = new MachineInstr(Get(inst.Opcode), false, inst.mDebugLoc);
		void Copy(int i)
		{
			var operand = inst[i];
			if (operand.IsReg)
				operand.TiedTo = 0;
			result.Add(operand);
		}
		// No need to fold return, the meta data, and function arguments
		for (int i < start)
		{
			if (i != foldedDef)
				Copy(i);
		}
		for (int i = start; i < count; i++)
		{
			if (operands.IndexOf(i) >= 0)
			{
				// Compute the spill slot size and offset.
				if (!GetStackSlotRange(func.mRegInfo.GetClass(inst[i].Reg), inst[i].SubReg, let size, let offset))
					CodeGenError.Fatal("cannot spill patchpoint subregister operand");
				result.Imm(StackMaps.cIndirectMemRefOp).Imm(size).Frame(slot).Imm(offset);
				continue;
			}
			var tied = (inst[i].IsReg && inst[i].IsUse) ? inst.GetTiedDef(i) : -1;
			Copy(i);
			if (tied >= 0)
			{
				if (tied > foldedDef)
					tied--;
				result.TieOperands(tied, result.NumOperands - 1);
			}
		}
		inst.mParent.Insert(result, inst);
		return result;
	}

	static bool IsPatchpoint(MachineInstr inst) =>
		(inst.Opcode == TargetOpcode.STACKMAP) || (inst.Opcode == TargetOpcode.PATCHPOINT) || (inst.Opcode == TargetOpcode.STATEPOINT);

	/// Whether the register operand of an INLINEASM instruction can be in memory.
	public static bool MayFoldAsmOperand(MachineInstr inst, int operand) =>
		inst[operand].IsReg && inst[operand - 1].IsImm && (InlineAsmFlag(inst[operand - 1].Imm).mKind <= .RegDefEarlyClobber) &&
		InlineAsmFlag(inst[operand - 1].Imm).MayBeFolded;

	void ReplaceAsmOperand(MachineInstr inst, int operand, int slot)
	{
		// The two operands were in the same register, and are in the same slot after that.
		if (inst[operand].IsTied)
		{
			let tied = inst.FindTiedOperand(operand);
			inst.UntieOperand(operand);
			ReplaceAsmOperand(inst, tied, slot);
		}
		let address = GetFrameIndexOperands(slot, .. scope .());
		inst.RemoveOperand(operand);
		for (int i < address.Count)
			inst.Insert(operand + i, address[i]);
		InlineAsmFlag flag = .(.Mem, address.Count);
		flag.MemConstraint = InlineAsmFlag.FindMemConstraint("m");
		inst[operand - 1].Imm = flag.mBits;
	}

	MachineInstr FoldAsmOperand(MachineInstr inst, Span<int> operands, int slot)
	{
		if ((operands.Length > 1) || !MayFoldAsmOperand(inst, operands[0]))
			return null;
		let func = inst.Func;
		let folded = Duplicate(inst.mParent, inst, inst);
		ReplaceAsmOperand(folded, operands[0], slot);
		let accesses = VirtRegInfo(inst, inst[operands[0]].Reg);
		MachineMemOperand.Flags flags = .None;
		var extra = ref folded[InlineAsmFlag.cExtraInfo];
		if (accesses.mReads)
		{
			extra.Imm |= InlineAsmFlag.cExtraMayLoad;
			flags |= .Load;
		}
		if (accesses.mWrites)
		{
			extra.Imm |= InlineAsmFlag.cExtraMayStore;
			flags |= .Store;
		}
		folded.AddMemOperand(CreateSlotMemOperand(func, slot, flags, func.mFrame[slot].mSize), func);
		return folded;
	}

	static MachineMemOperand CreateSlotMemOperand(MachineFunction func, int slot, MachineMemOperand.Flags flags, int64 size) =>
		func.CreateMemOperand(.FixedStack(func, slot), flags, .Scalar(size * 8), func.mFrame[slot].mAlign);

	/// The class with which to load or store in place of a copy one of whose registers is in memory, or null.
	static TargetRegisterClass GetFoldedCopyClass(MachineInstr copy, int operand)
	{
		if (copy.NumOperands != 2)
			return null;
		let live = copy[1 - operand];
		if ((copy[operand].SubReg != 0) || (live.SubReg != 0))
			return null;
		let regInfo = copy.Func.mRegInfo;
		let regClass = regInfo.GetClass(copy[operand].Reg);
		if (live.Reg.IsPhysical)
			return regClass.Contains(live.Reg.Physical) ? regClass : null;
		return regClass.HasSubClassEq(regInfo.GetClass(live.Reg)) ? regClass : null;
	}

	/// Puts an instruction in front of another that does the same with a stack slot in place of the operands. Returns null if there is none, but the
	/// operands may be in another order then.
	public MachineInstr FoldMemoryOperand(MachineInstr inst, Span<int> operands, int slot)
	{
		MachineMemOperand.Flags flags = .None;
		for (let i in operands)
			flags |= inst[i].IsDef ? .Store : .Load;
		let block = inst.mParent;
		let func = block.mFunc;
		int64 size = 0;
		if (flags.HasFlag(.Store))
			size = func.mFrame[slot].mSize;
		else
		{
			for (let i in operands)
			{
				int64 operandSize = func.mFrame[slot].mSize;
				if (inst[i].SubReg != 0)
				{
					let partSize = mRegisterInfo.GetSubRegIndexInfo(inst[i].SubReg).mSize;
					if ((partSize > 0) && (partSize % 8 == 0))
						operandSize = partSize / 8;
				}
				size = Math.Max(size, operandSize);
			}
		}
		if (inst.IsInlineAsm)
			return FoldAsmOperand(inst, operands, slot);
		let folded = IsPatchpoint(inst) ? FoldPatchpoint(inst, operands, slot) : FoldMemoryOperandImpl(inst, operands, slot);
		if (folded != null)
		{
			folded.CloneMemOperands(inst);
			folded.AddMemOperand(CreateSlotMemOperand(func, slot, flags, size), func);
			folded.CloneSymbols(inst);
			return folded;
		}
		// Straight copies can become a load or a store.
		if (!IsCopyInstr(inst) || (operands.Length != 1))
			return null;
		let regClass = GetFoldedCopyClass(inst, operands[0]);
		if (regClass == null)
			return null;
		let other = inst[1 - operands[0]];
		if (flags == .Store)
		{
			// There is no value to store.
			if (other.IsUndef)
				func.Build(block, inst, TargetOpcode.KILL, inst.mDebugLoc).Add(other);
			else
				StoreRegToStackSlot(block, inst, other.Reg, other.IsKill, slot, regClass, .None);
		}
		else
			LoadRegFromStackSlot(block, inst, other.Reg, slot, regClass, .None);
		return inst.PrevBundle;
	}

	/// The same with the value that another instruction loads. Operands can only be used.
	public MachineInstr FoldMemoryOperand(MachineInstr inst, Span<int> operands, MachineInstr load)
	{
		let func = inst.Func;
		let isSlot = IsLoadFromStackSlot(load, let slot).IsValid;
		if (inst.IsInlineAsm && isSlot)
			return FoldAsmOperand(inst, operands, slot);
		let folded = (IsPatchpoint(inst) && isSlot) ? FoldPatchpoint(inst, operands, slot) : FoldMemoryOperandImpl(inst, operands, load);
		if (folded == null)
			return null;
		if (inst.MemOperands.IsEmpty)
			folded.CloneMemOperands(load);
		else
		{
			folded.CloneMemOperands(inst);
			for (let memory in load.MemOperands)
				folded.AddMemOperand(memory, func);
		}
		return folded;
	}
}
