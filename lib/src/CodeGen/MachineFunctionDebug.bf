// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineFunction.cpp (instruction references of debug values)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

extension MachineFunction
{
	/// The operand number of a debug substitution that stands for the memory that an instruction writes.
	public const int32 cDebugOperandMemNumber = 1000000;

	/// Where the value of a PHI instruction is that does not exist any more.
	public struct DebugPHIPosition
	{
		/// The value is in the register at the start of the block.
		public MachineBasicBlock mBlock;
		public Register mRegister;
		public int mSubReg;
	}

	/// The places by the debug instruction number.
	public Dictionary<int32, DebugPHIPosition> mDebugPHIPositions = new .() ~ delete _;

	/// A number that no instruction has.
	public int32 GetNewDebugInstrNum() => ++mDebugInstrCount;

	/// Lets references to an operand of an instruction find the value in another one, or in a part of it.
	public void AddDebugSubstitution((int32 inst, int32 operand) from, (int32 inst, int32 operand) to, int subReg = 0)
	{
		Runtime.Assert(from.inst != to.inst, "a debug instruction reference would refer to itself");
		mDebugSubstitutions.Add(.() { mSourceInst = from.inst, mSourceOperand = from.operand, mDestInst = to.inst, mDestOperand = to.operand,
			mSubReg = (.)subReg });
	}

	/// The same for all definitions of an instruction that another one replaces, up to a number of operands.
	public void SubstituteDebugValues(MachineInstr old, MachineInstr replacement, int maxOperand = int.MaxValue)
	{
		// If the old instruction wasn't tracked at all, there is no work to do.
		if (old.mDebugInstrNum == 0)
			return;
		// Iterate over all operands looking for defs to create substitutions for. Avoid creating new instr numbers unless we create a new substitution.
		// While this has no functional effect, it risks confusing someone reading MIR output.
		// Examine all the operands, or the first N specified by the caller.
		let count = Math.Min(maxOperand, old.NumOperands);
		for (int i < count)
		{
			if (!old[i].IsReg || !old[i].IsDef)
				continue;
			AddDebugSubstitution((old.mDebugInstrNum, (.)i), (GetDebugInstrNum(replacement), (.)i));
		}
	}

	/// Whether an instruction only moves a value to another register.
	bool IsCopyLikeForDebug(MachineInstr inst) => inst.IsCopyLike || mInstrInfo.IsCopyInstr(inst);

	static (Register register, int subReg) GetCopySource(MachineInstr copy)
	{
		if (copy.IsSubregToReg)
			return (copy[2].Reg, (int)copy[3].Imm);
		return (copy[1].Reg, copy[1].SubReg);
	}

	/// Finds the operand that defines the value a copy-like instruction moves, or makes a DBG_PHI for it. This is before register allocation, so that each virtual
	/// register has one definition.
	(int32 inst, int32 operand) SalvageCopy(MachineInstr copy)
	{
		// Chase the value read by a copy-like instruction back to the instruction that ultimately _defines_ that value. This may pass:
		//  * Through multiple intermediate copies, including subregister moves / copies,
		//  * Copies from physical registers that must then be traced back to the defining instruction,
		//  * Or, physical registers may be live-in to (only) the entry block, which requires a DBG_PHI to be created.
		// We can pursue this problem in that order: trace back through copies, optionally through a physical register, to a defining instruction. We should never
		// move from physreg to vreg. As we're still in SSA form, no need to worry about partial definitions of registers.
		var state = GetCopySource(copy);
		var current = copy;
		let subRegs = scope List<int>();
		while (state.register.IsVirtual)
		{
			// Record any subregister qualifier.
			if (state.subReg != 0)
				subRegs.Add(state.subReg);
			current = mRegInfo.GetVirtualDef(state.register);
			// Any non-copy instruction is the defining instruction we're seeking.
			if (!IsCopyLikeForDebug(current))
				break;
			state = GetCopySource(current);
		}
		// Apply additional subregister substitutions to a known instruction/operand pair. Adds new (fake) substitutions so that we can record the subregister.
		(int32 inst, int32 operand) ApplySubRegs((int32 inst, int32 operand) pair)
		{
			var pair;
			for (int i = subRegs.Count - 1; i >= 0; i--)
			{
				// Fetch a new instruction number, not attached to an actual instruction.
				let number = GetNewDebugInstrNum();
				AddDebugSubstitution((number, 0), pair, subRegs[i]);
				// Return the new number; to find the underlying value, consumers need to deal with the qualifying subreg.
				pair = (number, 0);
			}
			return pair;
		}
		if (state.register.IsVirtual)
		{
			// Virtual register def -- we can just look up where this happens.
			for (int i < current.NumOperands)
			{
				if (current[i].IsReg && current[i].IsDef && (current[i].Reg == state.register))
					return ApplySubRegs((GetDebugInstrNum(current), (.)i));
			}
			Runtime.FatalError("Vreg def with no corresponding operand?");
		}
		// Our search ended in a copy from a physreg: walk back up the function looking for whatever defines the physreg.
		let wanted = GetCopySource(current).register;
		for (var inst = current; inst != null; inst = inst.mPrev)
		{
			for (int i < inst.NumOperands)
			{
				if (inst[i].IsReg && inst[i].IsDef && inst[i].Reg.IsValid && mRegisterInfo.Overlap(wanted, inst[i].Reg))
					return ApplySubRegs((GetDebugInstrNum(inst), (.)i));
			}
		}
		// We reached the start of the block before finding a defining instruction. There are numerous scenarios where this can happen: constant physical registers,
		// several intrinsics that allow LLVM-IR to read arbitary registers, arguments in the entry block, exception handling landing pads. Validating all of them is
		// too difficult, so just insert a DBG_PHI reading the variable value at this position, rather than checking it makes sense.
		let block = current.mParent;
		let number = GetNewDebugInstrNum();
		Build(block, block.FirstNonPHI, TargetOpcode.DBG_PHI).Use(state.register).Imm(number);
		return ApplySubRegs((number, 0));
	}

	/// Turns the virtual registers of debug values into numbers of the instructions that define them, once these are there.
	public void FinalizeDebugInstrRefs()
	{
		let salvaged = scope Dictionary<Register, (int32 inst, int32 operand)>();
		for (var block = FirstBlock; block != null; block = block.mNext)
		{
			for (let inst in block.Instructions)
			{
				if (!inst.IsDebugRef)
					continue;
				bool isValid = true;
				let (first, end) = inst.DebugOperandRange;
				for (int i = first; i < end; i++)
				{
					if (!inst[i].IsReg)
						continue;
					let register = inst[i].Reg;
					// Some vregs can be deleted as redundant in the meantime. Mark those as DBG_VALUE $noreg. Additionally, some normal instructions are quickly
					// deleted, leaving dangling references to vregs with no def.
					if (!register.IsValid || !mRegInfo.HasOneDef(register))
					{
						isValid = false;
						break;
					}
					let def = mRegInfo.GetVirtualDef(register);
					// If we've found a copy-like instruction, follow it back to the instruction that defines the source value.
					if (IsCopyLikeForDebug(def))
					{
						let dest = def[0].Reg;
						if (!salvaged.TryGetValue(dest, var pair))
						{
							pair = SalvageCopy(def);
							salvaged[dest] = pair;
						}
						inst[i].ChangeTo(.DbgInstrRef(pair.inst, pair.operand));
						continue;
					}
					// Otherwise, identify the operand number that the VReg refers to.
					int operand = 0;
					while (!(def[operand].IsReg && def[operand].IsDef && (def[operand].Reg == register)))
						operand++;
					inst[i].ChangeTo(.DbgInstrRef(GetDebugInstrNum(def), operand));
				}
				if (!isValid)
				{
					inst.mDesc = mInstrInfo.Get(TargetOpcode.DBG_VALUE_LIST);
					inst.SetDebugValueUndef();
				}
			}
		}
	}
}
