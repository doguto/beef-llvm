// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86OptimizeLEAs.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;

namespace BeefLLVM.Target;

/// Removes address computations that differ from another one of the block by a constant only. For size it also lets memory operands use the register with
/// such an address.
class X86OptimizeLEAs
{
	/// An address in the operands of an instruction. Two are equal if only a constant offset is between them.
	struct Address : IHashable
	{
		public MachineInstr mInst;
		public int mFirst;

		public this(MachineInstr inst, int first)
		{
			mInst = inst;
			mFirst = first;
		}

		public MachineOperand* Displacement => &mInst[mFirst + X86.AddrDisp];

		public int GetHashCode()
		{
			let displacement = Displacement;
			int hash = (int)displacement.mKind;
			if (displacement.IsExternalSymbol)
				hash = hash * 31 + displacement.SymbolName.GetHashCode();
			else if (!displacement.IsImm)
				hash = hash * 31 + displacement.Index;
			for (int i < X86.AddrNumOperands)
			{
				if (i == X86.AddrDisp)
					continue;
				let operand = ref mInst[mFirst + i];
				hash = hash * 31 + (operand.IsReg ? (int)operand.Reg.mID : operand.Index);
			}
			return hash;
		}

		public static bool operator==(Address a, Address b)
		{
			for (int i < X86.AddrNumOperands)
			{
				if ((i != X86.AddrDisp) && !IsSame(a.mInst[a.mFirst + i], b.mInst[b.mFirst + i]))
					return false;
			}
			let first = a.Displacement;
			let second = b.Displacement;
			if (first.mKind != second.mKind)
				return false;
			return first.IsImm || (first.IsExternalSymbol ? (first.SymbolName == second.SymbolName) : (first.Index == second.Index));
		}
	}

	readonly MachineFunction mFunc;
	readonly MachineRegisterInfo mRegInfo;
	readonly TargetInstrInfo mInstrInfo;
	// For the current block
	/// Even numbers, so that there is room for instructions that move.
	Dictionary<MachineInstr, int> mPositions = new .() ~ delete _;
	Dictionary<Address, List<MachineInstr>> mGroups = new .() ~ delete _;
	/// The address computations of each group, in order.
	List<List<MachineInstr>> mLists = new .() ~ DeleteContainerAndItems!(_);

	this(MachineFunction func)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mInstrInfo = func.mInstrInfo;
	}

	/// The contents of physical registers may change between two instructions.
	static bool IsSame(MachineOperand a, MachineOperand b) => a.IsIdenticalTo(b) && (!a.IsReg || !a.Reg.IsPhysical);

	static bool IsLEA(int opcode) => (opcode == X86.LEA16r) || (opcode == X86.LEA32r) || (opcode == X86.LEA64r) || (opcode == X86.LEA64_32r);

	/// The first operand of the address, or -1.
	static int GetMemoryOperand(MachineInstr inst)
	{
		let number = X86II.GetMemoryOperandNo(inst.mDesc.mTSFlags);
		return (number < 0) ? -1 : number + X86II.GetOperandBias(inst.mDesc);
	}

	static int64 GetDistance(MachineOperand* from, MachineOperand* to)
	{
		if (from.IsJumpTable)
			return 0;
		return from.IsImm ? to.Imm - from.Imm : to.Offset - from.Offset;
	}

	void Collect(MachineBasicBlock block)
	{
		mPositions.Clear();
		mGroups.Clear();
		ClearAndDeleteItems!(mLists);
		int position = 0;
		for (let inst in block.Instructions)
		{
			mPositions[inst] = position += 2;
			if (!IsLEA(inst.Opcode))
				continue;
			if (mGroups.TryAdd(.(inst, 1), var _, var list))
			{
				*list = new .();
				mLists.Add(*list);
			}
			(*list).Add(inst);
		}
	}

	/// Whether all uses of a computation can use an earlier one, with another offset.
	bool IsReplaceable(MachineInstr first, MachineInstr last)
	{
		let register = last[0].Reg;
		if (mRegInfo.GetClass(first[0].Reg) != mRegInfo.GetClass(register))
			return false;
		let distance = GetDistance(&first[1 + X86.AddrDisp], &last[1 + X86.AddrDisp]);
		for (let use in mRegInfo.UsesNoDebug(register))
		{
			let inst = use.mParent;
			let memory = GetMemoryOperand(inst);
			if ((memory < 0) || !IsSame(inst[memory + X86.AddrBaseReg], *use))
				return false;
			for (int i < inst.NumOperands)
			{
				if ((i != memory + X86.AddrBaseReg) && IsSame(inst[i], *use))
					return false;
			}
			let displacement = inst[memory + X86.AddrDisp];
			if (displacement.IsImm && ((int32)(displacement.Imm + distance) != displacement.Imm + distance))
				return false;
		}
		return true;
	}

	/// Has a debug value use another register, which differs by a number.
	static void ReplaceDebugValue(MachineInstr inst, Register old, Register replacement, int64 distance)
	{
		var expression = (MDNode)inst.DebugExpression.Metadata;
		let (start, end) = inst.DebugOperandRange;
		for (int i = start; i < end; i++)
		{
			if (!inst[i].IsReg || (inst[i].Reg != old))
				continue;
			if (distance != 0)
			{
				let ops = scope List<uint64>();
				DIExpr.AppendOffset(ops, distance);
				expression = inst.IsNonListDebugValue ? DIExpr.Prepend(expression, ops, true) : DIExpr.AppendOpsToArg(expression, ops, (.)(i - start), false);
			}
			inst[i].Reg = replacement;
			inst[i].SubReg = 0;
		}
		inst.DebugExpression.Metadata = expression;
	}

	void Replace(MachineInstr first, MachineInstr last)
	{
		let register = last[0].Reg;
		let distance = GetDistance(&first[1 + X86.AddrDisp], &last[1 + X86.AddrDisp]);
		while (!mRegInfo.HasNoUses(register))
		{
			let use = mRegInfo.Uses(register).First;
			let inst = use.mParent;
			if (inst.IsDebugInstr)
			{
				ReplaceDebugValue(inst, register, first[0].Reg, distance);
				continue;
			}
			use.Reg = first[0].Reg;
			let displacement = &inst[GetMemoryOperand(inst) + X86.AddrDisp];
			if (displacement.IsImm)
				displacement.Imm += distance;
			else if (!displacement.IsJumpTable)
				displacement.Offset += distance;
		}
		mRegInfo.ClearKillFlags(first[0].Reg);
		last.mParent.Erase(last);
	}

	void RemoveRedundant()
	{
		for (let list in mLists)
		{
			for (int i < list.Count)
			{
				for (int j = i + 1; j < list.Count;)
				{
					if (!IsReplaceable(list[i], list[j]))
					{
						j++;
						continue;
					}
					Replace(list[i], list[j]);
					list.RemoveAt(j);
				}
			}
		}
	}

	/// The computation to use for a memory operand: the nearest one above, but one with an offset of 8 bits if there is any. If all are below, the first.
	MachineInstr Choose(List<MachineInstr> list, MachineInstr inst, int memory, out int64 distance)
	{
		distance = 0;
		MachineInstr best = null;
		for (let lea in list)
		{
			let offset = GetDistance(&lea[1 + X86.AddrDisp], &inst[memory + X86.AddrDisp]);
			if (((int32)offset != offset) || (mInstrInfo.GetRegClass(inst.mDesc, memory + X86.AddrBaseReg) != mRegInfo.GetClass(lea[0].Reg)))
				continue;
			let isAbove = mPositions[lea] < mPositions[inst];
			if (isAbove || (best == null))
			{
				if ((best != null) && ((int8)offset != offset) && ((int8)distance == distance))
					continue;
				best = lea;
				distance = offset;
			}
			if (!isAbove)
				break;
		}
		return best;
	}

	void SimplifyAddresses(MachineBasicBlock block)
	{
		for (let inst in block.Instructions)
		{
			if (!inst.MayLoadOrStore)
				continue;
			let memory = GetMemoryOperand(inst);
			if (memory < 0)
				continue;
			if (!mGroups.TryGetValue(.(inst, memory), let list))
				continue;
			let lea = Choose(list, inst, memory, let distance);
			if (lea == null)
				continue;
			if (mPositions[lea] > mPositions[inst])
			{
				block.Splice(inst, block, lea, lea.NextBundle);
				mPositions[lea] = mPositions[inst] - 1;
			}
			mRegInfo.ClearKillFlags(lea[0].Reg);
			inst[memory + X86.AddrBaseReg].ChangeToRegister(lea[0].Reg, .None);
			inst[memory + X86.AddrScaleAmt].ChangeToImmediate(1);
			inst[memory + X86.AddrIndexReg].ChangeToRegister(.None, .None);
			inst[memory + X86.AddrDisp].ChangeToImmediate(distance);
			inst[memory + X86.AddrSegmentReg].ChangeToRegister(.None, .None);
		}
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations || CodeGenTuning.sDisableLEAOptimization)
			return;
		let pass = scope X86OptimizeLEAs(func);
		for (let block in func.Blocks)
		{
			pass.Collect(block);
			if (pass.mLists.IsEmpty)
				continue;
			pass.RemoveRedundant();
			if (block.ShouldOptimizeForSize(manager.ProfileFrequencies))
				pass.SimplifyAddresses(block);
		}
	}
}
