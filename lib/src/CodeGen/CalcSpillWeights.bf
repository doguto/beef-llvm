// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/CalcSpillWeights.cpp and llvm/include/llvm/CodeGen/CalcSpillWeights.h
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Computes how expensive it is to have a register in memory, and which physical registers would save copies.
class VirtRegAuxInfo
{
	struct CopyHint
	{
		public Register mRegister;
		public float mWeight;
		public bool mIsCalleeSaved;

		/// The best comes first.
		public static int Compare(CopyHint a, CopyHint b)
		{
			if (a.mRegister.IsPhysical != b.mRegister.IsPhysical)
				return a.mRegister.IsPhysical ? -1 : 1;
			if (a.mWeight != b.mWeight)
				return (a.mWeight > b.mWeight) ? -1 : 1;
			if (a.mRegister.IsPhysical && (a.mIsCalleeSaved != b.mIsCalleeSaved))
				return b.mIsCalleeSaved ? -1 : 1;
			return a.mRegister.mID <=> b.mRegister.mID;
		}
	}

	MachineFunction mFunc;
	MachineRegisterInfo mRegInfo;
	TargetInstrInfo mInstrInfo;
	TargetRegisterInfo mRegisterInfo;
	LiveIntervals mIntervals;
	VirtRegMap mMap;
	MachineLoopInfo mLoops;
	MachineBlockFrequencyInfo mFrequencies;
	/// Whether spills only count by the size of their code.
	bool mOptimizesForSize;

	public this(MachineFunction func, LiveIntervals intervals, VirtRegMap map, MachineLoopInfo loops, MachineBlockFrequencyInfo frequencies, bool optimizesForSize = false)
	{
		mOptimizesForSize = optimizesForSize;
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mInstrInfo = func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mIntervals = intervals;
		mMap = map;
		mLoops = loops;
		mFrequencies = frequencies;
	}

	public void CalculateAll()
	{
		for (int i < mRegInfo.NumVirtual)
		{
			let register = Register.Virtual(i);
			if (!mRegInfo.IsUnusedNoDebug(register))
				Calculate(mIntervals[register]);
		}
	}

	/// What a spill costs per slot in which the register is live. Small intervals would get too large weights without the constant.
	public static float Normalize(float frequency, int size) => frequency / (size + 25 * SlotIndex.cInstrDistance);

	/// The cost of accesses to memory in a block.
	public float GetSpillWeight(bool isDef, bool isUse, MachineBasicBlock block) => ((isDef ? 1 : 0) + (isUse ? 1 : 0)) * (mOptimizesForSize ? 1 : mFrequencies.GetRelative(block));

	/// The register that saves a copy to or from another one, or none.
	Register GetCopyHint(MachineInstr copy, Register register)
	{
		let i = (copy[0].Reg == register) ? 0 : 1;
		let subReg = copy[i].SubReg;
		let hint = copy[1 - i].Reg;
		let hintSub = copy[1 - i].SubReg;
		if (!hint.IsValid)
			return .None;
		if (hint.IsVirtual)
			return (subReg == hintSub) ? hint : .None;
		let regClass = mRegInfo.GetClass(register);
		let copied = (hintSub != 0) ? mRegisterInfo.GetSubReg(hint.Physical, hintSub) : hint.Physical;
		if (regClass.Contains(copied))
			return copied;
		// Copies from and to parts: the hint is for the whole.
		return (subReg != 0) ? Register(mRegisterInfo.GetMatchingSuperReg(copied, subReg, regClass)) : .None;
	}

	/// Whether all values come from instructions that can be executed again in place of loads.
	bool IsRematerializable(LiveInterval interval)
	{
		let original = mMap.GetOriginal(interval.mRegister);
		let defs = scope Dictionary<VNInfo, MachineInstr>();
		// Copies between the parts of a split register are followed. This goes on with the source for the next values, as upstream does.
		var register = interval.mRegister;
		for (let value in interval.mValues)
		{
			if (value.IsUnused)
				continue;
			if (value.IsPHIDef)
				return false;
			var def = mIntervals.mIndexes.GetInstr(value.mDef);
			var from = value;
			while (IsFullCopy(def))
			{
				if (def[0].Reg != register)
					return false;
				register = def[1].Reg;
				if (!register.IsVirtual || (mMap.GetOriginal(register) != original))
					return false;
				from = mIntervals[register].Query(from.mDef).ValueIn;
				if (from.IsPHIDef)
					return false;
				def = mIntervals.mIndexes.GetInstr(from.mDef);
			}
			if (!mInstrInfo.IsReMaterializable(def))
				return false;
			defs[value] = def;
		}
		for (let operand in mRegInfo.OperandsNoDebug(interval.mRegister))
		{
			if (!operand.ReadsReg)
				continue;
			let use = mIntervals.mIndexes[operand.mParent];
			if (!AllUsesAvailableAt(defs[interval.GetValue(use)], use, mIntervals))
				return false;
		}
		return true;
	}

	bool IsFullCopy(MachineInstr inst) => mInstrInfo.IsCopyInstr(inst) && (inst[0].SubReg == 0) && (inst[1].SubReg == 0);

	bool IsLiveAtStatepoint(Register register)
	{
		for (let operand in mRegInfo.Operands(register))
		{
			let inst = operand.mParent;
			if ((inst.Opcode == TargetOpcode.STATEPOINT) && (StatepointOpers(inst).VariableIndex <= inst.IndexOf(operand)))
				return true;
		}
		return false;
	}

	bool MayFoldInlineAsm(Register register)
	{
		for (let operand in mRegInfo.Operands(register))
		{
			let inst = operand.mParent;
			if (inst.IsInlineAsm && TargetInstrInfo.MayFoldAsmOperand(inst, inst.IndexOf(operand)))
				return true;
		}
		return false;
	}

	/// Sets the weight and the hints of a register.
	public void Calculate(LiveInterval interval)
	{
		let register = interval.mRegister;
		// A register that was split from one that cannot be spilled cannot be spilled.
		if (interval.IsSpillable && !mIntervals[mMap.GetOriginal(register)].IsSpillable)
			interval.MarkNotSpillable();
		let isSpillable = interval.IsSpillable;
		let (hintType, targetHint) = mRegInfo.GetHint(register);
		float total = 0;
		MachineBasicBlock block = null;
		bool isExiting = false;
		let visited = scope HashSet<MachineInstr>();
		let hints = scope Dictionary<Register, float>();
		for (let inst in mRegInfo.InstructionsNoDebug(register))
		{
			let isCopy = mInstrInfo.IsCopyInstr(inst);
			let isIdentityCopy = isCopy && (inst[0].Reg == inst[1].Reg) && (inst[0].SubReg == inst[1].SubReg);
			if (isIdentityCopy || inst.IsImplicitDef || !visited.Add(inst))
				continue;
			float weight = 1;
			if (isSpillable)
			{
				if (inst.mParent != block)
				{
					block = inst.mParent;
					let loop = mLoops.GetLoop(block);
					isExiting = (loop != null) && loop.IsExiting(block);
				}
				let (reads, writes) = inst.ReadsWritesVirtual(register);
				weight = GetSpillWeight(writes, reads, block);
				// This looks like the update of an induction variable.
				if (writes && isExiting && mIntervals.IsLiveOutOf(interval, block))
					weight *= 3;
				total += weight;
			}
			if (!isCopy)
				continue;
			let hint = GetCopyHint(inst, register);
			if (hint.IsValid && (hint.IsVirtual || mRegInfo.IsAllocatable(hint.Physical)))
			{
				if (!hints.TryAdd(hint, ?, var sum))
					*sum += weight;
				else
					*sum = weight;
			}
		}
		if (!hints.IsEmpty)
		{
			if ((hintType == 0) && targetHint.IsValid)
				mRegInfo.ClearHints(register);
			// The target's own hint stays in front.
			if (hintType != 0)
				hints.Remove(targetHint);
			let sorted = scope List<CopyHint>();
			for (let (hint, weight) in hints)
				sorted.Add(.() { mRegister = hint, mWeight = weight, mIsCalleeSaved = hint.IsPhysical && mRegisterInfo.IsCalleeSavedPhysReg(hint.Physical, mFunc) });
			sorted.Sort(scope (a, b) => CopyHint.Compare(a, b));
			for (let hint in sorted)
				mRegInfo.AddHint(register, hint.mRegister);
			// Hinted registers are preferred a little.
			total *= 1.01f;
		}
		if (!isSpillable)
			return;
		// It does not help to spill something that is only live between neighbouring instructions.
		if (interval.IsZeroLength(mIntervals.mIndexes) && !interval.IsLiveAtIndexes(mIntervals.MaskSlots) && !IsLiveAtStatepoint(register) && !MayFoldInlineAsm(register))
		{
			interval.MarkNotSpillable();
			return;
		}
		if (IsRematerializable(interval))
			total *= 0.5f;
		total *= mRegisterInfo.GetSpillWeightScaleFactor(mRegInfo.GetClass(register));
		interval.mWeight = Normalize(total, interval.GetSize());
	}

	/// Whether all registers that an instruction reads have the same values at another index.
	public static bool AllUsesAvailableAt(MachineInstr inst, SlotIndex at, LiveIntervals intervals)
	{
		let func = inst.Func;
		let original = intervals.mIndexes[inst].GetRegSlot(true);
		let use = SlotIndex.Max(at, at.GetRegSlot(true));
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsValid || !operand.ReadsReg)
				continue;
			if (operand.Reg.IsPhysical)
			{
				// Nothing is known about the values of other physical registers.
				if (func.mRegInfo.IsConstantPhysReg(operand.Reg.Physical))
					continue;
				return false;
			}
			let interval = intervals[operand.Reg];
			let value = interval.GetValue(original);
			if (value == null)
				continue;
			// Do not execute an instruction again right after it was, which would be a chain without end.
			if (SlotIndex.IsSameInstr(original, use))
				return false;
			if (value != interval.GetValue(use))
				return false;
			// Parts of the register may end before the whole one does.
			var lanes = (operand.SubReg != 0) ? func.mRegisterInfo.GetLaneMask(operand.SubReg) : func.mRegInfo.GetMaxLaneMask(operand.Reg);
			for (let range in interval.SubRanges)
			{
				if ((range.mLanes & lanes) == 0)
					continue;
				if (!range.IsLiveAt(use))
					return false;
				lanes &= ~range.mLanes;
				if (lanes == 0)
					break;
			}
		}
		return true;
	}
}
