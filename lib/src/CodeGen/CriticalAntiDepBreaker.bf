// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/CriticalAntiDepBreaker.cpp and llvm/include/llvm/CodeGen/AntiDepBreaker.h
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Renames registers after the allocation where an instruction on the critical path only has to wait because an earlier one still reads the register that it
/// writes. Goes over a block from the end to the start.
class CriticalAntiDepBreaker
{
	/// The index of something that is not there.
	const uint32 cNone = uint32.MaxValue;
	/// Values of mClasses for registers that are not used below, and for those that cannot be renamed.
	const int32 cUnused = -1;
	const int32 cFixed = -2;

	readonly MachineFunction mFunc;
	readonly TargetInstrInfo mInstrInfo;
	readonly TargetRegisterInfo mRegisterInfo;
	readonly RegisterClassInfo mClassInfo;
	readonly int mNumRegisters;
	/// The number of the class that all uses of each register need.
	int32[] mClasses ~ delete _;
	/// The operands with each register, null for none.
	List<MachineOperand*>[] mReferences ~ DeleteContainerAndItems!(_);
	/// The index of the instruction that reads a live register last, and of the one that writes a dead register next. One of both is cNone.
	uint32[] mKills ~ delete _;
	uint32[] mDefs ~ delete _;
	/// Registers whose number matters to an instruction.
	bool[] mKept ~ delete _;

	public this(MachineFunction func, RegisterClassInfo classInfo)
	{
		mFunc = func;
		mInstrInfo = func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mClassInfo = classInfo;
		mNumRegisters = mRegisterInfo.NumRegisters;
		mClasses = new .[mNumRegisters];
		mReferences = new .[mNumRegisters];
		mKills = new .[mNumRegisters];
		mDefs = new .[mNumRegisters];
		mKept = new .[mNumRegisters];
	}

	void AddReference(int register, MachineOperand* operand)
	{
		if (mReferences[register] == null)
			mReferences[register] = new .();
		mReferences[register].Add(operand);
	}

	public void StartBlock(MachineBasicBlock block, int size)
	{
		for (int i < mNumRegisters)
		{
			mClasses[i] = cUnused;
			mKills[i] = cNone;
			mDefs[i] = (.)size;
			mKept[i] = false;
			mReferences[i]?.Clear();
		}
		void AddLiveOut(MCRegister register)
		{
			for (let alias in mRegisterInfo.Aliases(register))
			{
				mClasses[alias] = cFixed;
				mKills[alias] = (.)size;
				mDefs[alias] = cNone;
			}
		}
		for (let successor in block.mSuccessors)
		{
			for (let liveIn in successor.mLiveIns)
				AddLiveOut(liveIn.mRegister);
		}
		// Callee-saved registers are live unless the function saves them.
		for (let register in mFunc.mRegInfo.CalleeSavedRegs)
		{
			if (block.IsReturnBlock || IsPristine(register))
				AddLiveOut(register);
		}
	}

	bool IsPristine(MCRegister register)
	{
		if (!mFunc.mFrame.mIsCalleeSavedValid)
			return false;
		for (let info in mFunc.mFrame.mCalleeSaved)
		{
			if ((info.mRegister == register) || mRegisterInfo.IsSubRegister(info.mRegister, register))
				return false;
		}
		return true;
	}

	/// An instruction between regions that has the index count, and is in front of one with the index end.
	public void Observe(MachineInstr inst, int count, int end)
	{
		if (inst.IsDebugInstr || inst.IsKill)
			return;
		// What is live now cannot be renamed above, as the instructions below have been scheduled.
		for (int register = 1; register < mNumRegisters; register++)
		{
			if (mKills[register] != cNone)
			{
				mClasses[register] = cFixed;
				mKills[register] = (.)count;
			}
			else if ((mDefs[register] < (uint32)end) && (mDefs[register] >= (uint32)count))
			{
				mClasses[register] = cFixed;
				mDefs[register] = (.)end;
			}
		}
		Prescan(inst);
		Scan(inst, count);
	}

	/// The class that an operand needs has to be the same as that of others with the register.
	void RestrictClass(MachineInstr inst, int operand, int register)
	{
		let regClass = (operand < inst.mDesc.NumOperands) ? mInstrInfo.GetRegClass(inst.mDesc, operand) : null;
		if ((mClasses[register] == cUnused) && (regClass != null))
			mClasses[register] = regClass.mID;
		else if ((regClass == null) || (mClasses[register] != regClass.mID))
			mClasses[register] = cFixed;
	}

	/// Before the choice of registers to rename in the instruction.
	void Prescan(MachineInstr inst)
	{
		let isSpecial = inst.IsCall || inst.HasExtraSrcRegAllocReq;
		for (int i < inst.NumOperands)
		{
			let operand = ref inst[i];
			if (!operand.IsReg || !operand.Reg.IsValid)
				continue;
			let register = operand.Reg.Physical;
			RestrictClass(inst, i, register);
			// Parts are not renamed.
			for (let alias in mRegisterInfo.Aliases(register))
			{
				if ((alias != register) && (mClasses[alias] != cUnused))
				{
					mClasses[alias] = cFixed;
					mClasses[register] = cFixed;
				}
			}
			if (mClasses[register] != cFixed)
				AddReference(register, &operand);
			if (operand.IsUse && isSpecial && !mKept[register])
				KeepParts(register);
		}
		for (int i < inst.NumOperands)
		{
			let operand = ref inst[i];
			if (!operand.IsReg || !operand.Reg.IsValid || !inst.IsRegTiedToUse(i) || (mClasses[operand.Reg.Physical] != cFixed))
				continue;
			KeepParts(operand.Reg.Physical);
			for (let outer in mRegisterInfo.SuperRegs(operand.Reg.Physical))
				mKept[outer] = true;
		}
	}

	void KeepParts(MCRegister register)
	{
		mKept[register] = true;
		for (let part in mRegisterInfo.SubRegs(register))
			mKept[part] = true;
	}

	/// Goes above the instruction.
	void Scan(MachineInstr inst, int count)
	{
		void Define(MCRegister register, bool isKept)
		{
			mDefs[register] = (.)count;
			mKills[register] = cNone;
			mClasses[register] = cUnused;
			mReferences[register]?.Clear();
			if (!isKept)
				mKept[register] = false;
		}
		for (int i < inst.NumOperands)
		{
			let operand = ref inst[i];
			if (operand.IsRegMask)
			{
				Clobber: for (int register = 1; register < mNumRegisters; register++)
				{
					if (!MachineOperand.Clobbers(operand.Mask, (.)register))
						continue;
					for (let part in mRegisterInfo.SubRegs((.)register))
					{
						if (!MachineOperand.Clobbers(operand.Mask, part))
							continue Clobber;
					}
					Define((.)register, false);
				}
			}
			if (!operand.IsReg || !operand.Reg.IsValid || !operand.IsDef || inst.IsRegTiedToUse(i))
				continue;
			let register = operand.Reg.Physical;
			let isKept = mKept[register];
			Define(register, isKept);
			for (let part in mRegisterInfo.SubRegs(register))
				Define(part, isKept);
			for (let outer in mRegisterInfo.SuperRegs(register))
				mClasses[outer] = cFixed;
		}
		for (int i < inst.NumOperands)
		{
			let operand = ref inst[i];
			if (!operand.IsReg || !operand.Reg.IsValid || !operand.IsUse)
				continue;
			let register = operand.Reg.Physical;
			RestrictClass(inst, i, register);
			AddReference(register, &operand);
			for (let alias in mRegisterInfo.Aliases(register))
			{
				if (mKills[alias] == cNone)
				{
					mKills[alias] = (.)count;
					mDefs[alias] = cNone;
				}
			}
		}
	}

	/// Whether an instruction that would get the register writes it as well.
	bool IsClobbered(List<MachineOperand*> references, MCRegister register)
	{
		for (let reference in references)
		{
			if (reference.IsDef && reference.IsEarlyClobber)
				return true;
			let inst = reference.mParent;
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsRegMask && MachineOperand.Clobbers(operand.Mask, register))
					return true;
				if (operand.IsReg && operand.IsDef && (operand.Reg == register) && (reference.IsDef || operand.IsEarlyClobber || inst.IsInlineAsm))
					return true;
			}
		}
		return false;
	}

	/// Returns 0 if there is none.
	MCRegister FindFree(MCRegister register, MCRegister last, List<MCRegister> forbidden)
	{
		Search: for (let candidate in mClassInfo.GetOrder(mRegisterInfo.GetRegClass(mClasses[register])))
		{
			// Taking the same one again would only make another dependency.
			if ((candidate == register) || (candidate == last) || IsClobbered(mReferences[register], candidate))
				continue;
			// It must be dead at the last use of the register, and stay so until then.
			if ((mKills[candidate] != cNone) || (mClasses[candidate] == cFixed) || (mKills[register] > mDefs[candidate]))
				continue;
			for (let other in forbidden)
			{
				if (mRegisterInfo.Overlap(candidate, other))
					continue Search;
			}
			return candidate;
		}
		return 0;
	}

	/// The dependency by which a unit starts so late, or null.
	static SDep* GetCriticalStep(SUnit unit)
	{
		SDep* result = null;
		int32 depth = 0;
		for (var pred in ref unit.mPreds)
		{
			let total = pred.mUnit.Depth + pred.mLatency;
			if ((depth < total) || ((depth == total) && (pred.mKind == .Anti)))
			{
				depth = total;
				result = &pred;
			}
		}
		return result;
	}

	/// The register whose dependency should be broken, or 0.
	MCRegister ChooseRegister(SUnit unit, SDep step)
	{
		if (step.mKind != .Anti)
			return 0;
		let register = step.Register.Physical;
		if (!mFunc.mRegInfo.IsAllocatable(register) || mKept[register])
			return 0;
		// It is in vain if there are other reasons to wait for the same instruction, or if the old value is needed.
		for (let pred in unit.mPreds)
		{
			if (pred.mUnit == step.mUnit)
			{
				if ((pred.mKind != .Anti) || (pred.Register != register))
					return 0;
			}
			else if ((pred.mKind == .Data) && (pred.Register == register))
				return 0;
		}
		return register;
	}

	/// Works on a region whose last instruction has the index end - 1. Returns whether something has changed.
	public bool Break(ScheduleDAGInstrs graph, int end, List<(MachineInstr mValue, MachineInstr mPrevious)> debugValues)
	{
		if (graph.mUnits.IsEmpty)
			return false;
		SUnit critical = null;
		for (let unit in graph.mUnits)
		{
			if ((critical == null) || (unit.Depth + unit.mLatency > critical.Depth + critical.mLatency))
				critical = unit;
		}
		let last = scope Dictionary<MCRegister, MCRegister>();
		let forbidden = scope List<MCRegister>();
		bool hasChanged = false;
		int count = end - 1;
		for (var position = graph.mRegionEnd; position != graph.mRegionBegin; count--)
		{
			let inst = graph.mBlock.GetPrevious(position);
			position = inst;
			if (inst.IsDebugInstr || inst.IsKill)
				continue;
			MCRegister register = 0;
			if ((critical != null) && (inst == critical.mInstr))
			{
				let step = GetCriticalStep(critical);
				if (step != null)
					register = ChooseRegister(critical, *step);
				critical = step?.mUnit;
			}
			Prescan(inst);
			if ((register != 0) && !inst.IsCall && !inst.HasExtraDefRegAllocReq && GetForbidden(inst, register, forbidden) && (mClasses[register] != cFixed))
			{
				let replacement = FindFree(register, last.GetValueOrDefault(register), forbidden);
				if (replacement != 0)
				{
					Rename(graph, register, replacement, debugValues);
					last[register] = replacement;
					hasChanged = true;
				}
			}
			Scan(inst, count);
		}
		return hasChanged;
	}

	/// Other registers that the instruction writes. Returns false if it reads the register.
	bool GetForbidden(MachineInstr inst, MCRegister register, List<MCRegister> forbidden)
	{
		forbidden.Clear();
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsValid)
				continue;
			if (operand.IsUse && mRegisterInfo.Overlap(register, operand.Reg.Physical))
				return false;
			if (operand.IsDef && (operand.Reg != register))
				forbidden.Add(operand.Reg.Physical);
		}
		return true;
	}

	void Rename(ScheduleDAGInstrs graph, MCRegister register, MCRegister replacement, List<(MachineInstr mValue, MachineInstr mPrevious)> debugValues)
	{
		for (let reference in mReferences[register])
		{
			reference.Reg = replacement;
			if (graph.GetUnit(reference.mParent) != null)
				UpdateDebugValues(debugValues, reference.mParent, register, replacement);
		}
		mClasses[replacement] = mClasses[register];
		mDefs[replacement] = mDefs[register];
		mKills[replacement] = mKills[register];
		mClasses[register] = cUnused;
		mDefs[register] = mKills[register];
		mKills[register] = cNone;
		mReferences[register].Clear();
	}

	/// The debug values right behind an instruction follow the register.
	static void UpdateDebugValues(List<(MachineInstr mValue, MachineInstr mPrevious)> debugValues, MachineInstr inst, MCRegister register, MCRegister replacement)
	{
		MachineInstr last = null;
		for (let (value, previous) in debugValues.Reversed)
		{
			if ((previous == inst) || ((last != null) && (previous == last)))
			{
				for (var operand in ref value.mOperands)
				{
					if (operand.IsReg && (operand.Reg == register))
						operand.Reg = replacement;
				}
				last = value;
			}
			else if (last != null)
				break;
		}
	}
}
