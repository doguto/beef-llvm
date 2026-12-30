// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/{RegAllocBasic,RegAllocBase,InlineSpiller,VirtRegMap}.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Replaces virtual registers with physical ones, heaviest first. What does not fit is kept on the stack.
class SimpleRegAllocBasic
{
	readonly MachineFunction mFunc;
	readonly SimpleTarget mInstrInfo;
	SimpleLiveIntervals mIntervals ~ delete _;
	bool[] mReserved ~ delete _;
	/// The register of each virtual register, 0 as long as it has none.
	List<MCRegister> mAssigned = new .() ~ delete _;
	/// The intervals in each unit.
	List<SimpleLiveInterval>[] mUnions ~ DeleteContainerAndItems!(_);
	/// Sorted by weight, the heaviest last.
	List<SimpleLiveInterval> mQueue = new .() ~ delete _;
	/// Instructions by the virtual registers in them. An instruction may be listed more than once.
	List<List<MachineInstr>> mUsers = new .() ~ DeleteContainerAndItems!(_);
	/// Registers to try first.
	List<Register>[] mHints ~ DeleteContainerAndItems!(_);

	this(MachineFunction func, SimpleTarget instrInfo)
	{
		mFunc = func;
		mInstrInfo = instrInfo;
		mReserved = new bool[func.mRegisterInfo.NumRegisters];
		instrInfo.GetReservedRegisters(func, mReserved);
		mUnions = new List<SimpleLiveInterval>[func.mRegisterInfo.NumRegisters];
	}

	public static void Run(MachineFunction func, SimpleTarget instrInfo)
	{
		let allocator = scope SimpleRegAllocBasic(func, instrInfo);
		allocator.mIntervals = new .(func);
		SimpleRegisterCoalescer.Run(func, allocator.mIntervals, instrInfo);
		allocator.Prepare();
		allocator.Allocate();
		allocator.Rewrite();
	}

	void Prepare()
	{
		let count = mFunc.mRegInfo.NumVirtual;
		mHints = new List<Register>[count];
		for (int i < count)
		{
			mAssigned.Add(0);
			mUsers.Add(null);
		}
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				for (let operand in ref inst.mOperands)
				{
					if (!operand.IsReg || !operand.Reg.IsVirtual)
						continue;
					let index = operand.Reg.VirtualIndex;
					AddUser(index, inst);
					let interval = mIntervals.mIntervals[index];
					if (interval != null)
						interval.mWeight += 1;
				}
				if (inst.Opcode == mInstrInfo.CopyOpcode)
				{
					AddHint(inst[0].Reg, inst[1].Reg);
					AddHint(inst[1].Reg, inst[0].Reg);
				}
			}
		}
		for (let interval in mIntervals.mIntervals)
		{
			if (interval == null)
				continue;
			int size = 0;
			for (let segment in interval.mSegments)
				size += segment.mEnd - segment.mStart;
			interval.mWeight /= size + 25 * SimpleSlotIndex.cPerInstruction;
			mQueue.Add(interval);
		}
		mQueue.Sort(scope (a, b) => a.mWeight <=> b.mWeight);
	}

	void AddUser(int index, MachineInstr inst)
	{
		if (mUsers[index] == null)
			mUsers[index] = new .();
		mUsers[index].Add(inst);
	}

	void AddHint(Register register, Register hint)
	{
		if (!register.IsVirtual)
			return;
		var hints = ref mHints[register.VirtualIndex];
		if (hints == null)
			hints = new .();
		hints.Add(hint);
	}

	void Allocate()
	{
		while (!mQueue.IsEmpty)
		{
			let interval = mQueue.PopBack();
			if (interval.IsEmpty)
				continue;
			SelectOrSpill(interval);
		}
	}

	bool IsAvailable(SimpleLiveInterval interval, MCRegister register)
	{
		if (mReserved[register])
			return false;
		if (let others = mUnions[mIntervals.mUnits[register]])
		{
			for (let other in others)
			{
				if (interval.Overlaps(other))
					return false;
			}
		}
		return !mIntervals.ConflictsWithFixed(interval, register);
	}

	/// The register of a class that belongs to the same unit as another register, or 0.
	MCRegister FindInUnit(MCRegisterClass regClass, MCRegister register)
	{
		if (regClass.Contains(register))
			return register;
		let unit = mIntervals.mUnits[register];
		if (regClass.Contains(unit))
			return unit;
		for (let part in mFunc.mRegisterInfo.GetSubRegs(unit))
		{
			if (regClass.Contains(part.mRegister))
				return part.mRegister;
		}
		return 0;
	}

	void Assign(SimpleLiveInterval interval, MCRegister register)
	{
		mAssigned[interval.mReg.VirtualIndex] = register;
		var others = ref mUnions[mIntervals.mUnits[register]];
		if (others == null)
			others = new .();
		others.Add(interval);
	}

	void SelectOrSpill(SimpleLiveInterval interval)
	{
		let index = interval.mReg.VirtualIndex;
		let regClass = mFunc.GetClass(interval.mReg);
		if ((index < mHints.Count) && (mHints[index] != null))
		{
			for (let hint in mHints[index])
			{
				let known = hint.IsVirtual ? mAssigned[hint.VirtualIndex] : hint.Physical;
				let register = (known != 0) ? FindInUnit(regClass, known) : 0;
				if ((register != 0) && IsAvailable(interval, register))
				{
					Assign(interval, register);
					return;
				}
			}
		}
		for (let register in regClass.mRegisters)
		{
			if (IsAvailable(interval, register))
			{
				Assign(interval, register);
				return;
			}
		}
		// Make room by spilling lighter intervals, or else this one.
		for (let register in regClass.mRegisters)
		{
			if (!mReserved[register] && !mIntervals.ConflictsWithFixed(interval, register) && SpillOthers(interval, register))
			{
				Assign(interval, register);
				return;
			}
		}
		if (!interval.IsSpillable)
		{
			mFunc.mContext.ReportError(scope $"inline assembly requires more registers than available in function '{mFunc.mSource.Name}'");
			Assign(interval, regClass.mRegisters[0]);
			return;
		}
		Spill(interval);
	}

	bool SpillOthers(SimpleLiveInterval interval, MCRegister register)
	{
		let others = mUnions[mIntervals.mUnits[register]];
		let victims = scope List<SimpleLiveInterval>();
		for (let other in others)
		{
			if (!interval.Overlaps(other))
				continue;
			if (!other.IsSpillable || (other.mWeight > interval.mWeight))
				return false;
			victims.Add(other);
		}
		for (let victim in victims)
		{
			others.Remove(victim);
			mAssigned[victim.mReg.VirtualIndex] = 0;
			Spill(victim);
		}
		return true;
	}

	/// Keeps a value in the stack frame, with a short-lived register around each instruction that uses it.
	void Spill(SimpleLiveInterval interval)
	{
		let register = interval.mReg;
		let regClass = mFunc.GetClass(register);
		let slot = mFunc.mFrame.CreateSpillObject(regClass.mSpillSize / 8, (.)regClass.mSpillAlignment / 8);
		let users = mUsers[register.VirtualIndex];
		mUsers[register.VirtualIndex] = null;
		defer delete users;
		interval.mSegments.Clear();
		for (let inst in users)
		{
			bool reads = false, writes = false, isEarly = false;
			for (let operand in ref inst.mOperands)
			{
				if (!operand.IsReg || (operand.Reg != register))
					continue;
				if (operand.IsDef)
				{
					writes = true;
					isEarly |= operand.IsEarlyClobber;
				}
				else if (!operand.IsUndef)
					reads = true;
			}
			if (!reads && !writes)
			{
				// Listed before, or only an undefined source.
				bool found = false;
				for (let operand in ref inst.mOperands)
					found |= operand.IsReg && (operand.Reg == register);
				if (!found)
					continue;
			}
			let temporary = mFunc.CreateVirtual(regClass);
			mAssigned.Add(0);
			mUsers.Add(null);
			for (var operand in ref inst.mOperands)
			{
				if (operand.IsReg && (operand.Reg == register))
					operand.Reg = temporary;
			}
			let position = inst.mSlot;
			if (reads)
				mInstrInfo.LoadFromStackSlot(mFunc, inst.mParent, inst, temporary, slot);
			if (writes)
				mInstrInfo.StoreToStackSlot(mFunc, inst.mParent, inst.mNext, temporary, slot);
			// The load happens right before the instruction, the store right after it.
			let start = reads ? position : position + (isEarly ? SimpleSlotIndex.cEarly : SimpleSlotIndex.cResult);
			let end = writes ? position + SimpleSlotIndex.cDead : position + SimpleSlotIndex.cResult;
			let shortInterval = mIntervals.AddShortInterval(temporary, Math.Min(start, end - 1), end);
			mQueue.Add(shortInterval);
		}
	}

	/// Puts the assigned registers into the instructions.
	void Rewrite()
	{
		let registerInfo = mFunc.mRegisterInfo;
		let used = scope bool[registerInfo.NumRegisters];
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				for (var operand in ref inst.mOperands)
				{
					if (!operand.IsReg || !operand.Reg.IsValid)
						continue;
					if (operand.Reg.IsVirtual)
					{
						var register = mAssigned[operand.Reg.VirtualIndex];
						if (register == 0)
						{
							// Only undefined sources have no interval.
							Runtime.Assert(operand.IsUndef, "a register was not allocated");
							for (let candidate in mFunc.GetClass(operand.Reg).mRegisters)
							{
								if (!mReserved[candidate])
								{
									register = candidate;
									break;
								}
							}
						}
						if (operand.SubReg != 0)
						{
							register = registerInfo.GetSubReg(register, operand.SubReg);
							Runtime.Assert(register != 0, "the register has no such part");
							operand.SubReg = 0;
						}
						operand.Reg = register;
					}
					if (operand.IsDef)
						used[mIntervals.mUnits[operand.Reg.Physical]] = true;
				}
			}
		}
		for (let register in mInstrInfo.GetCalleeSavedRegisters(mFunc))
		{
			if (used[mIntervals.mUnits[register]])
				mFunc.mSavedRegisters.Add(register);
		}
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.Opcode == mInstrInfo.CopyOpcode)
				{
					let dest = inst[0].Reg.Physical, source = inst[1].Reg.Physical;
					if ((dest != source) && !inst[1].IsUndef)
						mInstrInfo.CopyPhysReg(mFunc, inst, dest, source);
					inst.Erase();
				}
				else if (inst.Opcode == mInstrInfo.ImplicitDefOpcode)
					inst.Erase();
				else
					mInstrInfo.ExpandPostRAPseudo(mFunc, inst);
			}
		}
	}
}
