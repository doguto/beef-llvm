// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LivePhysRegs.cpp and llvm/include/llvm/CodeGen/LivePhysRegs.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// The physical registers that are live at a point of a block, each with its parts.
class LivePhysRegs
{
	readonly TargetRegisterInfo mRegisterInfo;
	/// Passes go through the registers in this order. A removed one is replaced by the last one.
	List<MCRegister> mRegisters = new .() ~ delete _;
	/// Place in mRegisters plus one.
	uint16[] mPlaces ~ delete _;

	public this(TargetRegisterInfo registerInfo)
	{
		mRegisterInfo = registerInfo;
		mPlaces = new .[registerInfo.NumRegisters];
	}

	public bool IsEmpty => mRegisters.IsEmpty;
	public bool Contains(MCRegister register) => mPlaces[register] != 0;
	public List<MCRegister>.Enumerator GetEnumerator() => mRegisters.GetEnumerator();

	public void Clear()
	{
		for (let register in mRegisters)
			mPlaces[register] = 0;
		mRegisters.Clear();
	}

	void AddOne(MCRegister register)
	{
		if (mPlaces[register] != 0)
			return;
		mRegisters.Add(register);
		mPlaces[register] = (.)mRegisters.Count;
	}

	void RemoveOne(MCRegister register)
	{
		let place = mPlaces[register];
		if (place == 0)
			return;
		let last = mRegisters.PopBack();
		if (last != register)
		{
			mRegisters[place - 1] = last;
			mPlaces[last] = place;
		}
		mPlaces[register] = 0;
	}

	public void Add(MCRegister register)
	{
		AddOne(register);
		for (let part in mRegisterInfo.SubRegs(register))
			AddOne(part);
	}

	/// Removes everything that shares bits with the register.
	public void Remove(MCRegister register)
	{
		RemoveOne(register);
		for (let alias in mRegisterInfo.Aliases(register))
			RemoveOne(alias);
	}

	/// Removes what a call with this mask changes, and appends it to a list if there is one.
	public void RemoveClobbered(uint8* mask, List<(MCRegister register, MachineOperand* operand)> clobbers = null, MachineOperand* operand = null)
	{
		for (int i = 0; i < mRegisters.Count;)
		{
			let register = mRegisters[i];
			if (!MachineOperand.Clobbers(mask, register))
			{
				i++;
				continue;
			}
			clobbers?.Add((register, operand));
			RemoveOne(register);
		}
	}

	/// Whether the register can be used for something else.
	public bool IsAvailable(MachineRegisterInfo regInfo, MCRegister register)
	{
		if (Contains(register) || regInfo.IsReserved(register))
			return false;
		for (let alias in mRegisterInfo.Aliases(register))
		{
			if (Contains(alias))
				return false;
		}
		return true;
	}

	public void RemoveDefs(MachineInstr bundle)
	{
		for (let inst in bundle.Bundle)
		{
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsRegMask)
					RemoveClobbered(operand.Mask);
				else if (operand.IsReg && operand.IsDef && !operand.IsDebug && operand.Reg.IsPhysical)
					Remove(operand.Reg.Physical);
			}
		}
	}

	public void AddUses(MachineInstr bundle)
	{
		for (let inst in bundle.Bundle)
		{
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsReg && !operand.IsDebug && operand.Reg.IsPhysical && operand.ReadsReg)
					Add(operand.Reg.Physical);
			}
		}
	}

	/// From behind a bundle to in front of it.
	public void StepBackward(MachineInstr bundle)
	{
		RemoveDefs(bundle);
		AddUses(bundle);
	}

	/// From in front of a bundle to behind it, which needs right kill flags. Appends what is overwritten to clobbers.
	public void StepForward(MachineInstr bundle, List<(MCRegister register, MachineOperand* operand)> clobbers)
	{
		for (let inst in bundle.Bundle)
		{
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsRegMask)
					RemoveClobbered(operand.Mask, clobbers, &operand);
				if (!operand.IsReg || operand.IsDebug || !operand.Reg.IsPhysical)
					continue;
				if (operand.IsDef)
					clobbers.Add((operand.Reg.Physical, &operand));
				else if (operand.IsKill)
					Remove(operand.Reg.Physical);
			}
		}
		for (let (register, operand) in clobbers)
		{
			if (operand.IsReg ? operand.IsDead : operand.Clobbers(register))
				continue;
			Add(register);
		}
	}

	void Add(RegisterMaskPair pair)
	{
		if ((pair.mLanes == LaneBitmask.MaxValue) || mRegisterInfo.SubRegs(pair.mRegister).IsEmpty)
		{
			Add(pair.mRegister);
			return;
		}
		mRegisterInfo.ForEachSubReg(pair.mRegister, scope [&](part, index) =>
			{
				if ((pair.mLanes & mRegisterInfo.GetLaneMask(index)) != 0)
					Add(part);
			});
	}

	/// Adds the callee-saved registers that the function does not save.
	void AddPristines(MachineFunction func)
	{
		if (!func.mFrame.mIsCalleeSavedValid)
			return;
		if (!IsEmpty)
		{
			let pristine = scope LivePhysRegs(mRegisterInfo);
			pristine.AddPristines(func);
			for (let register in pristine)
				Add(register);
			return;
		}
		for (let register in func.mRegInfo.CalleeSavedRegs)
			Add(register);
		for (let info in func.mFrame.mCalleeSaved)
			Remove(info.mRegister);
	}

	public void AddLiveOutsNoPristines(MachineBasicBlock block)
	{
		block.ForEachLiveOut(scope (liveOut) => Add(liveOut));
		// Callee-saved registers have their old values again when the function returns.
		if (!block.IsReturnBlock || !block.mFunc.mFrame.mIsCalleeSavedValid)
			return;
		for (let info in block.mFunc.mFrame.mCalleeSaved)
		{
			if (info.mIsRestored)
				Add(info.mRegister);
		}
	}

	public void AddLiveOuts(MachineBasicBlock block)
	{
		AddPristines(block.mFunc);
		AddLiveOutsNoPristines(block);
	}

	public void AddLiveInsNoPristines(MachineBasicBlock block)
	{
		for (let liveIn in block.mLiveIns)
			Add(liveIn);
	}

	public void AddLiveIns(MachineBasicBlock block)
	{
		AddPristines(block.mFunc);
		AddLiveInsNoPristines(block);
	}

	/// Goes from what is live at the end of the block to its start.
	public void ComputeLiveIns(MachineBasicBlock block)
	{
		Clear();
		AddLiveOutsNoPristines(block);
		for (var inst = block.LastBundle; inst != null; inst = inst.PrevBundle)
			StepBackward(inst);
	}

	/// Adds the registers to the empty live-in list of a block, leaving out parts of others in the set.
	public void AddToLiveIns(MachineBasicBlock block)
	{
		let regInfo = block.mFunc.mRegInfo;
		for (let register in mRegisters)
		{
			if (regInfo.IsReserved(register))
				continue;
			bool isPart = false;
			for (let outer in mRegisterInfo.SuperRegs(register))
				isPart |= Contains(outer) && !regInfo.IsReserved(outer);
			if (!isPart)
				block.AddLiveIn(register);
		}
	}

	public void ComputeAndAddLiveIns(MachineBasicBlock block)
	{
		ComputeLiveIns(block);
		AddToLiveIns(block);
	}

	/// Returns whether the live-in list was wrong.
	public static bool RecomputeLiveIns(MachineBasicBlock block)
	{
		let old = scope List<RegisterMaskPair>(block.mLiveIns.GetEnumerator());
		block.mLiveIns.Clear();
		scope LivePhysRegs(block.mFunc.mRegisterInfo).ComputeAndAddLiveIns(block);
		block.SortUniqueLiveIns();
		if (old.Count != block.mLiveIns.Count)
			return true;
		for (int i < old.Count)
		{
			if ((old[i].mRegister != block.mLiveIns[i].mRegister) || (old[i].mLanes != block.mLiveIns[i].mLanes))
				return true;
		}
		return false;
	}

	/// Repeats until the lists of all blocks agree.
	public static void RecomputeLiveIns(Span<MachineBasicBlock> blocks)
	{
		bool changed = true;
		while (changed)
		{
			changed = false;
			for (let block in blocks)
				changed |= RecomputeLiveIns(block);
		}
	}

	/// Sets the kill and dead flags of a block, whose successors have right live-in lists.
	public static void RecomputeFlags(MachineBasicBlock block)
	{
		let regInfo = block.mFunc.mRegInfo;
		let frame = block.mFunc.mFrame;
		let live = scope LivePhysRegs(block.mFunc.mRegisterInfo);
		live.AddLiveOutsNoPristines(block);
		for (var bundle = block.LastBundle; bundle != null; bundle = bundle.PrevBundle)
		{
			for (let inst in bundle.Bundle)
			{
				for (var operand in ref inst.mOperands)
				{
					if (!operand.IsReg || !operand.IsDef || operand.IsDebug || !operand.Reg.IsValid)
						continue;
					var isDead = live.IsAvailable(regInfo, operand.Reg.Physical);
					if (bundle.IsReturn && frame.mIsCalleeSavedValid)
					{
						for (let info in frame.mCalleeSaved)
						{
							if (info.mRegister == operand.Reg.Physical)
							{
								isDead = !info.mIsRestored;
								break;
							}
						}
					}
					operand.IsDead = isDead;
				}
			}
			live.RemoveDefs(bundle);
			for (let inst in bundle.Bundle)
			{
				for (var operand in ref inst.mOperands)
				{
					if (operand.IsReg && operand.ReadsReg && !operand.IsDebug && operand.Reg.IsValid)
						operand.IsKill = live.IsAvailable(regInfo, operand.Reg.Physical);
				}
			}
			live.AddUses(bundle);
		}
	}

	/// Whether something reads the register behind an instruction before it gets a new value.
	public static bool IsUsedAfter(MCRegister register, MachineInstr inst)
	{
		for (var other = inst.NextBundle; other != null; other = other.NextBundle)
		{
			if (other.ReadsRegister(register, null))
				return true;
			if (other.DefinesRegister(register, null))
				return false;
		}
		bool isUsed = false;
		inst.mParent.ForEachLiveOut(scope [&](liveOut) => { isUsed |= (liveOut.mRegister == register) && (liveOut.mLanes != 0); });
		return isUsed;
	}
}
