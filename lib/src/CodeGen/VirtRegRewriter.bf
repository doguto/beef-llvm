// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the rewriter in llvm/lib/CodeGen/VirtRegMap.cpp, and of LiveIntervals::addKillFlags in llvm/lib/CodeGen/LiveIntervals.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Replaces virtual registers by the physical ones that they have been assigned.
class VirtRegRewriter
{
	MachineFunction mFunc;
	MachineRegisterInfo mRegInfo;
	TargetRegisterInfo mRegisterInfo;
	LiveIntervals mIntervals;
	SlotIndexes mIndexes;
	VirtRegMap mMap;
	/// All physical registers that were assigned.
	HashSet<MCRegister> mAssigned = new .() ~ delete _;

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.mRegInfo.mTracksSubRegLiveness)
			CodeGenError.Fatal("rewriting registers whose parts are live separately is not supported yet");
		let rewriter = scope VirtRegRewriter(func, manager);
		rewriter.AddKillFlags();
		rewriter.AddLiveIns();
		rewriter.Rewrite();
		manager.Allocation.mDebugVariables.EmitDebugValues(rewriter.mMap);
		func.mRegInfo.ClearVirtual();
		func.mProperties |= .NoVRegs | .TracksDebugUserValues;
	}

	this(MachineFunction func, MachinePassManager manager)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mRegisterInfo = func.mRegisterInfo;
		mIntervals = manager.Intervals;
		mIndexes = manager.Indexes;
		mMap = manager.Allocation.mMap;
		for (int i < mRegInfo.NumVirtual)
		{
			if (!mRegInfo.IsUnusedNoDebug(Register.Virtual(i)) && !mMap.HasPhysical(Register.Virtual(i)))
				CodeGenError.Fatal("rewriting functions with registers that are not assigned is not supported yet");
		}
	}

	/// Marks the last uses of registers. An instruction that ends a register may define a part of the physical register that is live already.
	void AddKillFlags()
	{
		let units = scope List<(LiveRange mRange, int mPlace)>();
		for (int i < mRegInfo.NumVirtual)
		{
			let register = Register.Virtual(i);
			if (mRegInfo.IsUnusedNoDebug(register))
				continue;
			let interval = mIntervals[register];
			if (interval.IsEmpty)
				continue;
			units.Clear();
			for (let unit in mRegisterInfo.GetUnits(mMap.GetPhysical(register)))
			{
				let range = mIntervals.GetUnit(unit.mUnit);
				if (!range.IsEmpty)
					units.Add((range, range.Find(interval.mSegments[0].mEnd)));
			}
			for (let segment in interval.mSegments)
			{
				// The value is live out, or the instruction is gone.
				if (segment.mEnd.IsBlock)
					continue;
				let inst = mIndexes.GetInstr(segment.mEnd);
				if (inst == null)
					continue;
				bool isLive = false;
				for (var unit in ref units)
				{
					let segments = unit.mRange.mSegments;
					if (unit.mPlace < segments.Count)
						unit.mPlace = unit.mRange.AdvanceTo(unit.mPlace, segment.mEnd);
					if ((unit.mPlace < segments.Count) && (segments[unit.mPlace].mStart < segment.mEnd))
					{
						isLive = true;
						break;
					}
				}
				if (isLive)
					inst.ClearRegisterKills(register, null);
				else
					inst.AddRegisterKilled(register, null);
			}
		}
	}

	void AddLiveIns()
	{
		for (int i < mRegInfo.NumVirtual)
		{
			let register = Register.Virtual(i);
			if (mRegInfo.IsUnusedNoDebug(register))
				continue;
			let interval = mIntervals[register];
			if (interval.IsEmpty || (mIntervals.GetSingleBlock(interval) != null))
				continue;
			let physical = mMap.GetPhysical(register);
			let blocks = mIndexes.Blocks;
			int place = 0;
			for (let segment in interval.mSegments)
			{
				place = mIndexes.GetBlockLowerBound(segment.mStart, place);
				for (; (place < blocks.Count) && (blocks[place].mStart < segment.mEnd); place++)
					blocks[place].mBlock.AddLiveIn(physical);
			}
		}
		for (let block in mFunc.Blocks)
			block.SortUniqueLiveIns();
	}

	/// Whether another part of a physical register is live before and after an instruction.
	bool IsLiveThrough(MachineInstr inst, MCRegister physical)
	{
		let index = mIndexes[inst];
		for (let unit in mRegisterInfo.GetUnits(physical))
		{
			let range = mIntervals.GetUnit(unit.mUnit);
			if (range.IsLiveAt(index.BoundaryIndex) && range.IsLiveAt(index.BaseIndex))
				return true;
		}
		return false;
	}

	void Rewrite()
	{
		// Whole registers of which operands use a part.
		let killed = scope List<MCRegister>(), dead = scope List<MCRegister>(), defined = scope List<MCRegister>();
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				for (var operand in ref inst.mOperands)
				{
					if (operand.IsRegMask)
						mRegInfo.AddPhysRegsUsedFromMask(operand.Mask);
					if (!operand.IsReg || !operand.Reg.IsVirtual)
						continue;
					var physical = mMap.GetPhysical(operand.Reg);
					mAssigned.Add(physical);
					let subReg = operand.SubReg;
					if (subReg != 0)
					{
						// The operand only says what happens to the part, so others are needed for the whole.
						if ((operand.ReadsReg && (operand.IsDef || operand.IsKill)) || (operand.IsDef && IsLiveThrough(inst, physical)))
							killed.Add(physical);
						if (operand.IsDef)
						{
							(operand.IsDead ? dead : defined).Add(physical);
							// A physical register has no other parts that could be undefined.
							operand.IsUndef = false;
							operand.IsInternalRead = false;
						}
						physical = mRegisterInfo.GetSubReg(physical, subReg);
						Runtime.Assert(physical != 0, "invalid subregister index for a physical register");
						operand.SubReg = 0;
					}
					operand.Reg = physical;
					operand.IsRenamable = true;
				}
				while (!killed.IsEmpty)
					inst.AddRegisterKilled(killed.PopBack(), mRegisterInfo, true);
				while (!dead.IsEmpty)
					inst.AddRegisterDead(dead.PopBack(), mRegisterInfo, true);
				while (!defined.IsEmpty)
					inst.AddRegisterDefined(defined.PopBack(), mRegisterInfo);
				if (inst.IsIdentityCopy)
					RemoveIdentityCopy(inst);
			}
		}
		// The ranges of these do not have the virtual registers.
		for (let physical in mAssigned)
			mIntervals.RemoveUnits(physical);
	}

	void RemoveIdentityCopy(MachineInstr inst)
	{
		mAssigned.Add(inst[0].Reg.Physical);
		// These say something about whole registers, or that the value is not defined.
		if (inst[1].IsUndef || (inst.NumOperands > 2))
		{
			inst.mDesc = mFunc.mInstrInfo.Get(TargetOpcode.KILL);
			return;
		}
		mIndexes.RemoveSingle(inst);
		inst.Erase();
	}
}
