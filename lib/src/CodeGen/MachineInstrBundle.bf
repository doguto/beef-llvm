// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/MachineInstrBundle.h and llvm/lib/CodeGen/MachineInstrBundle.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// What the operands of an instruction, with those of its bundle, do with a physical register.
struct PhysRegInfo
{
	/// A register mask changes it.
	public bool mClobbered;
	/// The register or a part of it.
	public bool mDefined;
	/// The register or a larger one.
	public bool mFullyDefined;
	public bool mRead;
	public bool mFullyRead;
	public bool mDeadDef;
	/// Some parts are defined, and none of them is used.
	public bool mPartialDeadDef;
	public bool mKilled;

	public this(MachineInstr inst, MCRegister register, TargetRegisterInfo registerInfo)
	{
		this = default;
		bool allDefsDead = true;
		for (let part in inst.BundleStart.Bundle)
		{
			for (let operand in ref part.mOperands)
			{
				if (operand.IsRegMask && operand.Clobbers(register))
				{
					mClobbered = true;
					continue;
				}
				if (!operand.IsReg || !operand.Reg.IsPhysical || !registerInfo.Overlap(operand.Reg.Physical, register))
					continue;
				let isCovered = registerInfo.IsSuperRegisterEq(register, operand.Reg.Physical);
				if (operand.ReadsReg)
				{
					mRead = true;
					if (isCovered)
					{
						mFullyRead = true;
						mKilled |= operand.IsKill;
					}
				}
				else if (operand.IsDef)
				{
					mDefined = true;
					mFullyDefined |= isCovered;
					allDefsDead &= operand.IsDead;
				}
			}
		}
		if (allDefsDead)
		{
			if (mFullyDefined || mClobbered)
				mDeadDef = true;
			else if (mDefined)
				mPartialDeadDef = true;
		}
	}
}

/// The same for a virtual register.
struct VirtRegInfo
{
	public bool mReads;
	public bool mWrites;
	/// Must have the same place before and after the bundle.
	public bool mTied;

	/// Adds the operands with the register to a list if there is one.
	public this(MachineInstr inst, Register register, List<(MachineInstr mInst, int mOperand)> operands = null)
	{
		this = default;
		for (let part in inst.BundleStart.Bundle)
		{
			for (int i < part.NumOperands)
			{
				let operand = ref part[i];
				if (!operand.IsReg || (operand.Reg != register))
					continue;
				if (operands != null)
					operands.Add((part, i));
				if (operand.ReadsReg)
				{
					mReads = true;
					mTied |= operand.IsDef;
				}
				if (operand.IsDef)
					mWrites = true;
				else if (!mTied && part.IsRegTiedToDef(i))
					mTied = true;
			}
		}
	}
}

static class MachineInstrBundle
{
	/// The lanes of a virtual register that a bundle reads and writes.
	public static (LaneBitmask uses, LaneBitmask defs) AnalyzeLanes(MachineInstr inst, Register register, MachineRegisterInfo regInfo,
		TargetRegisterInfo registerInfo)
	{
		LaneBitmask uses = 0, defs = 0;
		for (let part in inst.BundleStart.Bundle)
		{
			for (let operand in ref part.mOperands)
			{
				if (!operand.IsReg || (operand.Reg != register))
					continue;
				if ((operand.SubReg == 0) && operand.IsUse && !operand.IsUndef)
					uses |= regInfo.GetMaxLaneMask(register);
				let lanes = registerInfo.GetLaneMask(operand.SubReg);
				if (operand.IsDef)
				{
					if (!operand.IsUndef)
						uses |= ~lanes;
					defs |= lanes;
				}
				else if (!operand.IsUndef)
					uses |= lanes;
			}
		}
		return (uses, defs);
	}

	/// Puts a BUNDLE with the registers that go in and out in front of instructions, which become a bundle.
	public static void Finalize(MachineBasicBlock block, MachineInstr first, MachineInstr end)
	{
		let func = block.mFunc;
		let registerInfo = func.mRegisterInfo;
		// The first position with a line number, or else the last one.
		BeefLLVM.IR.MDNode location = null;
		for (var inst = first; inst != end; inst = inst.mNext)
		{
			if (inst.mDebugLoc != null)
			{
				location = inst.mDebugLoc;
				if (BeefLLVM.IR.DebugInfo.GetNumber(location, "line") != 0)
					break;
			}
		}
		for (var inst = first.mNext; inst != end; inst = inst.mNext)
		{
			if (!inst.IsBundledWithPred)
				inst.BundleWithPred();
		}
		let bundle = func.CreateInstr(TargetOpcode.BUNDLE, location);
		block.Insert(bundle, first);
		if (!first.IsBundledWithPred)
			first.BundleWithPred();

		let localDefs = scope SetVector<Register>();
		let localUnits = scope BitVector(registerInfo.NumRegUnits);
		let deadDefs = scope HashSet<Register>();
		let externalUses = scope SetVector<Register>();
		let killedUses = scope HashSet<Register>();
		let undefUses = scope HashSet<Register>();
		let tied = scope List<(Register def, Register use)>();
		let memory = scope List<MachineInstr>();
		bool IsLocal(Register register)
		{
			if (!register.IsPhysical)
				return localDefs.Contains(register);
			for (let unit in registerInfo.GetUnits(register.Physical))
			{
				if (!localUnits[unit.mUnit])
					return false;
			}
			return true;
		}
		for (var inst = first; inst != end; inst = inst.mNext)
		{
			// Debug instructions may use what is not live.
			if (inst.IsDebugInstr)
				continue;
			for (var operand in ref inst.mOperands)
			{
				if (!operand.IsUse || !operand.Reg.IsValid)
					continue;
				let register = operand.Reg;
				if (IsLocal(register))
				{
					operand.IsInternalRead = true;
					if (operand.IsKill)
						deadDefs.Add(register);
					continue;
				}
				if (externalUses.Add(register) && operand.IsUndef)
					undefUses.Add(register);
				if (operand.IsKill)
					killedUses.Add(register);
				if (operand.IsTied && register.IsVirtual)
					tied.Add((inst[inst.FindTiedOperand(@operand.Index)].Reg, register));
			}
			for (let operand in ref inst.mOperands)
			{
				if (!operand.IsDef || !operand.Reg.IsValid)
					continue;
				let register = operand.Reg;
				if (localDefs.Add(register))
				{
					if (!operand.IsDead && register.IsPhysical)
					{
						for (let unit in registerInfo.GetUnits(register.Physical))
							localUnits.Add(unit.mUnit);
					}
				}
				else if (!operand.IsDead)
					deadDefs.Remove(register);
				if (operand.IsDead)
					deadDefs.Add(register);
			}
			bundle.mFlags |= inst.mFlags & (.FrameSetup | .FrameDestroy);
			if (inst.MayLoadIn(.Ignore) || inst.MayStoreIn(.Ignore))
				memory.Add(inst);
		}
		for (let register in localDefs)
			bundle.Add(.Reg(register, .ImplicitDefine | (deadDefs.Contains(register) ? .Dead : .None)));
		for (let register in externalUses)
		{
			bundle.Add(.Reg(register, .Implicit | (killedUses.Contains(register) ? .Kill : .None) | (undefUses.Contains(register) ? .Undef : .None)));
		}
		for (let (def, use) in tied)
			bundle.TieOperands(localDefs.mItems.IndexOf(def), localDefs.Count + externalUses.mItems.IndexOf(use));
		bundle.CloneMergedMemOperands(memory, func);
	}

	/// Does so for instructions that are bundled already. Returns the one behind the bundle.
	public static MachineInstr Finalize(MachineBasicBlock block, MachineInstr first)
	{
		var end = first.mNext;
		while ((end != null) && end.IsInsideBundle)
			end = end.mNext;
		Finalize(block, first, end);
		return end;
	}

	public static bool FinalizeAll(MachineFunction func)
	{
		bool changed = false;
		for (let block in func.Blocks)
		{
			var inst = block.mFirst?.mNext;
			while (inst != null)
			{
				if (inst.IsInsideBundle)
				{
					inst = Finalize(block, inst.mPrev);
					changed = true;
				}
				else
					inst = inst.mNext;
			}
		}
		return changed;
	}
}
