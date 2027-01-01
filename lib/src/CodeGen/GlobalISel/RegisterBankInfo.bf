// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/RegisterBank{,Info}.h and llvm/lib/CodeGen/RegisterBank{,Info}.cpp
using System;
using System.Collections;
using BeefLLVM.MC;
using BeefLLVM.Support;
using BeefLLVM.IR;
using BeefLLVM.ADT;

namespace BeefLLVM.CodeGen;

/// Where an operand has to be: all its bits in one register of a bank. Upstream can also break a value down into several, which x86 never does.
struct ValueMapping
{
	public RegisterBank mRegBank;
	public int mBits;

	public bool IsValid => mRegBank != null;
}

/// Where all operands of an instruction have to be.
class InstructionMapping
{
	/// Tells alternatives apart.
	public int mID;
	public int mCost;
	/// Not valid if there is no mapping.
	public bool mIsValid;
	/// Without the last operands if they do not matter. Those that are no registers are not valid.
	public List<ValueMapping> mOperands = new .() ~ delete _;

	public void Clear()
	{
		mID = 0;
		mCost = 0;
		mIsValid = false;
		mOperands.Clear();
	}
}

/// What a target knows about its register banks. Each class of registers belongs to a bank, and moving a value to another bank costs something.
abstract class RegisterBankInfo
{
	readonly Dictionary<MCRegister, TargetRegisterClass> mPhysRegMinimalRCs = new .() ~ delete _;

	public abstract Span<RegisterBank> Banks { get; }
	/// The bank that covers a class.
	public abstract RegisterBank GetRegBankFromRegClass(TargetRegisterClass regClass);

	/// The bank that the register has, or that its class belongs to, or null.
	public RegisterBank GetRegBank(Register reg, MachineRegisterInfo regInfo, TargetRegisterInfo registerInfo)
	{
		if (!reg.IsVirtual)
		{
			let regClass = GetMinimalPhysRegClass(reg.Physical, registerInfo);
			return (regClass != null) ? GetRegBankFromRegClass(regClass) : null;
		}
		if (let bank = regInfo.GetBank(reg))
			return bank;
		let regClass = regInfo.GetClass(reg);
		return (regClass != null) ? GetRegBankFromRegClass(regClass) : null;
	}

	TargetRegisterClass GetMinimalPhysRegClass(MCRegister reg, TargetRegisterInfo registerInfo)
	{
		if (mPhysRegMinimalRCs.TryAdd(reg, ?, let regClass))
			*regClass = registerInfo.GetMinimalClass(reg);
		return *regClass;
	}

	RegisterBank GetRegBankFromConstraints(MachineInstr inst, int operand, TargetInstrInfo instrInfo, MachineRegisterInfo regInfo)
	{
		let regClass = inst.GetClassConstraint(operand, instrInfo, regInfo.mRegisterInfo);
		return (regClass != null) ? GetRegBankFromRegClass(regClass) : null;
	}

	/// Gives a register a class, unless it is of another kind already. Returns null then.
	public static TargetRegisterClass ConstrainGenericRegister(Register reg, TargetRegisterClass regClass, MachineRegisterInfo regInfo)
	{
		// If the register already has a class, fallback to ConstrainClass.
		if (regInfo.GetClass(reg) != null)
			return regInfo.ConstrainClass(reg, regClass);
		// Otherwise, all we can do is ensure the bank covers the class, and set it.
		let bank = regInfo.GetBank(reg);
		if ((bank != null) && !bank.Covers(regClass))
			return null;
		regInfo.SetClass(reg, regClass);
		regInfo.SetBank(reg, null);
		return regClass;
	}

	/// The mapping for instructions of the target, which have classes for their operands, and for copies, which keep the bank that is known.
	protected void GetInstrMappingImpl(MachineInstr inst, InstructionMapping mapping)
	{
		mapping.Clear();
		let func = inst.Func;
		let regInfo = func.mRegInfo;
		let registerInfo = func.mRegisterInfo;
		// For copy like instruction, only the mapping of the definition is important. The rest is not constrained.
		if (inst.IsCopy || inst.IsPHI || inst.IsRegSequence)
		{
			for (let operand in inst.mOperands)
			{
				if (!operand.IsReg || !operand.Reg.IsValid)
					continue;
				let bank = GetRegBank(operand.Reg, regInfo, registerInfo);
				if (bank == null)
					continue;
				// For reg_sequence, the result size does not match the input.
				let sized = inst.IsRegSequence ? inst[0].Reg : operand.Reg;
				mapping.mOperands.Add(.() { mRegBank = bank, mBits = GetSizeInBits(sized, regInfo, registerInfo) });
				mapping.mCost = 1;
				mapping.mIsValid = true;
				return;
			}
			return;
		}
		for (let operand in inst.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsValid)
			{
				mapping.mOperands.Add(default);
				continue;
			}
			// If this is a target specific instruction, we can deduce the register bank from the encoding constraints.
			let bank = GetRegBankFromConstraints(inst, @operand.Index, func.mInstrInfo, regInfo);
			if (bank == null)
				return;
			mapping.mOperands.Add(.() { mRegBank = bank, mBits = GetSizeInBits(operand.Reg, regInfo, registerInfo) });
		}
		mapping.mCost = 1;
		mapping.mIsValid = true;
	}

	/// The default mapping of an instruction.
	public abstract void GetInstrMapping(MachineInstr inst, InstructionMapping mapping);

	/// Finds another mapping, which may be better for what is around the instruction. Returns false if there is none.
	public virtual bool GetInstrAlternativeMapping(MachineInstr inst, InstructionMapping mapping) => false;

	public int GetSizeInBits(Register reg, MachineRegisterInfo regInfo, TargetRegisterInfo registerInfo) => reg.IsPhysical ?
		GetMinimalPhysRegClass(reg.Physical, registerInfo).mRegSize : registerInfo.GetRegSizeInBits(reg, regInfo);

	/// Optimistically assume that copies are coalesced: they are free on the same bank.
	public virtual int CopyCost(RegisterBank a, RegisterBank b, int bits) => (a != b) ? 1 : 0;
}
