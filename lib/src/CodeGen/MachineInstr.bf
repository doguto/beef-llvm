// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/{Register,MachineOperand,MachineInstr}.h
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// A physical register of the target, or a virtual one that still needs a place. 0 means none.
struct Register : IHashable
{
	const uint32 cVirtual = 1 << 31;

	public uint32 mID;

	public this(uint32 id)
	{
		mID = id;
	}

	public static Register Virtual(int index) => .(cVirtual | (uint32)index);
	public bool IsValid => mID != 0;
	public bool IsVirtual => (mID & cVirtual) != 0;
	public bool IsPhysical => (mID != 0) && !IsVirtual;
	public int VirtualIndex => (int)(mID & ~cVirtual);
	public MCRegister Physical
	{
		get
		{
			Runtime.Assert(IsPhysical, "a virtual register has no number yet");
			return (.)mID;
		}
	}

	public int GetHashCode() => (int)mID;
	public static bool operator==(Register a, Register b) => a.mID == b.mID;
	public static bool operator!=(Register a, Register b) => a.mID != b.mID;
	public static implicit operator Register(MCRegister register) => .(register);
}

struct MachineOperand
{
	public enum Kind : uint8
	{
		Register,
		Immediate,
		Block,
		FrameIndex,
		/// mObject is a GlobalValue, mImm an offset.
		Global,
		/// mObject is a String, for example the name of a library function.
		ExternalSymbol,
		Symbol,
		JumpTable,
		/// Bit set of the registers a call preserves.
		RegisterMask,
		/// mObject is an InlineAsm.
		Asm
	}

	public Kind mKind;
	public bool mIsDef;
	/// Not part of the encoded instruction.
	public bool mIsImplicit;
	/// The value does not matter.
	public bool mIsUndef;
	/// Written before all sources are read.
	public bool mIsEarlyClobber;
	/// Part of the register, 0 for all of it.
	public uint8 mSubReg;
	/// Target specific, for x86 the relocation to use.
	public uint16 mTargetFlags;
	public Register mReg;
	public int64 mImm;
	public Object mObject;
	public uint8* mMask;

	public static MachineOperand Use(Register register, int subReg = 0) => .() { mReg = register, mSubReg = (.)subReg };
	public static MachineOperand Def(Register register) => .() { mReg = register, mIsDef = true };
	public static MachineOperand Implicit(Register register, bool isDef = false) => .() { mReg = register, mIsDef = isDef, mIsImplicit = true };
	public static MachineOperand Imm(int64 value) => .() { mKind = .Immediate, mImm = value };
	public static MachineOperand Block(MachineBasicBlock block) => .() { mKind = .Block, mObject = block };
	public static MachineOperand Frame(int index, int64 offset = 0) => .() { mKind = .FrameIndex, mReg = .((.)index), mImm = offset };
	public static MachineOperand Global(GlobalValue global, int64 offset = 0, uint16 flags = 0) =>
		.() { mKind = .Global, mObject = global, mImm = offset, mTargetFlags = flags };
	public static MachineOperand External(String name, uint16 flags = 0) => .() { mKind = .ExternalSymbol, mObject = name, mTargetFlags = flags };
	public static MachineOperand Symbol(MCSymbol symbol, uint16 flags = 0) => .() { mKind = .Symbol, mObject = symbol, mTargetFlags = flags };
	public static MachineOperand JumpTable(int index) => .() { mKind = .JumpTable, mImm = index };
	public static MachineOperand RegisterMask(uint8* mask) => .() { mKind = .RegisterMask, mMask = mask };

	public bool IsReg => mKind == .Register;
	public bool IsImm => mKind == .Immediate;
	public bool IsUse => IsReg && !mIsDef;
	public int FrameIndex => (int)(int32)mReg.mID;
	public MachineBasicBlock Block => (MachineBasicBlock)mObject;

	/// Whether a call with this mask changes the register.
	public bool Clobbers(MCRegister register) => (mMask[register >> 3] & (1 << (register & 7))) == 0;
}

/// An instruction of the target, or one of the pseudo instructions that are replaced before printing.
class MachineInstr
{
	public MCInstrDesc mDesc;
	/// The definitions, the sources, then the implicit ones.
	public List<MachineOperand> mOperands = new .() ~ delete _;
	public MachineBasicBlock mParent;
	public MachineInstr mPrev;
	public MachineInstr mNext;
	/// Position in the function while live intervals exist.
	public int32 mSlot;
	/// Target specific prefixes, for x86 the X86.IP_ constants.
	public uint32 mFlags;
	/// Must stay even if nobody uses the result.
	public bool mIsVolatile;

	public this(MCInstrDesc desc)
	{
		mDesc = desc;
	}

	public int Opcode => mDesc.mOpcode;
	public int NumOperands => mOperands.Count;
	public ref MachineOperand this[int index] => ref mOperands[index];

	/// Adds an operand. Explicit ones go in front of the implicit ones.
	public MachineInstr Add(MachineOperand operand)
	{
		int position = mOperands.Count;
		if (!operand.mIsImplicit && (operand.mKind != .RegisterMask))
		{
			while ((position > 0) && mOperands[position - 1].mIsImplicit)
				position--;
		}
		mOperands.Insert(position, operand);
		return this;
	}

	public MachineInstr Def(Register register) => Add(.Def(register));
	public MachineInstr Use(Register register, int subReg = 0) => Add(.Use(register, subReg));
	public MachineInstr Imm(int64 value) => Add(.Imm(value));
	public MachineInstr ImplicitUse(Register register) => Add(.Implicit(register));
	public MachineInstr ImplicitDef(Register register) => Add(.Implicit(register, true));

	public void AddImplicitOperands()
	{
		for (let register in mDesc.mImplicitDefs)
			mOperands.Add(.Implicit(register, true));
		for (let register in mDesc.mImplicitUses)
			mOperands.Add(.Implicit(register));
	}

	public bool HasRegisterMask
	{
		get
		{
			for (let operand in ref mOperands)
			{
				if (operand.mKind == .RegisterMask)
					return true;
			}
			return false;
		}
	}

	/// Takes the instruction out of its block and deletes it.
	public void Erase()
	{
		mParent.Remove(this);
		delete this;
	}
}
