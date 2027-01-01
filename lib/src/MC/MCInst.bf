// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/MC/MCInst.h
using System;

namespace BeefLLVM.MC;

struct MCOperand
{
	public enum Kind : uint8
	{
		case Invalid, Register, Immediate, Expression;
	}

	public Kind mKind;
	int64 mValue;
	MCExpr mExpr;

	public static MCOperand CreateReg(MCRegister register) => .() { mKind = .Register, mValue = register };
	public static MCOperand CreateImm(int64 value) => .() { mKind = .Immediate, mValue = value };
	public static MCOperand CreateExpr(MCExpr expr) => .() { mKind = .Expression, mExpr = expr };

	public bool IsReg => mKind == .Register;
	public bool IsImm => mKind == .Immediate;
	public bool IsExpr => mKind == .Expression;

	public MCRegister Reg
	{
		get
		{
			Runtime.Assert(mKind == .Register, "the operand is not a register");
			return (.)mValue;
		}
	}

	public int64 Imm
	{
		get
		{
			Runtime.Assert(mKind == .Immediate, "the operand is not an immediate");
			return mValue;
		}
	}

	public MCExpr Expr
	{
		get
		{
			Runtime.Assert(mKind == .Expression, "the operand is not an expression");
			return mExpr;
		}
	}
}

/// A machine instruction: scope MCInst(X86.ADD64rr).AddReg(X86.RAX).AddReg(X86.RAX).AddReg(X86.RCX).
/// Operands follow MCInstrDesc.mOperands, so sources tied to a definition are repeated.
class MCInst
{
	const int cMaxOperands = 16;

	public uint16 mOpcode;
	/// Target specific, for x86 the X86.IP_ constants.
	public uint32 mFlags;
	/// Target specific, for x86 one of X86Mode. 0 is the usual mode of the target.
	public uint8 mMode;
	uint8 mCount;
	MCOperand[cMaxOperands] mOperands;

	public this(int opcode = 0, uint32 flags = 0)
	{
		mOpcode = (.)opcode;
		mFlags = flags;
	}

	public int NumOperands => mCount;

	public ref MCOperand this[int index]
	{
		get
		{
			Runtime.Assert((index >= 0) && (index < mCount), "operand index out of range");
			return ref mOperands[index];
		}
	}

	public MCInst Add(MCOperand operand)
	{
		if (mCount == cMaxOperands)
			Runtime.FatalError(scope $"opcode {mOpcode} has more than {cMaxOperands} operands");
		mOperands[mCount++] = operand;
		return this;
	}

	public MCInst AddReg(MCRegister register) => Add(.CreateReg(register));
	public MCInst AddImm(int64 value) => Add(.CreateImm(value));
	public MCInst AddExpr(MCExpr expr) => Add(.CreateExpr(expr));

	/// Removes the operands.
	public void Clear() => mCount = 0;
	public void RemoveLast() => mCount--;

	public void CopyFrom(MCInst other)
	{
		mOpcode = other.mOpcode;
		mFlags = other.mFlags;
		mMode = other.mMode;
		mCount = other.mCount;
		mOperands = other.mOperands;
	}
}
