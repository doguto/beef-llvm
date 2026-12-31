// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/include/llvm/CodeGenTypes/LowLevelType.h and llvm/{include/llvm,lib}/CodeGen/{MachineRegisterInfo,MachineInstr}.* for GlobalISel
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.MC;
using BeefLLVM.ADT;

namespace BeefLLVM.CodeGen;

extension LLT
{
	public bool IsFixedVector => IsVector && !IsScalableVector;
	public bool IsPointerVector => IsVector && IsPointerOrPointerVector;
	public bool IsByteSized => (Bits & 7) == 0;

	public static Self ScalarOrVector(int count, Self element) => (count == 1) ? element : Vector(count, element);

	/// The same number of elements, or the scalar itself, of another type.
	public Self ChangeElement(Self element) => IsVector ? Vector(Count, element, IsScalableVector) : element;
	public Self ChangeElementSize(int bits) => IsVector ? Vector(Count, bits, IsScalableVector) : Scalar(bits);
	public Self ChangeCount(int count) => ScalarOrVector(count, ScalarType);

	/// A part with a fraction of the elements or bits.
	public Self Divide(int factor)
	{
		if (IsVector)
			return ScalarOrVector(Count / factor, Element);
		return Scalar(Bits / factor);
	}
	public Self MultiplyElements(int factor) => ScalarOrVector((IsVector ? Count : 1) * factor, ScalarType);
}

extension MachineRegisterInfo
{
	/// A register with everything it takes from others.
	public Register Create(VRegAttrs attributes)
	{
		let register = CreateGeneric(attributes.mTy);
		SetClass(register, attributes.mClass);
		SetBank(register, attributes.mBank);
		return register;
	}

	public VRegAttrs GetAttributes(Register register) => !register.IsVirtual ? default :
		.() { mClass = GetClass(register), mBank = GetBank(register), mTy = GetType(register) };
	public TargetRegisterClass GetClassOrNull(Register register) => GetClass(register);
	public RegisterBank GetBankOrNull(Register register) => GetBank(register);
	public bool HasClassOrBank(Register register) => (GetClass(register) != null) || (GetBank(register) != null);

	/// Forgets the types when no generic instruction is left.
	public void ClearTypes()
	{
		for (int i < NumVirtual)
			SetType(.Virtual(i), .None);
	}

	/// Whether at most so many instructions use the register, not counting debug information.
	public bool HasAtMostUsers(Register register, int count)
	{
		int seen = 0;
		for (let user in UseInstructionsNoDebug(register))
		{
			if (++seen > count)
				return false;
		}
		return true;
	}
}

extension MachineOperand
{
	public CmpPredicate Predicate => (.)Index;
	public Intrinsic Intrinsic => BeefLLVM.IR.Intrinsic.Get((IntrinsicID)Index);
}

extension MachineMemOperand
{
	public int SizeInBits => mType.Bits;
}

extension MachineInstr
{
	/// Flags that say something about the result of a generic instruction.
	public const Flags cAllMath = Flags.FmNoNans | .FmNoInfs | .FmNsz | .FmArcp | .FmContract | .FmAfn | .FmReassoc | .NoUWrap | .NoSWrap | .IsExact |
		.NoFPExcept | .Unpredictable | .NonNeg | .Disjoint | .NoUSWrap | .SameSign | .InBounds;

	/// Whether this is one of the generic calls of an intrinsic.
	public bool IsIntrinsicOpcode => (Opcode == TargetOpcode.G_INTRINSIC) || (Opcode == TargetOpcode.G_INTRINSIC_W_SIDE_EFFECTS) ||
		(Opcode == TargetOpcode.G_INTRINSIC_CONVERGENT) || (Opcode == TargetOpcode.G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS);
	public Span<MachineOperand> ExplicitOperands => mOperands.Slice(0, NumExplicitOperands);
	public Span<MachineOperand> ExplicitDefs => mOperands.Slice(0, NumExplicitDefs);
	public Span<MachineOperand> ExplicitUses => mOperands.Slice(NumExplicitDefs, NumExplicitOperands - NumExplicitDefs);
	/// Of G_INTRINSIC and its variants.
	public Intrinsic Intrinsic => this[NumExplicitDefs].Intrinsic;
	public IntrinsicID IntrinsicID => (.)this[NumExplicitDefs].Index;

	public (Register, Register) GetFirst2Regs() => (this[0].Reg, this[1].Reg);
	public (Register, Register, Register) GetFirst3Regs() => (this[0].Reg, this[1].Reg, this[2].Reg);
	public (Register, LLT, Register, LLT) GetFirst2RegLLTs() => (this[0].Reg, RegInfo.GetType(this[0].Reg), this[1].Reg, RegInfo.GetType(this[1].Reg));

	public MachineInstr Memory(MachineMemOperand operand) => With(operand, Func);
	public MachineInstr SetFlags(Flags flags) => With(flags);
}
