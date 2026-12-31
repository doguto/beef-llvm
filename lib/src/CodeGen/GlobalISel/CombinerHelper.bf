// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/GlobalISel/CombinerHelper.cpp (what the rules of x86 use)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Checks and applies rules of combiners that are too complicated for a match table.
class CombinerHelper
{
	readonly MachineIRBuilder mBuilder;
	readonly GISelChangeObserver mObserver;
	readonly MachineRegisterInfo mMRI;

	public this(MachineIRBuilder builder, GISelChangeObserver observer)
	{
		mBuilder = builder;
		mObserver = observer;
		mMRI = builder.mRegInfo;
	}

	/// The instruction that defines a register if it is one with the opcode, else null.
	MachineInstr DefOf(Register register, int opcode)
	{
		if (!register.IsVirtual)
			return null;
		let def = mMRI.GetVirtualDef(register);
		return ((def != null) && (def.Opcode == opcode)) ? def : null;
	}

	// Replacing

	public void ReplaceRegWith(Register from, Register to)
	{
		mObserver.ChangingAllUsesOfReg(mMRI, from);
		if (mMRI.ConstrainAttributes(to, from))
			mMRI.ReplaceRegister(from, to);
		else
			mBuilder.BuildCopy(from, to);
		mObserver.FinishedChangingAllUsesOfReg();
	}

	public void ReplaceSingleDefInstWithReg(MachineInstr inst, Register replacement)
	{
		let old = inst[0].Reg;
		ReplaceRegWith(old, replacement);
		inst.Erase();
	}

	public void ReplaceSingleDefInstWithOperand(MachineInstr inst, int operand) => ReplaceSingleDefInstWithReg(inst, inst[operand].Reg);

	// Values

	/// Whether two operands have the same value although they may come from different instructions.
	public bool MatchEqualDefs(MachineOperand a, MachineOperand b)
	{
		if (!a.IsReg || !b.IsReg)
			return false;
		let defA = GISel.GetDefSrcRegIgnoringCopies(a.Reg, mMRI);
		let defB = GISel.GetDefSrcRegIgnoringCopies(b.Reg, mMRI);
		if (!defA.HasValue || !defB.HasValue)
			return false;
		let instA = defA.Value.mMI, instB = defB.Value.mMI;
		// The results of one instruction may all be different.
		if (instA == instB)
			return a.Reg == b.Reg;
		// Memory may change between two loads.
		if (instA.MayLoadOrStore && !instA.IsDereferenceableInvariantLoad)
			return false;
		if (instA.MayLoadOrStore && instB.MayLoadOrStore)
		{
			let accessA = GInstr.As(instA, .GLoadStore), accessB = GInstr.As(instB, .GLoadStore);
			if ((accessA == null) || (accessB == null))
				return false;
			if (!instB.IsDereferenceableInvariantLoad || (accessA.MemOperands[0].mType.Bits != accessB.MemOperands[0].mType.Bits))
				return false;
		}
		// Copies of a physical register are only the same if they are one instruction, as the register may change in between.
		for (let operand in instA.mOperands)
		{
			if (operand.IsUse && operand.Reg.IsPhysical)
				return instA.IsIdenticalTo(instB);
		}
		if (mBuilder.mInstrInfo.ProduceSameValue(instA, instB, mMRI))
			return instA.FindDef(defA.Value.mReg, null) == instB.FindDef(defB.Value.mReg, null);
		return false;
	}

	public bool MatchConstantOp(MachineOperand operand, int64 value)
	{
		if (!operand.IsReg)
			return false;
		let known = GISel.IsConstantOrConstantSplatVector(mMRI.GetVirtualDef(operand.Reg), mMRI);
		return known.HasValue && (known.Value.Width <= 64) && (known.Value.SExtValue == value);
	}

	public bool MatchConstantFPOp(MachineOperand operand, double value)
	{
		if (!operand.IsReg)
			return false;
		var known = GISel.GetFConstantVRegValWithLookThrough(operand.Reg, mMRI);
		if (!known.HasValue)
			known = GISel.GetFConstantSplat(operand.Reg, mMRI);
		return known.HasValue && known.Value.mValue.IsExactlyValue(value);
	}

	public bool MatchSelectSameVal(MachineInstr inst) => MatchEqualDefs(inst[2], inst[3]) && GISel.CanReplaceReg(inst[0].Reg, inst[2].Reg, mMRI);

	public bool MatchOperandIsZero(MachineInstr inst, int operand) =>
		MatchConstantOp(inst[operand], 0) && GISel.CanReplaceReg(inst[0].Reg, inst[operand].Reg, mMRI);

	// Conversions

	/// G_INTTOPTR (G_PTRTOINT x) -> x
	public bool TryCombineI2PToP2I(MachineInstr inst)
	{
		let dest = inst[0].Reg;
		let conversion = DefOf(inst[1].Reg, TargetOpcode.G_PTRTOINT);
		if ((conversion == null) || (mMRI.GetType(conversion[1].Reg) != mMRI.GetType(dest)))
			return false;
		mBuilder.BuildCopy(dest, conversion[1].Reg);
		inst.Erase();
		return true;
	}

	/// G_PTRTOINT (G_INTTOPTR x) -> x, with the size of the result
	public void ApplyCombineP2IToI2P(MachineInstr inst, Register source)
	{
		mBuilder.BuildZExtOrTrunc(inst[0].Reg, source);
		inst.Erase();
	}

	/// G_ANYEXT (G_TRUNC x) -> x
	public bool MatchCombineAnyExtTrunc(MachineInstr inst, out Register source)
	{
		source = .None;
		let dest = inst[0].Reg;
		var from = inst[1].Reg;
		let original = GISel.GetSrcRegIgnoringCopies(from, mMRI);
		if (original.IsValid)
			from = original;
		let truncation = DefOf(from, TargetOpcode.G_TRUNC);
		if (truncation == null)
			return false;
		source = truncation[1].Reg;
		return (mMRI.GetType(source) == mMRI.GetType(dest)) && GISel.CanReplaceReg(dest, source, mMRI);
	}

	// Vectors

	/// The operand of the bitcast that defines the register, or none.
	Register BitcastSource(Register register)
	{
		let cast = DefOf(register, TargetOpcode.G_BITCAST);
		return (cast != null) ? cast[1].Reg : .None;
	}

	/// The definition with two elements of a register or of what its truncation has, or null.
	MachineInstr BuildVectorOfTwo(Register register)
	{
		let def = DefOf(register, TargetOpcode.G_BUILD_VECTOR);
		return ((def != null) && (def.NumOperands == 3)) ? def : null;
	}

	/// Finds vectors that are taken apart and put together again.
	///  G_BUILD_VECTOR_TRUNC (G_BITCAST x), (G_LSHR (G_BITCAST x), size of an element) -> x
	///  G_BUILD_VECTOR (G_TRUNC (G_BITCAST x)), (G_TRUNC (G_LSHR (G_BITCAST x), size of an element)) -> x
	///  G_BUILD_VECTOR (G_TRUNC (G_BITCAST x)), undef -> x
	public bool MatchBuildVectorIdentityFold(MachineInstr inst, out Register source)
	{
		source = .None;
		if (inst.NumOperands != 3)
			return false;
		let type = mMRI.GetType(inst[0].Reg);
		var low = inst[1].Reg, high = inst[2].Reg;
		if (inst.Opcode == TargetOpcode.G_BUILD_VECTOR)
		{
			let lowTruncation = DefOf(low, TargetOpcode.G_TRUNC);
			if (lowTruncation == null)
				return false;
			low = lowTruncation[1].Reg;
			if (DefOf(high, TargetOpcode.G_IMPLICIT_DEF) != null)
			{
				let whole = BitcastSource(low);
				if (whole.IsValid)
				{
					source = whole;
					return mMRI.GetType(source) == type;
				}
			}
			let highTruncation = DefOf(high, TargetOpcode.G_TRUNC);
			if (highTruncation == null)
				return false;
			high = highTruncation[1].Reg;
		}
		let lowSource = BitcastSource(low);
		let shift = DefOf(high, TargetOpcode.G_LSHR);
		if (!lowSource.IsValid || (shift == null) || (BitcastSource(shift[1].Reg) != lowSource))
			return false;
		let amount = GISel.GetIConstantVRegValWithLookThrough(shift[2].Reg, mMRI);
		if (!amount.HasValue || (amount.Value.mValue != (uint64)type.ScalarBits))
			return false;
		source = lowSource;
		return mMRI.GetType(source) == type;
	}

	/// G_TRUNC (G_BITCAST (G_BUILD_VECTOR x, y)) -> x
	public bool MatchTruncBuildVectorFold(MachineInstr inst, out Register source)
	{
		source = .None;
		let vector = BuildVectorOfTwo(BitcastSource(inst[1].Reg));
		if (vector == null)
			return false;
		source = vector[1].Reg;
		return mMRI.GetType(source) == mMRI.GetType(inst[0].Reg);
	}

	/// G_TRUNC (G_LSHR (G_BITCAST (G_BUILD_VECTOR x, y)), size of an element) -> y
	public bool MatchTruncLshrBuildVectorFold(MachineInstr inst, out Register source)
	{
		source = .None;
		let shift = DefOf(inst[1].Reg, TargetOpcode.G_LSHR);
		if (shift == null)
			return false;
		let vector = BuildVectorOfTwo(BitcastSource(shift[1].Reg));
		let amount = GISel.GetIConstantVRegValWithLookThrough(shift[2].Reg, mMRI);
		if ((vector == null) || !amount.HasValue)
			return false;
		source = vector[2].Reg;
		let type = mMRI.GetType(source);
		return (amount.Value.mValue.ZExtValue == (uint64)type.Bits) && (type == mMRI.GetType(inst[0].Reg));
	}

	// Reassociation

	/// Whether loads and stores could no longer have a constant as part of their address if it was added to another one.
	bool ReassociationCanBreakAddressingModePattern(MachineInstr ptrAdd)
	{
		let base_ = ptrAdd[1].Reg;
		let inner = GISel.GetOpcodeDef(TargetOpcode.G_PTR_ADD, base_, mMRI);
		if ((inner == null) || mMRI.HasOneUseNoDebug(base_))
			return false;
		let innerOffset = GISel.GetIConstantVRegVal(inner[2].Reg, mMRI);
		if (!innerOffset.HasValue)
			return false;
		let offset = GISel.GetIConstantVRegVal(ptrAdd[2].Reg, mMRI);
		if (!offset.HasValue)
			return false;
		let combined = (innerOffset.Value + offset.Value).SExtValue;
		let func = ptrAdd.Func;
		let lowering = func.mSubtarget.TargetLowering;
		for (let user in mMRI.UseInstructionsNoDebug(ptrAdd[0].Reg))
		{
			// Conversions may be in between that other rules are going to remove.
			var access = user;
			while ((access.Opcode == TargetOpcode.G_INTTOPTR) || (access.Opcode == TargetOpcode.G_PTRTOINT))
			{
				let converted = access[0].Reg;
				if (!mMRI.HasOneUseNoDebug(converted))
					break;
				access = mMRI.UseInstructionsNoDebug(converted).First;
			}
			if (GInstr.As(access, .GLoadStore) == null)
				continue;
			// Nothing breaks if the offset is not possible now either.
			AddrMode mode = default;
			mode.mHasBaseReg = true;
			mode.mBaseOffset = offset.Value.SExtValue;
			let addressSpace = mMRI.GetType(access[1].Reg).AddressSpace;
			let type = GISel.GetTypeForLLT(access.MemOperands[0].mType, func.mSource.mModule.mContext);
			if (!lowering.IsLegalAddressingMode(func.DataLayout, mode, type, addressSpace))
				continue;
			mode.mBaseOffset = combined;
			if (!lowering.IsLegalAddressingMode(func.DataLayout, mode, type, addressSpace))
				return true;
		}
		return false;
	}

	/// The flags of both additions that stay true for the new ones, if neither wraps.
	static MachineInstr.Flags SharedNoWrapFlags(MachineInstr.Flags shared)
	{
		if ((shared & .NoUWrap) == 0)
			return .None;
		return shared & (MachineInstr.Flags.NoUWrap | .NoUSWrap | .InBounds);
	}

	/// Brings constants together or outwards in additions to a pointer.
	public bool TryReassocPtrAdd(MachineInstr ptrAdd)
	{
		let inner = mMRI.GetVirtualDef(ptrAdd[1].Reg);
		let index = mMRI.GetVirtualDef(ptrAdd[2].Reg);
		return TryFoldConstantsInSubTree(ptrAdd, inner) || TryConstantInnerLHS(ptrAdd, inner) || TryConstantInnerRHS(ptrAdd, index);
	}

	/// G_PTR_ADD (G_PTR_ADD base, C1), C2 -> G_PTR_ADD base, C1 + C2
	bool TryFoldConstantsInSubTree(MachineInstr ptrAdd, MachineInstr inner)
	{
		if (inner.Opcode != TargetOpcode.G_PTR_ADD)
			return false;
		let index = ptrAdd[2].Reg;
		let first = GISel.GetIConstantVRegVal(inner[2].Reg, mMRI);
		if (!first.HasValue)
			return false;
		let second = GISel.GetIConstantVRegVal(index, mMRI);
		if (!second.HasValue || ReassociationCanBreakAddressingModePattern(ptrAdd))
			return false;
		// The sum is in bounds if both are, and then it is not more than the largest object, so the addition does not wrap.
		let shared = ptrAdd.mFlags & inner.mFlags;
		var flags = shared & .NoUWrap;
		if ((shared & .InBounds) != 0)
			flags |= .InBounds | .NoUSWrap;
		let sum = mBuilder.BuildConstant(mMRI.GetType(index), first.Value + second.Value);
		mObserver.ChangingInstr(ptrAdd);
		ptrAdd[1].Reg = inner[1].Reg;
		ptrAdd[2].Reg = sum[0].Reg;
		SetMathFlags(ptrAdd, flags);
		mObserver.ChangedInstr(ptrAdd);
		return true;
	}

	/// G_PTR_ADD (G_PTR_ADD x, C), y -> G_PTR_ADD (G_PTR_ADD x, y), C if the inner one has no other use
	bool TryConstantInnerLHS(MachineInstr ptrAdd, MachineInstr inner)
	{
		if (!mMRI.HasOneUseNoDebug(ptrAdd[1].Reg) || (inner.Opcode != TargetOpcode.G_PTR_ADD))
			return false;
		let offset = GISel.GetIConstantVRegValWithLookThrough(inner[2].Reg, mMRI);
		if (!offset.HasValue || ReassociationCanBreakAddressingModePattern(ptrAdd))
			return false;
		let flags = SharedNoWrapFlags(ptrAdd.mFlags & inner.mFlags);
		// The index may be computed between the two.
		inner.MoveBefore(ptrAdd);
		let index = ptrAdd[2].Reg;
		let constant = mBuilder.BuildConstant(mMRI.GetType(index), offset.Value.mValue);
		mObserver.ChangingInstr(ptrAdd);
		ptrAdd[2].Reg = constant[0].Reg;
		SetMathFlags(ptrAdd, flags);
		mObserver.ChangedInstr(ptrAdd);
		mObserver.ChangingInstr(inner);
		inner[2].Reg = index;
		SetMathFlags(inner, flags);
		mObserver.ChangedInstr(inner);
		return true;
	}

	/// G_PTR_ADD base, (G_ADD x, C) -> G_PTR_ADD (G_PTR_ADD base, x), C
	bool TryConstantInnerRHS(MachineInstr ptrAdd, MachineInstr index)
	{
		if (index.Opcode != TargetOpcode.G_ADD)
			return false;
		if (!GISel.GetIConstantVRegVal(index[2].Reg, mMRI).HasValue || ReassociationCanBreakAddressingModePattern(ptrAdd))
			return false;
		// Without unsigned wrapping, x and C are not negative if the sum is not, so what is in between is in bounds as well.
		var flags = ptrAdd.mFlags & (MachineInstr.Flags.NoUWrap | .NoUSWrap | .InBounds);
		if ((ptrAdd.mFlags & index.mFlags & .NoUWrap) == 0)
			flags = .None;
		let base_ = mBuilder.BuildPtrAdd(mMRI.GetType(ptrAdd[0].Reg), ptrAdd[1].Reg, index[1].Reg, flags);
		mObserver.ChangingInstr(ptrAdd);
		ptrAdd[1].Reg = base_[0].Reg;
		ptrAdd[2].Reg = index[2].Reg;
		SetMathFlags(ptrAdd, flags);
		mObserver.ChangedInstr(ptrAdd);
		return true;
	}

	/// Replaces all flags but those of bundles.
	static void SetMathFlags(MachineInstr inst, MachineInstr.Flags flags)
	{
		let bundle = MachineInstr.Flags.BundledPred | .BundledSucc;
		inst.mFlags = (inst.mFlags & bundle) | flags;
	}

	/// Moves constants outwards in a tree of the same commutative operation.
	public bool TryReassocCommBinOp(MachineInstr inst)
	{
		if (!TryReassocBinOp(inst, inst[1].Reg, inst[2].Reg) && !TryReassocBinOp(inst, inst[2].Reg, inst[1].Reg))
			return false;
		inst.Erase();
		return true;
	}

	bool TryReassocBinOp(MachineInstr inst, Register lhs, Register rhs)
	{
		let opcode = inst.Opcode;
		let inner = mMRI.GetVirtualDef(lhs);
		if (inner.Opcode != opcode)
			return false;
		let innerLHS = inner[1].Reg, innerRHS = inner[2].Reg;
		// Two constants stay as they are: folding them did not work, and moving one out would go on forever.
		if (!GISel.IsConstantOrConstantSplatVector(mMRI.GetVirtualDef(innerRHS), mMRI).HasValue ||
			GISel.IsConstantOrConstantSplatVector(mMRI.GetVirtualDef(innerLHS), mMRI).HasValue)
			return false;
		let type = mMRI.GetType(rhs);
		if (GISel.IsConstantOrConstantSplatVector(mMRI.GetVirtualDef(rhs), mMRI).HasValue)
		{
			// (op (op x, C1), C2) -> (op x, (op C1, C2))
			let constant = mBuilder.BuildInstr(opcode, type, innerRHS, rhs);
			mBuilder.BuildInstr(opcode, inst[0].Reg, innerLHS, constant);
			return true;
		}
		// (op (op x, C1), y) -> (op (op x, y), C1); this is what isReassocProfitable says for every target but AMDGPU and AArch64.
		if (!mMRI.HasOneUseNoDebug(lhs))
			return false;
		let variable = mBuilder.BuildInstr(opcode, type, innerLHS, rhs);
		mBuilder.BuildInstr(opcode, inst[0].Reg, variable, innerRHS);
		return true;
	}

	/// (0 - a) + b -> b - a and a + (0 - b) -> a - b
	public bool TrySimplifyAddToSub(MachineInstr inst)
	{
		for (int i = 1; i <= 2; i++)
		{
			let negation = DefOf(inst[i].Reg, TargetOpcode.G_SUB);
			if ((negation == null) || (GISel.GetIConstantVRegSExtVal(negation[1].Reg, mMRI) != 0))
				continue;
			mBuilder.BuildSub(inst[0].Reg, inst[3 - i].Reg, negation[2].Reg);
			inst.Erase();
			return true;
		}
		return false;
	}
}
