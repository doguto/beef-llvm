// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Stands in for dyn_cast and isa of the instruction classes of llvm/include/llvm/IR/{Instructions,InstrTypes,Operator,IntrinsicInst}.h
// that are plain instructions with an opcode here.
using System;

namespace BeefLLVM.IR;

/// AsX gives the value when it is an X and null otherwise; both accept null. For `using static`.
static class InstCast
{
	[Inline]
	static Instruction WithOpcode(Value value, Opcode opcode)
	{
		let inst = value as Instruction;
		return ((inst != null) && (inst.mOpcode == opcode)) ? inst : null;
	}

	/// Instructions and constant expressions with an opcode.
	[Inline]
	static User OperatorWith(Value value, Opcode opcode)
	{
		let user = value as User;
		return ((user != null) && (user.AnyOpcode == opcode)) ? user : null;
	}

	public static MemoryInst AsLoadInst(Value value) => (MemoryInst)WithOpcode(value, .Load);
	public static bool IsLoadInst(Value value) => WithOpcode(value, .Load) != null;

	public static MemoryInst AsStoreInst(Value value) => (MemoryInst)WithOpcode(value, .Store);
	public static bool IsStoreInst(Value value) => WithOpcode(value, .Store) != null;

	public static CmpInst AsICmpInst(Value value) => (CmpInst)WithOpcode(value, .ICmp);
	public static bool IsICmpInst(Value value) => WithOpcode(value, .ICmp) != null;

	public static CmpInst AsFCmpInst(Value value) => (CmpInst)WithOpcode(value, .FCmp);
	public static bool IsFCmpInst(Value value) => WithOpcode(value, .FCmp) != null;

	public static ValueIndexInst AsExtractValueInst(Value value) => (ValueIndexInst)WithOpcode(value, .ExtractValue);
	public static bool IsExtractValueInst(Value value) => WithOpcode(value, .ExtractValue) != null;

	public static ValueIndexInst AsInsertValueInst(Value value) => (ValueIndexInst)WithOpcode(value, .InsertValue);
	public static bool IsInsertValueInst(Value value) => WithOpcode(value, .InsertValue) != null;

	public static MemoryInst AsAtomicRMWInst(Value value) => (MemoryInst)WithOpcode(value, .AtomicRMW);
	public static bool IsAtomicRMWInst(Value value) => WithOpcode(value, .AtomicRMW) != null;

	public static MemoryInst AsAtomicCmpXchgInst(Value value) => (MemoryInst)WithOpcode(value, .AtomicCmpXchg);
	public static bool IsAtomicCmpXchgInst(Value value) => WithOpcode(value, .AtomicCmpXchg) != null;

	public static CallBase AsCallInst(Value value) => (CallBase)WithOpcode(value, .Call);
	public static bool IsCallInst(Value value) => WithOpcode(value, .Call) != null;

	public static CallBase AsInvokeInst(Value value) => (CallBase)WithOpcode(value, .Invoke);
	public static bool IsInvokeInst(Value value) => WithOpcode(value, .Invoke) != null;

	public static CallBase AsCallBrInst(Value value) => (CallBase)WithOpcode(value, .CallBr);
	public static bool IsCallBrInst(Value value) => WithOpcode(value, .CallBr) != null;

	public static Instruction AsSelectInst(Value value) => WithOpcode(value, .Select);
	public static bool IsSelectInst(Value value) => WithOpcode(value, .Select) != null;

	public static Instruction AsFreezeInst(Value value) => WithOpcode(value, .Freeze);
	public static bool IsFreezeInst(Value value) => WithOpcode(value, .Freeze) != null;

	public static Instruction AsExtractElementInst(Value value) => WithOpcode(value, .ExtractElement);
	public static bool IsExtractElementInst(Value value) => WithOpcode(value, .ExtractElement) != null;

	public static Instruction AsInsertElementInst(Value value) => WithOpcode(value, .InsertElement);
	public static bool IsInsertElementInst(Value value) => WithOpcode(value, .InsertElement) != null;

	public static Instruction AsFenceInst(Value value) => WithOpcode(value, .Fence);
	public static bool IsFenceInst(Value value) => WithOpcode(value, .Fence) != null;

	public static Instruction AsVAArgInst(Value value) => WithOpcode(value, .VAArg);
	public static bool IsVAArgInst(Value value) => WithOpcode(value, .VAArg) != null;

	public static Instruction AsTruncInst(Value value) => WithOpcode(value, .Trunc);
	public static bool IsTruncInst(Value value) => WithOpcode(value, .Trunc) != null;

	public static Instruction AsZExtInst(Value value) => WithOpcode(value, .ZExt);
	public static bool IsZExtInst(Value value) => WithOpcode(value, .ZExt) != null;

	public static Instruction AsSExtInst(Value value) => WithOpcode(value, .SExt);
	public static bool IsSExtInst(Value value) => WithOpcode(value, .SExt) != null;

	public static Instruction AsFPTruncInst(Value value) => WithOpcode(value, .FPTrunc);
	public static bool IsFPTruncInst(Value value) => WithOpcode(value, .FPTrunc) != null;

	public static Instruction AsFPExtInst(Value value) => WithOpcode(value, .FPExt);
	public static bool IsFPExtInst(Value value) => WithOpcode(value, .FPExt) != null;

	public static Instruction AsUIToFPInst(Value value) => WithOpcode(value, .UIToFP);
	public static bool IsUIToFPInst(Value value) => WithOpcode(value, .UIToFP) != null;

	public static Instruction AsSIToFPInst(Value value) => WithOpcode(value, .SIToFP);
	public static bool IsSIToFPInst(Value value) => WithOpcode(value, .SIToFP) != null;

	public static Instruction AsFPToUIInst(Value value) => WithOpcode(value, .FPToUI);
	public static bool IsFPToUIInst(Value value) => WithOpcode(value, .FPToUI) != null;

	public static Instruction AsFPToSIInst(Value value) => WithOpcode(value, .FPToSI);
	public static bool IsFPToSIInst(Value value) => WithOpcode(value, .FPToSI) != null;

	public static Instruction AsIntToPtrInst(Value value) => WithOpcode(value, .IntToPtr);
	public static bool IsIntToPtrInst(Value value) => WithOpcode(value, .IntToPtr) != null;

	public static Instruction AsPtrToIntInst(Value value) => WithOpcode(value, .PtrToInt);
	public static bool IsPtrToIntInst(Value value) => WithOpcode(value, .PtrToInt) != null;

	public static Instruction AsPtrToAddrInst(Value value) => WithOpcode(value, .PtrToAddr);
	public static bool IsPtrToAddrInst(Value value) => WithOpcode(value, .PtrToAddr) != null;

	public static Instruction AsBitCastInst(Value value) => WithOpcode(value, .BitCast);
	public static bool IsBitCastInst(Value value) => WithOpcode(value, .BitCast) != null;

	public static Instruction AsAddrSpaceCastInst(Value value) => WithOpcode(value, .AddrSpaceCast);
	public static bool IsAddrSpaceCastInst(Value value) => WithOpcode(value, .AddrSpaceCast) != null;

	public static Instruction AsBranchInst(Value value) => WithOpcode(value, .Br);
	public static bool IsBranchInst(Value value) => WithOpcode(value, .Br) != null;

	public static Instruction AsSwitchInst(Value value) => WithOpcode(value, .Switch);
	public static bool IsSwitchInst(Value value) => WithOpcode(value, .Switch) != null;

	public static Instruction AsIndirectBrInst(Value value) => WithOpcode(value, .IndirectBr);
	public static bool IsIndirectBrInst(Value value) => WithOpcode(value, .IndirectBr) != null;

	public static Instruction AsReturnInst(Value value) => WithOpcode(value, .Ret);
	public static bool IsReturnInst(Value value) => WithOpcode(value, .Ret) != null;

	public static Instruction AsUnreachableInst(Value value) => WithOpcode(value, .Unreachable);
	public static bool IsUnreachableInst(Value value) => WithOpcode(value, .Unreachable) != null;

	public static Instruction AsResumeInst(Value value) => WithOpcode(value, .Resume);
	public static bool IsResumeInst(Value value) => WithOpcode(value, .Resume) != null;

	public static Instruction AsCatchPadInst(Value value) => WithOpcode(value, .CatchPad);
	public static bool IsCatchPadInst(Value value) => WithOpcode(value, .CatchPad) != null;

	public static Instruction AsCleanupPadInst(Value value) => WithOpcode(value, .CleanupPad);
	public static bool IsCleanupPadInst(Value value) => WithOpcode(value, .CleanupPad) != null;

	public static Instruction AsCatchReturnInst(Value value) => WithOpcode(value, .CatchRet);
	public static bool IsCatchReturnInst(Value value) => WithOpcode(value, .CatchRet) != null;

	public static Instruction AsCleanupReturnInst(Value value) => WithOpcode(value, .CleanupRet);
	public static bool IsCleanupReturnInst(Value value) => WithOpcode(value, .CleanupRet) != null;

	public static User AsGEPOperator(Value value) => OperatorWith(value, .GetElementPtr);
	public static bool IsGEPOperator(Value value) => OperatorWith(value, .GetElementPtr) != null;

	public static User AsAddOperator(Value value) => OperatorWith(value, .Add);
	public static bool IsAddOperator(Value value) => OperatorWith(value, .Add) != null;

	public static User AsSubOperator(Value value) => OperatorWith(value, .Sub);
	public static bool IsSubOperator(Value value) => OperatorWith(value, .Sub) != null;

	public static User AsMulOperator(Value value) => OperatorWith(value, .Mul);
	public static bool IsMulOperator(Value value) => OperatorWith(value, .Mul) != null;

	public static User AsShlOperator(Value value) => OperatorWith(value, .Shl);
	public static bool IsShlOperator(Value value) => OperatorWith(value, .Shl) != null;

	public static User AsLShrOperator(Value value) => OperatorWith(value, .LShr);
	public static bool IsLShrOperator(Value value) => OperatorWith(value, .LShr) != null;

	public static User AsAShrOperator(Value value) => OperatorWith(value, .AShr);
	public static bool IsAShrOperator(Value value) => OperatorWith(value, .AShr) != null;

	public static User AsZExtOperator(Value value) => OperatorWith(value, .ZExt);
	public static bool IsZExtOperator(Value value) => OperatorWith(value, .ZExt) != null;

	public static User AsPtrToIntOperator(Value value) => OperatorWith(value, .PtrToInt);
	public static bool IsPtrToIntOperator(Value value) => OperatorWith(value, .PtrToInt) != null;

	public static User AsPtrToAddrOperator(Value value) => OperatorWith(value, .PtrToAddr);
	public static bool IsPtrToAddrOperator(Value value) => OperatorWith(value, .PtrToAddr) != null;

	public static User AsBitCastOperator(Value value) => OperatorWith(value, .BitCast);
	public static bool IsBitCastOperator(Value value) => OperatorWith(value, .BitCast) != null;

	public static User AsAddrSpaceCastOperator(Value value) => OperatorWith(value, .AddrSpaceCast);
	public static bool IsAddrSpaceCastOperator(Value value) => OperatorWith(value, .AddrSpaceCast) != null;

	public static Instruction AsBinaryOperator(Value value)
	{
		let inst = value as Instruction;
		return ((inst != null) && (inst.mOpcode.IsBinaryOp)) ? inst : null;
	}

	public static bool IsBinaryOperator(Value value) => AsBinaryOperator(value) != null;

	public static Instruction AsUnaryOperator(Value value)
	{
		let inst = value as Instruction;
		return ((inst != null) && (inst.mOpcode == .FNeg)) ? inst : null;
	}

	public static bool IsUnaryOperator(Value value) => AsUnaryOperator(value) != null;

	public static Instruction AsUnaryInstruction(Value value)
	{
		let inst = value as Instruction;
		return ((inst != null) && (inst.mOpcode.IsCast || (inst.mOpcode == .Load) || (inst.mOpcode == .Alloca) || (inst.mOpcode == .FNeg) || (inst.mOpcode == .Freeze) || (inst.mOpcode == .VAArg) || (inst.mOpcode == .ExtractValue))) ? inst : null;
	}

	public static bool IsUnaryInstruction(Value value) => AsUnaryInstruction(value) != null;

	public static Instruction AsCastInst(Value value)
	{
		let inst = value as Instruction;
		return ((inst != null) && (inst.mOpcode.IsCast)) ? inst : null;
	}

	public static bool IsCastInst(Value value) => AsCastInst(value) != null;

	public static Instruction AsPossiblyDisjointInst(Value value)
	{
		let inst = value as Instruction;
		return ((inst != null) && (inst.mOpcode == .Or)) ? inst : null;
	}

	public static bool IsPossiblyDisjointInst(Value value) => AsPossiblyDisjointInst(value) != null;

	public static Instruction AsPossiblyNonNegInst(Value value)
	{
		let inst = value as Instruction;
		return ((inst != null) && (inst.mOpcode.CanBeNonNeg)) ? inst : null;
	}

	public static bool IsPossiblyNonNegInst(Value value) => AsPossiblyNonNegInst(value) != null;

	public static Instruction AsFuncletPadInst(Value value)
	{
		let inst = value as Instruction;
		return ((inst != null) && ((inst.mOpcode == .CatchPad) || (inst.mOpcode == .CleanupPad))) ? inst : null;
	}

	public static bool IsFuncletPadInst(Value value) => AsFuncletPadInst(value) != null;

	public static User AsOverflowingBinaryOperator(Value value)
	{
		let user = value as User;
		return ((user != null) && (user.AnyOpcode.CanWrap && (user.AnyOpcode != .Trunc))) ? user : null;
	}

	public static bool IsOverflowingBinaryOperator(Value value) => AsOverflowingBinaryOperator(value) != null;

	public static User AsPossiblyExactOperator(Value value)
	{
		let user = value as User;
		return ((user != null) && (user.AnyOpcode.CanBeExact)) ? user : null;
	}

	public static bool IsPossiblyExactOperator(Value value) => AsPossiblyExactOperator(value) != null;

	public static User AsFPMathOperator(Value value)
	{
		let user = value as User;
		return ((user != null) && (user.IsFPMathOperation)) ? user : null;
	}

	public static bool IsFPMathOperator(Value value) => AsFPMathOperator(value) != null;

	public static User AsOperator(Value value)
	{
		let user = value as User;
		return ((user != null) && (user.OperatorOpcode.HasValue)) ? user : null;
	}

	public static bool IsOperator(Value value) => AsOperator(value) != null;

	public static CallBase AsIntrinsicInst(Value value)
	{
		let call = value as CallBase;
		if (call == null)
			return null;
		let id = call.IntrinsicID;
		return (id != .None) ? call : null;
	}

	public static bool IsIntrinsicInst(Value value) => AsIntrinsicInst(value) != null;

	public static CallBase AsAssumeInst(Value value)
	{
		let call = value as CallBase;
		if (call == null)
			return null;
		let id = call.IntrinsicID;
		return ((id == .Assume)) ? call : null;
	}

	public static bool IsAssumeInst(Value value) => AsAssumeInst(value) != null;

	public static CallBase AsMinMaxIntrinsic(Value value)
	{
		let call = value as CallBase;
		if (call == null)
			return null;
		let id = call.IntrinsicID;
		return ((id == .Smax) || (id == .Smin) || (id == .Umax) || (id == .Umin)) ? call : null;
	}

	public static bool IsMinMaxIntrinsic(Value value) => AsMinMaxIntrinsic(value) != null;

	public static CallBase AsWithOverflowInst(Value value)
	{
		let call = value as CallBase;
		if (call == null)
			return null;
		let id = call.IntrinsicID;
		return ((id == .SaddWithOverflow) || (id == .SsubWithOverflow) || (id == .SmulWithOverflow) || (id == .UaddWithOverflow) || (id == .UsubWithOverflow) || (id == .UmulWithOverflow)) ? call : null;
	}

	public static bool IsWithOverflowInst(Value value) => AsWithOverflowInst(value) != null;

	public static CallBase AsSaturatingInst(Value value)
	{
		let call = value as CallBase;
		if (call == null)
			return null;
		let id = call.IntrinsicID;
		return ((id == .SaddSat) || (id == .SsubSat) || (id == .UaddSat) || (id == .UsubSat)) ? call : null;
	}

	public static bool IsSaturatingInst(Value value) => AsSaturatingInst(value) != null;

	public static CallBase AsMemSetInst(Value value)
	{
		let call = value as CallBase;
		if (call == null)
			return null;
		let id = call.IntrinsicID;
		return ((id == .Memset) || (id == .MemsetInline)) ? call : null;
	}

	public static bool IsMemSetInst(Value value) => AsMemSetInst(value) != null;

	public static CallBase AsMemCpyInst(Value value)
	{
		let call = value as CallBase;
		if (call == null)
			return null;
		let id = call.IntrinsicID;
		return ((id == .Memcpy) || (id == .MemcpyInline)) ? call : null;
	}

	public static bool IsMemCpyInst(Value value) => AsMemCpyInst(value) != null;

	public static CallBase AsMemMoveInst(Value value)
	{
		let call = value as CallBase;
		if (call == null)
			return null;
		let id = call.IntrinsicID;
		return ((id == .Memmove)) ? call : null;
	}

	public static bool IsMemMoveInst(Value value) => AsMemMoveInst(value) != null;

	public static CallBase AsMemTransferInst(Value value)
	{
		let call = value as CallBase;
		if (call == null)
			return null;
		let id = call.IntrinsicID;
		return ((id == .Memcpy) || (id == .MemcpyInline) || (id == .Memmove)) ? call : null;
	}

	public static bool IsMemTransferInst(Value value) => AsMemTransferInst(value) != null;

	public static CallBase AsMemIntrinsic(Value value)
	{
		let call = value as CallBase;
		if (call == null)
			return null;
		let id = call.IntrinsicID;
		return ((id == .Memcpy) || (id == .MemcpyInline) || (id == .Memmove) || (id == .Memset) || (id == .MemsetInline)) ? call : null;
	}

	public static bool IsMemIntrinsic(Value value) => AsMemIntrinsic(value) != null;

	public static CallBase AsGCRelocateInst(Value value)
	{
		let call = value as CallBase;
		if (call == null)
			return null;
		let id = call.IntrinsicID;
		return ((id == .ExperimentalGcRelocate)) ? call : null;
	}

	public static bool IsGCRelocateInst(Value value) => AsGCRelocateInst(value) != null;

	public static CallBase AsLifetimeIntrinsic(Value value)
	{
		let call = value as CallBase;
		if (call == null)
			return null;
		let id = call.IntrinsicID;
		return ((id == .LifetimeStart) || (id == .LifetimeEnd)) ? call : null;
	}

	public static bool IsLifetimeIntrinsic(Value value) => AsLifetimeIntrinsic(value) != null;

	public static CallBase AsConstrainedFPIntrinsic(Value value)
	{
		let call = value as CallBase;
		if (call == null)
			return null;
		return call.IntrinsicBase.StartsWith("llvm.experimental.constrained.") ? call : null;
	}

	public static bool IsConstrainedFPIntrinsic(Value value) => AsConstrainedFPIntrinsic(value) != null;

	/// Division or remainder, which needs a divisor other than zero.
	public static bool IsDivRem(Value value) => (value is Instruction) && ((Instruction)value).mOpcode.IsIntDivRem;

	public static GlobalIndirect AsGlobalAlias(Value value)
	{
		let indirect = value as GlobalIndirect;
		return ((indirect != null) && !indirect.mIsIFunc) ? indirect : null;
	}

	public static bool IsGlobalAlias(Value value) => AsGlobalAlias(value) != null;

	/// The elements have a type and values that upstream stores as plain data.
	static bool HasDataElements(Constant value)
	{
		let type = value.mType.IsVector ? value.mType.ElementType : value.mType.IsArray ? value.mType.ElementType : null;
		if (type == null)
			return false;
		if (type.IsInteger ? !((type.BitWidth == 8) || (type.BitWidth == 16) || (type.BitWidth == 32) || (type.BitWidth == 64))
			: !((type.mKind == .Half) || (type.mKind == .BFloat) || (type.mKind == .Float) || (type.mKind == .Double)))
			return false;
		for (let operand in value.Operands)
		{
			if (!(operand is ConstantInt) && !(operand is ConstantFP))
				return false;
		}
		return true;
	}

	/// A constant vector or array of numbers. Arrays and vectors of zeros are of another class.
	public static Constant AsConstantDataSequential(Value value)
	{
		let constant = value as Constant;
		if (constant is ConstantString)
			return constant;
		return (((constant is ConstantAggregate) || (constant is ConstantSplat)) && !constant.mType.IsScalableVector && HasDataElements(constant)) ? constant : null;
	}

	public static bool IsConstantDataSequential(Value value) => AsConstantDataSequential(value) != null;
	public static Constant AsConstantDataVector(Value value) => value.mType.IsVector ? AsConstantDataSequential(value) : null;
	public static bool IsConstantDataVector(Value value) => AsConstantDataVector(value) != null;
	public static Constant AsConstantDataArray(Value value) => value.mType.IsArray ? AsConstantDataSequential(value) : null;
	public static bool IsConstantDataArray(Value value) => AsConstantDataArray(value) != null;

	/// A constant fixed vector with elements that are not all plain numbers.
	public static Constant AsConstantVector(Value value)
	{
		let constant = value as Constant;
		return (((constant is ConstantAggregate) || (constant is ConstantSplat)) && constant.mType.IsFixedVector && !HasDataElements(constant)) ? constant : null;
	}

	public static bool IsConstantVector(Value value) => AsConstantVector(value) != null;
}
