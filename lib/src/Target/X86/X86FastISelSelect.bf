// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FastISel.cpp: selection of instructions other than calls, and getX86ConditionCode of X86InstrInfo.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86FastISel
{
	/// Selects an instruction for which the way of all targets did not work.
	protected override bool FastSelectInstruction(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Load: return SelectLoad((MemoryInst)inst);
		case .Store: return SelectStore((MemoryInst)inst);
		case .Ret: return SelectRet(inst);
		case .ICmp, .FCmp: return SelectCmp((CmpInst)inst);
		case .ZExt: return SelectZExt(inst);
		case .SExt: return SelectSExt(inst);
		case .Br: return SelectBranch(inst);
		case .LShr, .AShr, .Shl: return SelectShift(inst);
		case .SDiv, .UDiv, .SRem, .URem: return SelectDivRem(inst);
		case .Select: return SelectSelect(inst);
		case .Trunc: return SelectTrunc(inst);
		case .FPExt: return SelectFPExt(inst);
		case .FPTrunc: return SelectFPTrunc(inst);
		case .SIToFP: return SelectIntToFP(inst, true);
		case .UIToFP: return SelectIntToFP(inst, false);
		case .IntToPtr, .PtrToInt:
			let sourceVT = mTLI.GetValueType(mDL, ((Value)inst.GetOperand(0)).mType);
			let resultVT = mTLI.GetValueType(mDL, inst.mType);
			if (resultVT.Bits > sourceVT.Bits)
				return SelectZExt(inst);
			return (resultVT.Bits < sourceVT.Bits) ? SelectTrunc(inst) : SelectAsOperand(inst);
		case .BitCast: return SelectVectorBitCast(inst);
		default: return false;
		}
	}

	bool IsSwiftError(Value pointer) => mTLI.SupportSwiftError && (((pointer is Argument) && ((Argument)pointer).HasAttribute(.SwiftError)) ||
		((pointer is AllocaInst) && ((AllocaInst)pointer).mSwiftError));

	bool SelectLoad(MemoryInst load)
	{
		if (load.IsAtomic || IsSwiftError(load.Pointer))
			return false;
		if (!IsTypeLegal(load.mType, let type, true))
			return false;
		var address = X86AddressMode();
		if (!SelectAddress(load.Pointer, ref address))
			return false;
		if (!EmitLoad(type, ref address, CreateMemOperandFor(load), let result, load.mAlign))
			return false;
		UpdateValueMap(load, result);
		return true;
	}

	bool SelectStore(MemoryInst store)
	{
		let value = (Value)store.GetOperand(0);
		if (store.IsAtomic || IsSwiftError(store.Pointer))
			return false;
		if (!IsTypeLegal(value.mType, let type, true))
			return false;
		let isAligned = store.mAlign >= mDL.ABIAlign(value.mType);
		var address = X86AddressMode();
		return SelectAddress(store.Pointer, ref address) && EmitStore(type, value, ref address, CreateMemOperandFor(store), isAligned);
	}

	// Comparisons

	/// The condition code for a predicate and whether the operands have to be swapped. There is none for OEQ and UNE, which need two.
	public static (int code, bool swaps) GetX86ConditionCode(CmpPredicate predicate)
	{
		switch (predicate)
		{
		case .UEQ, .IEQ: return (X86.COND_E, false);
		case .ONE, .INE: return (X86.COND_NE, false);
		case .OLT: return (X86.COND_A, true);
		case .OGT, .IUGT: return (X86.COND_A, false);
		case .OLE: return (X86.COND_AE, true);
		case .OGE, .IUGE: return (X86.COND_AE, false);
		case .UGT: return (X86.COND_B, true);
		case .ULT, .IULT: return (X86.COND_B, false);
		case .UGE: return (X86.COND_BE, true);
		case .ULE, .IULE: return (X86.COND_BE, false);
		case .UNO: return (X86.COND_P, false);
		case .ORD: return (X86.COND_NP, false);
		case .ISGT: return (X86.COND_G, false);
		case .ISGE: return (X86.COND_GE, false);
		case .ISLT: return (X86.COND_L, false);
		case .ISLE: return (X86.COND_LE, false);
		default: return (X86.COND_INVALID, false);
		}
	}

	/// The same for the immediate of comparisons of SSE. More than 7 needs AVX.
	static (int code, bool swaps) GetSSEConditionCode(CmpPredicate predicate)
	{
		switch (predicate)
		{
		case .OEQ: return (0, false);
		case .OGT: return (1, true);
		case .OLT: return (1, false);
		case .OGE: return (2, true);
		case .OLE: return (2, false);
		case .UNO: return (3, false);
		case .UNE: return (4, false);
		case .ULE: return (5, true);
		case .UGE: return (5, false);
		case .ULT: return (6, true);
		case .UGT: return (6, false);
		case .ORD: return (7, false);
		case .UEQ: return (8, false);
		case .ONE: return (12, false);
		default: Runtime.FatalError("unexpected predicate");
		}
	}

	int CompareOpcode(MVT type)
	{
		switch (type)
		{
		case MVT.i8: return X86.CMP8rr;
		case MVT.i16: return X86.CMP16rr;
		case MVT.i32: return X86.CMP32rr;
		case MVT.i64: return X86.CMP64rr;
		case MVT.f32: return mSubtarget.HasAVX512 ? X86.VUCOMISSZrr : (mSubtarget.HasAVX ? X86.VUCOMISSrr : (mSubtarget.HasSSE1 ? X86.UCOMISSrr : 0));
		case MVT.f64: return mSubtarget.HasAVX512 ? X86.VUCOMISDZrr : (mSubtarget.HasAVX ? X86.VUCOMISDrr : (mSubtarget.HasSSE2 ? X86.UCOMISDrr : 0));
		default: return 0;
		}
	}

	static int CompareImmediateOpcode(MVT type, ConstantInt right)
	{
		switch (type)
		{
		case MVT.i8: return X86.CMP8ri;
		case MVT.i16: return X86.CMP16ri;
		case MVT.i32: return X86.CMP32ri;
		case MVT.i64: return MathExtras.IsIntN(32, right.SExtValue) ? X86.CMP64ri32 : 0;
		default: return 0;
		}
	}

	bool EmitCompare(Value left, Value right, EVT type, MDNode debugLoc)
	{
		let op0 = GetRegForValue(left);
		if (!op0.IsValid)
			return false;
		let other = (right is ConstantPointerNull) ? Context.GetInt(mDL.GetIntPtrType(left.mType), 0) : right;
		if (!type.IsSimple)
			return false;
		if (let constant = other as ConstantInt)
		{
			let opcode = CompareImmediateOpcode(type.Simple, constant);
			if (opcode != 0)
			{
				Build(opcode, debugLoc).Use(op0).Imm(constant.SExtValue);
				return true;
			}
		}
		let opcode = CompareOpcode(type.Simple);
		if (opcode == 0)
			return false;
		let op1 = GetRegForValue(other);
		if (!op1.IsValid)
			return false;
		Build(opcode, debugLoc).Use(op0).Use(op1);
		return true;
	}

	/// A comparison with itself that an optimization has changed to one with zero needs no zero.
	static void SimplifyOperands(CmpPredicate predicate, Value left, ref Value right)
	{
		if (((predicate == .ORD) || (predicate == .UNO)) && (right is ConstantFP) && ((ConstantFP)right).IsNullValue)
			right = left;
	}

	int SetCCOpcode => (mSubtarget.HasZU && !mSubtarget.PreferLegacySetCC) ? X86.SETZUCCr : X86.SETCCr;

	bool SelectCmp(CmpInst compare)
	{
		var left = (Value)compare.GetOperand(0), right = (Value)compare.GetOperand(1);
		if (!IsTypeLegal(left.mType, let type) || type.IsVector)
			return false;
		let predicate = OptimizeCmpPredicate(compare);
		if (predicate == .FFalse)
		{
			let zero = CreateResultReg(GetClass(X86RegClass.GR32));
			Build(X86.MOV32r0).Def(zero);
			return Finish(compare, FastEmitExtractSubReg(MVT.i8, zero, X86.sub_8bit));
		}
		if (predicate == .FTrue)
		{
			let one = CreateResultReg(GetClass(X86RegClass.GR8));
			Build(X86.MOV8ri).Def(one).Imm(1);
			return Finish(compare, one);
		}
		SimplifyOperands(predicate, left, ref right);
		let result = CreateResultReg(GetClass(X86RegClass.GR8));
		// These need two flags.
		if ((predicate == .OEQ) || (predicate == .UNE))
		{
			if (!EmitCompare(left, right, type, compare.DebugLoc))
				return false;
			let isEqual = predicate == .OEQ;
			let first = CreateResultReg(GetClass(X86RegClass.GR8)), second = CreateResultReg(GetClass(X86RegClass.GR8));
			Build(SetCCOpcode).Def(first).Imm(isEqual ? X86.COND_E : X86.COND_NE);
			Build(SetCCOpcode).Def(second).Imm(isEqual ? X86.COND_NP : X86.COND_P);
			Build(isEqual ? X86.AND8rr : X86.OR8rr).Def(result).Use(first).Use(second);
			UpdateValueMap(compare, result);
			return true;
		}
		let (code, swaps) = GetX86ConditionCode(predicate);
		if (swaps)
			Swap!(left, right);
		if (!EmitCompare(left, right, type, compare.DebugLoc))
			return false;
		Build(SetCCOpcode).Def(result).Imm(code);
		UpdateValueMap(compare, result);
		return true;
	}

	/// Whether the condition is the overflow flag of an intrinsic whose code comes directly before inst, so that the flags are still there.
	bool FoldOverflowIntrinsic(ref int code, Instruction inst, Value condition)
	{
		let extract = condition as ValueIndexInst;
		if ((extract == null) || (extract.mOpcode != .ExtractValue))
			return false;
		let call = extract.GetOperand(0) as CallBase;
		if ((call == null) || (call.IntrinsicID == .None))
			return false;
		int found;
		switch (call.IntrinsicID)
		{
		case .SaddWithOverflow, .SsubWithOverflow, .SmulWithOverflow, .UmulWithOverflow: found = X86.COND_O;
		case .UaddWithOverflow, .UsubWithOverflow: found = X86.COND_B;
		default: return false;
		}
		if (!IsTypeLegal(call.mType.mContained[0], let type) || ((type != MVT.i32) && (type != MVT.i64)) || (call.mParent != inst.mParent))
			return false;
		// Only extractions of the results may come between them.
		for (var between = inst.mPrev; between != call; between = between.mPrev)
		{
			if ((between == null) || (between.mOpcode != .ExtractValue) || (between.GetOperand(0) != call))
				return false;
		}
		// Code for PHI nodes and constants could change the flags.
		if (inst.IsTerminator)
		{
			for (int i < inst.NumSuccessors)
			{
				if (inst.GetSuccessor(i).mFirst is PHINode)
					return false;
			}
		}
		for (int i < inst.NumOperands)
		{
			if (inst.GetOperand(i) is Constant)
				return false;
		}
		code = found;
		return true;
	}

	/// Gets a condition into a register for a test. Only its lowest bit counts.
	Register GetConditionReg(Value condition)
	{
		let register = GetRegForValue(condition);
		if (!register.IsValid || (mMRI.GetClass(register) != GetClass(X86RegClass.VK1)))
			return register;
		// Mask registers cannot be tested.
		return FastEmitExtractSubReg(MVT.i8, EmitCopy(GetClass(X86RegClass.GR32), register), X86.sub_8bit);
	}

	bool SelectBranch(Instruction branch)
	{
		var ifTrue = mFuncInfo.GetBlock(branch.GetSuccessor(0)), ifFalse = mFuncInfo.GetBlock(branch.GetSuccessor(1));
		let condition = (Value)branch.GetOperand(0);
		int code = 0;
		// Comparisons in other blocks may have operands without registers.
		if (let compare = condition as CmpInst)
		{
			if (compare.HasOneUse && (compare.mParent == branch.mParent))
			{
				var left = (Value)compare.GetOperand(0), right = (Value)compare.GetOperand(1);
				let type = mTLI.GetValueType(mDL, left.mType);
				var predicate = OptimizeCmpPredicate(compare);
				if ((predicate == .FFalse) || (predicate == .FTrue))
				{
					FastEmitBranch((predicate == .FTrue) ? ifTrue : ifFalse, mDebugLoc);
					return true;
				}
				SimplifyOperands(predicate, left, ref right);
				if (mFuncInfo.mBlock.IsLayoutSuccessor(ifTrue))
				{
					Swap!(ifTrue, ifFalse);
					predicate = predicate.Inverse;
				}
				// These need two flags, and so two branches to the same block.
				let needsParity = (predicate == .OEQ) || (predicate == .UNE);
				if (predicate == .OEQ)
					Swap!(ifTrue, ifFalse);
				if (needsParity)
					predicate = .ONE;
				let (compareCode, swaps) = GetX86ConditionCode(predicate);
				if (swaps)
					Swap!(left, right);
				if (!EmitCompare(left, right, type, compare.DebugLoc))
					return false;
				Build(X86.JCC_1).Block(ifTrue).Imm(compareCode);
				if (needsParity)
					Build(X86.JCC_1).Block(ifTrue).Imm(X86.COND_P);
				FinishCondBranch(branch.mParent, ifTrue, ifFalse);
				return true;
			}
		}
		else if ((condition is Instruction) && (((Instruction)condition).mOpcode == .Trunc))
		{
			// This is what frontends make for booleans.
			let trunc = (Instruction)condition;
			if (trunc.HasOneUse && (trunc.mParent == branch.mParent) && IsTypeLegal(((Value)trunc.GetOperand(0)).mType, let type))
			{
				int opcode = 0;
				switch (type)
				{
				case MVT.i8: opcode = X86.TEST8ri;
				case MVT.i16: opcode = X86.TEST16ri;
				case MVT.i32: opcode = X86.TEST32ri;
				case MVT.i64: opcode = X86.TEST64ri32;
				default:
				}
				if (opcode != 0)
				{
					let source = GetRegForValue(trunc.GetOperand(0));
					if (!source.IsValid)
						return false;
					Build(opcode).Use(source).Imm(1);
					code = X86.COND_NE;
					if (mFuncInfo.mBlock.IsLayoutSuccessor(ifTrue))
					{
						Swap!(ifTrue, ifFalse);
						code = X86.COND_E;
					}
					Build(X86.JCC_1).Block(ifTrue).Imm(code);
					FinishCondBranch(branch.mParent, ifTrue, ifFalse);
					return true;
				}
			}
		}
		else if (FoldOverflowIntrinsic(ref code, branch, condition))
		{
			// Without a request for its result, the intrinsic could vanish.
			if (!GetRegForValue(condition).IsValid)
				return false;
			Build(X86.JCC_1).Block(ifTrue).Imm(code);
			FinishCondBranch(branch.mParent, ifTrue, ifFalse);
			return true;
		}
		let register = GetConditionReg(condition);
		if (!register.IsValid)
			return false;
		Build(X86.TEST8ri).Use(register).Imm(1);
		Build(X86.JCC_1).Block(ifTrue).Imm(X86.COND_NE);
		FinishCondBranch(branch.mParent, ifTrue, ifFalse);
		return true;
	}

	// Integers

	bool SelectZExt(Instruction inst)
	{
		let resultVT = mTLI.GetValueType(mDL, inst.mType);
		if (!mTLI.IsTypeLegal(resultVT))
			return false;
		var result = GetRegForValue(inst.GetOperand(0));
		if (!result.IsValid)
			return false;
		var sourceVT = mTLI.GetValueType(mDL, ((Value)inst.GetOperand(0)).mType).Simple;
		if (sourceVT == MVT.i1)
		{
			result = FastEmitZExtFromI1(MVT.i8, result);
			if (!result.IsValid)
				return false;
			sourceVT = MVT.i8;
		}
		if (resultVT == MVT.i64)
		{
			int opcode;
			switch (sourceVT)
			{
			case MVT.i8: opcode = X86.MOVZX32rr8;
			case MVT.i16: opcode = X86.MOVZX32rr16;
			case MVT.i32: opcode = X86.MOV32rr;
			default: Runtime.FatalError("unexpected source type of zext to i64");
			}
			let low = CreateResultReg(GetClass(X86RegClass.GR32));
			Build(opcode).Def(low).Use(result);
			result = CreateResultReg(GetClass(X86RegClass.GR64));
			Build(TargetOpcode.SUBREG_TO_REG).Def(result).Imm(0).Use(low).Imm(X86.sub_32bit);
		}
		else if (resultVT == MVT.i16)
			result = ExtendToI16(X86.MOVZX32rr8, result);
		else if (resultVT != MVT.i8)
			result = FastEmitR(MVT.i8, resultVT.Simple, ISD.ZERO_EXTEND, result);
		return Finish(inst, result);
	}

	/// The tables have no extension from 8 to 16 bits, so do one to 32 bits.
	Register ExtendToI16(int opcode, Register source)
	{
		let wide = CreateResultReg(GetClass(X86RegClass.GR32));
		Build(opcode).Def(wide).Use(source);
		return FastEmitExtractSubReg(MVT.i16, wide, X86.sub_16bit);
	}

	bool SelectSExt(Instruction inst)
	{
		let resultVT = mTLI.GetValueType(mDL, inst.mType);
		if (!mTLI.IsTypeLegal(resultVT))
			return false;
		var result = GetRegForValue(inst.GetOperand(0));
		if (!result.IsValid)
			return false;
		if (mTLI.GetValueType(mDL, ((Value)inst.GetOperand(0)).mType) == MVT.i1)
		{
			let bit = FastEmitZExtFromI1(MVT.i8, result);
			if (!bit.IsValid)
				return false;
			result = CreateResultReg(GetClass(X86RegClass.GR8));
			Build(X86.NEG8r).Def(result).Use(bit);
		}
		if (resultVT == MVT.i16)
			result = ExtendToI16(X86.MOVSX32rr8, result);
		else if (resultVT != MVT.i8)
			result = FastEmitR(MVT.i8, resultVT.Simple, ISD.SIGN_EXTEND, result);
		return Finish(inst, result);
	}

	bool SelectTrunc(Instruction inst)
	{
		let sourceVT = mTLI.GetValueType(mDL, ((Value)inst.GetOperand(0)).mType);
		let resultVT = mTLI.GetValueType(mDL, inst.mType);
		if (((resultVT != MVT.i8) && (resultVT != MVT.i1)) || !mTLI.IsTypeLegal(sourceVT))
			return false;
		let source = GetRegForValue(inst.GetOperand(0));
		if (!source.IsValid)
			return false;
		// The other bits of a boolean do not count.
		return Finish(inst, (sourceVT == MVT.i8) ? source : FastEmitExtractSubReg(MVT.i8, source, X86.sub_8bit));
	}

	/// The position of a type in tables for 8, 16, 32 and 64 bits.
	static int WidthIndex(MVT type)
	{
		switch (type)
		{
		case MVT.i8: return 0;
		case MVT.i16: return 1;
		case MVT.i32: return 2;
		case MVT.i64: return 3;
		default: return -1;
		}
	}

	const int[4] cGPRClasses = .(X86RegClass.GR8, X86RegClass.GR16, X86RegClass.GR32, X86RegClass.GR64);

	bool SelectShift(Instruction inst)
	{
		const uint16[4] cAmounts = .(X86.CL, X86.CX, X86.ECX, X86.RCX);
		const uint16[4] cLShr = .(X86.SHR8rCL, X86.SHR16rCL, X86.SHR32rCL, X86.SHR64rCL);
		const uint16[4] cAShr = .(X86.SAR8rCL, X86.SAR16rCL, X86.SAR32rCL, X86.SAR64rCL);
		const uint16[4] cShl = .(X86.SHL8rCL, X86.SHL16rCL, X86.SHL32rCL, X86.SHL64rCL);
		if (!IsTypeLegal(inst.mType, let type) || (WidthIndex(type) < 0))
			return false;
		let width = WidthIndex(type);
		let opcode = (inst.mOpcode == .LShr) ? cLShr[width] : ((inst.mOpcode == .AShr) ? cAShr[width] : cShl[width]);
		let op0 = GetRegForValue(inst.GetOperand(0));
		if (!op0.IsValid)
			return false;
		let op1 = GetRegForValue(inst.GetOperand(1));
		if (!op1.IsValid)
			return false;
		let amount = Register(cAmounts[width]);
		Build(TargetOpcode.COPY).Def(amount).Use(op1);
		// The instruction only uses CL.
		if (width != 0)
			Build(TargetOpcode.KILL).Def(Register(X86.CL)).Use(amount, .Kill);
		let result = CreateResultReg(GetClass(cGPRClasses[width]));
		Build(opcode).Def(result).Use(op0);
		UpdateValueMap(inst, result);
		return true;
	}

	bool SelectDivRem(Instruction inst)
	{
		// The dividend is in two registers, and so are the quotient and the remainder. With 8 bits, it is AX, and the results are AL and AH.
		const uint16[4] cLow = .(X86.AX, X86.AX, X86.EAX, X86.RAX);
		const uint16[4] cHigh = .(0, X86.DX, X86.EDX, X86.RDX);
		const uint16[4] cSigned = .(X86.IDIV8r, X86.IDIV16r, X86.IDIV32r, X86.IDIV64r);
		const uint16[4] cUnsigned = .(X86.DIV8r, X86.DIV16r, X86.DIV32r, X86.DIV64r);
		const uint16[4] cSignExtend = .(0, X86.CWD, X86.CDQ, X86.CQO);
		if (!IsTypeLegal(inst.mType, let type))
			return false;
		let width = WidthIndex(type);
		if ((width < 0) || ((width == 3) && !mSubtarget.Is64Bit))
			return false;
		let isSigned = (inst.mOpcode == .SDiv) || (inst.mOpcode == .SRem);
		let isRemainder = (inst.mOpcode == .SRem) || (inst.mOpcode == .URem);
		let op0 = GetRegForValue(inst.GetOperand(0));
		if (!op0.IsValid)
			return false;
		let op1 = GetRegForValue(inst.GetOperand(1));
		if (!op1.IsValid)
			return false;
		let high = Register(cHigh[width]);
		Build((width != 0) ? TargetOpcode.COPY : (isSigned ? X86.MOVSX16rr8 : X86.MOVZX16rr8)).Def(Register(cLow[width])).Use(op0);
		if ((width != 0) && isSigned)
			Build(cSignExtend[width]);
		else if (width != 0)
		{
			let zero = CreateResultReg(GetClass(X86RegClass.GR32));
			Build(X86.MOV32r0).Def(zero);
			if (width == 1)
				Build(TargetOpcode.COPY).Def(high).Use(zero, X86.sub_16bit);
			else if (width == 2)
				Build(TargetOpcode.COPY).Def(high).Use(zero);
			else
				Build(TargetOpcode.SUBREG_TO_REG).Def(high).Imm(0).Use(zero).Imm(X86.sub_32bit);
		}
		Build(isSigned ? cSigned[width] : cUnsigned[width]).Use(op1);
		Register result = default;
		if ((width == 0) && isRemainder && mSubtarget.Is64Bit)
		{
			// Some instructions cannot have AH, so shift AX instead.
			let source = CreateResultReg(GetClass(X86RegClass.GR16)), shifted = CreateResultReg(GetClass(X86RegClass.GR16));
			Build(TargetOpcode.COPY).Def(source).Use(Register(X86.AX));
			Build(X86.SHR16ri).Def(shifted).Use(source).Imm(8);
			result = FastEmitExtractSubReg(MVT.i8, shifted, X86.sub_8bit);
		}
		if (!result.IsValid)
			result = EmitCopy(GetClass(cGPRClasses[width]), (width == 0) ? Register(isRemainder ? X86.AH : X86.AL) : (isRemainder ? high : Register(cLow[width])));
		UpdateValueMap(inst, result);
		return true;
	}

	// Select

	bool SelectSelect(Instruction inst)
	{
		if (!IsTypeLegal(inst.mType, let type))
			return false;
		if (let compare = inst.GetOperand(0) as CmpInst)
		{
			let predicate = OptimizeCmpPredicate(compare);
			if ((predicate == .FFalse) || (predicate == .FTrue))
			{
				let source = GetRegForValue(inst.GetOperand((predicate == .FTrue) ? 1 : 2));
				if (!source.IsValid)
					return false;
				UpdateValueMap(inst, EmitCopy(mTLI.GetRegClassFor(type), source));
				return true;
			}
		}
		return SelectWithCMov(type, inst) || SelectWithSSE(type, inst) || SelectWithPseudo(type, inst);
	}

	static CmpInst ComparisonInSameBlock(Instruction select)
	{
		let compare = select.GetOperand(0) as CmpInst;
		return ((compare != null) && (compare.mParent == select.mParent)) ? compare : null;
	}

	bool SelectWithCMov(MVT type, Instruction inst)
	{
		if (!mSubtarget.CanUseCMOV || (type < MVT.i16) || (type > MVT.i64))
			return false;
		let condition = (Value)inst.GetOperand(0);
		var code = X86.COND_NE;
		bool needsTest = true;
		let compare = ComparisonInSameBlock(inst);
		if (compare != null)
		{
			var predicate = OptimizeCmpPredicate(compare);
			// These need two flags, which are combined to one.
			let isEqual = predicate == .OEQ, isUnequal = predicate == .UNE;
			if (isEqual || isUnequal)
				predicate = .INE;
			let (compareCode, swaps) = GetX86ConditionCode(predicate);
			code = compareCode;
			var left = (Value)compare.GetOperand(0), right = (Value)compare.GetOperand(1);
			if (swaps)
				Swap!(left, right);
			if (!EmitCompare(left, right, mTLI.GetValueType(mDL, left.mType), compare.DebugLoc))
				return false;
			if (isEqual || isUnequal)
			{
				let first = CreateResultReg(GetClass(X86RegClass.GR8)), second = CreateResultReg(GetClass(X86RegClass.GR8));
					Build(SetCCOpcode).Def(first).Imm(isEqual ? X86.COND_NP : X86.COND_P);
				Build(SetCCOpcode).Def(second).Imm(isEqual ? X86.COND_E : X86.COND_NE);
				if (isEqual)
					Build(X86.TEST8rr).Use(second).Use(first);
				else
				{
					let ignored = CreateResultReg(GetClass(X86RegClass.GR8));
					Build(X86.OR8rr).Def(ignored).Use(second).Use(first);
				}
			}
			needsTest = false;
		}
		else if (FoldOverflowIntrinsic(ref code, inst, condition))
		{
			// Without a request for its result, the intrinsic could vanish.
			if (!GetRegForValue(condition).IsValid)
				return false;
			needsTest = false;
		}
		if (needsTest)
		{
			let register = GetConditionReg(condition);
			if (!register.IsValid)
				return false;
			Build(X86.TEST8ri).Use(register).Imm(1);
		}
		let ifFalse = GetRegForValue(inst.GetOperand(2));
		let ifTrue = GetRegForValue(inst.GetOperand(1));
		if (!ifTrue.IsValid || !ifFalse.IsValid)
			return false;
		int opcode;
		switch (type)
		{
		case MVT.i16: opcode = mSubtarget.HasNDD ? X86.CMOV16rr_ND : X86.CMOV16rr;
		case MVT.i32: opcode = mSubtarget.HasNDD ? X86.CMOV32rr_ND : X86.CMOV32rr;
		default: opcode = mSubtarget.HasNDD ? X86.CMOV64rr_ND : X86.CMOV64rr;
		}
		UpdateValueMap(inst, FastEmitInst(opcode, mTLI.GetRegClassFor(type), scope Register[](ifFalse, ifTrue), scope uint64[]((.)code)));
		return true;
	}

	/// A select of a floating-point comparison of the same type: with a mask, a blend, or logic instructions.
	bool SelectWithSSE(MVT type, Instruction inst)
	{
		let compare = ComparisonInSameBlock(inst);
		if ((compare == null) || (compare.mOpcode != .FCmp) || (inst.mType != ((Value)compare.GetOperand(0)).mType) ||
			!((mSubtarget.HasSSE1 && (type == MVT.f32)) || (mSubtarget.HasSSE2 && (type == MVT.f64))))
			return false;
		var left = (Value)compare.GetOperand(0), right = (Value)compare.GetOperand(1);
		let predicate = OptimizeCmpPredicate(compare);
		SimplifyOperands(predicate, left, ref right);
		let (code, swaps) = GetSSEConditionCode(predicate);
		if ((code > 7) && !mSubtarget.HasAVX)
			return false;
		if (swaps)
			Swap!(left, right);
		let ifTrue = GetRegForValue(inst.GetOperand(1));
		let ifFalse = GetRegForValue(inst.GetOperand(2));
		let leftReg = GetRegForValue(left);
		let rightReg = GetRegForValue(right);
		if (!ifTrue.IsValid || !ifFalse.IsValid || !leftReg.IsValid || !rightReg.IsValid)
			return false;
		let regClass = mTLI.GetRegClassFor(type);
		let isFloat = type == MVT.f32;
		let immediates = scope uint64[]((.)code);
		let operands = scope Register[](leftReg, rightReg);
		Register result;
		if (mSubtarget.HasAVX512)
		{
			let vector = GetClass(X86RegClass.VR128X);
			let mask = FastEmitInst(isFloat ? X86.VCMPSSZrri : X86.VCMPSDZrri, GetClass(X86RegClass.VK1), operands, immediates);
			// The upper elements do not matter.
			let upper = EmitImplicitDef(vector);
			result = FastEmitInst(isFloat ? X86.VMOVSSZrrk : X86.VMOVSDZrrk, vector, scope Register[](ifFalse, mask, upper, ifTrue));
		}
		else if (mSubtarget.HasAVX)
		{
			// The blend of SSE 4.1 has its mask in XMM0, which makes it no better than logic instructions.
			let mask = FastEmitInst(isFloat ? X86.VCMPSSrri : X86.VCMPSDrri, regClass, operands, immediates);
			result = FastEmitInst(isFloat ? X86.VBLENDVPSrrr : X86.VBLENDVPDrrr, GetClass(X86RegClass.VR128), scope Register[](ifFalse, ifTrue, mask));
		}
		else
		{
			let vector = GetClass(X86RegClass.VR128);
			let mask = FastEmitInst(isFloat ? X86.CMPSSrri : X86.CMPSDrri, regClass, operands, immediates);
			let selected = FastEmitInst(isFloat ? X86.ANDPSrr : X86.ANDPDrr, vector, scope Register[](mask, ifTrue));
			let others = FastEmitInst(isFloat ? X86.ANDNPSrr : X86.ANDNPDrr, vector, scope Register[](mask, ifFalse));
			result = FastEmitInst(isFloat ? X86.ORPSrr : X86.ORPDrr, vector, scope Register[](others, selected));
		}
		UpdateValueMap(inst, EmitCopy(regClass, result));
		return true;
	}

	/// An instruction that later becomes branches.
	bool SelectWithPseudo(MVT type, Instruction inst)
	{
		int opcode;
		switch (type)
		{
		case MVT.i8: opcode = X86.CMOV_GR8;
		case MVT.i16: opcode = X86.CMOV_GR16;
		case MVT.i32: opcode = X86.CMOV_GR32;
		case MVT.f16: opcode = mSubtarget.HasAVX512 ? X86.CMOV_FR16X : X86.CMOV_FR16;
		case MVT.f32: opcode = mSubtarget.HasAVX512 ? X86.CMOV_FR32X : X86.CMOV_FR32;
		case MVT.f64: opcode = mSubtarget.HasAVX512 ? X86.CMOV_FR64X : X86.CMOV_FR64;
		default: return false;
		}
		var code = X86.COND_NE;
		let compare = ComparisonInSameBlock(inst);
		if (compare != null)
		{
			let (compareCode, swaps) = GetX86ConditionCode(compare.mPredicate);
			if (compareCode == X86.COND_INVALID)
				return false;
			code = compareCode;
			var left = (Value)compare.GetOperand(0), right = (Value)compare.GetOperand(1);
			if (swaps)
				Swap!(left, right);
			if (!EmitCompare(left, right, mTLI.GetValueType(mDL, left.mType), compare.DebugLoc))
				return false;
		}
		else
		{
			let register = GetConditionReg(inst.GetOperand(0));
			if (!register.IsValid)
				return false;
			Build(X86.TEST8ri).Use(register).Imm(1);
		}
		let ifTrue = GetRegForValue(inst.GetOperand(1));
		let ifFalse = GetRegForValue(inst.GetOperand(2));
		if (!ifTrue.IsValid || !ifFalse.IsValid)
			return false;
		UpdateValueMap(inst, FastEmitInst(opcode, mTLI.GetRegClassFor(type), scope Register[](ifFalse, ifTrue), scope uint64[]((.)code)));
		return true;
	}

	// Floating-point numbers and vectors

	/// The tables have the conversions of SSE. Those of AVX also have the upper elements of the result as an operand.
	bool SelectIntToFP(Instruction inst, bool isSigned)
	{
		let isWide = mSubtarget.HasAVX512;
		if (!mSubtarget.HasAVX || (!isSigned && !isWide))
			return false;
		let sourceVT = mTLI.GetValueType(mDL, ((Value)inst.GetOperand(0)).mType);
		if ((sourceVT != MVT.i32) && (sourceVT != MVT.i64))
			return false;
		let source = GetRegForValue(inst.GetOperand(0));
		if (!source.IsValid)
			return false;
		let is64 = sourceVT == MVT.i64;
		int opcode;
		if (inst.mType.mKind == .Double)
			opcode = !isSigned ? (is64 ? X86.VCVTUSI642SDZrr : X86.VCVTUSI2SDZrr) :
				(isWide ? (is64 ? X86.VCVTSI642SDZrr : X86.VCVTSI2SDZrr) : (is64 ? X86.VCVTSI642SDrr : X86.VCVTSI2SDrr));
		else if (inst.mType.mKind == .Float)
			opcode = !isSigned ? (is64 ? X86.VCVTUSI642SSZrr : X86.VCVTUSI2SSZrr) :
				(isWide ? (is64 ? X86.VCVTSI642SSZrr : X86.VCVTSI2SSZrr) : (is64 ? X86.VCVTSI642SSrr : X86.VCVTSI2SSrr));
		else
			return false;
		let regClass = mTLI.GetRegClassFor(mTLI.GetValueType(mDL, inst.mType).Simple);
		let upper = EmitImplicitDef(regClass);
		UpdateValueMap(inst, FastEmitInst(opcode, regClass, scope Register[](upper, source)));
		return true;
	}

	bool ConvertFP(Instruction inst, int opcode, TargetRegisterClass regClass)
	{
		let source = GetRegForValue(inst.GetOperand(0));
		if (!source.IsValid)
			return false;
		let upper = mSubtarget.HasAVX ? EmitImplicitDef(regClass) : Register.None;
		let result = CreateResultReg(regClass);
		let convert = Build(opcode).Def(result);
		if (upper.IsValid)
			convert.Use(upper);
		convert.Use(source);
		UpdateValueMap(inst, result);
		return true;
	}

	bool SelectFPExt(Instruction inst) => mSubtarget.HasSSE2 && (inst.mType.mKind == .Double) && (((Value)inst.GetOperand(0)).mType.mKind == .Float) &&
		ConvertFP(inst, mSubtarget.HasAVX512 ? X86.VCVTSS2SDZrr : (mSubtarget.HasAVX ? X86.VCVTSS2SDrr : X86.CVTSS2SDrr), mTLI.GetRegClassFor(MVT.f64));

	bool SelectFPTrunc(Instruction inst) => mSubtarget.HasSSE2 && (inst.mType.mKind == .Float) && (((Value)inst.GetOperand(0)).mType.mKind == .Double) &&
		ConvertFP(inst, mSubtarget.HasAVX512 ? X86.VCVTSD2SSZrr : (mSubtarget.HasAVX ? X86.VCVTSD2SSrr : X86.CVTSD2SSrr), mTLI.GetRegClassFor(MVT.f32));

	bool SelectVectorBitCast(Instruction inst)
	{
		if (!mSubtarget.HasSSE2)
			return false;
		if (!IsTypeLegal(((Value)inst.GetOperand(0)).mType, let sourceVT))
			return false;
		if (!IsTypeLegal(inst.mType, let resultVT))
			return false;
		// Vectors of booleans are in mask registers.
		if (!sourceVT.IsVector || !resultVT.IsVector || (sourceVT.Scalar == MVT.i1) || (resultVT.Scalar == MVT.i1))
			return false;
		let source = GetRegForValue(inst.GetOperand(0));
		if (!source.IsValid)
			return false;
		// With a copy, what is known about the bits of the old type is not taken for the new one.
		UpdateValueMap(inst, EmitCopy(mTLI.GetRegClassFor(resultVT), source));
		return true;
	}
}
