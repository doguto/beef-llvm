// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/GlobalISel/MachineIRBuilder.h and llvm/lib/CodeGen/GlobalISel/MachineIRBuilder.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// The class, bank and type of a virtual register, as far as it has them.
struct VRegAttrs
{
	public TargetRegisterClass mClass;
	public RegisterBank mBank;
	public LLT mTy;
}

/// What a new instruction defines: a register, or something to make one of.
struct DstOp
{
	public enum Kind : uint8 { Type, Reg, Class, Attributes }

	public Kind mKind;
	Register mRegister;
	LLT mType;
	public TargetRegisterClass mRegClass;
	RegisterBank mBank;

	this(Kind kind)
	{
		this = default;
		mKind = kind;
	}

	public static implicit operator Self(Register register) => .(.Reg) { mRegister = register };
	public static implicit operator Self(LLT type) => .(.Type) { mType = type };
	public static implicit operator Self(TargetRegisterClass regClass) => .(.Class) { mRegClass = regClass };
	public static implicit operator Self(VRegAttrs attributes) => .(.Attributes) { mRegClass = attributes.mClass, mBank = attributes.mBank, mType = attributes.mTy };
	/// The register that another instruction defines.
	public static implicit operator Self(MachineInstr inst) => inst[0].Reg;
	public static implicit operator Self(MachineOperand operand) => operand.Reg;

	public Register Reg
	{
		get
		{
			Runtime.Assert(mKind == .Reg);
			return mRegister;
		}
	}
	public VRegAttrs Attributes => .() { mClass = mRegClass, mBank = mBank, mTy = mType };

	public void AddTo(MachineRegisterInfo regInfo, MachineInstr inst)
	{
		switch (mKind)
		{
		case .Reg: inst.Def(mRegister);
		case .Type: inst.Def(regInfo.CreateGeneric(mType));
		case .Class: inst.Def(regInfo.CreateVirtual(mRegClass));
		case .Attributes: inst.Def(regInfo.Create(Attributes));
		}
	}

	public LLT GetType(MachineRegisterInfo regInfo)
	{
		switch (mKind)
		{
		case .Class: return .None;
		case .Reg: return regInfo.GetType(mRegister);
		case .Type, .Attributes: return mType;
		}
	}
}

/// What a new instruction reads.
struct SrcOp
{
	public enum Kind : uint8 { Reg, Predicate, Imm }

	public Kind mKind;
	Register mRegister;
	int64 mValue;

	this(Kind kind, Register register, int64 value)
	{
		mKind = kind;
		mRegister = register;
		mValue = value;
	}

	public static implicit operator Self(Register register) => .(.Reg, register, 0);
	public static implicit operator Self(CmpPredicate predicate) => .(.Predicate, .None, (int64)predicate);
	public static implicit operator Self(int64 value) => .(.Imm, .None, value);
	public static implicit operator Self(uint64 value) => .(.Imm, .None, (int64)value);
	/// The register that another instruction defines.
	public static implicit operator Self(MachineInstr inst) => inst[0].Reg;
	public static implicit operator Self(MachineOperand operand) => operand.Reg;

	public Register Reg
	{
		get
		{
			Runtime.Assert(mKind == .Reg, "not a register");
			return mRegister;
		}
	}
	public CmpPredicate Predicate => (.)mValue;
	public int64 Imm => mValue;

	public void AddTo(MachineInstr inst)
	{
		switch (mKind)
		{
		case .Predicate: inst.Add(.Predicate((.)mValue));
		case .Reg: inst.Use(mRegister);
		case .Imm: inst.Imm(mValue);
		}
	}

	public LLT GetType(MachineRegisterInfo regInfo) => regInfo.GetType(Reg);
}

/// Makes generic instructions at a place in a function.
class MachineIRBuilder
{
	public MachineFunction mFunc;
	public TargetInstrInfo mInstrInfo;
	public MachineRegisterInfo mRegInfo;
	/// What new instructions get.
	public MDNode mDebugLoc;
	public MDNode mPCSections;
	public MDNode mMMRA;
	public Value mDeactivationSymbol;
	public MachineBasicBlock mBlock;
	/// New instructions go in front of this one, or to the end of the block if it is null.
	public MachineInstr mPosition;
	/// Told about new instructions, or null.
	public GISelChangeObserver mObserver;
	/// Instructions that can be used again, or null.
	public GISelCSEInfo mCSEInfo;

	public this()
	{
	}
	public this(MachineFunction func)
	{
		SetMF(func);
	}
	public this(MachineBasicBlock block, MachineInstr position)
	{
		SetMF(block.mFunc);
		SetInsertPt(block, position);
	}
	public this(MachineInstr inst, GISelChangeObserver observer = null) : this(inst.mParent, inst)
	{
		SetInstrAndDebugLoc(inst);
		mObserver = observer;
	}

	public DataLayout DataLayout => mFunc.DataLayout;
	public Context Context => mFunc.mSource.mModule.mContext;

	public void SetMF(MachineFunction func)
	{
		mFunc = func;
		mBlock = null;
		mRegInfo = func.mRegInfo;
		mInstrInfo = func.mInstrInfo;
		mDebugLoc = null;
		mPCSections = null;
		mMMRA = null;
		mDeactivationSymbol = null;
		mPosition = null;
		mObserver = null;
	}

	/// The place, and what new instructions get, is that of another builder.
	public void CopyState(MachineIRBuilder other)
	{
		mFunc = other.mFunc;
		mInstrInfo = other.mInstrInfo;
		mRegInfo = other.mRegInfo;
		mDebugLoc = other.mDebugLoc;
		mPCSections = other.mPCSections;
		mMMRA = other.mMMRA;
		mDeactivationSymbol = other.mDeactivationSymbol;
		mBlock = other.mBlock;
		mPosition = other.mPosition;
		mObserver = other.mObserver;
		mCSEInfo = other.mCSEInfo;
	}

	public void SetInsertPt(MachineBasicBlock block, MachineInstr position)
	{
		mBlock = block;
		mPosition = position;
	}

	/// Goes to the end of a block.
	public void SetMBB(MachineBasicBlock block) => SetInsertPt(block, null);

	/// Goes in front of an instruction.
	public void SetInstr(MachineInstr inst)
	{
		SetInsertPt(inst.mParent, inst);
		mPCSections = inst.PCSections;
		mMMRA = inst.MMRA;
		mDeactivationSymbol = inst.DeactivationSymbol;
	}

	public void SetInstrAndDebugLoc(MachineInstr inst)
	{
		SetInstr(inst);
		mDebugLoc = inst.mDebugLoc;
	}

	protected void RecordInsertion(MachineInstr inst) => mObserver?.CreatedInstr(inst);

	/// Belongs to the caller until it is given to InsertInstr.
	public MachineInstr BuildInstrNoInsert(int opcode)
	{
		let inst = mFunc.CreateInstr(opcode, mDebugLoc);
		inst.PCSections = mPCSections;
		inst.MMRA = mMMRA;
		inst.DeactivationSymbol = mDeactivationSymbol;
		return inst;
	}

	public MachineInstr InsertInstr(MachineInstr inst)
	{
		mBlock.Insert(inst, mPosition);
		RecordInsertion(inst);
		return inst;
	}

	/// Without operands.
	public MachineInstr BuildInstr(int opcode) => InsertInstr(BuildInstrNoInsert(opcode));

	public virtual MachineInstr BuildInstr(int opcode, Span<DstOp> dsts, Span<SrcOp> srcs, MachineInstr.Flags flags = .None)
	{
		let inst = BuildInstr(opcode);
		for (let dst in dsts)
			dst.AddTo(mRegInfo, inst);
		for (let src in srcs)
			src.AddTo(inst);
		inst.mFlags |= flags;
		return inst;
	}
	public MachineInstr BuildInstr(int opcode, DstOp dst, Span<SrcOp> srcs, MachineInstr.Flags flags = .None)
	{
		var dst;
		return BuildInstr(opcode, Span<DstOp>(&dst, 1), srcs, flags);
	}
	public MachineInstr BuildInstr(int opcode, Span<DstOp> dsts, SrcOp src, MachineInstr.Flags flags = .None)
	{
		var src;
		return BuildInstr(opcode, dsts, Span<SrcOp>(&src, 1), flags);
	}
	public MachineInstr BuildInstr(int opcode, DstOp dst, SrcOp src, MachineInstr.Flags flags = .None)
	{
		var src;
		return BuildInstr(opcode, dst, Span<SrcOp>(&src, 1), flags);
	}
	public MachineInstr BuildInstr(int opcode, DstOp dst, SrcOp a, SrcOp b, MachineInstr.Flags flags = .None)
	{
		SrcOp[2] srcs = .(a, b);
		return BuildInstr(opcode, dst, Span<SrcOp>(&srcs, 2), flags);
	}
	public MachineInstr BuildInstr(int opcode, DstOp dst, SrcOp a, SrcOp b, SrcOp c, MachineInstr.Flags flags = .None)
	{
		SrcOp[3] srcs = .(a, b, c);
		return BuildInstr(opcode, dst, Span<SrcOp>(&srcs, 3), flags);
	}

	ConstantFP GetFP(APFloat value) => (ConstantFP)Context.GetFP(GISel.GetFPType(Context, value.mKind), value);

	Span<int32> CopyMask(Span<int32> mask)
	{
		let copy = new:(mFunc.mAlloc) int32[mask.Length]*;
		mask.CopyTo(.(copy, mask.Length));
		return .(copy, mask.Length);
	}

	/// Build and insert \p Res = G_PTRMASK \p Op0, \p Op1
	public MachineInstr BuildPtrMask(DstOp res, SrcOp op0, SrcOp op1) => BuildInstr(TargetOpcode.G_PTRMASK, res, op0, op1);

	/// Build and insert \p Res, \p CarryOut = G_UADDO \p Op0, \p Op1
	/// G_UADDO sets \p Res to \p Op0 + \p Op1 (truncated to the bit width) and
	/// sets \p CarryOut to 1 if the result overflowed in unsigned arithmetic.
	/// \pre setBasicBlock or setMI must have been called.
	/// \pre \p Res, \p Op0 and \p Op1 must be generic virtual registers with the
	/// same scalar type.
	/// \pre \p CarryOut must be generic virtual register with scalar type
	/// (typically s1)
	/// \return The newly created instruction.
	public MachineInstr BuildUAddo(DstOp res, DstOp carryOut, SrcOp op0, SrcOp op1) => BuildInstr(TargetOpcode.G_UADDO, scope DstOp[](res, carryOut), scope SrcOp[](op0, op1));

	/// Build and insert \p Res, \p CarryOut = G_USUBO \p Op0, \p Op1
	public MachineInstr BuildUSubo(DstOp res, DstOp carryOut, SrcOp op0, SrcOp op1) => BuildInstr(TargetOpcode.G_USUBO, scope DstOp[](res, carryOut), scope SrcOp[](op0, op1));

	/// Build and insert \p Res, \p CarryOut = G_SADDO \p Op0, \p Op1
	public MachineInstr BuildSAddo(DstOp res, DstOp carryOut, SrcOp op0, SrcOp op1) => BuildInstr(TargetOpcode.G_SADDO, scope DstOp[](res, carryOut), scope SrcOp[](op0, op1));

	/// Build and insert \p Res, \p CarryOut = G_SUBO \p Op0, \p Op1
	public MachineInstr BuildSSubo(DstOp res, DstOp carryOut, SrcOp op0, SrcOp op1) => BuildInstr(TargetOpcode.G_SSUBO, scope DstOp[](res, carryOut), scope SrcOp[](op0, op1));

	/// Build and insert \p Res, \p CarryOut = G_UADDE \p Op0,
	/// \p Op1, \p CarryIn
	/// G_UADDE sets \p Res to \p Op0 + \p Op1 + \p CarryIn (truncated to the bit
	/// width) and sets \p CarryOut to 1 if the result overflowed in unsigned
	/// arithmetic.
	/// \pre setBasicBlock or setMI must have been called.
	/// \pre \p Res, \p Op0 and \p Op1 must be generic virtual registers
	///      with the same scalar type.
	/// \pre \p CarryOut and \p CarryIn must be generic virtual
	///      registers with the same scalar type (typically s1)
	/// \return The newly created instruction.
	public MachineInstr BuildUAdde(DstOp res, DstOp carryOut, SrcOp op0, SrcOp op1, SrcOp carryIn) => BuildInstr(TargetOpcode.G_UADDE, scope DstOp[](res, carryOut), scope SrcOp[](op0, op1, carryIn));

	/// Build and insert \p Res, \p CarryOut = G_USUBE \p Op0, \p Op1, \p CarryInp
	public MachineInstr BuildUSube(DstOp res, DstOp carryOut, SrcOp op0, SrcOp op1, SrcOp carryIn) => BuildInstr(TargetOpcode.G_USUBE, scope DstOp[](res, carryOut), scope SrcOp[](op0, op1, carryIn));

	/// Build and insert \p Res, \p CarryOut = G_SADDE \p Op0, \p Op1, \p CarryInp
	public MachineInstr BuildSAdde(DstOp res, DstOp carryOut, SrcOp op0, SrcOp op1, SrcOp carryIn) => BuildInstr(TargetOpcode.G_SADDE, scope DstOp[](res, carryOut), scope SrcOp[](op0, op1, carryIn));

	/// Build and insert \p Res, \p CarryOut = G_SSUBE \p Op0, \p Op1, \p CarryInp
	public MachineInstr BuildSSube(DstOp res, DstOp carryOut, SrcOp op0, SrcOp op1, SrcOp carryIn) => BuildInstr(TargetOpcode.G_SSUBE, scope DstOp[](res, carryOut), scope SrcOp[](op0, op1, carryIn));

	/// Build and insert \p Res = G_SEXT_INREG \p Op, ImmOp
	public MachineInstr BuildSExtInReg(DstOp res, SrcOp op, int64 immOp) => BuildInstr(TargetOpcode.G_SEXT_INREG, res, op, immOp);

	/// Build and insert \p Res = G_FPEXT \p Op
	public MachineInstr BuildFPExt(DstOp res, SrcOp op, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FPEXT, res, op, flags);

	/// Build and insert a G_PTRTOINT instruction.
	public MachineInstr BuildPtrToInt(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_PTRTOINT, dst, src);

	/// Build and insert a G_INTTOPTR instruction.
	public MachineInstr BuildIntToPtr(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_INTTOPTR, dst, src);

	/// Build and insert \p Dst = G_BITCAST \p Src
	public MachineInstr BuildBitcast(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_BITCAST, dst, src);

	/// Build and insert \p Dst = G_ADDRSPACE_CAST \p Src
	public MachineInstr BuildAddrSpaceCast(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_ADDRSPACE_CAST, dst, src);

	/// Build and insert \p Res = \p G_TRUNC_SSAT_S \p Op
	/// G_TRUNC_SSAT_S truncates the signed input, \p Op, to a signed result with
	/// saturation.
	/// \pre setBasicBlock or setMI must have been called.
	/// \pre \p Res must be a generic virtual register with scalar or vector type.
	/// \pre \p Op must be a generic virtual register with scalar or vector type.
	/// \return The newly created instruction.
	public MachineInstr BuildTruncSSatS(DstOp res, SrcOp op) => BuildInstr(TargetOpcode.G_TRUNC_SSAT_S, res, op);

	/// Build and insert \p Res = \p G_TRUNC_SSAT_U \p Op
	/// G_TRUNC_SSAT_U truncates the signed input, \p Op, to an unsigned result
	/// with saturation.
	/// \pre setBasicBlock or setMI must have been called.
	/// \pre \p Res must be a generic virtual register with scalar or vector type.
	/// \pre \p Op must be a generic virtual register with scalar or vector type.
	/// \return The newly created instruction.
	public MachineInstr BuildTruncSSatU(DstOp res, SrcOp op) => BuildInstr(TargetOpcode.G_TRUNC_SSAT_U, res, op);

	/// Build and insert \p Res = \p G_TRUNC_USAT_U \p Op
	/// G_TRUNC_USAT_U truncates the unsigned input, \p Op, to an unsigned result
	/// with saturation.
	/// \pre setBasicBlock or setMI must have been called.
	/// \pre \p Res must be a generic virtual register with scalar or vector type.
	/// \pre \p Op must be a generic virtual register with scalar or vector type.
	/// \return The newly created instruction.
	public MachineInstr BuildTruncUSatU(DstOp res, SrcOp op) => BuildInstr(TargetOpcode.G_TRUNC_USAT_U, res, op);

	/// Build and insert G_ASSERT_SEXT, G_ASSERT_ZEXT, or G_ASSERT_ALIGN
	/// \return a MachineInstrBuilder for the newly created instruction.
	public MachineInstr BuildAssertInstr(int opc, DstOp res, SrcOp op, int val) => BuildInstr(opc, res, op).Imm(val);

	/// Build and insert \p Res = G_ASSERT_ZEXT Op, Size
	/// \return a MachineInstrBuilder for the newly created instruction.
	public MachineInstr BuildAssertZExt(DstOp res, SrcOp op, int size) => BuildAssertInstr(TargetOpcode.G_ASSERT_ZEXT, res, op, size);

	/// Build and insert \p Res = G_ASSERT_SEXT Op, Size
	/// \return a MachineInstrBuilder for the newly created instruction.
	public MachineInstr BuildAssertSExt(DstOp res, SrcOp op, int size) => BuildAssertInstr(TargetOpcode.G_ASSERT_SEXT, res, op, size);

	/// Build and insert \p Res = G_ASSERT_ALIGN Op, AlignVal
	/// \return a MachineInstrBuilder for the newly created instruction.
	public MachineInstr BuildAssertAlign(DstOp res, SrcOp op, uint64 alignVal) => BuildAssertInstr(TargetOpcode.G_ASSERT_ALIGN, res, op, (int)alignVal);

	/// Build and insert `Res = G_LOAD Addr, MMO`.
	/// Loads the value stored at \p Addr. Puts the result in \p Res.
	/// \pre setBasicBlock or setMI must have been called.
	/// \pre \p Res must be a generic virtual register.
	/// \pre \p Addr must be a generic virtual register with pointer type.
	/// \return a MachineInstrBuilder for the newly created instruction.
	public MachineInstr BuildLoad(DstOp res, SrcOp addr, MachineMemOperand mmo) => BuildLoadInstr(TargetOpcode.G_LOAD, res, addr, mmo);

	/// Build and insert a \p Res = G_IS_FPCLASS \p Src, \p Mask
	public MachineInstr BuildIsFPClass(DstOp res, SrcOp src, int mask) => BuildInstr(TargetOpcode.G_IS_FPCLASS, res, src, (int64)mask);

	/// Build and insert \p Res = G_EXTRACT_VECTOR_ELT \p Val, \p Idx
	/// \pre setBasicBlock or setMI must have been called.
	/// \pre \p Res must be a generic virtual register with scalar type.
	/// \pre \p Val must be a generic virtual register with vector type.
	/// \return The newly created instruction.
	public MachineInstr BuildExtractVectorElementConstant(DstOp res, SrcOp val, int idx)
	{
		let tli = mFunc.mSubtarget.TargetLowering;
		let idxTy = LLT.Scalar(tli.GetVectorIdxWidth(DataLayout));
		return BuildExtractVectorElement(res, val, BuildConstant(idxTy, idx));
	}

	/// Build and insert \p Dst = G_FREEZE \p Src
	public MachineInstr BuildFreeze(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_FREEZE, dst, src);

	/// Build and insert \p Res = G_ADD \p Op0, \p Op1
	/// G_ADD sets \p Res to the sum of integer parameters \p Op0 and \p Op1,
	/// truncated to their width.
	/// \pre setBasicBlock or setMI must have been called.
	/// \pre \p Res, \p Op0 and \p Op1 must be generic virtual registers
	///      with the same (scalar or vector) type).
	/// \return a MachineInstrBuilder for the newly created instruction.
	public MachineInstr BuildAdd(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_ADD, dst, src0, src1, flags);

	/// Build and insert \p Res = G_SUB \p Op0, \p Op1
	/// G_SUB sets \p Res to the difference of integer parameters \p Op0 and
	/// \p Op1, truncated to their width.
	/// \pre setBasicBlock or setMI must have been called.
	/// \pre \p Res, \p Op0 and \p Op1 must be generic virtual registers
	///      with the same (scalar or vector) type).
	/// \return a MachineInstrBuilder for the newly created instruction.
	public MachineInstr BuildSub(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_SUB, dst, src0, src1, flags);

	/// Build and insert \p Res = G_MUL \p Op0, \p Op1
	/// G_MUL sets \p Res to the product of integer parameters \p Op0 and \p Op1,
	/// truncated to their width.
	/// \pre setBasicBlock or setMI must have been called.
	/// \pre \p Res, \p Op0 and \p Op1 must be generic virtual registers
	///      with the same (scalar or vector) type).
	/// \return a MachineInstrBuilder for the newly created instruction.
	public MachineInstr BuildMul(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_MUL, dst, src0, src1, flags);

	/// Build and insert \p Res = G_ABDS \p Op0, \p Op1
	/// G_ABDS return the signed absolute difference of \p Op0 and \p Op1.
	/// \pre setBasicBlock or setMI must have been called.
	/// \pre \p Res, \p Op0 and \p Op1 must be generic virtual registers
	///      with the same (scalar or vector) type).
	/// \return a MachineInstrBuilder for the newly created instruction.
	public MachineInstr BuildAbds(DstOp dst, SrcOp src0, SrcOp src1) => BuildInstr(TargetOpcode.G_ABDS, dst, src0, src1);

	/// Build and insert \p Res = G_ABDU \p Op0, \p Op1
	/// G_ABDU return the unsigned absolute difference of \p Op0 and \p Op1.
	/// \pre setBasicBlock or setMI must have been called.
	/// \pre \p Res, \p Op0 and \p Op1 must be generic virtual registers
	///      with the same (scalar or vector) type).
	/// \return a MachineInstrBuilder for the newly created instruction.
	public MachineInstr BuildAbdu(DstOp dst, SrcOp src0, SrcOp src1) => BuildInstr(TargetOpcode.G_ABDU, dst, src0, src1);

	public MachineInstr BuildUMulH(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_UMULH, dst, src0, src1, flags);

	public MachineInstr BuildSMulH(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_SMULH, dst, src0, src1, flags);

	/// Build and insert \p Res = G_UREM \p Op0, \p Op1
	public MachineInstr BuildURem(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_UREM, dst, src0, src1, flags);

	public MachineInstr BuildFMul(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FMUL, dst, src0, src1, flags);

	public MachineInstr BuildFMinNum(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FMINNUM, dst, src0, src1, flags);

	public MachineInstr BuildFMaxNum(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FMAXNUM, dst, src0, src1, flags);

	public MachineInstr BuildFMinNumIEEE(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FMINNUM_IEEE, dst, src0, src1, flags);

	public MachineInstr BuildFMaxNumIEEE(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FMAXNUM_IEEE, dst, src0, src1, flags);

	public MachineInstr BuildShl(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_SHL, dst, src0, src1, flags);

	public MachineInstr BuildLShr(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_LSHR, dst, src0, src1, flags);

	public MachineInstr BuildAShr(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_ASHR, dst, src0, src1, flags);

	/// Build and insert \p Res = G_AND \p Op0, \p Op1
	/// G_AND sets \p Res to the bitwise and of integer parameters \p Op0 and \p
	/// Op1.
	/// \pre setBasicBlock or setMI must have been called.
	/// \pre \p Res, \p Op0 and \p Op1 must be generic virtual registers
	///      with the same (scalar or vector) type).
	/// \return a MachineInstrBuilder for the newly created instruction.
	public MachineInstr BuildAnd(DstOp dst, SrcOp src0, SrcOp src1) => BuildInstr(TargetOpcode.G_AND, dst, src0, src1);

	/// Build and insert \p Res = G_OR \p Op0, \p Op1
	/// G_OR sets \p Res to the bitwise or of integer parameters \p Op0 and \p
	/// Op1.
	/// \pre setBasicBlock or setMI must have been called.
	/// \pre \p Res, \p Op0 and \p Op1 must be generic virtual registers
	///      with the same (scalar or vector) type).
	/// \return a MachineInstrBuilder for the newly created instruction.
	public MachineInstr BuildOr(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_OR, dst, src0, src1, flags);

	/// Build and insert \p Res = G_XOR \p Op0, \p Op1
	public MachineInstr BuildXor(DstOp dst, SrcOp src0, SrcOp src1) => BuildInstr(TargetOpcode.G_XOR, dst, src0, src1);

	/// Build and insert a bitwise not,
	/// \p NegOne = G_CONSTANT -1
	/// \p Res = G_OR \p Op0, NegOne
	public MachineInstr BuildNot(DstOp dst, SrcOp src0)
	{
		let negOne = BuildConstant(dst.GetType(mRegInfo), -1);
		return BuildInstr(TargetOpcode.G_XOR, dst, src0, negOne);
	}

	/// Build and insert integer negation
	/// \p Zero = G_CONSTANT 0
	/// \p Res = G_SUB Zero, \p Op0
	public MachineInstr BuildNeg(DstOp dst, SrcOp src0)
	{
		let zero = BuildConstant(dst.GetType(mRegInfo), 0);
		return BuildInstr(TargetOpcode.G_SUB, dst, zero, src0);
	}

	/// Build and insert \p Res = G_CTPOP \p Op0, \p Src0
	public MachineInstr BuildCTPOP(DstOp dst, SrcOp src0) => BuildInstr(TargetOpcode.G_CTPOP, dst, src0);

	/// Build and insert \p Res = G_CTLZ \p Op0, \p Src0
	public MachineInstr BuildCTLZ(DstOp dst, SrcOp src0) => BuildInstr(TargetOpcode.G_CTLZ, dst, src0);

	/// Build and insert \p Res = G_CTLZ_ZERO_UNDEF \p Op0, \p Src0
	public MachineInstr BuildCTLZZEROUNDEF(DstOp dst, SrcOp src0) => BuildInstr(TargetOpcode.G_CTLZ_ZERO_UNDEF, dst, src0);

	/// Build and insert \p Res = G_CTTZ \p Op0, \p Src0
	public MachineInstr BuildCTTZ(DstOp dst, SrcOp src0) => BuildInstr(TargetOpcode.G_CTTZ, dst, src0);

	/// Build and insert \p Res = G_CTTZ_ZERO_UNDEF \p Op0, \p Src0
	public MachineInstr BuildCTTZZEROUNDEF(DstOp dst, SrcOp src0) => BuildInstr(TargetOpcode.G_CTTZ_ZERO_UNDEF, dst, src0);

	/// Build and insert \p Dst = G_BSWAP \p Src0
	public MachineInstr BuildBSwap(DstOp dst, SrcOp src0) => BuildInstr(TargetOpcode.G_BSWAP, dst, src0);

	/// Build and insert \p Res = G_FADD \p Op0, \p Op1
	public MachineInstr BuildFAdd(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FADD, dst, src0, src1, flags);

	/// Build and insert \p Res = G_STRICT_FADD \p Op0, \p Op1
	public MachineInstr BuildStrictFAdd(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_STRICT_FADD, dst, src0, src1, flags);

	/// Build and insert \p Res = G_FSUB \p Op0, \p Op1
	public MachineInstr BuildFSub(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FSUB, dst, src0, src1, flags);

	/// Build and insert \p Res = G_FDIV \p Op0, \p Op1
	public MachineInstr BuildFDiv(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FDIV, dst, src0, src1, flags);

	/// Build and insert \p Res = G_FMA \p Op0, \p Op1, \p Op2
	public MachineInstr BuildFMA(DstOp dst, SrcOp src0, SrcOp src1, SrcOp src2, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FMA, dst, src0, src1, src2, flags);

	/// Build and insert \p Res = G_FMAD \p Op0, \p Op1, \p Op2
	public MachineInstr BuildFMAD(DstOp dst, SrcOp src0, SrcOp src1, SrcOp src2, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FMAD, dst, src0, src1, src2, flags);

	/// Build and insert \p Res = G_FNEG \p Op0
	public MachineInstr BuildFNeg(DstOp dst, SrcOp src0, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FNEG, dst, src0, flags);

	/// Build and insert \p Res = G_FABS \p Op0
	public MachineInstr BuildFAbs(DstOp dst, SrcOp src0, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FABS, dst, src0, flags);

	/// Build and insert \p Dst = G_FCANONICALIZE \p Src0
	public MachineInstr BuildFCanonicalize(DstOp dst, SrcOp src0, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FCANONICALIZE, dst, src0, flags);

	/// Build and insert \p Dst = G_INTRINSIC_TRUNC \p Src0
	public MachineInstr BuildIntrinsicTrunc(DstOp dst, SrcOp src0, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_INTRINSIC_TRUNC, dst, src0, flags);

	/// Build and insert \p Res = GFFLOOR \p Op0, \p Op1
	public MachineInstr BuildFFloor(DstOp dst, SrcOp src0, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FFLOOR, dst, src0, flags);

	/// Build and insert \p Dst = G_FLOG \p Src
	public MachineInstr BuildFLog(DstOp dst, SrcOp src, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FLOG, dst, src, flags);

	/// Build and insert \p Dst = G_FLOG2 \p Src
	public MachineInstr BuildFLog2(DstOp dst, SrcOp src, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FLOG2, dst, src, flags);

	/// Build and insert \p Dst = G_FEXP2 \p Src
	public MachineInstr BuildFExp2(DstOp dst, SrcOp src, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FEXP2, dst, src, flags);

	/// Build and insert \p Dst = G_FPOW \p Src0, \p Src1
	public MachineInstr BuildFPow(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FPOW, dst, src0, src1, flags);

	/// Build and insert \p Dst = G_FLDEXP \p Src0, \p Src1
	public MachineInstr BuildFLdexp(DstOp dst, SrcOp src0, SrcOp src1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FLDEXP, dst, src0, src1, flags);

	/// Build and insert \p Fract, \p Exp = G_FFREXP \p Src
	public MachineInstr BuildFFrexp(DstOp fract, DstOp exp, SrcOp src, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FFREXP, scope DstOp[](fract,
		exp), src, flags);

	/// Build and insert \p Sin, \p Cos = G_FSINCOS \p Src
	public MachineInstr BuildFSincos(DstOp sin, DstOp cos, SrcOp src, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FSINCOS, scope DstOp[](sin,
		cos), src, flags);

	/// Build and insert \p Fract, \p Int = G_FMODF \p Src
	public MachineInstr BuildModf(DstOp fract, DstOp intValue, SrcOp src, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FMODF, scope DstOp[](fract, intValue), src, flags);

	/// Build and insert \p Res = G_FCOPYSIGN \p Op0, \p Op1
	public MachineInstr BuildFCopysign(DstOp dst, SrcOp src0, SrcOp src1) => BuildInstr(TargetOpcode.G_FCOPYSIGN, dst, src0, src1);

	/// Build and insert \p Res = G_UITOFP \p Src0
	public MachineInstr BuildUITOFP(DstOp dst, SrcOp src0) => BuildInstr(TargetOpcode.G_UITOFP, dst, src0);

	/// Build and insert \p Res = G_SITOFP \p Src0
	public MachineInstr BuildSITOFP(DstOp dst, SrcOp src0) => BuildInstr(TargetOpcode.G_SITOFP, dst, src0);

	/// Build and insert \p Res = G_FPTOUI \p Src0
	public MachineInstr BuildFPTOUI(DstOp dst, SrcOp src0) => BuildInstr(TargetOpcode.G_FPTOUI, dst, src0);

	/// Build and insert \p Res = G_FPTOSI \p Src0
	public MachineInstr BuildFPTOSI(DstOp dst, SrcOp src0) => BuildInstr(TargetOpcode.G_FPTOSI, dst, src0);

	/// Build and insert \p Res = G_FPTOUI_SAT \p Src0
	public MachineInstr BuildFPTOUISAT(DstOp dst, SrcOp src0) => BuildInstr(TargetOpcode.G_FPTOUI_SAT, dst, src0);

	/// Build and insert \p Res = G_FPTOSI_SAT \p Src0
	public MachineInstr BuildFPTOSISAT(DstOp dst, SrcOp src0) => BuildInstr(TargetOpcode.G_FPTOSI_SAT, dst, src0);

	/// Build and insert \p Dst = G_INTRINSIC_ROUNDEVEN \p Src0, \p Src1
	public MachineInstr BuildIntrinsicRoundeven(DstOp dst, SrcOp src0, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_INTRINSIC_ROUNDEVEN, dst, src0, flags);

	/// Build and insert \p Res = G_SMIN \p Op0, \p Op1
	public MachineInstr BuildSMin(DstOp dst, SrcOp src0, SrcOp src1) => BuildInstr(TargetOpcode.G_SMIN, dst, src0, src1);

	/// Build and insert \p Res = G_SMAX \p Op0, \p Op1
	public MachineInstr BuildSMax(DstOp dst, SrcOp src0, SrcOp src1) => BuildInstr(TargetOpcode.G_SMAX, dst, src0, src1);

	/// Build and insert \p Res = G_UMIN \p Op0, \p Op1
	public MachineInstr BuildUMin(DstOp dst, SrcOp src0, SrcOp src1) => BuildInstr(TargetOpcode.G_UMIN, dst, src0, src1);

	/// Build and insert \p Res = G_UMAX \p Op0, \p Op1
	public MachineInstr BuildUMax(DstOp dst, SrcOp src0, SrcOp src1) => BuildInstr(TargetOpcode.G_UMAX, dst, src0, src1);

	/// Build and insert \p Dst = G_ABS \p Src
	public MachineInstr BuildAbs(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_ABS, dst, src);

	/// Build and insert \p Res = G_VECREDUCE_SEQ_FADD \p ScalarIn, \p VecIn
	/// \p ScalarIn is the scalar accumulator input to start the sequential
	/// reduction operation of \p VecIn.
	public MachineInstr BuildVecReduceSeqFAdd(DstOp dst, SrcOp scalarIn, SrcOp vecIn) => BuildInstr(TargetOpcode.G_VECREDUCE_SEQ_FADD, dst, scalarIn, vecIn);

	/// Build and insert \p Res = G_VECREDUCE_SEQ_FMUL \p ScalarIn, \p VecIn
	/// \p ScalarIn is the scalar accumulator input to start the sequential
	/// reduction operation of \p VecIn.
	public MachineInstr BuildVecReduceSeqFMul(DstOp dst, SrcOp scalarIn, SrcOp vecIn) => BuildInstr(TargetOpcode.G_VECREDUCE_SEQ_FMUL, dst, scalarIn, vecIn);

	/// Build and insert \p Res = G_VECREDUCE_FADD \p Src
	/// \p ScalarIn is the scalar accumulator input to the reduction operation of
	/// \p VecIn.
	public MachineInstr BuildVecReduceFAdd(DstOp dst, SrcOp scalarIn, SrcOp vecIn) => BuildInstr(TargetOpcode.G_VECREDUCE_FADD, dst, scalarIn, vecIn);

	/// Build and insert \p Res = G_VECREDUCE_FMUL \p Src
	/// \p ScalarIn is the scalar accumulator input to the reduction operation of
	/// \p VecIn.
	public MachineInstr BuildVecReduceFMul(DstOp dst, SrcOp scalarIn, SrcOp vecIn) => BuildInstr(TargetOpcode.G_VECREDUCE_FMUL, dst, scalarIn, vecIn);

	/// Build and insert \p Res = G_VECREDUCE_FMAX \p Src
	public MachineInstr BuildVecReduceFMax(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_VECREDUCE_FMAX, dst, src);

	/// Build and insert \p Res = G_VECREDUCE_FMIN \p Src
	public MachineInstr BuildVecReduceFMin(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_VECREDUCE_FMIN, dst, src);

	/// Build and insert \p Res = G_VECREDUCE_FMAXIMUM \p Src
	public MachineInstr BuildVecReduceFMaximum(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_VECREDUCE_FMAXIMUM, dst, src);

	/// Build and insert \p Res = G_VECREDUCE_FMINIMUM \p Src
	public MachineInstr BuildVecReduceFMinimum(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_VECREDUCE_FMINIMUM, dst, src);

	/// Build and insert \p Res = G_VECREDUCE_ADD \p Src
	public MachineInstr BuildVecReduceAdd(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_VECREDUCE_ADD, dst, src);

	/// Build and insert \p Res = G_VECREDUCE_MUL \p Src
	public MachineInstr BuildVecReduceMul(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_VECREDUCE_MUL, dst, src);

	/// Build and insert \p Res = G_VECREDUCE_AND \p Src
	public MachineInstr BuildVecReduceAnd(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_VECREDUCE_AND, dst, src);

	/// Build and insert \p Res = G_VECREDUCE_OR \p Src
	public MachineInstr BuildVecReduceOr(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_VECREDUCE_OR, dst, src);

	/// Build and insert \p Res = G_VECREDUCE_XOR \p Src
	public MachineInstr BuildVecReduceXor(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_VECREDUCE_XOR, dst, src);

	/// Build and insert \p Res = G_VECREDUCE_SMAX \p Src
	public MachineInstr BuildVecReduceSMax(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_VECREDUCE_SMAX, dst, src);

	/// Build and insert \p Res = G_VECREDUCE_SMIN \p Src
	public MachineInstr BuildVecReduceSMin(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_VECREDUCE_SMIN, dst, src);

	/// Build and insert \p Res = G_VECREDUCE_UMAX \p Src
	public MachineInstr BuildVecReduceUMax(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_VECREDUCE_UMAX, dst, src);

	/// Build and insert \p Res = G_VECREDUCE_UMIN \p Src
	public MachineInstr BuildVecReduceUMin(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_VECREDUCE_UMIN, dst, src);

	/// Build and insert G_MEMCPY or G_MEMMOVE
	public MachineInstr BuildMemTransferInst(int opcode, SrcOp dstPtr, SrcOp srcPtr, SrcOp size, MachineMemOperand dstMMO, MachineMemOperand srcMMO)
	{
		let mib = BuildInstr(opcode, Span<DstOp>(), scope SrcOp[](dstPtr, srcPtr, size, (int64)0));
		mib.Memory(dstMMO);
		mib.Memory(srcMMO);
		return mib;
	}

	public MachineInstr BuildMemCpy(SrcOp dstPtr, SrcOp srcPtr, SrcOp size, MachineMemOperand dstMMO,
		MachineMemOperand srcMMO) => BuildMemTransferInst(TargetOpcode.G_MEMCPY, dstPtr, srcPtr, size, dstMMO, srcMMO);

	/// Build and insert G_TRAP or G_DEBUGTRAP
	public MachineInstr BuildTrap(bool debug = false) => BuildInstr(debug ? TargetOpcode.G_DEBUGTRAP : TargetOpcode.G_TRAP);

	/// Build and insert \p Dst = G_SBFX \p Src, \p LSB, \p Width.
	public MachineInstr BuildSbfx(DstOp dst, SrcOp src, SrcOp lsb, SrcOp width) => BuildInstr(TargetOpcode.G_SBFX, dst, src, lsb, width);

	/// Build and insert \p Dst = G_UBFX \p Src, \p LSB, \p Width.
	public MachineInstr BuildUbfx(DstOp dst, SrcOp src, SrcOp lsb, SrcOp width) => BuildInstr(TargetOpcode.G_UBFX, dst, src, lsb, width);

	/// Build and insert \p Dst = G_ROTR \p Src, \p Amt
	public MachineInstr BuildRotateRight(DstOp dst, SrcOp src, SrcOp amt) => BuildInstr(TargetOpcode.G_ROTR, dst, src, amt);

	/// Build and insert \p Dst = G_ROTL \p Src, \p Amt
	public MachineInstr BuildRotateLeft(DstOp dst, SrcOp src, SrcOp amt) => BuildInstr(TargetOpcode.G_ROTL, dst, src, amt);

	/// Build and insert \p Dst = G_BITREVERSE \p Src
	public MachineInstr BuildBitReverse(DstOp dst, SrcOp src) => BuildInstr(TargetOpcode.G_BITREVERSE, dst, src);

	/// Build and insert \p Dst = G_GET_FPENV
	public MachineInstr BuildGetFPEnv(DstOp dst) => BuildInstr(TargetOpcode.G_GET_FPENV, dst, Span<SrcOp>());

	/// Build and insert G_SET_FPENV \p Src
	public MachineInstr BuildSetFPEnv(SrcOp src) => BuildInstr(TargetOpcode.G_SET_FPENV, Span<DstOp>(), src);

	/// Build and insert G_RESET_FPENV
	public MachineInstr BuildResetFPEnv() => BuildInstr(TargetOpcode.G_RESET_FPENV, Span<DstOp>(), Span<SrcOp>());

	/// Build and insert \p Dst = G_GET_FPMODE
	public MachineInstr BuildGetFPMode(DstOp dst) => BuildInstr(TargetOpcode.G_GET_FPMODE, dst, Span<SrcOp>());

	/// Build and insert G_SET_FPMODE \p Src
	public MachineInstr BuildSetFPMode(SrcOp src) => BuildInstr(TargetOpcode.G_SET_FPMODE, Span<DstOp>(), src);

	/// Build and insert G_RESET_FPMODE
	public MachineInstr BuildResetFPMode() => BuildInstr(TargetOpcode.G_RESET_FPMODE, Span<DstOp>(), Span<SrcOp>());

	/// Build and insert \p Dst = G_GET_ROUNDING
	public MachineInstr BuildGetRounding(DstOp dst) => BuildInstr(TargetOpcode.G_GET_ROUNDING, dst, Span<SrcOp>());

	/// Build and insert G_SET_ROUNDING
	public MachineInstr BuildSetRounding(SrcOp src) => BuildInstr(TargetOpcode.G_SET_ROUNDING, Span<DstOp>(), src);

	public MachineInstr BuildFIDbgValue(int fi, MDNode variable, MDNode expr)
	{
		return InsertInstr(BuildInstrNoInsert(TargetOpcode.DBG_VALUE).Frame((.)fi).Imm(0).Add(.Metadata(variable)).Add(.Metadata(expr)));
	}

	public MachineInstr BuildDbgLabel(MDNode label)
	{
		let mib = BuildInstr(TargetOpcode.DBG_LABEL);
		return mib.Add(.Metadata(label));
	}

	public MachineInstr BuildDynStackAlloc(DstOp res, SrcOp size, uint64 alignment)
	{
		let mib = BuildInstr(TargetOpcode.G_DYN_STACKALLOC);
		res.AddTo(mRegInfo, mib);
		size.AddTo(mib);
		mib.Imm((int64)alignment);
		return mib;
	}

	public MachineInstr BuildFrameIndex(DstOp res, int idx)
	{
		let mib = BuildInstr(TargetOpcode.G_FRAME_INDEX);
		res.AddTo(mRegInfo, mib);
		mib.Frame((.)idx);
		return mib;
	}

	public MachineInstr BuildGlobalValue(DstOp res, GlobalValue gv)
	{
		let mib = BuildInstr(TargetOpcode.G_GLOBAL_VALUE);
		res.AddTo(mRegInfo, mib);
		mib.Add(.Global(gv));
		return mib;
	}

	public MachineInstr BuildConstantPool(DstOp res, int idx)
	{
		let mib = BuildInstr(TargetOpcode.G_CONSTANT_POOL);
		res.AddTo(mRegInfo, mib);
		mib.Add(.ConstantPool(idx));
		return mib;
	}

	public MachineInstr BuildJumpTable(LLT ptrTy, int jti) => BuildInstr(TargetOpcode.G_JUMP_TABLE, ptrTy, Span<SrcOp>()).Add(.JumpTable(jti));

	public MachineInstr BuildPtrAdd(DstOp res, SrcOp op0, SrcOp op1, MachineInstr.Flags flags = .None)
	{
		return BuildInstr(TargetOpcode.G_PTR_ADD, res, op0, op1, flags);
	}

	public MachineInstr BuildObjectPtrOffset(DstOp res, SrcOp op0, SrcOp op1) => BuildPtrAdd(res, op0, op1, MachineInstr.Flags.NoUWrap | MachineInstr.Flags.InBounds);

	public MachineInstr MaterializePtrAdd(ref Register res, Register op0, LLT valueTy, uint64 value, MachineInstr.Flags flags = .None)
	{
		if (value == 0)
		{
			res = op0;
			return null;
		}
		res = mRegInfo.CreateGeneric(mRegInfo.GetType(op0));
		let cst = BuildConstant(valueTy, (int64)value);
		return BuildPtrAdd(res, op0, cst[0].Reg, flags);
	}

	public MachineInstr MaterializeObjectPtrOffset(ref Register res, Register op0, LLT valueTy, uint64 value) => MaterializePtrAdd(ref res, op0, valueTy, value,
		MachineInstr.Flags.NoUWrap | MachineInstr.Flags.InBounds);

	public MachineInstr BuildMaskLowPtrBits(DstOp res, SrcOp op0, uint32 numBits)
	{
		let ptrTy = res.GetType(mRegInfo);
		let maskTy = LLT.Scalar(ptrTy.Bits);
		let maskReg = mRegInfo.CreateGeneric(maskTy);
		BuildConstant(maskReg, -1L << numBits);
		return BuildPtrMask(res, op0, maskReg);
	}

	public MachineInstr BuildPadVectorWithUndefElements(DstOp res, SrcOp op0)
	{
		let resTy = res.GetType(mRegInfo);
		let op0Ty = op0.GetType(mRegInfo);
		let regs = scope List<Register>();
		if (op0Ty.IsVector)
		{
			let unmerge = BuildUnmerge(op0Ty.Element, op0);
			for (let op in unmerge.ExplicitDefs)
				regs.Add(op.Reg);
		}
		else
			regs.Add(op0.Reg);
		let undef = BuildUndef(op0Ty.IsVector ? op0Ty.Element : op0Ty)[0].Reg;
		int numberOfPadElts = resTy.Count - regs.Count;
		for (int i < numberOfPadElts)
			regs.Add(undef);
		return BuildMergeLikeInstr(res, regs);
	}

	public MachineInstr BuildDeleteTrailingVectorElements(DstOp res, SrcOp op0)
	{
		let resTy = res.GetType(mRegInfo);
		let op0Ty = op0.GetType(mRegInfo);
		let unmerge = BuildUnmerge(op0Ty.Element, op0);
		if (resTy.IsScalar)
			return BuildCopy(res, unmerge[0].Reg);
		let regs = scope List<Register>();
		for (int i < resTy.Count)
			regs.Add(unmerge[i].Reg);
		return BuildMergeLikeInstr(res, regs);
	}

	public MachineInstr BuildBr(MachineBasicBlock dest)
	{
		return BuildInstr(TargetOpcode.G_BR).Block(dest);
	}

	public MachineInstr BuildBrIndirect(Register tgt)
	{
		return BuildInstr(TargetOpcode.G_BRINDIRECT).Use(tgt);
	}

	public MachineInstr BuildBrJT(Register tablePtr, int jti, Register indexReg)
	{
		return BuildInstr(TargetOpcode.G_BRJT).Use(tablePtr).Add(.JumpTable(jti)).Use(indexReg);
	}

	public MachineInstr BuildCopy(DstOp res, SrcOp op) => BuildInstr(TargetOpcode.COPY, res, op);

	public virtual MachineInstr BuildConstant(DstOp res, ConstantInt val)
	{
		let ty = res.GetType(mRegInfo);
		let eltTy = ty.ScalarType;
		if (ty.IsFixedVector)
		{
			let constValue = BuildInstr(TargetOpcode.G_CONSTANT).Def(mRegInfo.CreateGeneric(eltTy)).Add(.CImm(val));
			return BuildSplatBuildVector(res, constValue);
		}
		let constValue = BuildInstr(TargetOpcode.G_CONSTANT);
		constValue.mDebugLoc = null;
		res.AddTo(mRegInfo, constValue);
		constValue.Add(.CImm(val));
		return constValue;
	}

	public MachineInstr BuildConstant(DstOp res, int64 val)
	{
		let intN = Context.GetInt(res.GetType(mRegInfo).ScalarBits);
		let ci = (ConstantInt)Context.GetInt(intN, (uint64)val, true);
		return BuildConstant(res, ci);
	}

	public virtual MachineInstr BuildFConstant(DstOp res, ConstantFP val)
	{
		let ty = res.GetType(mRegInfo);
		let eltTy = ty.ScalarType;
		if (ty.IsFixedVector)
		{
			let constValue = BuildInstr(TargetOpcode.G_FCONSTANT).Def(mRegInfo.CreateGeneric(eltTy)).Add(.FPImm(val));
			return BuildSplatBuildVector(res, constValue);
		}
		let constValue = BuildInstr(TargetOpcode.G_FCONSTANT);
		constValue.mDebugLoc = null;
		res.AddTo(mRegInfo, constValue);
		constValue.Add(.FPImm(val));
		return constValue;
	}

	public MachineInstr BuildConstant(DstOp res, APInt val)
	{
		let ci = (ConstantInt)Context.GetInt(Context.GetInt(val.Width), val);
		return BuildConstant(res, ci);
	}

	public MachineInstr BuildFConstant(DstOp res, double val)
	{
		let dstTy = res.GetType(mRegInfo);
		let cfp = GetFP(GISel.GetAPFloatFromSize(val, dstTy.ScalarBits));
		return BuildFConstant(res, cfp);
	}

	public MachineInstr BuildFConstant(DstOp res, APFloat val)
	{
		let cfp = GetFP(val);
		return BuildFConstant(res, cfp);
	}

	public MachineInstr BuildBrCond(SrcOp tst, MachineBasicBlock dest)
	{
		let mib = BuildInstr(TargetOpcode.G_BRCOND);
		tst.AddTo(mib);
		mib.Block(dest);
		return mib;
	}

	public MachineInstr BuildLoad(DstOp dst, SrcOp addr, MachinePointerInfo ptrInfo, uint64 alignment, MachineMemOperand.Flags mmoFlags = default,
		AAMDNodes aaInfo = default)
	{
		var mmoFlags;
		mmoFlags |= MachineMemOperand.Flags.Load;
		let ty = dst.GetType(mRegInfo);
		let mmo = mFunc.CreateMemOperand(ptrInfo, mmoFlags, ty, alignment, aaInfo);
		return BuildLoad(dst, addr, mmo);
	}

	public MachineInstr BuildLoadInstr(int opcode, DstOp res, SrcOp addr, MachineMemOperand mmo)
	{
		let mib = BuildInstr(opcode);
		res.AddTo(mRegInfo, mib);
		addr.AddTo(mib);
		mib.Memory(mmo);
		return mib;
	}

	public MachineInstr BuildLoadFromOffset(DstOp dst, SrcOp basePtr, MachineMemOperand baseMMO, int64 offset)
	{
		let loadTy = dst.GetType(mRegInfo);
		let offsetMMO = mFunc.CreateMemOperand(baseMMO, offset, loadTy);
		if (offset == 0)
			return BuildLoad(dst, basePtr, offsetMMO);
		let ptrTy = basePtr.GetType(mRegInfo);
		let offsetTy = LLT.Scalar(ptrTy.Bits);
		let constOffset = BuildConstant(offsetTy, offset);
		let ptr = BuildPtrAdd(ptrTy, basePtr, constOffset);
		return BuildLoad(dst, ptr, offsetMMO);
	}

	public MachineInstr BuildStore(SrcOp val, SrcOp addr, MachineMemOperand mmo)
	{
		let mib = BuildInstr(TargetOpcode.G_STORE);
		val.AddTo(mib);
		addr.AddTo(mib);
		mib.Memory(mmo);
		return mib;
	}

	public MachineInstr BuildStore(SrcOp val, SrcOp addr, MachinePointerInfo ptrInfo, uint64 alignment, MachineMemOperand.Flags mmoFlags = default,
		AAMDNodes aaInfo = default)
	{
		var mmoFlags;
		mmoFlags |= MachineMemOperand.Flags.Store;
		let ty = val.GetType(mRegInfo);
		let mmo = mFunc.CreateMemOperand(ptrInfo, mmoFlags, ty, alignment, aaInfo);
		return BuildStore(val, addr, mmo);
	}

	public MachineInstr BuildAnyExt(DstOp res, SrcOp op) => BuildInstr(TargetOpcode.G_ANYEXT, res, op);

	public MachineInstr BuildSExt(DstOp res, SrcOp op) => BuildInstr(TargetOpcode.G_SEXT, res, op);

	public MachineInstr BuildZExt(DstOp res, SrcOp op, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_ZEXT, res, op, flags);

	public int32 GetBoolExtOp(bool isVec, bool isFP)
	{
		let tli = mFunc.mSubtarget.TargetLowering;
		switch (tli.GetBooleanContents(isVec, isFP))
		{
		case BooleanContent.ZeroOrNegativeOne:
			return TargetOpcode.G_SEXT;
		case BooleanContent.ZeroOrOne:
			return TargetOpcode.G_ZEXT;
		default:
			return TargetOpcode.G_ANYEXT;
		}
	}

	public MachineInstr BuildBoolExt(DstOp res, SrcOp op, bool isFP)
	{
		let extOp = GetBoolExtOp(mRegInfo.GetType(op.Reg).IsVector, isFP);
		return BuildInstr(extOp, res, op);
	}

	public MachineInstr BuildBoolExtInReg(DstOp res, SrcOp op, bool isVector, bool isFP)
	{
		let tli = mFunc.mSubtarget.TargetLowering;
		switch (tli.GetBooleanContents(isVector, isFP))
		{
		case BooleanContent.ZeroOrNegativeOne:
			return BuildSExtInReg(res, op, 1);
		case BooleanContent.ZeroOrOne:
			return BuildZExtInReg(res, op, 1);
		case BooleanContent.Undefined:
			return BuildCopy(res, op);
		}
		Runtime.FatalError("unexpected BooleanContent");
	}

	public MachineInstr BuildExtOrTrunc(int32 extOpc, DstOp res, SrcOp op)
	{
		int32 opcode = TargetOpcode.COPY;
		if (res.GetType(mRegInfo).Bits > op.GetType(mRegInfo).Bits)
			opcode = extOpc;
		else if (res.GetType(mRegInfo).Bits < op.GetType(mRegInfo).Bits)
			opcode = TargetOpcode.G_TRUNC;
		else
		{
		}
		return BuildInstr(opcode, res, op);
	}

	public MachineInstr BuildSExtOrTrunc(DstOp res, SrcOp op) => BuildExtOrTrunc(TargetOpcode.G_SEXT, res, op);

	public MachineInstr BuildZExtOrTrunc(DstOp res, SrcOp op) => BuildExtOrTrunc(TargetOpcode.G_ZEXT, res, op);

	public MachineInstr BuildAnyExtOrTrunc(DstOp res, SrcOp op) => BuildExtOrTrunc(TargetOpcode.G_ANYEXT, res, op);

	public MachineInstr BuildZExtInReg(DstOp res, SrcOp op, int64 immOp)
	{
		let resTy = res.GetType(mRegInfo);
		let mask = BuildConstant(resTy, APInt.LowBitsSet(resTy.ScalarBits, immOp));
		return BuildAnd(res, op, mask);
	}

	public MachineInstr BuildCast(DstOp dst, SrcOp src)
	{
		let srcTy = src.GetType(mRegInfo);
		let dstTy = dst.GetType(mRegInfo);
		if (srcTy == dstTy)
			return BuildCopy(dst, src);
		int32 opcode = 0;
		if (srcTy.IsPointerOrPointerVector)
			opcode = TargetOpcode.G_PTRTOINT;
		else if (dstTy.IsPointerOrPointerVector)
			opcode = TargetOpcode.G_INTTOPTR;
		else
			opcode = TargetOpcode.G_BITCAST;
		return BuildInstr(opcode, dst, src);
	}

	public MachineInstr BuildExtract(DstOp dst, SrcOp src, uint64 index)
	{
		let srcTy = src.GetType(mRegInfo);
		let dstTy = dst.GetType(mRegInfo);
		if (dstTy.Bits == srcTy.Bits)
			return BuildCast(dst, src);
		let extract = BuildInstr(TargetOpcode.G_EXTRACT);
		dst.AddTo(mRegInfo, extract);
		src.AddTo(extract);
		extract.Imm((int64)index);
		return extract;
	}

	public MachineInstr BuildUndef(DstOp res) => BuildInstr(TargetOpcode.G_IMPLICIT_DEF, res, Span<SrcOp>());

	public MachineInstr BuildMergeValues(DstOp res, Span<Register> ops)
	{
		let tmpVec = scope List<SrcOp>();
		for (let one in ops)
			tmpVec.Add(one);
		return BuildInstr(TargetOpcode.G_MERGE_VALUES, res, tmpVec);
	}

	public MachineInstr BuildMergeLikeInstr(DstOp res, Span<Register> ops)
	{
		let tmpVec = scope List<SrcOp>();
		for (let one in ops)
			tmpVec.Add(one);
		return BuildInstr(GetOpcodeForMerge(res, tmpVec), res, tmpVec);
	}

	public int32 GetOpcodeForMerge(DstOp dstOp, Span<SrcOp> srcOps)
	{
		if (dstOp.GetType(mRegInfo).IsVector)
		{
			if (srcOps[0].GetType(mRegInfo).IsVector)
				return TargetOpcode.G_CONCAT_VECTORS;
			return TargetOpcode.G_BUILD_VECTOR;
		}
		return TargetOpcode.G_MERGE_VALUES;
	}

	public MachineInstr BuildUnmerge(Span<LLT> res, SrcOp op)
	{
		let tmpVec = scope List<DstOp>();
		for (let one in res)
			tmpVec.Add(one);
		return BuildInstr(TargetOpcode.G_UNMERGE_VALUES, tmpVec, op);
	}

	public MachineInstr BuildUnmerge(LLT res, SrcOp op)
	{
		int numReg = op.GetType(mRegInfo).Bits / res.Bits;
		let tmpVec = scope List<DstOp>()..Resize(numReg, res);
		return BuildInstr(TargetOpcode.G_UNMERGE_VALUES, tmpVec, op);
	}

	public MachineInstr BuildUnmerge(VRegAttrs attrs, SrcOp op)
	{
		let opTy = op.GetType(mRegInfo);
		int numRegs = opTy.Bits / attrs.mTy.Bits;
		let tmpVec = scope List<DstOp>()..Resize(numRegs, attrs);
		return BuildInstr(TargetOpcode.G_UNMERGE_VALUES, tmpVec, op);
	}

	public MachineInstr BuildUnmerge(Span<Register> res, SrcOp op)
	{
		let tmpVec = scope List<DstOp>();
		for (let one in res)
			tmpVec.Add(one);
		return BuildInstr(TargetOpcode.G_UNMERGE_VALUES, tmpVec, op);
	}

	public MachineInstr BuildBuildVector(DstOp res, Span<Register> ops)
	{
		let tmpVec = scope List<SrcOp>();
		for (let one in ops)
			tmpVec.Add(one);
		return BuildInstr(TargetOpcode.G_BUILD_VECTOR, res, tmpVec);
	}

	public MachineInstr BuildBuildVectorConstant(DstOp res, Span<APInt> ops)
	{
		let tmpVec = scope List<SrcOp>();
		tmpVec.Reserve(ops.Count);
		let eltTy = res.GetType(mRegInfo).Element;
		for (let op in ops)
			tmpVec.Add(BuildConstant(eltTy, op));
		return BuildInstr(TargetOpcode.G_BUILD_VECTOR, res, tmpVec);
	}

	public MachineInstr BuildSplatBuildVector(DstOp res, SrcOp src)
	{
		let tmpVec = scope List<SrcOp>()..Resize(res.GetType(mRegInfo).Count, src);
		return BuildInstr(TargetOpcode.G_BUILD_VECTOR, res, tmpVec);
	}

	public MachineInstr BuildBuildVectorTrunc(DstOp res, Span<Register> ops)
	{
		let tmpVec = scope List<SrcOp>();
		for (let one in ops)
			tmpVec.Add(one);
		if (tmpVec[0].GetType(mRegInfo).Bits == res.GetType(mRegInfo).Element.Bits)
			return BuildInstr(TargetOpcode.G_BUILD_VECTOR, res, tmpVec);
		return BuildInstr(TargetOpcode.G_BUILD_VECTOR_TRUNC, res, tmpVec);
	}

	public MachineInstr BuildShuffleSplat(DstOp res, SrcOp src)
	{
		let dstTy = res.GetType(mRegInfo);
		let undefVec = BuildUndef(dstTy);
		let zero = BuildConstant(LLT.Scalar(64), 0);
		let insElt = BuildInsertVectorElement(dstTy, undefVec, src, zero);
		let zeroMask = scope List<int32>()..Resize(dstTy.Count);
		return BuildShuffleVector(dstTy, insElt, undefVec, zeroMask);
	}

	public MachineInstr BuildSplatVector(DstOp res, SrcOp src)
	{
		return BuildInstr(TargetOpcode.G_SPLAT_VECTOR, res, src);
	}

	public MachineInstr BuildShuffleVector(DstOp res, SrcOp src1, SrcOp src2, Span<int32> mask)
	{
		let dstTy = res.GetType(mRegInfo);
		let src1Ty = src1.GetType(mRegInfo);
		let src2Ty = src2.GetType(mRegInfo);
		let dstElemTy = dstTy.ScalarType;
		let elemTy1 = src1Ty.ScalarType;
		let elemTy2 = src2Ty.ScalarType;
		let maskAlloc = CopyMask(mask);
		return BuildInstr(TargetOpcode.G_SHUFFLE_VECTOR, res, src1, src2).Add(.ShuffleMask(maskAlloc));
	}

	public MachineInstr BuildConcatVectors(DstOp res, Span<Register> ops)
	{
		let tmpVec = scope List<SrcOp>();
		for (let one in ops)
			tmpVec.Add(one);
		return BuildInstr(TargetOpcode.G_CONCAT_VECTORS, res, tmpVec);
	}

	public MachineInstr BuildInsert(DstOp res, SrcOp src, SrcOp op, int index)
	{
		if (res.GetType(mRegInfo).Bits == op.GetType(mRegInfo).Bits)
			return BuildCast(res, op);
		return BuildInstr(TargetOpcode.G_INSERT, res, src, op, (uint64)index);
	}

	public MachineInstr BuildStepVector(DstOp res, int step)
	{
		int bitwidth = res.GetType(mRegInfo).Element.Bits;
		let ci = (ConstantInt)Context.GetInt(Context.GetInt(bitwidth), (uint64)step);
		let stepVector = BuildInstr(TargetOpcode.G_STEP_VECTOR);
		stepVector.mDebugLoc = null;
		res.AddTo(mRegInfo, stepVector);
		stepVector.Add(.CImm(ci));
		return stepVector;
	}

	public MachineInstr BuildVScale(DstOp res, int minElts)
	{
		let intN = Context.GetInt(res.GetType(mRegInfo).ScalarBits);
		let ci = (ConstantInt)Context.GetInt(intN, (uint64)minElts);
		return BuildVScale(res, ci);
	}

	public MachineInstr BuildVScale(DstOp res, ConstantInt minElts)
	{
		let vScale = BuildInstr(TargetOpcode.G_VSCALE);
		vScale.mDebugLoc = null;
		res.AddTo(mRegInfo, vScale);
		vScale.Add(.CImm(minElts));
		return vScale;
	}

	public MachineInstr BuildVScale(DstOp res, APInt minElts)
	{
		let ci = (ConstantInt)Context.GetInt(Context.GetInt(minElts.Width), minElts);
		return BuildVScale(res, ci);
	}

	public static int32 GetIntrinsicOpcode(bool hasSideEffects, bool isConvergent)
	{
		if (hasSideEffects && isConvergent)
			return TargetOpcode.G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS;
		if (hasSideEffects)
			return TargetOpcode.G_INTRINSIC_W_SIDE_EFFECTS;
		if (isConvergent)
			return TargetOpcode.G_INTRINSIC_CONVERGENT;
		return TargetOpcode.G_INTRINSIC;
	}

	public MachineInstr BuildIntrinsic(Intrinsic intrinsic, Span<Register> resultRegs, bool hasSideEffects, bool isConvergent)
	{
		let mib = BuildInstr(GetIntrinsicOpcode(hasSideEffects, isConvergent));
		for (let resultReg in resultRegs)
			mib.Def(resultReg);
		mib.Add(.IntrinsicID((int)intrinsic.mID));
		return mib;
	}

	public MachineInstr BuildIntrinsic(Intrinsic intrinsic, Span<Register> resultRegs)
	{
		let hasSideEffects = !intrinsic.DoesNotAccessMemory;
		let isConvergent = intrinsic.IsConvergent;
		return BuildIntrinsic(intrinsic, resultRegs, hasSideEffects, isConvergent);
	}

	public MachineInstr BuildIntrinsic(Intrinsic intrinsic, Span<DstOp> results, bool hasSideEffects, bool isConvergent)
	{
		let mib = BuildInstr(GetIntrinsicOpcode(hasSideEffects, isConvergent));
		for (let result in results)
			result.AddTo(mRegInfo, mib);
		mib.Add(.IntrinsicID((int)intrinsic.mID));
		return mib;
	}

	public MachineInstr BuildIntrinsic(Intrinsic intrinsic, Span<DstOp> results)
	{
		let hasSideEffects = !intrinsic.DoesNotAccessMemory;
		let isConvergent = intrinsic.IsConvergent;
		return BuildIntrinsic(intrinsic, results, hasSideEffects, isConvergent);
	}

	public MachineInstr BuildTrunc(DstOp res, SrcOp op, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_TRUNC, res, op, flags);

	public MachineInstr BuildFPTrunc(DstOp res, SrcOp op, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FPTRUNC, res, op, flags);

	public MachineInstr BuildICmp(CmpPredicate pred, DstOp res, SrcOp op0, SrcOp op1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_ICMP, res, pred, op0, op1, flags);

	public MachineInstr BuildFCmp(CmpPredicate pred, DstOp res, SrcOp op0, SrcOp op1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_FCMP, res, pred, op0, op1, flags);

	public MachineInstr BuildSCmp(DstOp res, SrcOp op0, SrcOp op1) => BuildInstr(TargetOpcode.G_SCMP, res, op0, op1);

	public MachineInstr BuildUCmp(DstOp res, SrcOp op0, SrcOp op1) => BuildInstr(TargetOpcode.G_UCMP, res, op0, op1);

	public MachineInstr BuildSelect(DstOp res, SrcOp tst, SrcOp op0, SrcOp op1, MachineInstr.Flags flags = .None) => BuildInstr(TargetOpcode.G_SELECT, res, tst, op0, op1, flags);

	public MachineInstr BuildInsertSubvector(DstOp res, SrcOp src0, SrcOp src1, int idx) => BuildInstr(TargetOpcode.G_INSERT_SUBVECTOR, res, src0, src1, (uint64)idx);

	public MachineInstr BuildExtractSubvector(DstOp res, SrcOp src, int idx) => BuildInstr(TargetOpcode.G_EXTRACT_SUBVECTOR, res, src, (uint64)idx);

	public MachineInstr BuildInsertVectorElement(DstOp res, SrcOp val, SrcOp elt, SrcOp idx) => BuildInstr(TargetOpcode.G_INSERT_VECTOR_ELT, res, val, elt, idx);

	public MachineInstr BuildExtractVectorElement(DstOp res, SrcOp val, SrcOp idx) => BuildInstr(TargetOpcode.G_EXTRACT_VECTOR_ELT, res, val, idx);

	public MachineInstr BuildAtomicCmpXchgWithSuccess(DstOp oldValRes, DstOp successRes, SrcOp addr, SrcOp cmpVal, SrcOp newVal, MachineMemOperand mmo)
	{
		let mib = BuildInstr(TargetOpcode.G_ATOMIC_CMPXCHG_WITH_SUCCESS);
		oldValRes.AddTo(mRegInfo, mib);
		successRes.AddTo(mRegInfo, mib);
		addr.AddTo(mib);
		cmpVal.AddTo(mib);
		newVal.AddTo(mib);
		mib.Memory(mmo);
		return mib;
	}

	public MachineInstr BuildAtomicCmpXchg(DstOp oldValRes, SrcOp addr, SrcOp cmpVal, SrcOp newVal, MachineMemOperand mmo)
	{
		let mib = BuildInstr(TargetOpcode.G_ATOMIC_CMPXCHG);
		oldValRes.AddTo(mRegInfo, mib);
		addr.AddTo(mib);
		cmpVal.AddTo(mib);
		newVal.AddTo(mib);
		mib.Memory(mmo);
		return mib;
	}

	public MachineInstr BuildAtomicRMW(int opcode, DstOp oldValRes, SrcOp addr, SrcOp val, MachineMemOperand mmo)
	{
		let mib = BuildInstr(opcode);
		oldValRes.AddTo(mRegInfo, mib);
		addr.AddTo(mib);
		val.AddTo(mib);
		mib.Memory(mmo);
		return mib;
	}

	public MachineInstr BuildAtomicRMWXchg(Register oldValRes, Register addr, Register val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_XCHG,
		oldValRes, addr, val, mmo);

	public MachineInstr BuildAtomicRMWAdd(Register oldValRes, Register addr, Register val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_ADD,
		oldValRes, addr, val, mmo);

	public MachineInstr BuildAtomicRMWSub(Register oldValRes, Register addr, Register val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_SUB,
		oldValRes, addr, val, mmo);

	public MachineInstr BuildAtomicRMWAnd(Register oldValRes, Register addr, Register val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_AND,
		oldValRes, addr, val, mmo);

	public MachineInstr BuildAtomicRMWNand(Register oldValRes, Register addr, Register val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_NAND,
		oldValRes, addr, val, mmo);

	public MachineInstr BuildAtomicRMWOr(Register oldValRes, Register addr, Register val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_OR,
		oldValRes, addr, val, mmo);

	public MachineInstr BuildAtomicRMWXor(Register oldValRes, Register addr, Register val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_XOR,
		oldValRes, addr, val, mmo);

	public MachineInstr BuildAtomicRMWMax(Register oldValRes, Register addr, Register val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_MAX,
		oldValRes, addr, val, mmo);

	public MachineInstr BuildAtomicRMWMin(Register oldValRes, Register addr, Register val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_MIN,
		oldValRes, addr, val, mmo);

	public MachineInstr BuildAtomicRMWUmax(Register oldValRes, Register addr, Register val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_UMAX,
		oldValRes, addr, val, mmo);

	public MachineInstr BuildAtomicRMWUmin(Register oldValRes, Register addr, Register val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_UMIN,
		oldValRes, addr, val, mmo);

	public MachineInstr BuildAtomicRMWFAdd(DstOp oldValRes, SrcOp addr, SrcOp val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_FADD, oldValRes,
		addr, val, mmo);

	public MachineInstr BuildAtomicRMWFSub(DstOp oldValRes, SrcOp addr, SrcOp val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_FSUB, oldValRes,
		addr, val, mmo);

	public MachineInstr BuildAtomicRMWFMax(DstOp oldValRes, SrcOp addr, SrcOp val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_FMAX, oldValRes,
		addr, val, mmo);

	public MachineInstr BuildAtomicRMWFMin(DstOp oldValRes, SrcOp addr, SrcOp val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_FMIN, oldValRes,
		addr, val, mmo);

	public MachineInstr BuildAtomicRMWFMaximum(DstOp oldValRes, SrcOp addr, SrcOp val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_FMAXIMUM,
		oldValRes, addr, val, mmo);

	public MachineInstr BuildAtomicRMWFMinimum(DstOp oldValRes, SrcOp addr, SrcOp val, MachineMemOperand mmo) => BuildAtomicRMW(TargetOpcode.G_ATOMICRMW_FMINIMUM,
		oldValRes, addr, val, mmo);

	public MachineInstr BuildFence(int ordering, int scopeValue) => BuildInstr(TargetOpcode.G_FENCE).Imm(ordering).Imm(scopeValue);

	public MachineInstr BuildPrefetch(SrcOp addr, int rw, int locality, int cacheType, MachineMemOperand mmo)
	{
		let mib = BuildInstr(TargetOpcode.G_PREFETCH);
		addr.AddTo(mib);
		mib.Imm(rw).Imm(locality).Imm(cacheType);
		mib.Memory(mmo);
		return mib;
	}

	public MachineInstr BuildBlockAddress(Register res, BlockAddress ba) => BuildInstr(TargetOpcode.G_BLOCK_ADDR).Def(res).Add(.BlockAddress(ba));
}
