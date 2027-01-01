// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/GISel/X86InstructionSelector.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// Selects the instructions that the rules of the match table do not cover.
class X86InstructionSelector : InstructionSelector
{
	readonly X86Subtarget mSubtarget;
	TargetMachine mTM;
	bool mOptForSize;
	bool[cFeatures] mFeatures;
	static uint8[] sTable ~ delete _;

	static uint8[] Table
	{
		get
		{
			if (sTable == null)
				sTable = DecodeTable();
			return sTable;
		}
	}

	public this(X86Subtarget subtarget) : base(Table, .(&sTypeObjects, sTypeObjects.Count))
	{
		mSubtarget = subtarget;
	}

	IRFunction Source => mFunc.mSource;
	bool HasFramePointer => mFunc.mFrameLowering.HasFP(mFunc);
	bool ImportCallOptimization => Source.mModule.GetModuleFlag("import-call-optimization") != null;

	public override void SetupMF(MachineFunction func)
	{
		base.SetupMF(func);
		mTM = func.TargetMachine;
		mOptForSize = func.mSource.HasOptSize;
		ComputeFeatures();
	}

	TargetRegisterClass Class(int number) => mRegisterInfo.GetRegClass(number);
	RegisterBank GetBank(Register register) => mBanks.GetRegBank(register, mRegInfo, mRegisterInfo);
	int BankOf(Register register) => GetBank(register).mID;
	bool Constrain(Register register, TargetRegisterClass regClass) => RegisterBankInfo.ConstrainGenericRegister(register, regClass, mRegInfo) != null;
	bool Constrain(MachineInstr inst) => GISel.ConstrainSelectedInstRegOperands(inst, mInstrInfo, mRegisterInfo, mBanks);
	/// Makes an instruction in front of another one.
	MachineInstr Build(MachineInstr before, int opcode) => mFunc.Build(before.mParent, before, opcode, before.mDebugLoc);

	TargetRegisterClass GetRegClass(LLT type, RegisterBank bank)
	{
		let bits = type.Bits;
		let wide = mSubtarget.HasAVX512;
		switch (bank.mID)
		{
		case X86RegisterBankInfo.cGPR:
			if (bits <= 8)
				return Class(X86RegClass.GR8);
			switch (bits)
			{
			case 16: return Class(X86RegClass.GR16);
			case 32: return Class(X86RegClass.GR32);
			case 64: return Class(X86RegClass.GR64);
			}
		case X86RegisterBankInfo.cVECR:
			switch (bits)
			{
			case 16: return Class(wide ? X86RegClass.FR16X : X86RegClass.FR16);
			case 32: return Class(wide ? X86RegClass.FR32X : X86RegClass.FR32);
			case 64: return Class(wide ? X86RegClass.FR64X : X86RegClass.FR64);
			case 128: return Class(wide ? X86RegClass.VR128X : X86RegClass.VR128);
			case 256: return Class(wide ? X86RegClass.VR256X : X86RegClass.VR256);
			case 512: return Class(X86RegClass.VR512);
			}
		case X86RegisterBankInfo.cPSR:
			switch (bits)
			{
			case 32: return Class(X86RegClass.RFP32);
			case 64: return Class(X86RegClass.RFP64);
			case 80: return Class(X86RegClass.RFP80);
			}
		}
		CodeGenError.Fatal(scope $"no register class for {bits} bits in the bank {bank.mName} in the function '{Source.Name}'");
	}

	int GetSubRegIndex(TargetRegisterClass regClass)
	{
		switch (regClass.mID)
		{
		case X86RegClass.GR32: return X86.sub_32bit;
		case X86RegClass.GR16: return X86.sub_16bit;
		case X86RegClass.GR8: return X86.sub_8bit;
		default: return 0;
		}
	}

	TargetRegisterClass GetRegClassFromGRPhysReg(Register register)
	{
		for (let number in int[?](X86RegClass.GR64, X86RegClass.GR32, X86RegClass.GR16, X86RegClass.GR8))
		{
			if (Class(number).Contains(register.Physical))
				return Class(number);
		}
		Runtime.FatalError("no general register");
	}

	/// Gives the registers that debug information refers to a class.
	void SelectDebugInstr(MachineInstr inst)
	{
		for (let operand in inst.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsVirtual)
				continue;
			let register = operand.Reg;
			var regClass = mRegInfo.GetClass(register);
			if (regClass == null)
			{
				let bank = mRegInfo.GetBank(register);
				if (bank == null)
					break;
				regClass = GetRegClass(mRegInfo.GetType(register), bank);
			}
			Constrain(register, regClass);
		}
	}

	public override bool Select(MachineInstr inst)
	{
		if (!inst.IsPreISelOpcode)
		{
			// Certain instructions of the target also need some special handling.
			if (inst.Opcode == TargetOpcode.LOAD_STACK_GUARD)
				return false;
			if (inst.IsCopy)
				return SelectCopy(inst);
			if (inst.IsDebugInstr)
				SelectDebugInstr(inst);
			return true;
		}
		if (ExecuteMatchTable(inst))
			return true;
		switch (inst.Opcode)
		{
		case TargetOpcode.G_STORE, TargetOpcode.G_LOAD: return SelectLoadStoreOp(inst);
		case TargetOpcode.G_PTR_ADD, TargetOpcode.G_FRAME_INDEX: return SelectFrameIndexOrGep(inst);
		case TargetOpcode.G_GLOBAL_VALUE: return SelectGlobalValue(inst);
		case TargetOpcode.G_CONSTANT: return SelectConstant(inst);
		case TargetOpcode.G_FCONSTANT: return MaterializeFP(inst);
		case TargetOpcode.G_PTRTOINT, TargetOpcode.G_TRUNC: return SelectTruncOrPtrToInt(inst);
		case TargetOpcode.G_INTTOPTR, TargetOpcode.G_FREEZE: return SelectCopy(inst);
		case TargetOpcode.G_ZEXT: return SelectZext(inst);
		case TargetOpcode.G_ANYEXT: return SelectAnyext(inst);
		case TargetOpcode.G_ICMP: return SelectCmp(inst);
		case TargetOpcode.G_FCMP: return SelectFCmp(inst);
		case TargetOpcode.G_UADDE, TargetOpcode.G_UADDO, TargetOpcode.G_USUBE, TargetOpcode.G_USUBO: return SelectUAddSub(inst);
		case TargetOpcode.G_UNMERGE_VALUES: return SelectUnmergeValues(inst);
		case TargetOpcode.G_MERGE_VALUES, TargetOpcode.G_CONCAT_VECTORS: return SelectMergeValues(inst);
		case TargetOpcode.G_EXTRACT: return SelectExtract(inst);
		case TargetOpcode.G_INSERT: return SelectInsert(inst);
		case TargetOpcode.G_BRCOND: return SelectCondBranch(inst);
		case TargetOpcode.G_IMPLICIT_DEF, TargetOpcode.G_PHI: return SelectImplicitDefOrPHI(inst);
		case TargetOpcode.G_MUL, TargetOpcode.G_SMULH, TargetOpcode.G_UMULH, TargetOpcode.G_SDIV, TargetOpcode.G_UDIV, TargetOpcode.G_SREM, TargetOpcode.G_UREM:
			return SelectMulDivRem(inst);
		case TargetOpcode.G_SELECT: return SelectSelect(inst);
		default: return false;
		}
	}

	/// Finds an address that instructions can have in the definition of a pointer.
	bool SelectAddress(MachineInstr inst, ref X86AddressMode address)
	{
		switch (inst.Opcode)
		{
		case TargetOpcode.G_FRAME_INDEX:
			address.mFrameIndex = inst[1].Index;
			address.mIsFrameBase = true;
			return true;
		case TargetOpcode.G_PTR_ADD:
			let offset = GISel.GetIConstantVRegSExtVal(inst[2].Reg, mRegInfo);
			if (offset.HasValue && MathExtras.IsIntN(32, offset.Value))
			{
				address.mDisp = offset.Value;
				address.mBase = inst[1].Reg;
				return true;
			}
		case TargetOpcode.G_GLOBAL_VALUE:
			let global = inst[1].Global;
			// Thread-local variables and other code models have no code yet.
			if ((global.mThreadLocal != .None) || (mTM.mCodeModel != .Small))
				return false;
			address.mGlobal = global;
			address.mGlobalFlags = mSubtarget.ClassifyGlobalReference(global);
			// Nor does an address that has to be loaded or that is relative to a register.
			if (X86II.IsGlobalStubReference(address.mGlobalFlags) || X86II.IsGlobalRelativeToPICBase(address.mGlobalFlags))
				return false;
			if (mSubtarget.IsPICStyleRIPRel)
				address.mBase = X86.RIP;
			return true;
		case TargetOpcode.G_CONSTANT_POOL:
			if (mTM.mCodeModel == .Large)
				return false;
			address.mGlobalFlags = mSubtarget.ClassifyLocalReference(null);
			if (address.mGlobalFlags == X86II.MO_GOTOFF)
				address.mBase = ((X86InstrInfo)mInstrInfo).GetGlobalBaseReg(mFunc);
			else if (mSubtarget.Is64Bit)
				address.mBase = X86.RIP;
			address.mIsConstantPool = true;
			address.mDisp = inst[1].Index;
			return true;
		}
		address.mBase = inst[0].Reg;
		return true;
	}

	protected override bool SelectComplex(int pattern, MachineOperand operand, List<MachineOperand> operands)
	{
		// The only pattern is an address. What was found stays even if it is not one that can be used, as upstream does it.
		var address = X86AddressMode();
		SelectAddress(mRegInfo.GetVirtualDef(operand.Reg), ref address);
		if (address.mIndex.IsValid)
			return false;
		address.GetOperands(operands);
		return true;
	}

	TargetRegisterClass GetRegClass(LLT ty, Register reg)
	{
		let regBank = GetBank(reg);
		return GetRegClass(ty, regBank);
	}

	/// Set X86 Opcode and constrain DestReg.
	bool SelectCopy(MachineInstr i)
	{
		let dstReg = i[0].Reg;
		int dstSize = mBanks.GetSizeInBits(dstReg, mRegInfo, mRegisterInfo);
		let dstRegBank = GetBank(dstReg);
		let srcReg = i[1].Reg;
		int srcSize = mBanks.GetSizeInBits(srcReg, mRegInfo, mRegisterInfo);
		let srcRegBank = GetBank(srcReg);
		if (dstReg.IsPhysical)
		{
			if ((dstSize > srcSize) && (srcRegBank.mID == X86RegisterBankInfo.cGPR) && (dstRegBank.mID == X86RegisterBankInfo.cGPR))
			{
				let srcRC = GetRegClass(mRegInfo.GetType(srcReg), srcRegBank);
				let dstRC = GetRegClassFromGRPhysReg(dstReg);
				if (srcRC != dstRC)
				{
					// This case can be generated by ABI lowering, performe anyext
					let extSrc = mRegInfo.CreateVirtual(dstRC);
					Build(i, TargetOpcode.SUBREG_TO_REG).Def(extSrc).Imm(0).Use(srcReg).Imm(GetSubRegIndex(srcRC));
					i[1].Reg = extSrc;
				}
			}
			// Special case GPR16 -> XMM
			if ((srcSize == 16) && (srcRegBank.mID == X86RegisterBankInfo.cGPR) && (dstRegBank.mID == X86RegisterBankInfo.cVECR))
			{
				// Any extend GPR16 -> GPR32
				let extReg = mRegInfo.CreateVirtual(Class(X86RegClass.GR32));
				Build(i, TargetOpcode.SUBREG_TO_REG).Def(extReg).Imm(0).Use(srcReg).Imm(X86.sub_16bit);
				// Copy GR32 -> XMM
				Build(i, TargetOpcode.COPY).Def(dstReg).Use(extReg);
				i.Erase();
			}
			// Special case XMM -> GR16
			if ((dstSize == 16) && (dstRegBank.mID == X86RegisterBankInfo.cGPR) && (srcRegBank.mID == X86RegisterBankInfo.cVECR))
			{
				// Move XMM to GR32 register.
				let temp32 = mRegInfo.CreateVirtual(Class(X86RegClass.GR32));
				Build(i, TargetOpcode.COPY).Def(temp32).Use(srcReg);
				// Extract the lower 16 bits
				let dst32 = (Register)mRegisterInfo.GetMatchingSuperReg(dstReg.Physical, X86.sub_16bit, Class(X86RegClass.GR32));
				if (dst32.IsValid)
				{
					// Optimization for Physical Dst (e.g. AX): Copy to EAX directly.
					Build(i, TargetOpcode.COPY).Def(dst32).Use(temp32);
				}
				else
				{
					// Handle if there is no super.
					Build(i, TargetOpcode.COPY).Def(dstReg).Use(temp32, X86.sub_16bit);
				}
				i.Erase();
			}
			return true;
		}
		let dstRC = GetRegClass(mRegInfo.GetType(dstReg), dstRegBank);
		if ((srcRegBank.mID == X86RegisterBankInfo.cGPR) && (dstRegBank.mID == X86RegisterBankInfo.cGPR) && (srcSize > dstSize) && srcReg.IsPhysical)
		{
			// Change the physical register to performe truncate.
			let srcRC = GetRegClassFromGRPhysReg(srcReg);
			if (dstRC != srcRC)
			{
				i[1].SubReg = GetSubRegIndex(dstRC);
				i[1].SubstPhysical(srcReg.Physical, mRegisterInfo);
			}
		}
		// No need to constrain SrcReg. It will get constrained when
		// we hit another of its use or its defs.
		// Copies do not have constraints.
		let oldRC = mRegInfo.GetClass(dstReg);
		if ((oldRC == null) || !dstRC.HasSubClassEq(oldRC))
		{
			if (!Constrain(dstReg, dstRC))
				return false;
		}
		i.mDesc = mInstrInfo.Get(X86.COPY);
		return true;
	}

	int GetPtrLoadStoreOp(LLT ty, RegisterBank rb, int opc)
	{
		if (ty.IsPointer && (X86RegisterBankInfo.cGPR == rb.mID))
		{
			let isLoad = opc == TargetOpcode.G_LOAD;
			switch (ty.Bits)
			{
			case 32:
				return isLoad ? X86.MOV32rm : X86.MOV32mr;
			case 64:
				return isLoad ? X86.MOV64rm : X86.MOV64mr;
			default:
				break;
			}
		}
		return opc;
	}

	int GetLoadStoreOp(LLT ty, RegisterBank rb, int opc, uint64 alignment)
	{
		let isload = opc == TargetOpcode.G_LOAD;
		let hasAVX = mSubtarget.HasAVX;
		let hasAVX512 = mSubtarget.HasAVX512;
		let hasVLX = mSubtarget.HasVLX;
		if (ty == LLT.Scalar(8))
		{
			if (X86RegisterBankInfo.cGPR == rb.mID)
				return isload ? X86.MOV8rm : X86.MOV8mr;
		}
		else if (ty == LLT.Scalar(16))
		{
			if (X86RegisterBankInfo.cGPR == rb.mID)
				return isload ? X86.MOV16rm : X86.MOV16mr;
		}
		else if (ty == LLT.Scalar(32))
		{
			if (X86RegisterBankInfo.cGPR == rb.mID)
				return isload ? X86.MOV32rm : X86.MOV32mr;
			if (X86RegisterBankInfo.cVECR == rb.mID)
			{
				return isload ? (hasAVX512 ? X86.VMOVSSZrm_alt : (hasAVX ? X86.VMOVSSrm_alt : X86.MOVSSrm_alt)) : (hasAVX512 ? X86.VMOVSSZmr : (hasAVX ?
					X86.VMOVSSmr : X86.MOVSSmr));
			}
			if (X86RegisterBankInfo.cPSR == rb.mID)
				return isload ? X86.LD_Fp32m : X86.ST_Fp32m;
		}
		else if (ty == LLT.Scalar(64))
		{
			if (X86RegisterBankInfo.cGPR == rb.mID)
				return isload ? X86.MOV64rm : X86.MOV64mr;
			if (X86RegisterBankInfo.cVECR == rb.mID)
			{
				return isload ? (hasAVX512 ? X86.VMOVSDZrm_alt : (hasAVX ? X86.VMOVSDrm_alt : X86.MOVSDrm_alt)) : (hasAVX512 ? X86.VMOVSDZmr : (hasAVX ?
					X86.VMOVSDmr : X86.MOVSDmr));
			}
			if (X86RegisterBankInfo.cPSR == rb.mID)
				return isload ? X86.LD_Fp64m : X86.ST_Fp64m;
		}
		else if (ty == LLT.Scalar(80))
			return isload ? X86.LD_Fp80m : X86.ST_FpP80m;
		else if (ty.IsVector && (ty.Bits == 128))
		{
			if (alignment >= 16)
			{
				return isload ? (hasVLX ? X86.VMOVAPSZ128rm : (hasAVX512 ? X86.VMOVAPSZ128rm_NOVLX : (hasAVX ? X86.VMOVAPSrm : X86.MOVAPSrm))) : (hasVLX ?
					X86.VMOVAPSZ128mr : (hasAVX512 ? X86.VMOVAPSZ128mr_NOVLX : (hasAVX ? X86.VMOVAPSmr : X86.MOVAPSmr)));
			}
			else
			{
				return isload ? (hasVLX ? X86.VMOVUPSZ128rm : (hasAVX512 ? X86.VMOVUPSZ128rm_NOVLX : (hasAVX ? X86.VMOVUPSrm : X86.MOVUPSrm))) : (hasVLX ?
					X86.VMOVUPSZ128mr : (hasAVX512 ? X86.VMOVUPSZ128mr_NOVLX : (hasAVX ? X86.VMOVUPSmr : X86.MOVUPSmr)));
			}
		}
		else if (ty.IsVector && (ty.Bits == 256))
		{
			if (alignment >= 32)
			{
				return isload ? (hasVLX ? X86.VMOVAPSZ256rm : (hasAVX512 ? X86.VMOVAPSZ256rm_NOVLX : X86.VMOVAPSYrm)) : (hasVLX ? X86.VMOVAPSZ256mr : (hasAVX512 ?
					X86.VMOVAPSZ256mr_NOVLX : X86.VMOVAPSYmr));
			}
			else
			{
				return isload ? (hasVLX ? X86.VMOVUPSZ256rm : (hasAVX512 ? X86.VMOVUPSZ256rm_NOVLX : X86.VMOVUPSYrm)) : (hasVLX ? X86.VMOVUPSZ256mr : (hasAVX512 ?
					X86.VMOVUPSZ256mr_NOVLX : X86.VMOVUPSYmr));
			}
		}
		else if (ty.IsVector && (ty.Bits == 512))
		{
			if (alignment >= 64)
				return isload ? X86.VMOVAPSZrm : X86.VMOVAPSZmr;
			else
				return isload ? X86.VMOVUPSZrm : X86.VMOVUPSZmr;
		}
		return opc;
	}

	bool SelectLoadStoreOp(MachineInstr i)
	{
		int opc = i.Opcode;
		let defReg = i[0].Reg;
		let ty = mRegInfo.GetType(defReg);
		let rb = GetBank(defReg);
		let memOp = i.MemOperands[0];
		if (memOp.IsAtomic)
		{
			// Note: for unordered operations, we rely on the fact the appropriate MMO
			// is already on the instruction we're mutating, and thus we don't need to
			// make any changes.  So long as we select an opcode which is capable of
			// loading or storing the appropriate size atomically, the rest of the
			// backend is required to respect the MMO state.
			if (!memOp.IsUnordered)
				return false;
			if (memOp.Align < (uint64)(ty.Bits / 8))
				return false;
		}
		int newOpc = GetPtrLoadStoreOp(ty, rb, opc);
		if (newOpc == opc)
			return false;
		i.mDesc = mInstrInfo.Get(newOpc);
		let ptr = mRegInfo.GetVirtualDef(i[1].Reg);
		var am = X86AddressMode();
		if (!SelectAddress(ptr, ref am))
			return false;
		if (opc == TargetOpcode.G_LOAD)
		{
			i.RemoveOperand(1);
			am.AddTo(i);
		}
		else
		{
			// G_STORE (VAL, Addr), X86Store instruction (Addr, VAL)
			i.RemoveOperand(1);
			i.RemoveOperand(0);
			am.AddTo(i);
			i.Use(defReg);
		}
		let constrained = Constrain(i);
		i.AddImplicitOperands();
		return constrained;
	}

	int GetLeaOP(LLT ty)
	{
		if (ty == LLT.Pointer(0, 64))
			return X86.LEA64r;
		else if (ty == LLT.Pointer(0, 32))
			return mSubtarget.IsTarget64BitILP32 ? X86.LEA64_32r : X86.LEA32r;
		else
			Runtime.FatalError("Can't get LEA opcode. Unsupported type.");
	}

	bool SelectFrameIndexOrGep(MachineInstr i)
	{
		int opc = i.Opcode;
		let defReg = i[0].Reg;
		let ty = mRegInfo.GetType(defReg);
		// Use LEA to calculate frame index and GEP
		int newOpc = GetLeaOP(ty);
		i.mDesc = mInstrInfo.Get(newOpc);
		if (opc == TargetOpcode.G_FRAME_INDEX)
			X86InstrInfo.AddOffset(i, 0);
		else
		{
			// The scale takes the place of the index.
			i.Add(i[2]);
			i[2].ChangeToImmediate(1);
			i.Imm(0).Use(.None);
		}
		return Constrain(i);
	}

	bool SelectGlobalValue(MachineInstr i)
	{
		var am = X86AddressMode();
		if (!SelectAddress(i, ref am))
			return false;
		let defReg = i[0].Reg;
		let ty = mRegInfo.GetType(defReg);
		int newOpc = GetLeaOP(ty);
		i.mDesc = mInstrInfo.Get(newOpc);
		i.RemoveOperand(1);
		am.AddTo(i);
		return Constrain(i);
	}

	bool SelectConstant(MachineInstr i)
	{
		let defReg = i[0].Reg;
		let ty = mRegInfo.GetType(defReg);
		if (BankOf(defReg) != X86RegisterBankInfo.cGPR)
			return false;
		uint64 val = 0;
		if (i[1].IsCImm)
		{
			val = i[1].CImm.mValue.ZExtValue;
			i[1].ChangeToImmediate((int64)val);
		}
		else if (i[1].IsImm)
			val = (uint64)i[1].Imm;
		else
			Runtime.FatalError("Unsupported operand type.");
		int newOpc = 0;
		switch (ty.Bits)
		{
		case 8:
			newOpc = X86.MOV8ri;
		case 16:
			newOpc = X86.MOV16ri;
		case 32:
			newOpc = X86.MOV32ri;
		case 64:
			if (MathExtras.IsIntN(32, ((int64)val)))
				newOpc = X86.MOV64ri32;
			else
				newOpc = X86.MOV64ri;
		default:
			Runtime.FatalError("Can't select G_CONSTANT, unsupported type.");
		}
		i.mDesc = mInstrInfo.Get(newOpc);
		return Constrain(i);
	}

	/// Helper function for selectTruncOrPtrToInt and selectAnyext.
	/// Returns true if DstRC lives on a floating register class and
	/// SrcRC lives on a 128-bit vector class.
	bool CanTurnIntoCOPY(TargetRegisterClass dstRC, TargetRegisterClass srcRC) => ((dstRC == Class(X86RegClass.FR32)) || (dstRC == Class(X86RegClass.FR32X)) ||
		(dstRC == Class(X86RegClass.FR64)) || (dstRC == Class(X86RegClass.FR64X))) && ((srcRC == Class(X86RegClass.VR128)) || (srcRC == Class(X86RegClass.VR128X)));

	bool SelectTurnIntoCOPY(MachineInstr i, Register dstReg, TargetRegisterClass dstRC, Register srcReg, TargetRegisterClass srcRC)
	{
		if (!Constrain(srcReg, srcRC) || !Constrain(dstReg, dstRC))
			return false;
		i.mDesc = mInstrInfo.Get(X86.COPY);
		return true;
	}

	bool SelectTruncOrPtrToInt(MachineInstr i)
	{
		let dstReg = i[0].Reg;
		let srcReg = i[1].Reg;
		let dstTy = mRegInfo.GetType(dstReg);
		let srcTy = mRegInfo.GetType(srcReg);
		let dstRB = GetBank(dstReg);
		let srcRB = GetBank(srcReg);
		if (dstRB.mID != srcRB.mID)
			return false;
		let dstRC = GetRegClass(dstTy, dstRB);
		var srcRC = GetRegClass(srcTy, srcRB);
		if ((dstRC == null) || (srcRC == null))
			return false;
		// If that's truncation of the value that lives on the vector class and goes
		// into the floating class, just replace it with copy, as we are able to
		// select it as a regular move.
		if (CanTurnIntoCOPY(dstRC, srcRC))
			return SelectTurnIntoCOPY(i, dstReg, dstRC, srcReg, srcRC);
		if (dstRB.mID != X86RegisterBankInfo.cGPR)
			return false;
		int subIdx = 0;
		if (dstRC == srcRC)
		{
			// Nothing to be done
			subIdx = 0;
		}
		else if (dstRC == Class(X86RegClass.GR32))
			subIdx = X86.sub_32bit;
		else if (dstRC == Class(X86RegClass.GR16))
			subIdx = X86.sub_16bit;
		else if (dstRC == Class(X86RegClass.GR8))
			subIdx = X86.sub_8bit;
		else
			return false;
		srcRC = mRegisterInfo.GetSubClassWithSubReg(srcRC, subIdx);
		if (!Constrain(srcReg, srcRC) || !Constrain(dstReg, dstRC))
			return false;
		i[1].SubReg = subIdx;
		i.mDesc = mInstrInfo.Get(X86.COPY);
		return true;
	}

	bool SelectZext(MachineInstr i)
	{
		let dstReg = i[0].Reg;
		let srcReg = i[1].Reg;
		let dstTy = mRegInfo.GetType(dstReg);
		let srcTy = mRegInfo.GetType(srcReg);
		if (srcTy != LLT.Scalar(1))
			return false;
		int andOpc = 0;
		if (dstTy == LLT.Scalar(8))
			andOpc = X86.AND8ri;
		else if (dstTy == LLT.Scalar(16))
			andOpc = X86.AND16ri;
		else if (dstTy == LLT.Scalar(32))
			andOpc = X86.AND32ri;
		else if (dstTy == LLT.Scalar(64))
			andOpc = X86.AND64ri32;
		else
			return false;
		var defReg = srcReg;
		if (dstTy != LLT.Scalar(8))
		{
			let impDefReg = mRegInfo.CreateVirtual(GetRegClass(dstTy, dstReg));
			Build(i, TargetOpcode.IMPLICIT_DEF).Def(impDefReg);
			defReg = mRegInfo.CreateVirtual(GetRegClass(dstTy, dstReg));
			Build(i, TargetOpcode.INSERT_SUBREG).Def(defReg).Use(impDefReg).Use(srcReg).Imm(X86.sub_8bit);
		}
		let andInst = Build(i, andOpc).Def(dstReg).Use(defReg).Imm(1);
		Constrain(andInst);
		i.Erase();
		return true;
	}

	bool SelectAnyext(MachineInstr i)
	{
		let dstReg = i[0].Reg;
		let srcReg = i[1].Reg;
		let dstTy = mRegInfo.GetType(dstReg);
		let srcTy = mRegInfo.GetType(srcReg);
		let dstRB = GetBank(dstReg);
		let srcRB = GetBank(srcReg);
		let dstRC = GetRegClass(dstTy, dstRB);
		let srcRC = GetRegClass(srcTy, srcRB);
		// If that's ANY_EXT of the value that lives on the floating class and goes
		// into the vector class, just replace it with copy, as we are able to select
		// it as a regular move.
		if (CanTurnIntoCOPY(srcRC, dstRC))
			return SelectTurnIntoCOPY(i, srcReg, srcRC, dstReg, dstRC);
		if (dstRB.mID != X86RegisterBankInfo.cGPR)
			return false;
		if (!Constrain(srcReg, srcRC) || !Constrain(dstReg, dstRC))
			return false;
		if (srcRC == dstRC)
		{
			i.mDesc = mInstrInfo.Get(X86.COPY);
			return true;
		}
		Build(i, TargetOpcode.SUBREG_TO_REG).Def(dstReg).Imm(0).Use(srcReg).Imm(GetSubRegIndex(srcRC));
		i.Erase();
		return true;
	}

	bool SelectCmp(MachineInstr i)
	{
		let (cc, swapArgs) = X86FastISel.GetX86ConditionCode((CmpPredicate)i[1].Predicate);
		var lhs = i[2].Reg;
		var rhs = i[3].Reg;
		if (swapArgs)
			Swap!(lhs, rhs);
		int opCmp = 0;
		let ty = mRegInfo.GetType(lhs);
		switch (ty.Bits)
		{
		case 8:
			opCmp = X86.CMP8rr;
		case 16:
			opCmp = X86.CMP16rr;
		case 32:
			opCmp = X86.CMP32rr;
		case 64:
			opCmp = X86.CMP64rr;
		default:
			return false;
		}
		let cmpInst = Build(i, opCmp).Use(lhs).Use(rhs);
		let setInst = Build(i, X86.SETCCr).Def(i[0].Reg).Imm(cc);
		Constrain(cmpInst);
		Constrain(setInst);
		i.Erase();
		return true;
	}

	bool SelectFCmp(MachineInstr i)
	{
		var lhsReg = i[2].Reg;
		var rhsReg = i[3].Reg;
		let predicate = (CmpPredicate)i[1].Predicate;
		// FCMP_OEQ and FCMP_UNE cannot be checked with a single instruction.
		(int first, int second, int opcode) parts = default;
		if (predicate == .OEQ)
			parts = (X86.COND_E, X86.COND_NP, X86.AND8rr);
		else if (predicate == .UNE)
			parts = (X86.COND_NE, X86.COND_P, X86.OR8rr);
		let lhsBank = GetBank(lhsReg);
		let rhsBank = GetBank(rhsReg);
		// Compute the opcode for the CMP instruction.
		int opCmp = 0;
		let ty = mRegInfo.GetType(lhsReg);
		switch (ty.Bits)
		{
		case 32:
			opCmp = (lhsBank.mID == X86RegisterBankInfo.cPSR) ? X86.UCOM_FpIr32 : X86.UCOMISSrr;
		case 64:
			opCmp = (lhsBank.mID == X86RegisterBankInfo.cPSR) ? X86.UCOM_FpIr64 : X86.UCOMISDrr;
		case 80:
			opCmp = X86.UCOM_FpIr80;
		default:
			return false;
		}
		let resultReg = i[0].Reg;
		Constrain(resultReg, GetRegClass(LLT.Scalar(8), GetBank(resultReg)));
		if (parts.opcode != 0)
		{
			let cmpInst = Build(i, opCmp).Use(lhsReg).Use(rhsReg);
			let flagReg1 = mRegInfo.CreateVirtual(Class(X86RegClass.GR8));
			let flagReg2 = mRegInfo.CreateVirtual(Class(X86RegClass.GR8));
			let set1 = Build(i, X86.SETCCr).Def(flagReg1).Imm(parts.first);
			let set2 = Build(i, X86.SETCCr).Def(flagReg2).Imm(parts.second);
			let set3 = Build(i, parts.opcode).Def(resultReg).Use(flagReg1).Use(flagReg2);
			Constrain(cmpInst);
			Constrain(set1);
			Constrain(set2);
			Constrain(set3);
			i.Erase();
			return true;
		}
		let (cc, swapArgs) = X86FastISel.GetX86ConditionCode(predicate);
		if (swapArgs)
			Swap!(lhsReg, rhsReg);
		// Emit a compare of LHS/RHS.
		let cmpInst = Build(i, opCmp).Use(lhsReg).Use(rhsReg);
		let set = Build(i, X86.SETCCr).Def(resultReg).Imm(cc);
		Constrain(cmpInst);
		Constrain(set);
		i.Erase();
		return true;
	}

	bool SelectUAddSub(MachineInstr i)
	{
		let carryMI = i;
		let dstReg = carryMI[0].Reg;
		let carryOutReg = carryMI[1].Reg;
		let op0Reg = carryMI[2].Reg;
		let op1Reg = carryMI[3].Reg;
		let isSub = (carryMI.Opcode == TargetOpcode.G_USUBE) || (carryMI.Opcode == TargetOpcode.G_USUBO);
		let dstTy = mRegInfo.GetType(dstReg);
		// TODO: Handle immediate argument variants?
		int opADC = 0;
		int opADD = 0;
		int opSBB = 0;
		int opSUB = 0;
		switch (dstTy.Bits)
		{
		case 8:
			opADC = X86.ADC8rr;
			opADD = X86.ADD8rr;
			opSBB = X86.SBB8rr;
			opSUB = X86.SUB8rr;
		case 16:
			opADC = X86.ADC16rr;
			opADD = X86.ADD16rr;
			opSBB = X86.SBB16rr;
			opSUB = X86.SUB16rr;
		case 32:
			opADC = X86.ADC32rr;
			opADD = X86.ADD32rr;
			opSBB = X86.SBB32rr;
			opSUB = X86.SUB32rr;
		case 64:
			opADC = X86.ADC64rr;
			opADD = X86.ADD64rr;
			opSBB = X86.SBB64rr;
			opSUB = X86.SUB64rr;
		default:
			Runtime.FatalError("selectUAddSub unsupported type.");
		}
		let carryRB = GetBank(carryOutReg);
		let carryRC = GetRegClass(mRegInfo.GetType(carryOutReg), carryRB);
		int opcode = isSub ? opSUB : opADD;
		// G_UADDE/G_USUBE - find CarryIn def instruction.
		let carryInMI = GInstr.As(i, .GAddSubCarryInOut);
		if (carryInMI != null)
		{
			var carryInReg = carryInMI[4].Reg;
			var def = mRegInfo.GetVirtualDef(carryInReg);
			while (def.Opcode == TargetOpcode.G_TRUNC)
			{
				carryInReg = def[1].Reg;
				def = mRegInfo.GetVirtualDef(carryInReg);
			}
			// TODO - handle more CF generating instructions
			if ((def.Opcode == TargetOpcode.G_UADDE) || (def.Opcode == TargetOpcode.G_UADDO) || (def.Opcode == TargetOpcode.G_USUBE) ||
				(def.Opcode == TargetOpcode.G_USUBO))
			{
				// carry set by prev ADD/SUB.
				Build(i, X86.CMP8ri).Use(carryInReg).Imm(1);
				if (!Constrain(carryInReg, carryRC))
					return false;
				opcode = isSub ? opSBB : opADC;
			}
			else
			{
				let val = GISel.GetIConstantVRegVal(carryInReg, mRegInfo);
				if (val.HasValue)
				{
					// carry is constant, support only 0.
					if (val.Value != 0)
						return false;
					opcode = isSub ? opSUB : opADD;
				}
				else
					return false;
			}
		}
		let inst = Build(i, opcode).Def(dstReg).Use(op0Reg).Use(op1Reg);
		Build(i, X86.SETCCr).Def(carryOutReg).Imm(X86.COND_B);
		if (!Constrain(inst) || !Constrain(carryOutReg, carryRC))
			return false;
		i.Erase();
		return true;
	}

	bool SelectExtract(MachineInstr i)
	{
		let dstReg = i[0].Reg;
		let srcReg = i[1].Reg;
		var index = i[2].Imm;
		let dstTy = mRegInfo.GetType(dstReg);
		let srcTy = mRegInfo.GetType(srcReg);
		// Meanwile handle vector type only.
		if (!dstTy.IsVector)
			return false;
		if ((index % dstTy.Bits) != 0)
			return false;
		// Not extract subvector.
		if (index == 0)
		{
			// Replace by extract subreg copy.
			if (!EmitExtractSubreg(dstReg, srcReg, i))
				return false;
			i.Erase();
			return true;
		}
		let hasAVX = mSubtarget.HasAVX;
		let hasAVX512 = mSubtarget.HasAVX512;
		let hasVLX = mSubtarget.HasVLX;
		if ((srcTy.Bits == 256) && (dstTy.Bits == 128))
		{
			if (hasVLX)
				i.mDesc = mInstrInfo.Get(X86.VEXTRACTF32X4Z256rri);
			else if (hasAVX)
				i.mDesc = mInstrInfo.Get(X86.VEXTRACTF128rri);
			else
				return false;
		}
		else if ((srcTy.Bits == 512) && hasAVX512)
		{
			if (dstTy.Bits == 128)
				i.mDesc = mInstrInfo.Get(X86.VEXTRACTF32X4Zrri);
			else if (dstTy.Bits == 256)
				i.mDesc = mInstrInfo.Get(X86.VEXTRACTF64X4Zrri);
			else
				return false;
		}
		else
			return false;
		// Convert to X86 VEXTRACT immediate.
		index = index / dstTy.Bits;
		i[2].Imm = index;
		return Constrain(i);
	}

	bool EmitExtractSubreg(Register dstReg, Register srcReg, MachineInstr i)
	{
		let dstTy = mRegInfo.GetType(dstReg);
		let srcTy = mRegInfo.GetType(srcReg);
		int subIdx = 0;
		if (!dstTy.IsVector || !srcTy.IsVector)
			return false;
		if (dstTy.Bits == 128)
			subIdx = X86.sub_xmm;
		else if (dstTy.Bits == 256)
			subIdx = X86.sub_ymm;
		else
			return false;
		let dstRC = GetRegClass(dstTy, dstReg);
		var srcRC = GetRegClass(srcTy, srcReg);
		srcRC = mRegisterInfo.GetSubClassWithSubReg(srcRC, subIdx);
		if (!Constrain(srcReg, srcRC) || !Constrain(dstReg, dstRC))
			return false;
		Build(i, X86.COPY).Def(dstReg).Use(srcReg, subIdx);
		return true;
	}

	bool EmitInsertSubreg(Register dstReg, Register srcReg, MachineInstr i)
	{
		let dstTy = mRegInfo.GetType(dstReg);
		let srcTy = mRegInfo.GetType(srcReg);
		int subIdx = 0;
		// TODO: support scalar types
		if (!dstTy.IsVector || !srcTy.IsVector)
			return false;
		if (srcTy.Bits == 128)
			subIdx = X86.sub_xmm;
		else if (srcTy.Bits == 256)
			subIdx = X86.sub_ymm;
		else
			return false;
		let srcRC = GetRegClass(srcTy, srcReg);
		let dstRC = GetRegClass(dstTy, dstReg);
		if (!Constrain(srcReg, srcRC) || !Constrain(dstReg, dstRC))
			return false;
		Build(i, X86.COPY).Reg(dstReg, .Define | .Undef, subIdx).Use(srcReg);
		return true;
	}

	bool SelectInsert(MachineInstr i)
	{
		let dstReg = i[0].Reg;
		let srcReg = i[1].Reg;
		let insertReg = i[2].Reg;
		var index = i[3].Imm;
		let dstTy = mRegInfo.GetType(dstReg);
		let insertRegTy = mRegInfo.GetType(insertReg);
		// Meanwile handle vector type only.
		if (!dstTy.IsVector)
			return false;
		if ((index % insertRegTy.Bits) != 0)
			return false;
		// Not insert subvector.
		if ((index == 0) && (mRegInfo.GetVirtualDef(srcReg).Opcode == TargetOpcode.IMPLICIT_DEF))
		{
			// Replace by subreg copy.
			if (!EmitInsertSubreg(dstReg, insertReg, i))
				return false;
			i.Erase();
			return true;
		}
		let hasAVX = mSubtarget.HasAVX;
		let hasAVX512 = mSubtarget.HasAVX512;
		let hasVLX = mSubtarget.HasVLX;
		if ((dstTy.Bits == 256) && (insertRegTy.Bits == 128))
		{
			if (hasVLX)
				i.mDesc = mInstrInfo.Get(X86.VINSERTF32X4Z256rri);
			else if (hasAVX)
				i.mDesc = mInstrInfo.Get(X86.VINSERTF128rri);
			else
				return false;
		}
		else if ((dstTy.Bits == 512) && hasAVX512)
		{
			if (insertRegTy.Bits == 128)
				i.mDesc = mInstrInfo.Get(X86.VINSERTF32X4Zrri);
			else if (insertRegTy.Bits == 256)
				i.mDesc = mInstrInfo.Get(X86.VINSERTF64X4Zrri);
			else
				return false;
		}
		else
			return false;
		// Convert to X86 VINSERT immediate.
		index = index / insertRegTy.Bits;
		i[3].Imm = index;
		return Constrain(i);
	}

	bool SelectUnmergeValues(MachineInstr i)
	{
		// Split to extracts.
		int numDefs = i.NumOperands - 1;
		let srcReg = i[numDefs].Reg;
		int defSize = mRegInfo.GetType(i[0].Reg).Bits;
		for (int idx < numDefs)
		{
			let extrInst = Build(i, TargetOpcode.G_EXTRACT).Def(i[idx].Reg).Use(srcReg).Imm(idx * defSize);
			if (!Select(extrInst))
				return false;
		}
		i.Erase();
		return true;
	}

	bool SelectMergeValues(MachineInstr i)
	{
		// Split to inserts.
		let dstReg = i[0].Reg;
		let srcReg0 = i[1].Reg;
		let dstTy = mRegInfo.GetType(dstReg);
		let srcTy = mRegInfo.GetType(srcReg0);
		int srcSize = srcTy.Bits;
		let regBank = GetBank(dstReg);
		// For the first src use insertSubReg.
		var defReg = mRegInfo.CreateGeneric(dstTy);
		mRegInfo.SetBank(defReg, regBank);
		if (!EmitInsertSubreg(defReg, i[1].Reg, i))
			return false;
		for (int idx = 2; idx < i.NumOperands; idx++)
		{
			let tmp = mRegInfo.CreateGeneric(dstTy);
			mRegInfo.SetBank(tmp, regBank);
			let insertInst = Build(i, TargetOpcode.G_INSERT).Def(tmp).Use(defReg).Reg(i[idx].Reg).Imm((idx - 1) * srcSize);
			defReg = tmp;
			if (!Select(insertInst))
				return false;
		}
		let copyInst = Build(i, TargetOpcode.COPY).Def(dstReg).Use(defReg);
		if (!Select(copyInst))
			return false;
		i.Erase();
		return true;
	}

	bool SelectCondBranch(MachineInstr i)
	{
		let condReg = i[0].Reg;
		let destMBB = i[1].Block;
		let testInst = Build(i, X86.TEST8ri).Use(condReg).Imm(1);
		Build(i, X86.JCC_1).Block(destMBB).Imm(X86.COND_NE);
		Constrain(testInst);
		i.Erase();
		return true;
	}

	bool SelectImplicitDefOrPHI(MachineInstr i)
	{
		let dstReg = i[0].Reg;
		if (mRegInfo.GetClass(dstReg) == null)
		{
			let dstTy = mRegInfo.GetType(dstReg);
			let rc = GetRegClass(dstTy, dstReg);
			if (!Constrain(dstReg, rc))
				return false;
		}
		if (i.Opcode == TargetOpcode.G_IMPLICIT_DEF)
			i.mDesc = mInstrInfo.Get(X86.IMPLICIT_DEF);
		else
			i.mDesc = mInstrInfo.Get(X86.PHI);
		return true;
	}

	bool SelectSelect(MachineInstr i)
	{
		let sel = i;
		let dstReg = sel[0].Reg;
		Build(sel, X86.TEST32rr).Reg(sel[1].Reg).Reg(sel[1].Reg);
		int opCmp = 0;
		let ty = mRegInfo.GetType(dstReg);
		if (ty.Bits == 80)
			Build(sel, X86.CMOVE_Fp80).Def(dstReg).Reg(sel[2].Reg).Reg(sel[3].Reg);
		else
		{
			switch (ty.Bits)
			{
			case 8:
				opCmp = X86.CMOV_GR8;
			case 16:
				opCmp = mSubtarget.CanUseCMOV ? X86.CMOV16rr : X86.CMOV_GR16;
			case 32:
				opCmp = mSubtarget.CanUseCMOV ? X86.CMOV32rr : X86.CMOV_GR32;
			case 64:
				opCmp = X86.CMOV64rr;
			default:
				return false;
			}
			Build(sel, opCmp).Def(dstReg).Reg(sel[2].Reg).Reg(sel[3].Reg).Imm(X86.COND_E);
		}
		let dstRC = GetRegClass(ty, dstReg);
		if (!Constrain(dstReg, dstRC))
			return false;
		sel.Erase();
		return true;
	}

	bool MaterializeFP(MachineInstr i)
	{
		let model = mTM.mCodeModel;
		if ((model != .Small) && (model != .Large))
			return false;
		let register = i[0].Reg;
		// Create the load from the constant pool.
		let constant = i[1].FPImm;
		let layout = mFunc.DataLayout;
		let align = layout.PreferredAlign(constant.mType);
		let opcode = GetLoadStoreOp(mRegInfo.GetType(register), GetBank(register), TargetOpcode.G_LOAD, align);
		let index = mFunc.mConstantPool.GetIndex(constant, align);
		let flags = mSubtarget.ClassifyLocalReference(null);
		MachineInstr load;
		if ((model == .Large) && mSubtarget.Is64Bit)
		{
			// The address does not fit into the instruction.
			let address = mRegInfo.CreateVirtual(Class(X86RegClass.GR64));
			Build(i, X86.MOV64ri).Def(address).Add(.ConstantPool(index, 0, flags));
			let memory = mFunc.CreateMemOperand(.ConstantPool(mFunc), .Load, .Pointer(0, layout.PointerBits()), align);
			load = X86InstrInfo.AddOffset(Build(i, opcode).Def(register).Use(address), 0).With(memory, mFunc);
		}
		else if ((model == .Small) || !mSubtarget.Is64Bit)
		{
			// 32-bit code that can be anywhere needs a register for the base, which is not supported.
			if ((flags == X86II.MO_PIC_BASE_OFFSET) || (flags == X86II.MO_GOTOFF))
				return false;
			load = Build(i, opcode).Def(register).Use(mSubtarget.Is64Bit ? X86.RIP : .None).Imm(1).Use(.None).Add(.ConstantPool(index, 0, flags)).Use(.None);
		}
		else
			return false;
		Constrain(load);
		i.Erase();
		return true;
	}

	bool SelectMulDivRem(MachineInstr i)
	{
		let dest = i[0].Reg;
		let left = i[1].Reg;
		let right = i[2].Reg;
		let type = mRegInfo.GetType(dest);
		let bank = GetBank(dest);
		if ((bank == null) || (bank.mID != X86RegisterBankInfo.cGPR))
			return false;
		int size;
		switch (type.Bits)
		{
		case 8: size = 0;
		case 16: size = 1;
		case 32: size = 2;
		case 64: size = 3;
		default: return false;
		}
		let low = MCRegister[?](X86.AX, X86.AX, X86.EAX, X86.RAX)[size];
		let high = MCRegister[?](X86.AH, X86.DX, X86.EDX, X86.RDX)[size];
		// The low half of a product and the quotient are in the same place, and so are the high half and the remainder.
		bool isSigned = false, takesHigh = false, isDivision = false;
		switch (i.Opcode)
		{
		case TargetOpcode.G_SDIV:
			isSigned = isDivision = true;
		case TargetOpcode.G_SREM:
			isSigned = isDivision = takesHigh = true;
		case TargetOpcode.G_UDIV:
			isDivision = true;
		case TargetOpcode.G_UREM:
			isDivision = takesHigh = true;
		case TargetOpcode.G_MUL:
			isSigned = true;
		case TargetOpcode.G_SMULH:
			isSigned = takesHigh = true;
		case TargetOpcode.G_UMULH:
			takesHigh = true;
		}
		int opcode;
		if (isDivision)
			opcode = isSigned ? int[?](X86.IDIV8r, X86.IDIV16r, X86.IDIV32r, X86.IDIV64r)[size] : int[?](X86.DIV8r, X86.DIV16r, X86.DIV32r, X86.DIV64r)[size];
		else
			opcode = isSigned ? int[?](X86.IMUL8r, X86.IMUL16r, X86.IMUL32r, X86.IMUL64r)[size] : int[?](X86.MUL8r, X86.MUL16r, X86.MUL32r, X86.MUL64r)[size];
		let regClass = GetRegClass(type, bank);
		if (!Constrain(left, regClass) || !Constrain(right, regClass) || !Constrain(dest, regClass))
			return false;
		// The left side goes into the low register. For 8 bits it is extended into AX, which has both halves.
		Build(i, (size > 0) ? TargetOpcode.COPY : isSigned ? X86.MOVSX16rr8 : X86.MOVZX16rr8).Def(low).Use(left);
		if (size > 0)
		{
			// Upstream's table has the clearing instruction of unsigned division for signed products too, and uses it as it is.
			if (isSigned)
				Build(i, isDivision ? int[?](0, X86.CWD, X86.CDQ, X86.CQO)[size] : X86.MOV32r0);
			else
			{
				let zero = mRegInfo.CreateVirtual(Class(X86RegClass.GR32));
				Build(i, X86.MOV32r0).Def(zero);
				if (size == 1)
					Build(i, TargetOpcode.COPY).Def(high).Use(zero, X86.sub_16bit);
				else if (size == 2)
					Build(i, TargetOpcode.COPY).Def(high).Use(zero);
				else
					Build(i, TargetOpcode.SUBREG_TO_REG).Def(high).Imm(0).Use(zero).Imm(X86.sub_32bit);
			}
		}
		Build(i, opcode).Use(right);
		if ((size == 0) && takesHigh && mSubtarget.Is64Bit)
		{
			// AH cannot be used together with a REX prefix, so the half is shifted down.
			let source = mRegInfo.CreateVirtual(Class(X86RegClass.GR16));
			let result = mRegInfo.CreateVirtual(Class(X86RegClass.GR16));
			Build(i, TargetOpcode.COPY).Def(source).Use(X86.AX);
			Build(i, X86.SHR16ri).Def(result).Use(source).Imm(8);
			Build(i, TargetOpcode.COPY).Def(dest).Use(result, X86.sub_8bit);
		}
		else
			Build(i, TargetOpcode.COPY).Def(dest).Use(takesHigh ? high : (size == 0) ? X86.AL : low);
		i.Erase();
		return true;
	}
}
