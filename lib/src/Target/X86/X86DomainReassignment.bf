// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86DomainReassignment.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Moves computations from general registers to mask registers if that saves copies between them.
class X86DomainReassignment
{
	enum Kind
	{
		/// The instruction works with both kinds of registers.
		case Keep;
		/// The other instruction has the same operands.
		case Replace;
		/// The other instruction has a smaller result, which a copy extends.
		case ReplaceAndCopy;
		case Copy;
		case InsertSubreg;
	}

	struct Replacement : this(uint16 mFrom, uint16 mTo)
	{
	}

	static readonly Replacement[?] cAlways = .(
		.(X86.MOV16rm, X86.KMOVWkm), .(X86.MOV16mr, X86.KMOVWmk), .(X86.MOV16rr, X86.KMOVWkk),
		.(X86.SHR16ri, X86.KSHIFTRWki), .(X86.SHL16ri, X86.KSHIFTLWki), .(X86.NOT16r, X86.KNOTWkk),
		.(X86.OR16rr, X86.KORWkk), .(X86.AND16rr, X86.KANDWkk), .(X86.XOR16rr, X86.KXORWkk),
		.(X86.SHR16ri_ND, X86.KSHIFTRWki), .(X86.SHL16ri_ND, X86.KSHIFTLWki), .(X86.NOT16r_ND, X86.KNOTWkk),
		.(X86.OR16rr_ND, X86.KORWkk), .(X86.AND16rr_ND, X86.KANDWkk), .(X86.XOR16rr_ND, X86.KXORWkk),
		// The pass only runs with BWI.
		.(X86.MOV32rm, X86.KMOVDkm), .(X86.MOV64rm, X86.KMOVQkm), .(X86.MOV32mr, X86.KMOVDmk), .(X86.MOV64mr, X86.KMOVQmk),
		.(X86.MOV32rr, X86.KMOVDkk), .(X86.MOV64rr, X86.KMOVQkk),
		.(X86.SHR32ri, X86.KSHIFTRDki), .(X86.SHR64ri, X86.KSHIFTRQki), .(X86.SHL32ri, X86.KSHIFTLDki), .(X86.SHL64ri, X86.KSHIFTLQki),
		.(X86.ADD32rr, X86.KADDDkk), .(X86.ADD64rr, X86.KADDQkk), .(X86.NOT32r, X86.KNOTDkk), .(X86.NOT64r, X86.KNOTQkk),
		.(X86.OR32rr, X86.KORDkk), .(X86.OR64rr, X86.KORQkk), .(X86.AND32rr, X86.KANDDkk), .(X86.AND64rr, X86.KANDQkk),
		.(X86.ANDN32rr, X86.KANDNDkk), .(X86.ANDN64rr, X86.KANDNQkk), .(X86.XOR32rr, X86.KXORDkk), .(X86.XOR64rr, X86.KXORQkk),
		.(X86.SHR32ri_ND, X86.KSHIFTRDki), .(X86.SHR64ri_ND, X86.KSHIFTRQki), .(X86.SHL32ri_ND, X86.KSHIFTLDki), .(X86.SHL64ri_ND, X86.KSHIFTLQki),
		.(X86.ADD32rr_ND, X86.KADDDkk), .(X86.ADD64rr_ND, X86.KADDQkk), .(X86.NOT32r_ND, X86.KNOTDkk), .(X86.NOT64r_ND, X86.KNOTQkk),
		.(X86.OR32rr_ND, X86.KORDkk), .(X86.OR64rr_ND, X86.KORQkk), .(X86.AND32rr_ND, X86.KANDDkk), .(X86.AND64rr_ND, X86.KANDQkk),
		.(X86.XOR32rr_ND, X86.KXORDkk), .(X86.XOR64rr_ND, X86.KXORQkk));
	static readonly Replacement[?] cWithDQI = .(
		.(X86.ADD8rr, X86.KADDBkk), .(X86.ADD16rr, X86.KADDWkk), .(X86.AND8rr, X86.KANDBkk),
		.(X86.MOV8rm, X86.KMOVBkm), .(X86.MOV8mr, X86.KMOVBmk), .(X86.MOV8rr, X86.KMOVBkk),
		.(X86.NOT8r, X86.KNOTBkk), .(X86.OR8rr, X86.KORBkk), .(X86.SHR8ri, X86.KSHIFTRBki), .(X86.SHL8ri, X86.KSHIFTLBki), .(X86.XOR8rr, X86.KXORBkk),
		.(X86.ADD8rr_ND, X86.KADDBkk), .(X86.ADD16rr_ND, X86.KADDWkk), .(X86.AND8rr_ND, X86.KANDBkk), .(X86.NOT8r_ND, X86.KNOTBkk),
		.(X86.OR8rr_ND, X86.KORBkk), .(X86.SHR8ri_ND, X86.KSHIFTRBki), .(X86.SHL8ri_ND, X86.KSHIFTLBki), .(X86.XOR8rr_ND, X86.KXORBkk));
	static readonly Replacement[?] cExtending = .(
		.(X86.MOVZX32rm16, X86.KMOVWkm), .(X86.MOVZX64rm16, X86.KMOVWkm), .(X86.MOVZX32rr16, X86.KMOVWkk), .(X86.MOVZX64rr16, X86.KMOVWkk));
	static readonly Replacement[?] cExtendingWithDQI = .(
		.(X86.MOVZX16rm8, X86.KMOVBkm), .(X86.MOVZX32rm8, X86.KMOVBkm), .(X86.MOVZX64rm8, X86.KMOVBkm),
		.(X86.MOVZX16rr8, X86.KMOVBkk), .(X86.MOVZX32rr8, X86.KMOVBkk), .(X86.MOVZX64rr8, X86.KMOVBkk));

	/// Registers that can only be moved together.
	class Closure
	{
		public HashSet<Register> mRegisters = new .() ~ delete _;
		public List<MachineInstr> mInsts = new .() ~ delete _;
	}

	readonly MachineFunction mFunc;
	readonly MachineRegisterInfo mRegInfo;
	readonly TargetInstrInfo mInstrInfo;
	readonly TargetRegisterInfo mRegisterInfo;
	readonly Dictionary<int, (Kind mKind, uint16 mOpcode)> mConverters = new .() ~ delete _;
	readonly Dictionary<Register, int> mClosureOfRegister = new .() ~ delete _;
	readonly Dictionary<MachineInstr, int> mClosureOfInst = new .() ~ delete _;
	readonly TargetRegisterClass mMask;

	/// The closure being built.
	Closure mClosure;
	int mNumber;
	readonly List<Register> mWork = new .() ~ delete _;

	this(MachineFunction func, X86Subtarget features)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mInstrInfo = func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mMask = mRegisterInfo.GetRegClass(X86RegClass.VK16);
		mConverters[TargetOpcode.PHI] = (.Keep, 0);
		mConverters[TargetOpcode.IMPLICIT_DEF] = (.Keep, 0);
		mConverters[TargetOpcode.INSERT_SUBREG] = (.InsertSubreg, TargetOpcode.COPY);
		mConverters[TargetOpcode.COPY] = (.Copy, TargetOpcode.COPY);
		void Add(Span<Replacement> pairs, Kind kind)
		{
			for (let pair in pairs)
				mConverters[pair.mFrom] = (kind, features.HasEGPR ? WithEGPR(pair.mTo) : pair.mTo);
		}
		Add(cAlways, .Replace);
		Add(cExtending, .ReplaceAndCopy);
		if (features.HasDQI)
		{
			Add(cWithDQI, .Replace);
			Add(cExtendingWithDQI, .ReplaceAndCopy);
		}
	}

	static uint16 WithEGPR(uint16 opcode)
	{
		switch (opcode)
		{
		case X86.KMOVBkk: return X86.KMOVBkk_EVEX;
		case X86.KMOVBkm: return X86.KMOVBkm_EVEX;
		case X86.KMOVBmk: return X86.KMOVBmk_EVEX;
		case X86.KMOVWkk: return X86.KMOVWkk_EVEX;
		case X86.KMOVWkm: return X86.KMOVWkm_EVEX;
		case X86.KMOVWmk: return X86.KMOVWmk_EVEX;
		case X86.KMOVDkk: return X86.KMOVDkk_EVEX;
		case X86.KMOVDkm: return X86.KMOVDkm_EVEX;
		case X86.KMOVDmk: return X86.KMOVDmk_EVEX;
		case X86.KMOVQkk: return X86.KMOVQkk_EVEX;
		case X86.KMOVQkm: return X86.KMOVQkm_EVEX;
		case X86.KMOVQmk: return X86.KMOVQmk_EVEX;
		default: return opcode;
		}
	}

	bool IsGeneral(Register register) => mRegisterInfo.IsGeneralPurposeClass(mRegInfo.GetClass(register));

	bool CanConvert(MachineInstr inst)
	{
		if (!mConverters.TryGetValue(inst.Opcode, let converter))
			return false;
		if (converter.mKind == .Copy)
		{
			// There are no copies between these physical registers and mask registers.
			for (int i < 2)
			{
				let register = inst[i].Reg;
				if (register.IsPhysical && (mRegisterInfo.GetRegClass(X86RegClass.GR8).Contains(register.Physical) ||
					mRegisterInfo.GetRegClass(X86RegClass.GR16).Contains(register.Physical)))
					return false;
			}
		}
		if (converter.mKind == .Replace)
		{
			// Mask instructions do not set the flags.
			for (let operand in inst.mOperands)
			{
				if (operand.IsReg && operand.IsImplicit && operand.IsDef && !operand.IsDead)
					return false;
			}
		}
		return true;
	}

	/// Adds a register to the work if it belongs to the closure. Returns whether it is not part of another closure.
	bool Visit(Register register)
	{
		if (!register.IsVirtual)
			return true;
		if (mClosureOfRegister.TryGetValue(register, let number))
			return number == mNumber;
		if (mRegInfo.HasOneDef(register) && IsGeneral(register))
			mWork.Add(register);
		return true;
	}

	bool Enclose(MachineInstr inst)
	{
		if (mClosureOfInst.TryGetValue(inst, let number))
			return number == mNumber;
		mClosureOfInst[inst] = mNumber;
		mClosure.mInsts.Add(inst);
		return CanConvert(inst);
	}

	/// Where the operands of the address start, or -1.
	int GetAddressStart(MachineInstr inst)
	{
		let start = X86II.GetMemoryOperandNo(inst.mDesc.mTSFlags);
		return (start < 0) ? -1 : start + X86II.GetOperandBias(inst.mDesc);
	}

	bool IsInAddress(MachineInstr inst, Register register)
	{
		if (!inst.MayLoadOrStore)
			return false;
		let start = GetAddressStart(inst);
		if (start < 0)
			return false;
		for (int i < X86.AddrNumOperands)
		{
			if (inst[start + i].IsReg && (inst[start + i].Reg == register))
				return true;
		}
		return false;
	}

	/// Finds what must be moved together with a register. Returns whether that is possible.
	bool Build(Register start)
	{
		mWork.Clear();
		if (!Visit(start))
			return false;
		while (!mWork.IsEmpty)
		{
			let register = mWork.PopBack();
			if (!mClosure.mRegisters.Add(register))
				continue;
			// As upstream, which does not note the register itself.
			mClosureOfRegister[start] = mNumber;

			let def = mRegInfo.GetVirtualDef(register);
			if (!Enclose(def))
				return false;
			let address = GetAddressStart(def);
			for (int i < def.NumOperands)
			{
				if ((address >= 0) && (i >= address) && (i < address + X86.AddrNumOperands))
					continue;
				if (def[i].IsReg && def[i].IsUse && !Visit(def[i].Reg))
					return false;
			}

			for (let user in mRegInfo.UseInstructions(register))
			{
				if (user.IsDebugInstr)
					continue;
				if (IsInAddress(user, register) || !Enclose(user))
					return false;
				for (int i < user.NumExplicitDefs)
				{
					if (user[i].IsReg && (!user[i].Reg.IsVirtual || !Visit(user[i].Reg)))
						return false;
				}
			}
		}
		return !mClosure.mRegisters.IsEmpty;
	}

	/// Whether the closure has more copies from and to mask registers than ones that it would make worse.
	bool IsProfitable(Closure closure)
	{
		int cost = 0;
		for (let inst in closure.mInsts)
		{
			if (!inst.IsCopy)
				continue;
			for (int i < 2)
			{
				if (inst[i].Reg.IsPhysical)
				{
					cost++;
					break;
				}
				if (mMask.HasSubClassEq(mRegInfo.GetClass(inst[i].Reg)))
				{
					cost--;
					break;
				}
			}
		}
		return cost < 0;
	}

	/// Creates the new instructions. Returns whether the old one is to be removed.
	bool Convert(MachineInstr inst)
	{
		let block = inst.mParent;
		let (kind, opcode) = mConverters[inst.Opcode];
		switch (kind)
		{
		case .Keep: return false;
		case .InsertSubreg: mFunc.Build(block, inst, opcode, inst.mDebugLoc).Add(inst[0]).Add(inst[2]);
		case .Copy, .Replace:
			let result = mFunc.Build(block, inst, opcode, inst.mDebugLoc);
			for (let operand in inst.mOperands)
			{
				if (!operand.IsReg || !operand.IsImplicit)
					result.Add(operand);
			}
		case .ReplaceAndCopy:
			let register = mRegInfo.CreateVirtual(mInstrInfo.GetRegClass(mInstrInfo.Get(opcode), 0));
			let result = mFunc.Build(block, inst, opcode, inst.mDebugLoc).Def(register);
			for (int i = 1; i < inst.NumOperands; i++)
				result.Add(inst[i]);
			mFunc.Build(block, inst, TargetOpcode.COPY, inst.mDebugLoc).Add(inst[0]).Reg(register);
		}
		return true;
	}

	TargetRegisterClass GetMaskClass(TargetRegisterClass regClass)
	{
		if (mRegisterInfo.GetRegClass(X86RegClass.GR8).HasSubClassEq(regClass))
			return mRegisterInfo.GetRegClass(X86RegClass.VK8);
		if (mRegisterInfo.GetRegClass(X86RegClass.GR16).HasSubClassEq(regClass))
			return mRegisterInfo.GetRegClass(X86RegClass.VK16);
		if (mRegisterInfo.GetRegClass(X86RegClass.GR32).HasSubClassEq(regClass))
			return mRegisterInfo.GetRegClass(X86RegClass.VK32);
		return mRegisterInfo.GetRegClass(X86RegClass.VK64);
	}

	void Reassign(Closure closure)
	{
		let removed = scope List<MachineInstr>();
		for (let inst in closure.mInsts)
		{
			if (Convert(inst))
				removed.Add(inst);
		}
		for (let register in closure.mRegisters)
		{
			mRegInfo.SetClass(register, GetMaskClass(mRegInfo.GetClass(register)));
			for (let operand in mRegInfo.Uses(register))
				operand.SubReg = 0;
		}
		for (let inst in removed)
			inst.Erase();
	}

	void Run()
	{
		let closures = scope List<Closure>();
		for (int i < mRegInfo.NumVirtual)
		{
			let register = Register.Virtual(i);
			if (mRegInfo.IsUnusedNoDebug(register) || !IsGeneral(register) ||
				mClosureOfRegister.ContainsKey(register))
				continue;
			mClosure = new Closure();
			mNumber++;
			if (Build(register))
				closures.Add(mClosure);
			else
				delete mClosure;
		}
		for (let closure in closures)
		{
			if (IsProfitable(closure))
				Reassign(closure);
			delete closure;
		}
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let features = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		if (!func.SkipsOptimizations && features.HasAVX512 && features.HasBWI)
			scope X86DomainReassignment(func, features).Run();
	}
}
