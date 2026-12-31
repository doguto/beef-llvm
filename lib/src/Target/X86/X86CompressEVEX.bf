// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86CompressEVEX.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Replaces instructions in the EVEX encoding by ones that do the same with less bytes, now that it is known which registers they use.
class X86CompressEVEX
{
	readonly MachineFunction mFunc;
	readonly X86InstrInfo mInstrInfo;
	readonly TargetRegisterInfo mRegisterInfo;
	readonly X86Subtarget mFeatures;

	this(MachineFunction func)
	{
		mFunc = func;
		mInstrInfo = (.)func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mFeatures = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let pass = scope X86CompressEVEX(func);
		if (!pass.mFeatures.HasAVX512 && !pass.mFeatures.HasEGPR && !pass.mFeatures.HasNDD && !pass.mFeatures.HasZU)
			return;
		let dead = scope List<MachineInstr>();
		for (let block in func.Blocks)
		{
			var inst = block.mFirst;
			while (inst != null)
			{
				let next = inst.NextBundle;
				pass.Visit(inst, dead);
				inst = next;
			}
			for (let old in dead)
				old.Erase();
			dead.Clear();
		}
	}

	static bool UsesExtendedRegister(MachineInstr inst)
	{
		for (int i < inst.NumExplicitOperands)
		{
			if (!inst[i].IsReg)
				continue;
			let register = inst[i].Reg.PhysicalOrNone;
			if (((register >= X86.XMM16) && (register <= X86.XMM31)) || ((register >= X86.YMM16) && (register <= X86.YMM31)) ||
				X86.IsApxExtendedReg(register))
				return true;
		}
		return false;
	}

	/// Changes the immediate where the other instruction reads it differently. Returns false if it cannot express it.
	static bool AdjustImmediate(MachineInstr inst)
	{
		var last = ref inst[inst.NumExplicitOperands - 1];
		switch (inst.Opcode)
		{
		// Counts bytes instead of elements.
		case X86.VALIGNDZ128rri, X86.VALIGNDZ128rmi: last.Imm *= 4;
		case X86.VALIGNQZ128rri, X86.VALIGNQZ128rmi: last.Imm *= 8;
		// The upper half comes from the second operand, which is chosen by bit 5.
		case X86.VSHUFF32X4Z256rmi, X86.VSHUFF32X4Z256rri, X86.VSHUFF64X2Z256rmi, X86.VSHUFF64X2Z256rri, X86.VSHUFI32X4Z256rmi, X86.VSHUFI32X4Z256rri,
			X86.VSHUFI64X2Z256rmi, X86.VSHUFI64X2Z256rri:
			last.Imm = 0x20 | ((last.Imm & 2) << 3) | (last.Imm & 1);
		// The upper bits scale.
		case X86.VRNDSCALEPDZ128rri, X86.VRNDSCALEPDZ128rmi, X86.VRNDSCALEPSZ128rri, X86.VRNDSCALEPSZ128rmi, X86.VRNDSCALEPDZ256rri, X86.VRNDSCALEPDZ256rmi,
			X86.VRNDSCALEPSZ256rri, X86.VRNDSCALEPSZ256rmi, X86.VRNDSCALESDZrri, X86.VRNDSCALESDZrmi, X86.VRNDSCALESSZrri, X86.VRNDSCALESSZrmi,
			X86.VRNDSCALESDZrri_Int, X86.VRNDSCALESDZrmi_Int, X86.VRNDSCALESSZrri_Int, X86.VRNDSCALESSZrmi_Int:
			return (last.Imm & 15) == last.Imm;
		default:
		}
		return true;
	}

	/// Replaces a mask of the signs of a vector that is only moved to a general register, by the instruction that puts it there directly.
	bool ReplaceSignMask(MachineInstr inst, List<MachineInstr> dead)
	{
		int opcode, bits;
		switch (inst.Opcode)
		{
		case X86.VPMOVQ2MZ128kr: (opcode, bits) = (X86.VMOVMSKPDrr, 2);
		case X86.VPMOVQ2MZ256kr: (opcode, bits) = (X86.VMOVMSKPDYrr, 4);
		case X86.VPMOVD2MZ128kr: (opcode, bits) = (X86.VMOVMSKPSrr, 4);
		case X86.VPMOVD2MZ256kr: (opcode, bits) = (X86.VMOVMSKPSYrr, 8);
		case X86.VPMOVB2MZ128kr: (opcode, bits) = (X86.VPMOVMSKBrr, 16);
		case X86.VPMOVB2MZ256kr: (opcode, bits) = (X86.VPMOVMSKBYrr, 32);
		default: return false;
		}
		if (UsesExtendedRegister(inst))
			return false;
		let mask = inst[0].Reg, source = inst[1].Reg;
		MachineInstr move = null;
		for (var other = inst.NextBundle; other != null; other = other.NextBundle)
		{
			if (other.ModifiesRegister(mask, mRegisterInfo))
				break;
			if (other.ReadsRegister(mask, mRegisterInfo))
			{
				if (move != null)
					return false;
				int size;
				switch (other.Opcode)
				{
				case X86.KMOVBrk: size = 8;
				case X86.KMOVWrk: size = 16;
				case X86.KMOVDrk: size = 32;
				default: return false;
				}
				if ((other[1].Reg != mask) || (size < bits))
					return false;
				move = other;
			}
			if ((move == null) && other.ModifiesRegister(source, mRegisterInfo))
				return false;
		}
		if (move == null)
			return false;
		for (let use in mFunc.mRegInfo.UseInstructions(mask))
		{
			if (use.mParent != inst.mParent)
				return false;
		}
		move.mDesc = mInstrInfo.Get(opcode);
		move[1].Reg = source;
		move.mIsCompressed = true;
		dead.Add(inst);
		return true;
	}

	/// Whether the new destination is one of the sources, which is made the first one.
	bool HasRedundantDest(MachineInstr inst)
	{
		if (!inst[1].IsReg || (X86InstrInfo.GetFirstAddressOperand(inst) == 1) || ((inst.Opcode >= X86.CFCMOV16mr) && (inst.Opcode <= X86.CFCMOV64rr_REV)))
			return false;
		if (inst[0].Reg == inst[1].Reg)
			return true;
		if (!inst.mDesc.IsCommutable || (inst.mDesc.NumOperands < 3) || !inst[2].IsReg || (inst[2].Reg != inst[0].Reg))
			return false;
		mInstrInfo.Commute(inst, false, 1, 2);
		return true;
	}

	/// An addition with a new destination whose flags do not matter becomes an address computation.
	bool ReplaceByLEA(MachineInstr inst)
	{
		bool is32Bit, isImm;
		switch (inst.Opcode)
		{
		case X86.ADD32ri_ND: (is32Bit, isImm) = (true, true);
		case X86.ADD64ri32_ND: (is32Bit, isImm) = (false, true);
		case X86.ADD32rr_ND: (is32Bit, isImm) = (true, false);
		case X86.ADD64rr_ND: (is32Bit, isImm) = (false, false);
		default: return false;
		}
		if (UsesExtendedRegister(inst) || !inst.RegisterDefIsDead(X86.EFLAGS, null))
			return false;
		Register Widen(Register register) => is32Bit ? X86Operand.GetSubSuperRegister(register.Physical, 64) : register;
		let result = mFunc.Build(inst.mParent, inst, is32Bit ? X86.LEA64_32r : X86.LEA64r, inst.mDebugLoc).Def(inst[0].Reg).Use(Widen(inst[1].Reg)).Imm(1);
		if (isImm)
			result.Use(.None).Add(inst[2]);
		else if (is32Bit)
			result.Use(Widen(inst[2].Reg)).Imm(0);
		else
			result.Add(inst[2]).Imm(0);
		result.Use(.None);
		inst.Erase();
		return true;
	}

	void Visit(MachineInstr inst, List<MachineInstr> dead)
	{
		let flags = inst.mDesc.mTSFlags;
		// Nothing else has masks or 512 bits.
		if (((flags & X86II.EncodingMask) != X86II.EVEX) || ((flags & (X86II.EVEX_K | X86II.EVEX_L2)) != 0) || ReplaceSignMask(inst, dead))
			return;
		let hasNewDest = X86II.HasNewDataDest(flags);
		// The same bit stands for a broadcast.
		if (((flags & X86II.EVEX_B) != 0) && !hasNewDest && (inst.Opcode != X86.SETZUCCm))
			return;
		let isLikeNewDest = hasNewDest || (inst.Opcode == X86.MOVBE32rr) || (inst.Opcode == X86.MOVBE64rr);
		var isRedundant = isLikeNewDest && HasRedundantDest(inst);
		if (isRedundant)
		{
			// The short instruction would keep the rest of the register, which is expected to be cleared.
			let dest = inst[0].Reg.PhysicalOrNone;
			if ((mRegisterInfo.GetRegClass(X86RegClass.GR16).Contains(dest) || mRegisterInfo.GetRegClass(X86RegClass.GR8).Contains(dest)) &&
				inst.DefinesRegister(X86Operand.GetSubSuperRegister(dest, 64), null))
				isRedundant = false;
		}
		else if (ReplaceByLEA(inst))
			return;

		int opcode;
		if (isRedundant)
			opcode = X86InstrMapping.GetWithoutNewDest(inst.Opcode);
		else if (isLikeNewDest && mFeatures.HasNF && inst.RegisterDefIsDead(X86.EFLAGS, null))
			opcode = X86InstrMapping.GetWithoutFlags(inst.Opcode);
		else
		{
			opcode = X86InstrMapping.GetCompressed(inst.Opcode, mFeatures);
			if ((opcode == 0) || UsesExtendedRegister(inst) || !AdjustImmediate(inst))
				return;
		}
		if (opcode == 0)
			return;
		inst.mDesc = mInstrInfo.Get(opcode);
		inst.mIsCompressed = true;
		if (isRedundant)
			inst.TieOperands(0, 1);
	}
}
