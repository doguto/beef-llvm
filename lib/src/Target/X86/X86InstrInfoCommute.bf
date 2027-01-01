// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of what exchanges operands in llvm/lib/Target/X86/X86InstrInfo.cpp, with llvm/lib/Target/X86/X86InstrFMA3Info.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// Three instructions that multiply and add with a different order of the operands.
struct X86FMA3Group
{
	/// Forms 132, 213 and 231.
	public int32[3] mOpcodes;
	public bool mIsIntrinsic;
}

extension X86InstrInfo
{
	/// Finds the instructions that differ from this one only in the order of the operands. Returns false if it is not a fused multiply-add.
	public bool GetFMA3Group(MCInstrDesc desc, out X86FMA3Group group)
	{
		group = default;
		let tsFlags = desc.mTSFlags;
		let baseOpcode = (uint8)(tsFlags >> X86II.OpcodeShift);
		if ((baseOpcode < 0x90) || (baseOpcode > 0xBF) || ((baseOpcode & 15) < 6))
			return false;
		let map = tsFlags & X86II.OpMapMask;
		let encoding = tsFlags & X86II.EncodingMask;
		if (!((map == X86II.T8) && ((encoding == X86II.VEX) || (encoding == X86II.EVEX))) && !((map == X86II.T_MAP6) && (encoding == X86II.EVEX)))
			return false;
		let prefix = tsFlags & X86II.OpPrefixMask;
		if ((prefix != X86II.PD) && (prefix != 0))
			return false;
		// The names say the order.
		let name = mInstructions.GetName(desc.mOpcode);
		StringView[3] forms = .("132", "213", "231");
		int at = -1;
		for (let form in forms)
			at = Math.Max(at, name.IndexOf(form));
		Runtime.Assert(at > 0);
		for (int i < 3)
		{
			group.mOpcodes[i] = (.)mInstructions.FindOpcode(scope $"{name.Substring(0, at)}{forms[i]}{name.Substring(at + 3)}");
			Runtime.Assert(group.mOpcodes[i] >= 0);
		}
		// Upstream's table also has the scalar ones with a rounding mode as intrinsics.
		let suffix = name.Substring(at + 3);
		group.mIsIntrinsic = name.Contains("_Int") || (((tsFlags & X86II.EVEX_RC) != 0) && suffix.StartsWith('S'));
		return true;
	}

	static int GetSwappedVPCMPImm(int imm)
	{
		switch (imm)
		{
		case 1:
			return 6;
		case 2:
			return 5;
		case 5:
			return 2;
		case 6:
			return 1;
		default:
			return imm;
		}
	}
	static int GetSwappedVPCOMImm(int imm) => (imm < 4) ? imm ^ 2 : imm;
	static int GetSwappedVCMPImm(int imm) => (((imm & 3) == 1) || ((imm & 3) == 2)) ? imm ^ 15 : imm;

	/// The VPERMT2 instruction for VPERMI2 and the other way around, or -1 where the mask keeps parts of an operand.
	int GetCommutedVPERMV3(int opcode)
	{
		let name = mInstructions.GetName(opcode);
		if ((!name.StartsWith("VPERMI2") && !name.StartsWith("VPERMT2")) || name.EndsWith('k'))
			return -1;
		return mInstructions.FindOpcode(scope $"VPERM{(name[5] == 'I') ? 'T' : 'I'}{name.Substring(6)}");
	}

	int GetCommutedFMA3(MachineInstr inst, int operand1, int operand2, X86FMA3Group group)
	{
		// The new form for each of the old ones.
		const int[3][3] cMapping = .(.(2, 1, 0), .(0, 2, 1), .(1, 0, 2));
		let caseValue = GetThreeSrcCommuteCase(inst.mDesc.mTSFlags, operand1, operand2);
		for (int i < 3)
		{
			if (inst.Opcode == group.mOpcodes[i])
				return group.mOpcodes[cMapping[caseValue][i]];
		}
		Runtime.FatalError("Illegal FMA3 format");
	}

	static void CommuteVPTERNLOG(MachineInstr mi, int srcOpIdx1, int srcOpIdx2)
	{
		// Determine which case this commute is or if it can't be done.
		let caseValue = GetThreeSrcCommuteCase(mi.mDesc.mTSFlags, srcOpIdx1, srcOpIdx2);
		// For each case we need to swap two pairs of bits in the final immediate.
		const uint8[3][4] swapMasks = .(.(0x04, 0x10, 0x08, 0x20), .(0x02, 0x10, 0x08, 0x40), .(0x02, 0x04, 0x20, 0x40));
		uint8 imm = (uint8)mi[mi.NumOperands - 1].Imm;
		// Clear out the bits we are swapping.
		uint8 newImm = (uint8)(imm & ~(((swapMasks[caseValue][0] | swapMasks[caseValue][1]) | swapMasks[caseValue][2]) | swapMasks[caseValue][3]));
		// If the immediate had a bit of the pair set, then set the opposite bit.
		if ((imm & swapMasks[caseValue][0]) != 0)
			newImm |= swapMasks[caseValue][1];
		if ((imm & swapMasks[caseValue][1]) != 0)
			newImm |= swapMasks[caseValue][0];
		if ((imm & swapMasks[caseValue][2]) != 0)
			newImm |= swapMasks[caseValue][3];
		if ((imm & swapMasks[caseValue][3]) != 0)
			newImm |= swapMasks[caseValue][2];
		mi[mi.NumOperands - 1].Imm = newImm;
	}

	protected override MachineInstr CommuteImpl(MachineInstr mi, bool makeNew, int opIdx1, int opIdx2)
	{
		var newMI = makeNew;
		MachineInstr CloneIfNew(MachineInstr inst)
		{
			if (!makeNew)
				return inst;
			newMI = false;
			return inst.Clone();
		}
		MachineInstr workingMI = null;
		var opc = mi.Opcode;
		switch (opc)
		{
		// SHLD B, C, I <-> SHRD C, B, (BitWidth - I)
		case X86.SHRD16rri8, X86.SHRD16rri8_ND, X86.SHLD16rri8, X86.SHLD16rri8_ND, X86.SHRD32rri8, X86.SHRD32rri8_ND, X86.SHLD32rri8, X86.SHLD32rri8_ND,
			X86.SHRD64rri8, X86.SHRD64rri8_ND, X86.SHLD64rri8, X86.SHLD64rri8_ND:
			int size = 0;
			switch (opc)
			{
			case X86.SHRD16rri8:
				opc = X86.SHLD16rri8;
				size = 16;
			case X86.SHRD16rri8_ND:
				opc = X86.SHLD16rri8_ND;
				size = 16;
			case X86.SHLD16rri8:
				opc = X86.SHRD16rri8;
				size = 16;
			case X86.SHLD16rri8_ND:
				opc = X86.SHRD16rri8_ND;
				size = 16;
			case X86.SHRD32rri8:
				opc = X86.SHLD32rri8;
				size = 32;
			case X86.SHRD32rri8_ND:
				opc = X86.SHLD32rri8_ND;
				size = 32;
			case X86.SHLD32rri8:
				opc = X86.SHRD32rri8;
				size = 32;
			case X86.SHLD32rri8_ND:
				opc = X86.SHRD32rri8_ND;
				size = 32;
			case X86.SHRD64rri8:
				opc = X86.SHLD64rri8;
				size = 64;
			case X86.SHRD64rri8_ND:
				opc = X86.SHLD64rri8_ND;
				size = 64;
			case X86.SHLD64rri8:
				opc = X86.SHRD64rri8;
				size = 64;
			case X86.SHLD64rri8_ND:
				opc = X86.SHRD64rri8_ND;
				size = 64;
			default:
				Runtime.FatalError();
			}
			workingMI = CloneIfNew(mi);
			workingMI.mDesc = Get(opc);
			workingMI[3].Imm = size - mi[3].Imm;
		case X86.PFSUBrr, X86.PFSUBRrr:
			workingMI = CloneIfNew(mi);
			workingMI.mDesc = Get((X86.PFSUBRrr == opc) ? X86.PFSUBrr : X86.PFSUBRrr);
		case X86.BLENDPDrri, X86.BLENDPSrri, X86.PBLENDWrri, X86.VBLENDPDrri, X86.VBLENDPSrri, X86.VBLENDPDYrri, X86.VBLENDPSYrri, X86.VPBLENDDrri,
			X86.VPBLENDWrri, X86.VPBLENDDYrri, X86.VPBLENDWYrri:
			int mask = 0;
			switch (opc)
			{
			case X86.BLENDPDrri:
				mask = 0x03;
			case X86.BLENDPSrri:
				mask = 0x0F;
			case X86.PBLENDWrri:
				mask = 0xFF;
			case X86.VBLENDPDrri:
				mask = 0x03;
			case X86.VBLENDPSrri:
				mask = 0x0F;
			case X86.VBLENDPDYrri:
				mask = 0x0F;
			case X86.VBLENDPSYrri:
				mask = 0xFF;
			case X86.VPBLENDDrri:
				mask = 0x0F;
			case X86.VPBLENDWrri:
				mask = 0xFF;
			case X86.VPBLENDDYrri:
				mask = 0xFF;
			case X86.VPBLENDWYrri:
				mask = 0xFF;
			default:
				Runtime.FatalError();
			}
			// Only the least significant bits of Imm are used.
			// Using int8_t to ensure it will be sign extended to the int64_t that
			// setImm takes in order to match isel behavior.
			int imm = (mi[3].Imm & mask);
			workingMI = CloneIfNew(mi);
			workingMI[3].Imm = mask ^ imm;
		case X86.INSERTPSrri, X86.VINSERTPSrri, X86.VINSERTPSZrri:
			int imm = mi[mi.NumOperands - 1].Imm;
			int zMask = imm & 15;
			int dstIdx = (imm >> 4) & 3;
			int srcIdx = (imm >> 6) & 3;
			// We can commute insertps if we zero 2 of the elements, the insertion is
			// "inline" and we don't override the insertion with a zero.
			if ((dstIdx == srcIdx) && ((zMask & (1 << dstIdx)) == 0) && (MathExtras.PopCount((uint64)zMask) == 2))
			{
				let altIdx = MathExtras.CountTrailingZeros((uint64)((zMask | (1 << dstIdx)) ^ 15));
				int altImm = ((altIdx << 6) | (altIdx << 4)) | zMask;
				workingMI = CloneIfNew(mi);
				workingMI[mi.NumOperands - 1].Imm = altImm;
				break;
			}
			return null;
		case X86.MOVSDrr, X86.MOVSSrr, X86.VMOVSDrr, X86.VMOVSSrr:
			// On SSE41 or later we can commute a MOVSS/MOVSD to a BLENDPS/BLENDPD.
			if (mSubtarget.HasSSE41)
			{
				int mask = 0;
				switch (opc)
				{
				case X86.MOVSDrr:
					opc = X86.BLENDPDrri;
					mask = 0x02;
				case X86.MOVSSrr:
					opc = X86.BLENDPSrri;
					mask = 0x0E;
				case X86.VMOVSDrr:
					opc = X86.VBLENDPDrri;
					mask = 0x02;
				case X86.VMOVSSrr:
					opc = X86.VBLENDPSrri;
					mask = 0x0E;
				default:
					Runtime.FatalError();
				}
				workingMI = CloneIfNew(mi);
				workingMI.mDesc = Get(opc);
				workingMI.Add(.Imm(mask));
				break;
			}
			workingMI = CloneIfNew(mi);
			workingMI.mDesc = Get(X86.SHUFPDrri);
			workingMI.Add(.Imm(0x02));
		case X86.SHUFPDrri:
			// Commute to MOVSD.
			workingMI = CloneIfNew(mi);
			workingMI.mDesc = Get(X86.MOVSDrr);
			workingMI.RemoveOperand(3);
		case X86.PCLMULQDQrri, X86.VPCLMULQDQrri, X86.VPCLMULQDQYrri, X86.VPCLMULQDQZrri, X86.VPCLMULQDQZ128rri, X86.VPCLMULQDQZ256rri:
			// SRC1 64bits = Imm[0] ? SRC1[127:64] : SRC1[63:0]
			// SRC2 64bits = Imm[4] ? SRC2[127:64] : SRC2[63:0]
			int imm = mi[3].Imm;
			int src1Hi = imm & 0x01;
			int src2Hi = imm & 0x10;
			workingMI = CloneIfNew(mi);
			workingMI[3].Imm = (src1Hi << 4) | (src2Hi >> 4);
		case X86.VPCMPBZ128rri, X86.VPCMPUBZ128rri, X86.VPCMPBZ256rri, X86.VPCMPUBZ256rri, X86.VPCMPBZrri, X86.VPCMPUBZrri, X86.VPCMPDZ128rri,
			X86.VPCMPUDZ128rri, X86.VPCMPDZ256rri, X86.VPCMPUDZ256rri, X86.VPCMPDZrri, X86.VPCMPUDZrri, X86.VPCMPQZ128rri, X86.VPCMPUQZ128rri, X86.VPCMPQZ256rri,
			X86.VPCMPUQZ256rri, X86.VPCMPQZrri, X86.VPCMPUQZrri, X86.VPCMPWZ128rri, X86.VPCMPUWZ128rri, X86.VPCMPWZ256rri, X86.VPCMPUWZ256rri, X86.VPCMPWZrri,
			X86.VPCMPUWZrri, X86.VPCMPBZ128rrik, X86.VPCMPUBZ128rrik, X86.VPCMPBZ256rrik, X86.VPCMPUBZ256rrik, X86.VPCMPBZrrik, X86.VPCMPUBZrrik,
			X86.VPCMPDZ128rrik, X86.VPCMPUDZ128rrik, X86.VPCMPDZ256rrik, X86.VPCMPUDZ256rrik, X86.VPCMPDZrrik, X86.VPCMPUDZrrik, X86.VPCMPQZ128rrik,
			X86.VPCMPUQZ128rrik, X86.VPCMPQZ256rrik, X86.VPCMPUQZ256rrik, X86.VPCMPQZrrik, X86.VPCMPUQZrrik, X86.VPCMPWZ128rrik, X86.VPCMPUWZ128rrik,
			X86.VPCMPWZ256rrik, X86.VPCMPUWZ256rrik, X86.VPCMPWZrrik, X86.VPCMPUWZrrik:
			workingMI = CloneIfNew(mi);
			// Flip comparison mode immediate (if necessary).
			workingMI[mi.NumOperands - 1].Imm = GetSwappedVPCMPImm(mi[mi.NumOperands - 1].Imm & 0x7);
		case X86.VPCOMBri, X86.VPCOMUBri, X86.VPCOMDri, X86.VPCOMUDri, X86.VPCOMQri, X86.VPCOMUQri, X86.VPCOMWri, X86.VPCOMUWri:
			workingMI = CloneIfNew(mi);
			// Flip comparison mode immediate (if necessary).
			workingMI[3].Imm = GetSwappedVPCOMImm(mi[3].Imm & 0x7);
		case X86.VCMPSDZrri, X86.VCMPSSZrri, X86.VCMPPDZrri, X86.VCMPPSZrri, X86.VCMPSHZrri, X86.VCMPPHZrri, X86.VCMPPHZ128rri, X86.VCMPPHZ256rri,
			X86.VCMPPDZ128rri, X86.VCMPPSZ128rri, X86.VCMPPDZ256rri, X86.VCMPPSZ256rri, X86.VCMPPDZrrik, X86.VCMPPSZrrik, X86.VCMPPHZrrik, X86.VCMPPDZ128rrik,
			X86.VCMPPSZ128rrik, X86.VCMPPHZ128rrik, X86.VCMPPDZ256rrik, X86.VCMPPSZ256rrik, X86.VCMPPHZ256rrik:
			workingMI = CloneIfNew(mi);
			workingMI[mi.NumExplicitOperands - 1].Imm = GetSwappedVCMPImm(mi[mi.NumExplicitOperands - 1].Imm & 0x1f);
		case X86.VPERM2F128rri, X86.VPERM2I128rri:
			workingMI = CloneIfNew(mi);
			workingMI[3].Imm = (mi[3].Imm & 0xFF) ^ 0x22;
		case X86.MOVHLPSrr, X86.UNPCKHPDrr, X86.VMOVHLPSrr, X86.VUNPCKHPDrr, X86.VMOVHLPSZrr, X86.VUNPCKHPDZ128rr:
			switch (opc)
			{
			case X86.MOVHLPSrr:
				opc = X86.UNPCKHPDrr;
			case X86.UNPCKHPDrr:
				opc = X86.MOVHLPSrr;
			case X86.VMOVHLPSrr:
				opc = X86.VUNPCKHPDrr;
			case X86.VUNPCKHPDrr:
				opc = X86.VMOVHLPSrr;
			case X86.VMOVHLPSZrr:
				opc = X86.VUNPCKHPDZ128rr;
			case X86.VUNPCKHPDZ128rr:
				opc = X86.VMOVHLPSZrr;
			default:
				Runtime.FatalError();
			}
			workingMI = CloneIfNew(mi);
			workingMI.mDesc = Get(opc);
		case X86.CMOV16rr, X86.CMOV16rr_ND, X86.CMOV32rr, X86.CMOV32rr_ND, X86.CMOV64rr, X86.CMOV64rr_ND:
			workingMI = CloneIfNew(mi);
			int opNo = mi.mDesc.NumOperands - 1;
			let cc = mi[opNo].Imm;
			workingMI[opNo].Imm = GetOppositeCondition((int)cc);
		case X86.VPTERNLOGDZrri, X86.VPTERNLOGDZrmi, X86.VPTERNLOGDZ128rri, X86.VPTERNLOGDZ128rmi, X86.VPTERNLOGDZ256rri, X86.VPTERNLOGDZ256rmi,
			X86.VPTERNLOGQZrri, X86.VPTERNLOGQZrmi, X86.VPTERNLOGQZ128rri, X86.VPTERNLOGQZ128rmi, X86.VPTERNLOGQZ256rri, X86.VPTERNLOGQZ256rmi,
			X86.VPTERNLOGDZrrik, X86.VPTERNLOGDZ128rrik, X86.VPTERNLOGDZ256rrik, X86.VPTERNLOGQZrrik, X86.VPTERNLOGQZ128rrik, X86.VPTERNLOGQZ256rrik,
			X86.VPTERNLOGDZrrikz, X86.VPTERNLOGDZrmikz, X86.VPTERNLOGDZ128rrikz, X86.VPTERNLOGDZ128rmikz, X86.VPTERNLOGDZ256rrikz, X86.VPTERNLOGDZ256rmikz,
			X86.VPTERNLOGQZrrikz, X86.VPTERNLOGQZrmikz, X86.VPTERNLOGQZ128rrikz, X86.VPTERNLOGQZ128rmikz, X86.VPTERNLOGQZ256rrikz, X86.VPTERNLOGQZ256rmikz,
			X86.VPTERNLOGDZ128rmbi, X86.VPTERNLOGDZ256rmbi, X86.VPTERNLOGDZrmbi, X86.VPTERNLOGQZ128rmbi, X86.VPTERNLOGQZ256rmbi, X86.VPTERNLOGQZrmbi,
			X86.VPTERNLOGDZ128rmbikz, X86.VPTERNLOGDZ256rmbikz, X86.VPTERNLOGDZrmbikz, X86.VPTERNLOGQZ128rmbikz, X86.VPTERNLOGQZ256rmbikz, X86.VPTERNLOGQZrmbikz:
			workingMI = CloneIfNew(mi);
			CommuteVPTERNLOG(workingMI, opIdx1, opIdx2);
		default:
			let permute = GetCommutedVPERMV3(opc);
			if (permute >= 0)
			{
				workingMI = CloneIfNew(mi);
				workingMI.mDesc = Get(permute);
			}
			else if (GetFMA3Group(mi.mDesc, let fma3Group))
			{
				workingMI = CloneIfNew(mi);
				workingMI.mDesc = Get(GetCommutedFMA3(mi, opIdx1, opIdx2, fma3Group));
			}
		}
		return base.CommuteImpl(workingMI ?? mi, newMI, opIdx1, opIdx2);
	}

	/// Whether the operands from the given one on are an address.
	static bool IsMemory(MachineInstr mi, int op)
	{
		if (mi[op].IsFrameIndex)
			return true;
		if ((op + X86.AddrNumOperands > mi.NumOperands) || !mi[op + X86.AddrSegmentReg].IsReg || !mi[op + X86.AddrBaseReg].IsReg || !mi[op + X86.AddrIndexReg].IsReg)
			return false;
		let scale = mi[op + X86.AddrScaleAmt];
		let displacement = mi[op + X86.AddrDisp];
		return scale.IsImm && ((scale.Imm == 1) || (scale.Imm == 2) || (scale.Imm == 4) || (scale.Imm == 8)) &&
			(displacement.IsImm || displacement.IsGlobal || displacement.IsConstantPool || displacement.IsJumpTable);
	}

	bool FindThreeSrcCommutedOpIndices(MachineInstr mi, ref int srcOpIdx1, ref int srcOpIdx2, bool isIntrinsic = false)
	{
		let tsFlags = mi.mDesc.mTSFlags;
		int firstCommutableVecOp = 1;
		int lastCommutableVecOp = 3;
		int kMaskOp = -1;
		if (X86II.IsKMasked(tsFlags))
		{
			// For k-zero-masked operations it is Ok to commute the first vector
			// operand. Unless this is an intrinsic instruction.
			// For regular k-masked operations a conservative choice is done as the
			// elements of the first vector operand, for which the corresponding bit
			// in the k-mask operand is set to 0, are copied to the result of the
			// instruction.
			// TODO/FIXME: The commute still may be legal if it is known that the
			// k-mask operand is set to either all ones or all zeroes.
			// It is also Ok to commute the 1st operand if all users of MI use only
			// the elements enabled by the k-mask operand. For example,
			//   v4 = VFMADD213PSZrk v1, k, v2, v3; // v1[i] = k[i] ? v2[i]*v1[i]+v3[i]
			//                                                     : v1[i];
			//   VMOVAPSZmrk <mem_addr>, k, v4; // this is the ONLY user of v4 ->
			//                                  // Ok, to commute v1 in FMADD213PSZrk.
			// The k-mask operand has index = 2 for masked and zero-masked operations.
			kMaskOp = 2;
			// The operand with index = 1 is used as a source for those elements for
			// which the corresponding bit in the k-mask is set to 0.
			if (X86II.IsKMergeMasked(tsFlags) || isIntrinsic)
				firstCommutableVecOp = 3;
			lastCommutableVecOp++;
		}
		else if (isIntrinsic)
		{
			// Commuting the first operand of an intrinsic instruction isn't possible
			// unless we can prove that only the lowest element of the result is used.
			firstCommutableVecOp = 2;
		}
		if (IsMemory(mi, lastCommutableVecOp))
			lastCommutableVecOp--;
		// Only the first RegOpsNum operands are commutable.
		// Also, the value 'CommuteAnyOperandIndex' is valid here as it means
		// that the operand is not specified/fixed.
		if ((srcOpIdx1 != cAnyOperand) && ((srcOpIdx1 < firstCommutableVecOp) || (srcOpIdx1 > lastCommutableVecOp) || (srcOpIdx1 == kMaskOp)))
			return false;
		if ((srcOpIdx2 != cAnyOperand) && ((srcOpIdx2 < firstCommutableVecOp) || (srcOpIdx2 > lastCommutableVecOp) || (srcOpIdx2 == kMaskOp)))
			return false;
		// Look for two different register operands assumed to be commutable
		// regardless of the FMA opcode. The FMA opcode is adjusted later.
		if ((srcOpIdx1 == cAnyOperand) || (srcOpIdx2 == cAnyOperand))
		{
			var commutableOpIdx2 = srcOpIdx2;
			// At least one of operands to be commuted is not specified and
			// this method is free to choose appropriate commutable operands.
			if (srcOpIdx1 == srcOpIdx2)
				commutableOpIdx2 = lastCommutableVecOp;
			else if (srcOpIdx2 == cAnyOperand)
				commutableOpIdx2 = srcOpIdx1;
			// CommutableOpIdx2 is well defined now. Let's choose another commutable
			// operand and assign its index to CommutableOpIdx1.
			let op2Reg = mi[commutableOpIdx2].Reg;
			int commutableOpIdx1 = 0;
			for (commutableOpIdx1 = lastCommutableVecOp; commutableOpIdx1 >= firstCommutableVecOp; commutableOpIdx1--)
			{
				// Just ignore and skip the k-mask operand.
				if (commutableOpIdx1 == kMaskOp)
					continue;
				// The commuted operands must have different registers.
				// Otherwise, the commute transformation does not change anything and
				// is useless then.
				if (op2Reg != mi[commutableOpIdx1].Reg)
					break;
			}
			// No appropriate commutable operands were found.
			if (commutableOpIdx1 < firstCommutableVecOp)
				return false;
			// Assign the found pair of commutable indices to SrcOpIdx1 and SrcOpidx2
			// to return those values.
			if (!FixCommutedOperands(ref srcOpIdx1, ref srcOpIdx2, commutableOpIdx1, commutableOpIdx2))
				return false;
		}
		return true;
	}

	public override bool FindCommutedOperands(MachineInstr mi, ref int srcOpIdx1, ref int srcOpIdx2)
	{
		let desc = mi.mDesc;
		if (!desc.IsCommutable)
			return false;
		switch (mi.Opcode)
		{
		case X86.CMPSDrri, X86.CMPSSrri, X86.CMPPDrri, X86.CMPPSrri, X86.VCMPSDrri, X86.VCMPSSrri, X86.VCMPPDrri, X86.VCMPPSrri, X86.VCMPPDYrri,
			X86.VCMPPSYrri, X86.VCMPSDZrri, X86.VCMPSSZrri, X86.VCMPPDZrri, X86.VCMPPSZrri, X86.VCMPSHZrri, X86.VCMPPHZrri, X86.VCMPPHZ128rri, X86.VCMPPHZ256rri,
			X86.VCMPPDZ128rri, X86.VCMPPSZ128rri, X86.VCMPPDZ256rri, X86.VCMPPSZ256rri, X86.VCMPPDZrrik, X86.VCMPPSZrrik, X86.VCMPPHZrrik, X86.VCMPPDZ128rrik,
			X86.VCMPPSZ128rrik, X86.VCMPPHZ128rrik, X86.VCMPPDZ256rrik, X86.VCMPPSZ256rrik, X86.VCMPPHZ256rrik:
			int opOffset = X86II.IsKMasked(desc.mTSFlags) ? 1 : 0;
			// Float comparison can be safely commuted for
			// Ordered/Unordered/Equal/NotEqual tests
			int imm = mi[3 + opOffset].Imm & 0x7;
			switch (imm)
			{
			case 0x00, 0x03, 0x04, 0x07:
				break;
			default:
				if ((desc.mTSFlags & X86II.EncodingMask) == X86II.EVEX)
					break;
				return false;
			}
			// The indices of the commutable operands are 1 and 2 (or 2 and 3
			// when masked).
			// Assign them to the returned operand indices here.
			return FixCommutedOperands(ref srcOpIdx1, ref srcOpIdx2, 1 + opOffset, 2 + opOffset);
		case X86.MOVSSrr:
			if (mSubtarget.HasSSE41)
				return base.FindCommutedOperands(mi, ref srcOpIdx1, ref srcOpIdx2);
			return false;
		case X86.SHUFPDrri:
			if (mi[3].Imm == 0x02)
				return base.FindCommutedOperands(mi, ref srcOpIdx1, ref srcOpIdx2);
			return false;
		case X86.MOVHLPSrr, X86.UNPCKHPDrr, X86.VMOVHLPSrr, X86.VUNPCKHPDrr, X86.VMOVHLPSZrr, X86.VUNPCKHPDZ128rr:
			if (mSubtarget.HasSSE2)
				return base.FindCommutedOperands(mi, ref srcOpIdx1, ref srcOpIdx2);
			return false;
		case X86.VPTERNLOGDZrri, X86.VPTERNLOGDZrmi, X86.VPTERNLOGDZ128rri, X86.VPTERNLOGDZ128rmi, X86.VPTERNLOGDZ256rri, X86.VPTERNLOGDZ256rmi,
			X86.VPTERNLOGQZrri, X86.VPTERNLOGQZrmi, X86.VPTERNLOGQZ128rri, X86.VPTERNLOGQZ128rmi, X86.VPTERNLOGQZ256rri, X86.VPTERNLOGQZ256rmi,
			X86.VPTERNLOGDZrrik, X86.VPTERNLOGDZ128rrik, X86.VPTERNLOGDZ256rrik, X86.VPTERNLOGQZrrik, X86.VPTERNLOGQZ128rrik, X86.VPTERNLOGQZ256rrik,
			X86.VPTERNLOGDZrrikz, X86.VPTERNLOGDZrmikz, X86.VPTERNLOGDZ128rrikz, X86.VPTERNLOGDZ128rmikz, X86.VPTERNLOGDZ256rrikz, X86.VPTERNLOGDZ256rmikz,
			X86.VPTERNLOGQZrrikz, X86.VPTERNLOGQZrmikz, X86.VPTERNLOGQZ128rrikz, X86.VPTERNLOGQZ128rmikz, X86.VPTERNLOGQZ256rrikz, X86.VPTERNLOGQZ256rmikz,
			X86.VPTERNLOGDZ128rmbi, X86.VPTERNLOGDZ256rmbi, X86.VPTERNLOGDZrmbi, X86.VPTERNLOGQZ128rmbi, X86.VPTERNLOGQZ256rmbi, X86.VPTERNLOGQZrmbi,
			X86.VPTERNLOGDZ128rmbikz, X86.VPTERNLOGDZ256rmbikz, X86.VPTERNLOGDZrmbikz, X86.VPTERNLOGQZ128rmbikz, X86.VPTERNLOGQZ256rmbikz, X86.VPTERNLOGQZrmbikz:
			return FindThreeSrcCommutedOpIndices(mi, ref srcOpIdx1, ref srcOpIdx2);
		case X86.VPDPWSSDYrr, X86.VPDPWSSDrr, X86.VPDPWSSDSYrr, X86.VPDPWSSDSrr, X86.VPDPWUUDrr, X86.VPDPWUUDYrr, X86.VPDPWUUDSrr, X86.VPDPWUUDSYrr,
			X86.VPDPBSSDSrr, X86.VPDPBSSDSYrr, X86.VPDPBSSDrr, X86.VPDPBSSDYrr, X86.VPDPBUUDSrr, X86.VPDPBUUDSYrr, X86.VPDPBUUDrr, X86.VPDPBUUDYrr,
			X86.VPDPBSSDSZ128rr, X86.VPDPBSSDSZ128rrk, X86.VPDPBSSDSZ128rrkz, X86.VPDPBSSDSZ256rr, X86.VPDPBSSDSZ256rrk, X86.VPDPBSSDSZ256rrkz, X86.VPDPBSSDSZrr,
			X86.VPDPBSSDSZrrk, X86.VPDPBSSDSZrrkz, X86.VPDPBSSDZ128rr, X86.VPDPBSSDZ128rrk, X86.VPDPBSSDZ128rrkz, X86.VPDPBSSDZ256rr, X86.VPDPBSSDZ256rrk,
			X86.VPDPBSSDZ256rrkz, X86.VPDPBSSDZrr, X86.VPDPBSSDZrrk, X86.VPDPBSSDZrrkz, X86.VPDPBUUDSZ128rr, X86.VPDPBUUDSZ128rrk, X86.VPDPBUUDSZ128rrkz,
			X86.VPDPBUUDSZ256rr, X86.VPDPBUUDSZ256rrk, X86.VPDPBUUDSZ256rrkz, X86.VPDPBUUDSZrr, X86.VPDPBUUDSZrrk, X86.VPDPBUUDSZrrkz, X86.VPDPBUUDZ128rr,
			X86.VPDPBUUDZ128rrk, X86.VPDPBUUDZ128rrkz, X86.VPDPBUUDZ256rr, X86.VPDPBUUDZ256rrk, X86.VPDPBUUDZ256rrkz, X86.VPDPBUUDZrr, X86.VPDPBUUDZrrk,
			X86.VPDPBUUDZrrkz, X86.VPDPWSSDZ128rr, X86.VPDPWSSDZ128rrk, X86.VPDPWSSDZ128rrkz, X86.VPDPWSSDZ256rr, X86.VPDPWSSDZ256rrk, X86.VPDPWSSDZ256rrkz,
			X86.VPDPWSSDZrr, X86.VPDPWSSDZrrk, X86.VPDPWSSDZrrkz, X86.VPDPWSSDSZ128rr, X86.VPDPWSSDSZ128rrk, X86.VPDPWSSDSZ128rrkz, X86.VPDPWSSDSZ256rr,
			X86.VPDPWSSDSZ256rrk, X86.VPDPWSSDSZ256rrkz, X86.VPDPWSSDSZrr, X86.VPDPWSSDSZrrk, X86.VPDPWSSDSZrrkz, X86.VPDPWUUDZ128rr, X86.VPDPWUUDZ128rrk,
			X86.VPDPWUUDZ128rrkz, X86.VPDPWUUDZ256rr, X86.VPDPWUUDZ256rrk, X86.VPDPWUUDZ256rrkz, X86.VPDPWUUDZrr, X86.VPDPWUUDZrrk, X86.VPDPWUUDZrrkz,
			X86.VPDPWUUDSZ128rr, X86.VPDPWUUDSZ128rrk, X86.VPDPWUUDSZ128rrkz, X86.VPDPWUUDSZ256rr, X86.VPDPWUUDSZ256rrk, X86.VPDPWUUDSZ256rrkz, X86.VPDPWUUDSZrr,
			X86.VPDPWUUDSZrrk, X86.VPDPWUUDSZrrkz, X86.VPMADD52HUQrr, X86.VPMADD52HUQYrr, X86.VPMADD52HUQZ128r, X86.VPMADD52HUQZ128rk, X86.VPMADD52HUQZ128rkz,
			X86.VPMADD52HUQZ256r, X86.VPMADD52HUQZ256rk, X86.VPMADD52HUQZ256rkz, X86.VPMADD52HUQZr, X86.VPMADD52HUQZrk, X86.VPMADD52HUQZrkz, X86.VPMADD52LUQrr,
			X86.VPMADD52LUQYrr, X86.VPMADD52LUQZ128r, X86.VPMADD52LUQZ128rk, X86.VPMADD52LUQZ128rkz, X86.VPMADD52LUQZ256r, X86.VPMADD52LUQZ256rk,
			X86.VPMADD52LUQZ256rkz, X86.VPMADD52LUQZr, X86.VPMADD52LUQZrk, X86.VPMADD52LUQZrkz, X86.VFMADDCPHZr, X86.VFMADDCPHZrk, X86.VFMADDCPHZrkz,
			X86.VFMADDCPHZ128r, X86.VFMADDCPHZ128rk, X86.VFMADDCPHZ128rkz, X86.VFMADDCPHZ256r, X86.VFMADDCPHZ256rk, X86.VFMADDCPHZ256rkz, X86.VFMADDCSHZr,
			X86.VFMADDCSHZrk, X86.VFMADDCSHZrkz:
			int commutableOpIdx1 = 2;
			int commutableOpIdx2 = 3;
			if (X86II.IsKMasked(desc.mTSFlags))
			{
				// Skip the mask register.
				commutableOpIdx1++;
				commutableOpIdx2++;
			}
			if (!FixCommutedOperands(ref srcOpIdx1, ref srcOpIdx2, commutableOpIdx1, commutableOpIdx2))
				return false;
			if (!mi[srcOpIdx1].IsReg || !mi[srcOpIdx2].IsReg)
				return false;
			return true;
		default:
			if (GetFMA3Group(desc, let fma3Group))
				return FindThreeSrcCommutedOpIndices(mi, ref srcOpIdx1, ref srcOpIdx2, fma3Group.mIsIntrinsic);
			// Handled masked instructions since we need to skip over the mask input
			// and the preserved input.
			if (X86II.IsKMasked(desc.mTSFlags))
			{
				// First assume that the first input is the mask operand and skip past it.
				int commutableOpIdx1 = desc.mNumDefs + 1;
				int commutableOpIdx2 = desc.mNumDefs + 2;
				// Check if the first input is tied. If there isn't one then we only
				// need to skip the mask operand which we did above.
				if (desc.GetTiedTo(desc.mNumDefs) != -1)
				{
					// If this is zero masking instruction with a tied operand, we need to
					// move the first index back to the first input since this must
					// be a 3 input instruction and we want the first two non-mask inputs.
					// Otherwise this is a 2 input instruction with a preserved input and
					// mask, so we need to move the indices to skip one more input.
					if (X86II.IsKMergeMasked(desc.mTSFlags))
					{
						commutableOpIdx1++;
						commutableOpIdx2++;
					}
					else
						commutableOpIdx1--;
				}
				if (!FixCommutedOperands(ref srcOpIdx1, ref srcOpIdx2, commutableOpIdx1, commutableOpIdx2))
					return false;
				if (!mi[srcOpIdx1].IsReg || !mi[srcOpIdx2].IsReg)
					return false;
				return true;
			}
			return base.FindCommutedOperands(mi, ref srcOpIdx1, ref srcOpIdx2);
		}
		return false;
	}

	static bool IsConvertibleLEA(MachineInstr mi)
	{
		var opcode = mi.Opcode;
		if ((opcode != X86.LEA32r) && (opcode != X86.LEA64r) && (opcode != X86.LEA64_32r))
			return false;
		let scale = mi[1 + X86.AddrScaleAmt];
		let disp = mi[1 + X86.AddrDisp];
		let segment = mi[1 + X86.AddrSegmentReg];
		if (segment.Reg.IsValid || !disp.IsImm || (disp.Imm != 0) || (scale.Imm > 1))
			return false;
		return true;
	}

	public override bool HasCommutePreference(MachineInstr mi, out bool commute)
	{
		commute = false;
		// Currently we're interested in following sequence only.
		//   r3 = lea r1, r2
		//   r5 = add r3, r4
		// Both r3 and r4 are killed in add, we hope the add instruction has the
		// operand order
		//   r5 = add r4, r3
		// So later in X86FixupLEAs the lea instruction can be rewritten as add.
		var opcode = mi.Opcode;
		if ((opcode != X86.ADD32rr) && (opcode != X86.ADD64rr))
			return false;
		let mri = mi.mParent.mFunc.mRegInfo;
		let reg1 = mi[1].Reg;
		let reg2 = mi[2].Reg;
		// Check if Reg1 comes from LEA in the same MBB.
		var inst = mri.GetUniqueDef(reg1);
		if (inst != null)
		{
			if (IsConvertibleLEA(inst) && (inst.mParent == mi.mParent))
			{
				commute = true;
				return true;
			}
		}
		// Check if Reg2 comes from LEA in the same MBB.
		inst = mri.GetUniqueDef(reg2);
		if (inst != null)
		{
			if (IsConvertibleLEA(inst) && (inst.mParent == mi.mParent))
			{
				commute = false;
				return true;
			}
		}
		return false;
	}
}
