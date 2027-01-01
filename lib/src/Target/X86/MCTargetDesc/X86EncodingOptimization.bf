// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/MCTargetDesc/X86EncodingOptimization.cpp
using System;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// Changes instructions to forms that do the same but take fewer bytes. All of the methods return whether they changed something.
static class X86EncodingOptimization
{
	/// r8 to r15, xmm8 to xmm31 and the like, whose numbers do not fit into the instruction itself.
	public static bool IsExtendedReg(MCRegister register) => (register != 0) && (X86MCTargetDesc.RegisterInfo.GetEncodingValue(register) >= 8);

	/// Uses VEX.R in place of VEX.B by exchanging operands, which allows the shorter prefix.
	public static bool OptimizeVEX3ToVEX2(MCInst inst)
	{
		int index1 = 0;
		int index2 = 1;
		int newOpcode = 0;
		switch (inst.mOpcode)
		{
		case X86.VCMPPDrri, X86.VCMPPDYrri, X86.VCMPPSrri, X86.VCMPPSYrri, X86.VCMPSDrri, X86.VCMPSSrri:
			if (!inst[3].IsImm)
				return false;
			switch (inst[3].Imm & 7)
			{
			case 0, 3, 4, 7:
			default: return false;
			}
			index1 = 1;
			index2 = 2;
		case X86.VMOVZPQILo2PQIrr: newOpcode = X86.VMOVPQI2QIrr;
		case X86.VMOVAPDrr: newOpcode = X86.VMOVAPDrr_REV;
		case X86.VMOVAPDYrr: newOpcode = X86.VMOVAPDYrr_REV;
		case X86.VMOVAPSrr: newOpcode = X86.VMOVAPSrr_REV;
		case X86.VMOVAPSYrr: newOpcode = X86.VMOVAPSYrr_REV;
		case X86.VMOVDQArr: newOpcode = X86.VMOVDQArr_REV;
		case X86.VMOVDQAYrr: newOpcode = X86.VMOVDQAYrr_REV;
		case X86.VMOVDQUrr: newOpcode = X86.VMOVDQUrr_REV;
		case X86.VMOVDQUYrr: newOpcode = X86.VMOVDQUYrr_REV;
		case X86.VMOVUPDrr: newOpcode = X86.VMOVUPDrr_REV;
		case X86.VMOVUPDYrr: newOpcode = X86.VMOVUPDYrr_REV;
		case X86.VMOVUPSrr: newOpcode = X86.VMOVUPSrr_REV;
		case X86.VMOVUPSYrr: newOpcode = X86.VMOVUPSYrr_REV;
		case X86.VMOVSDrr: newOpcode = X86.VMOVSDrr_REV; index2 = 2;
		case X86.VMOVSSrr: newOpcode = X86.VMOVSSrr_REV; index2 = 2;
		// These are not really commutable.
		case X86.VMOVHLPSrr, X86.VUNPCKHPDrr: return false;
		default:
			let desc = X86MCTargetDesc.InstrInfo.Get(inst.mOpcode);
			let tsFlags = desc.mTSFlags;
			if (!desc.IsCommutable || ((tsFlags & X86II.EncodingMask) != X86II.VEX) || ((tsFlags & X86II.OpMapMask) != X86II.TB) ||
				((tsFlags & X86II.FormMask) != X86II.MRMSrcReg) || ((tsFlags & X86II.REX_W) != 0) || ((tsFlags & X86II.VEX_4V) == 0) ||
				(inst.NumOperands != 3))
				return false;
			index1 = 1;
			index2 = 2;
		}
		if (IsExtendedReg(inst[index1].Reg) || !IsExtendedReg(inst[index2].Reg))
			return false;
		if (newOpcode != 0)
			inst.mOpcode = (.)newOpcode;
		else
			Swap!(inst[index1], inst[index2]);
		return true;
	}

	/// Uses the forms of shifts and rotates by one bit, which have no immediate.
	public static bool OptimizeShiftRotateWithImmediateOne(MCInst inst)
	{
		int newOpcode;
		switch (inst.mOpcode)
		{
		case X86.RCR8ri: newOpcode = X86.RCR8r1;
		case X86.RCR8ri_EVEX: newOpcode = X86.RCR8r1_EVEX;
		case X86.RCR8ri_ND: newOpcode = X86.RCR8r1_ND;
		case X86.RCR16ri: newOpcode = X86.RCR16r1;
		case X86.RCR16ri_EVEX: newOpcode = X86.RCR16r1_EVEX;
		case X86.RCR16ri_ND: newOpcode = X86.RCR16r1_ND;
		case X86.RCR32ri: newOpcode = X86.RCR32r1;
		case X86.RCR32ri_EVEX: newOpcode = X86.RCR32r1_EVEX;
		case X86.RCR32ri_ND: newOpcode = X86.RCR32r1_ND;
		case X86.RCR64ri: newOpcode = X86.RCR64r1;
		case X86.RCR64ri_EVEX: newOpcode = X86.RCR64r1_EVEX;
		case X86.RCR64ri_ND: newOpcode = X86.RCR64r1_ND;
		case X86.RCL8ri: newOpcode = X86.RCL8r1;
		case X86.RCL8ri_EVEX: newOpcode = X86.RCL8r1_EVEX;
		case X86.RCL8ri_ND: newOpcode = X86.RCL8r1_ND;
		case X86.RCL16ri: newOpcode = X86.RCL16r1;
		case X86.RCL16ri_EVEX: newOpcode = X86.RCL16r1_EVEX;
		case X86.RCL16ri_ND: newOpcode = X86.RCL16r1_ND;
		case X86.RCL32ri: newOpcode = X86.RCL32r1;
		case X86.RCL32ri_EVEX: newOpcode = X86.RCL32r1_EVEX;
		case X86.RCL32ri_ND: newOpcode = X86.RCL32r1_ND;
		case X86.RCL64ri: newOpcode = X86.RCL64r1;
		case X86.RCL64ri_EVEX: newOpcode = X86.RCL64r1_EVEX;
		case X86.RCL64ri_ND: newOpcode = X86.RCL64r1_ND;
		case X86.RCR8mi: newOpcode = X86.RCR8m1;
		case X86.RCR8mi_EVEX: newOpcode = X86.RCR8m1_EVEX;
		case X86.RCR8mi_ND: newOpcode = X86.RCR8m1_ND;
		case X86.RCR16mi: newOpcode = X86.RCR16m1;
		case X86.RCR16mi_EVEX: newOpcode = X86.RCR16m1_EVEX;
		case X86.RCR16mi_ND: newOpcode = X86.RCR16m1_ND;
		case X86.RCR32mi: newOpcode = X86.RCR32m1;
		case X86.RCR32mi_EVEX: newOpcode = X86.RCR32m1_EVEX;
		case X86.RCR32mi_ND: newOpcode = X86.RCR32m1_ND;
		case X86.RCR64mi: newOpcode = X86.RCR64m1;
		case X86.RCR64mi_EVEX: newOpcode = X86.RCR64m1_EVEX;
		case X86.RCR64mi_ND: newOpcode = X86.RCR64m1_ND;
		case X86.RCL8mi: newOpcode = X86.RCL8m1;
		case X86.RCL8mi_EVEX: newOpcode = X86.RCL8m1_EVEX;
		case X86.RCL8mi_ND: newOpcode = X86.RCL8m1_ND;
		case X86.RCL16mi: newOpcode = X86.RCL16m1;
		case X86.RCL16mi_EVEX: newOpcode = X86.RCL16m1_EVEX;
		case X86.RCL16mi_ND: newOpcode = X86.RCL16m1_ND;
		case X86.RCL32mi: newOpcode = X86.RCL32m1;
		case X86.RCL32mi_EVEX: newOpcode = X86.RCL32m1_EVEX;
		case X86.RCL32mi_ND: newOpcode = X86.RCL32m1_ND;
		case X86.RCL64mi: newOpcode = X86.RCL64m1;
		case X86.RCL64mi_EVEX: newOpcode = X86.RCL64m1_EVEX;
		case X86.RCL64mi_ND: newOpcode = X86.RCL64m1_ND;
		case X86.ROR8ri: newOpcode = X86.ROR8r1;
		case X86.ROR8ri_EVEX: newOpcode = X86.ROR8r1_EVEX;
		case X86.ROR8ri_NF: newOpcode = X86.ROR8r1_NF;
		case X86.ROR8ri_ND: newOpcode = X86.ROR8r1_ND;
		case X86.ROR8ri_NF_ND: newOpcode = X86.ROR8r1_NF_ND;
		case X86.ROR16ri: newOpcode = X86.ROR16r1;
		case X86.ROR16ri_EVEX: newOpcode = X86.ROR16r1_EVEX;
		case X86.ROR16ri_NF: newOpcode = X86.ROR16r1_NF;
		case X86.ROR16ri_ND: newOpcode = X86.ROR16r1_ND;
		case X86.ROR16ri_NF_ND: newOpcode = X86.ROR16r1_NF_ND;
		case X86.ROR32ri: newOpcode = X86.ROR32r1;
		case X86.ROR32ri_EVEX: newOpcode = X86.ROR32r1_EVEX;
		case X86.ROR32ri_NF: newOpcode = X86.ROR32r1_NF;
		case X86.ROR32ri_ND: newOpcode = X86.ROR32r1_ND;
		case X86.ROR32ri_NF_ND: newOpcode = X86.ROR32r1_NF_ND;
		case X86.ROR64ri: newOpcode = X86.ROR64r1;
		case X86.ROR64ri_EVEX: newOpcode = X86.ROR64r1_EVEX;
		case X86.ROR64ri_NF: newOpcode = X86.ROR64r1_NF;
		case X86.ROR64ri_ND: newOpcode = X86.ROR64r1_ND;
		case X86.ROR64ri_NF_ND: newOpcode = X86.ROR64r1_NF_ND;
		case X86.ROL8ri: newOpcode = X86.ROL8r1;
		case X86.ROL8ri_EVEX: newOpcode = X86.ROL8r1_EVEX;
		case X86.ROL8ri_NF: newOpcode = X86.ROL8r1_NF;
		case X86.ROL8ri_ND: newOpcode = X86.ROL8r1_ND;
		case X86.ROL8ri_NF_ND: newOpcode = X86.ROL8r1_NF_ND;
		case X86.ROL16ri: newOpcode = X86.ROL16r1;
		case X86.ROL16ri_EVEX: newOpcode = X86.ROL16r1_EVEX;
		case X86.ROL16ri_NF: newOpcode = X86.ROL16r1_NF;
		case X86.ROL16ri_ND: newOpcode = X86.ROL16r1_ND;
		case X86.ROL16ri_NF_ND: newOpcode = X86.ROL16r1_NF_ND;
		case X86.ROL32ri: newOpcode = X86.ROL32r1;
		case X86.ROL32ri_EVEX: newOpcode = X86.ROL32r1_EVEX;
		case X86.ROL32ri_NF: newOpcode = X86.ROL32r1_NF;
		case X86.ROL32ri_ND: newOpcode = X86.ROL32r1_ND;
		case X86.ROL32ri_NF_ND: newOpcode = X86.ROL32r1_NF_ND;
		case X86.ROL64ri: newOpcode = X86.ROL64r1;
		case X86.ROL64ri_EVEX: newOpcode = X86.ROL64r1_EVEX;
		case X86.ROL64ri_NF: newOpcode = X86.ROL64r1_NF;
		case X86.ROL64ri_ND: newOpcode = X86.ROL64r1_ND;
		case X86.ROL64ri_NF_ND: newOpcode = X86.ROL64r1_NF_ND;
		case X86.SAR8ri: newOpcode = X86.SAR8r1;
		case X86.SAR8ri_EVEX: newOpcode = X86.SAR8r1_EVEX;
		case X86.SAR8ri_NF: newOpcode = X86.SAR8r1_NF;
		case X86.SAR8ri_ND: newOpcode = X86.SAR8r1_ND;
		case X86.SAR8ri_NF_ND: newOpcode = X86.SAR8r1_NF_ND;
		case X86.SAR16ri: newOpcode = X86.SAR16r1;
		case X86.SAR16ri_EVEX: newOpcode = X86.SAR16r1_EVEX;
		case X86.SAR16ri_NF: newOpcode = X86.SAR16r1_NF;
		case X86.SAR16ri_ND: newOpcode = X86.SAR16r1_ND;
		case X86.SAR16ri_NF_ND: newOpcode = X86.SAR16r1_NF_ND;
		case X86.SAR32ri: newOpcode = X86.SAR32r1;
		case X86.SAR32ri_EVEX: newOpcode = X86.SAR32r1_EVEX;
		case X86.SAR32ri_NF: newOpcode = X86.SAR32r1_NF;
		case X86.SAR32ri_ND: newOpcode = X86.SAR32r1_ND;
		case X86.SAR32ri_NF_ND: newOpcode = X86.SAR32r1_NF_ND;
		case X86.SAR64ri: newOpcode = X86.SAR64r1;
		case X86.SAR64ri_EVEX: newOpcode = X86.SAR64r1_EVEX;
		case X86.SAR64ri_NF: newOpcode = X86.SAR64r1_NF;
		case X86.SAR64ri_ND: newOpcode = X86.SAR64r1_ND;
		case X86.SAR64ri_NF_ND: newOpcode = X86.SAR64r1_NF_ND;
		case X86.SHR8ri: newOpcode = X86.SHR8r1;
		case X86.SHR8ri_EVEX: newOpcode = X86.SHR8r1_EVEX;
		case X86.SHR8ri_NF: newOpcode = X86.SHR8r1_NF;
		case X86.SHR8ri_ND: newOpcode = X86.SHR8r1_ND;
		case X86.SHR8ri_NF_ND: newOpcode = X86.SHR8r1_NF_ND;
		case X86.SHR16ri: newOpcode = X86.SHR16r1;
		case X86.SHR16ri_EVEX: newOpcode = X86.SHR16r1_EVEX;
		case X86.SHR16ri_NF: newOpcode = X86.SHR16r1_NF;
		case X86.SHR16ri_ND: newOpcode = X86.SHR16r1_ND;
		case X86.SHR16ri_NF_ND: newOpcode = X86.SHR16r1_NF_ND;
		case X86.SHR32ri: newOpcode = X86.SHR32r1;
		case X86.SHR32ri_EVEX: newOpcode = X86.SHR32r1_EVEX;
		case X86.SHR32ri_NF: newOpcode = X86.SHR32r1_NF;
		case X86.SHR32ri_ND: newOpcode = X86.SHR32r1_ND;
		case X86.SHR32ri_NF_ND: newOpcode = X86.SHR32r1_NF_ND;
		case X86.SHR64ri: newOpcode = X86.SHR64r1;
		case X86.SHR64ri_EVEX: newOpcode = X86.SHR64r1_EVEX;
		case X86.SHR64ri_NF: newOpcode = X86.SHR64r1_NF;
		case X86.SHR64ri_ND: newOpcode = X86.SHR64r1_ND;
		case X86.SHR64ri_NF_ND: newOpcode = X86.SHR64r1_NF_ND;
		case X86.SHL8ri: newOpcode = X86.SHL8r1;
		case X86.SHL8ri_EVEX: newOpcode = X86.SHL8r1_EVEX;
		case X86.SHL8ri_NF: newOpcode = X86.SHL8r1_NF;
		case X86.SHL8ri_ND: newOpcode = X86.SHL8r1_ND;
		case X86.SHL8ri_NF_ND: newOpcode = X86.SHL8r1_NF_ND;
		case X86.SHL16ri: newOpcode = X86.SHL16r1;
		case X86.SHL16ri_EVEX: newOpcode = X86.SHL16r1_EVEX;
		case X86.SHL16ri_NF: newOpcode = X86.SHL16r1_NF;
		case X86.SHL16ri_ND: newOpcode = X86.SHL16r1_ND;
		case X86.SHL16ri_NF_ND: newOpcode = X86.SHL16r1_NF_ND;
		case X86.SHL32ri: newOpcode = X86.SHL32r1;
		case X86.SHL32ri_EVEX: newOpcode = X86.SHL32r1_EVEX;
		case X86.SHL32ri_NF: newOpcode = X86.SHL32r1_NF;
		case X86.SHL32ri_ND: newOpcode = X86.SHL32r1_ND;
		case X86.SHL32ri_NF_ND: newOpcode = X86.SHL32r1_NF_ND;
		case X86.SHL64ri: newOpcode = X86.SHL64r1;
		case X86.SHL64ri_EVEX: newOpcode = X86.SHL64r1_EVEX;
		case X86.SHL64ri_NF: newOpcode = X86.SHL64r1_NF;
		case X86.SHL64ri_ND: newOpcode = X86.SHL64r1_ND;
		case X86.SHL64ri_NF_ND: newOpcode = X86.SHL64r1_NF_ND;
		case X86.ROR8mi: newOpcode = X86.ROR8m1;
		case X86.ROR8mi_EVEX: newOpcode = X86.ROR8m1_EVEX;
		case X86.ROR8mi_NF: newOpcode = X86.ROR8m1_NF;
		case X86.ROR8mi_ND: newOpcode = X86.ROR8m1_ND;
		case X86.ROR8mi_NF_ND: newOpcode = X86.ROR8m1_NF_ND;
		case X86.ROR16mi: newOpcode = X86.ROR16m1;
		case X86.ROR16mi_EVEX: newOpcode = X86.ROR16m1_EVEX;
		case X86.ROR16mi_NF: newOpcode = X86.ROR16m1_NF;
		case X86.ROR16mi_ND: newOpcode = X86.ROR16m1_ND;
		case X86.ROR16mi_NF_ND: newOpcode = X86.ROR16m1_NF_ND;
		case X86.ROR32mi: newOpcode = X86.ROR32m1;
		case X86.ROR32mi_EVEX: newOpcode = X86.ROR32m1_EVEX;
		case X86.ROR32mi_NF: newOpcode = X86.ROR32m1_NF;
		case X86.ROR32mi_ND: newOpcode = X86.ROR32m1_ND;
		case X86.ROR32mi_NF_ND: newOpcode = X86.ROR32m1_NF_ND;
		case X86.ROR64mi: newOpcode = X86.ROR64m1;
		case X86.ROR64mi_EVEX: newOpcode = X86.ROR64m1_EVEX;
		case X86.ROR64mi_NF: newOpcode = X86.ROR64m1_NF;
		case X86.ROR64mi_ND: newOpcode = X86.ROR64m1_ND;
		case X86.ROR64mi_NF_ND: newOpcode = X86.ROR64m1_NF_ND;
		case X86.ROL8mi: newOpcode = X86.ROL8m1;
		case X86.ROL8mi_EVEX: newOpcode = X86.ROL8m1_EVEX;
		case X86.ROL8mi_NF: newOpcode = X86.ROL8m1_NF;
		case X86.ROL8mi_ND: newOpcode = X86.ROL8m1_ND;
		case X86.ROL8mi_NF_ND: newOpcode = X86.ROL8m1_NF_ND;
		case X86.ROL16mi: newOpcode = X86.ROL16m1;
		case X86.ROL16mi_EVEX: newOpcode = X86.ROL16m1_EVEX;
		case X86.ROL16mi_NF: newOpcode = X86.ROL16m1_NF;
		case X86.ROL16mi_ND: newOpcode = X86.ROL16m1_ND;
		case X86.ROL16mi_NF_ND: newOpcode = X86.ROL16m1_NF_ND;
		case X86.ROL32mi: newOpcode = X86.ROL32m1;
		case X86.ROL32mi_EVEX: newOpcode = X86.ROL32m1_EVEX;
		case X86.ROL32mi_NF: newOpcode = X86.ROL32m1_NF;
		case X86.ROL32mi_ND: newOpcode = X86.ROL32m1_ND;
		case X86.ROL32mi_NF_ND: newOpcode = X86.ROL32m1_NF_ND;
		case X86.ROL64mi: newOpcode = X86.ROL64m1;
		case X86.ROL64mi_EVEX: newOpcode = X86.ROL64m1_EVEX;
		case X86.ROL64mi_NF: newOpcode = X86.ROL64m1_NF;
		case X86.ROL64mi_ND: newOpcode = X86.ROL64m1_ND;
		case X86.ROL64mi_NF_ND: newOpcode = X86.ROL64m1_NF_ND;
		case X86.SAR8mi: newOpcode = X86.SAR8m1;
		case X86.SAR8mi_EVEX: newOpcode = X86.SAR8m1_EVEX;
		case X86.SAR8mi_NF: newOpcode = X86.SAR8m1_NF;
		case X86.SAR8mi_ND: newOpcode = X86.SAR8m1_ND;
		case X86.SAR8mi_NF_ND: newOpcode = X86.SAR8m1_NF_ND;
		case X86.SAR16mi: newOpcode = X86.SAR16m1;
		case X86.SAR16mi_EVEX: newOpcode = X86.SAR16m1_EVEX;
		case X86.SAR16mi_NF: newOpcode = X86.SAR16m1_NF;
		case X86.SAR16mi_ND: newOpcode = X86.SAR16m1_ND;
		case X86.SAR16mi_NF_ND: newOpcode = X86.SAR16m1_NF_ND;
		case X86.SAR32mi: newOpcode = X86.SAR32m1;
		case X86.SAR32mi_EVEX: newOpcode = X86.SAR32m1_EVEX;
		case X86.SAR32mi_NF: newOpcode = X86.SAR32m1_NF;
		case X86.SAR32mi_ND: newOpcode = X86.SAR32m1_ND;
		case X86.SAR32mi_NF_ND: newOpcode = X86.SAR32m1_NF_ND;
		case X86.SAR64mi: newOpcode = X86.SAR64m1;
		case X86.SAR64mi_EVEX: newOpcode = X86.SAR64m1_EVEX;
		case X86.SAR64mi_NF: newOpcode = X86.SAR64m1_NF;
		case X86.SAR64mi_ND: newOpcode = X86.SAR64m1_ND;
		case X86.SAR64mi_NF_ND: newOpcode = X86.SAR64m1_NF_ND;
		case X86.SHR8mi: newOpcode = X86.SHR8m1;
		case X86.SHR8mi_EVEX: newOpcode = X86.SHR8m1_EVEX;
		case X86.SHR8mi_NF: newOpcode = X86.SHR8m1_NF;
		case X86.SHR8mi_ND: newOpcode = X86.SHR8m1_ND;
		case X86.SHR8mi_NF_ND: newOpcode = X86.SHR8m1_NF_ND;
		case X86.SHR16mi: newOpcode = X86.SHR16m1;
		case X86.SHR16mi_EVEX: newOpcode = X86.SHR16m1_EVEX;
		case X86.SHR16mi_NF: newOpcode = X86.SHR16m1_NF;
		case X86.SHR16mi_ND: newOpcode = X86.SHR16m1_ND;
		case X86.SHR16mi_NF_ND: newOpcode = X86.SHR16m1_NF_ND;
		case X86.SHR32mi: newOpcode = X86.SHR32m1;
		case X86.SHR32mi_EVEX: newOpcode = X86.SHR32m1_EVEX;
		case X86.SHR32mi_NF: newOpcode = X86.SHR32m1_NF;
		case X86.SHR32mi_ND: newOpcode = X86.SHR32m1_ND;
		case X86.SHR32mi_NF_ND: newOpcode = X86.SHR32m1_NF_ND;
		case X86.SHR64mi: newOpcode = X86.SHR64m1;
		case X86.SHR64mi_EVEX: newOpcode = X86.SHR64m1_EVEX;
		case X86.SHR64mi_NF: newOpcode = X86.SHR64m1_NF;
		case X86.SHR64mi_ND: newOpcode = X86.SHR64m1_ND;
		case X86.SHR64mi_NF_ND: newOpcode = X86.SHR64m1_NF_ND;
		case X86.SHL8mi: newOpcode = X86.SHL8m1;
		case X86.SHL8mi_EVEX: newOpcode = X86.SHL8m1_EVEX;
		case X86.SHL8mi_NF: newOpcode = X86.SHL8m1_NF;
		case X86.SHL8mi_ND: newOpcode = X86.SHL8m1_ND;
		case X86.SHL8mi_NF_ND: newOpcode = X86.SHL8m1_NF_ND;
		case X86.SHL16mi: newOpcode = X86.SHL16m1;
		case X86.SHL16mi_EVEX: newOpcode = X86.SHL16m1_EVEX;
		case X86.SHL16mi_NF: newOpcode = X86.SHL16m1_NF;
		case X86.SHL16mi_ND: newOpcode = X86.SHL16m1_ND;
		case X86.SHL16mi_NF_ND: newOpcode = X86.SHL16m1_NF_ND;
		case X86.SHL32mi: newOpcode = X86.SHL32m1;
		case X86.SHL32mi_EVEX: newOpcode = X86.SHL32m1_EVEX;
		case X86.SHL32mi_NF: newOpcode = X86.SHL32m1_NF;
		case X86.SHL32mi_ND: newOpcode = X86.SHL32m1_ND;
		case X86.SHL32mi_NF_ND: newOpcode = X86.SHL32m1_NF_ND;
		case X86.SHL64mi: newOpcode = X86.SHL64m1;
		case X86.SHL64mi_EVEX: newOpcode = X86.SHL64m1_EVEX;
		case X86.SHL64mi_NF: newOpcode = X86.SHL64m1_NF;
		case X86.SHL64mi_ND: newOpcode = X86.SHL64m1_ND;
		case X86.SHL64mi_NF_ND: newOpcode = X86.SHL64m1_NF_ND;
		default: return false;
		}
		let last = inst[inst.NumOperands - 1];
		if (!last.IsImm || (last.Imm != 1))
			return false;
		inst.mOpcode = (.)newOpcode;
		inst.RemoveLast();
		return true;
	}

	/// Uses the comparisons for equal and greater, which have no immediate.
	public static bool OptimizeVPCMPWithImmediateOneOrSix(MCInst inst)
	{
		int equal, greater;
		switch (inst.mOpcode)
		{
		case X86.VPCMPBZ128rmi: equal = X86.VPCMPEQBZ128rm; greater = X86.VPCMPGTBZ128rm;
		case X86.VPCMPBZ128rmik: equal = X86.VPCMPEQBZ128rmk; greater = X86.VPCMPGTBZ128rmk;
		case X86.VPCMPBZ128rri: equal = X86.VPCMPEQBZ128rr; greater = X86.VPCMPGTBZ128rr;
		case X86.VPCMPBZ128rrik: equal = X86.VPCMPEQBZ128rrk; greater = X86.VPCMPGTBZ128rrk;
		case X86.VPCMPBZ256rmi: equal = X86.VPCMPEQBZ256rm; greater = X86.VPCMPGTBZ256rm;
		case X86.VPCMPBZ256rmik: equal = X86.VPCMPEQBZ256rmk; greater = X86.VPCMPGTBZ256rmk;
		case X86.VPCMPBZ256rri: equal = X86.VPCMPEQBZ256rr; greater = X86.VPCMPGTBZ256rr;
		case X86.VPCMPBZ256rrik: equal = X86.VPCMPEQBZ256rrk; greater = X86.VPCMPGTBZ256rrk;
		case X86.VPCMPBZrmi: equal = X86.VPCMPEQBZrm; greater = X86.VPCMPGTBZrm;
		case X86.VPCMPBZrmik: equal = X86.VPCMPEQBZrmk; greater = X86.VPCMPGTBZrmk;
		case X86.VPCMPBZrri: equal = X86.VPCMPEQBZrr; greater = X86.VPCMPGTBZrr;
		case X86.VPCMPBZrrik: equal = X86.VPCMPEQBZrrk; greater = X86.VPCMPGTBZrrk;
		case X86.VPCMPDZ128rmi: equal = X86.VPCMPEQDZ128rm; greater = X86.VPCMPGTDZ128rm;
		case X86.VPCMPDZ128rmbi: equal = X86.VPCMPEQDZ128rmb; greater = X86.VPCMPGTDZ128rmb;
		case X86.VPCMPDZ128rmbik: equal = X86.VPCMPEQDZ128rmbk; greater = X86.VPCMPGTDZ128rmbk;
		case X86.VPCMPDZ128rmik: equal = X86.VPCMPEQDZ128rmk; greater = X86.VPCMPGTDZ128rmk;
		case X86.VPCMPDZ128rri: equal = X86.VPCMPEQDZ128rr; greater = X86.VPCMPGTDZ128rr;
		case X86.VPCMPDZ128rrik: equal = X86.VPCMPEQDZ128rrk; greater = X86.VPCMPGTDZ128rrk;
		case X86.VPCMPDZ256rmi: equal = X86.VPCMPEQDZ256rm; greater = X86.VPCMPGTDZ256rm;
		case X86.VPCMPDZ256rmbi: equal = X86.VPCMPEQDZ256rmb; greater = X86.VPCMPGTDZ256rmb;
		case X86.VPCMPDZ256rmbik: equal = X86.VPCMPEQDZ256rmbk; greater = X86.VPCMPGTDZ256rmbk;
		case X86.VPCMPDZ256rmik: equal = X86.VPCMPEQDZ256rmk; greater = X86.VPCMPGTDZ256rmk;
		case X86.VPCMPDZ256rri: equal = X86.VPCMPEQDZ256rr; greater = X86.VPCMPGTDZ256rr;
		case X86.VPCMPDZ256rrik: equal = X86.VPCMPEQDZ256rrk; greater = X86.VPCMPGTDZ256rrk;
		case X86.VPCMPDZrmi: equal = X86.VPCMPEQDZrm; greater = X86.VPCMPGTDZrm;
		case X86.VPCMPDZrmbi: equal = X86.VPCMPEQDZrmb; greater = X86.VPCMPGTDZrmb;
		case X86.VPCMPDZrmbik: equal = X86.VPCMPEQDZrmbk; greater = X86.VPCMPGTDZrmbk;
		case X86.VPCMPDZrmik: equal = X86.VPCMPEQDZrmk; greater = X86.VPCMPGTDZrmk;
		case X86.VPCMPDZrri: equal = X86.VPCMPEQDZrr; greater = X86.VPCMPGTDZrr;
		case X86.VPCMPDZrrik: equal = X86.VPCMPEQDZrrk; greater = X86.VPCMPGTDZrrk;
		case X86.VPCMPQZ128rmi: equal = X86.VPCMPEQQZ128rm; greater = X86.VPCMPGTQZ128rm;
		case X86.VPCMPQZ128rmbi: equal = X86.VPCMPEQQZ128rmb; greater = X86.VPCMPGTQZ128rmb;
		case X86.VPCMPQZ128rmbik: equal = X86.VPCMPEQQZ128rmbk; greater = X86.VPCMPGTQZ128rmbk;
		case X86.VPCMPQZ128rmik: equal = X86.VPCMPEQQZ128rmk; greater = X86.VPCMPGTQZ128rmk;
		case X86.VPCMPQZ128rri: equal = X86.VPCMPEQQZ128rr; greater = X86.VPCMPGTQZ128rr;
		case X86.VPCMPQZ128rrik: equal = X86.VPCMPEQQZ128rrk; greater = X86.VPCMPGTQZ128rrk;
		case X86.VPCMPQZ256rmi: equal = X86.VPCMPEQQZ256rm; greater = X86.VPCMPGTQZ256rm;
		case X86.VPCMPQZ256rmbi: equal = X86.VPCMPEQQZ256rmb; greater = X86.VPCMPGTQZ256rmb;
		case X86.VPCMPQZ256rmbik: equal = X86.VPCMPEQQZ256rmbk; greater = X86.VPCMPGTQZ256rmbk;
		case X86.VPCMPQZ256rmik: equal = X86.VPCMPEQQZ256rmk; greater = X86.VPCMPGTQZ256rmk;
		case X86.VPCMPQZ256rri: equal = X86.VPCMPEQQZ256rr; greater = X86.VPCMPGTQZ256rr;
		case X86.VPCMPQZ256rrik: equal = X86.VPCMPEQQZ256rrk; greater = X86.VPCMPGTQZ256rrk;
		case X86.VPCMPQZrmi: equal = X86.VPCMPEQQZrm; greater = X86.VPCMPGTQZrm;
		case X86.VPCMPQZrmbi: equal = X86.VPCMPEQQZrmb; greater = X86.VPCMPGTQZrmb;
		case X86.VPCMPQZrmbik: equal = X86.VPCMPEQQZrmbk; greater = X86.VPCMPGTQZrmbk;
		case X86.VPCMPQZrmik: equal = X86.VPCMPEQQZrmk; greater = X86.VPCMPGTQZrmk;
		case X86.VPCMPQZrri: equal = X86.VPCMPEQQZrr; greater = X86.VPCMPGTQZrr;
		case X86.VPCMPQZrrik: equal = X86.VPCMPEQQZrrk; greater = X86.VPCMPGTQZrrk;
		case X86.VPCMPWZ128rmi: equal = X86.VPCMPEQWZ128rm; greater = X86.VPCMPGTWZ128rm;
		case X86.VPCMPWZ128rmik: equal = X86.VPCMPEQWZ128rmk; greater = X86.VPCMPGTWZ128rmk;
		case X86.VPCMPWZ128rri: equal = X86.VPCMPEQWZ128rr; greater = X86.VPCMPGTWZ128rr;
		case X86.VPCMPWZ128rrik: equal = X86.VPCMPEQWZ128rrk; greater = X86.VPCMPGTWZ128rrk;
		case X86.VPCMPWZ256rmi: equal = X86.VPCMPEQWZ256rm; greater = X86.VPCMPGTWZ256rm;
		case X86.VPCMPWZ256rmik: equal = X86.VPCMPEQWZ256rmk; greater = X86.VPCMPGTWZ256rmk;
		case X86.VPCMPWZ256rri: equal = X86.VPCMPEQWZ256rr; greater = X86.VPCMPGTWZ256rr;
		case X86.VPCMPWZ256rrik: equal = X86.VPCMPEQWZ256rrk; greater = X86.VPCMPGTWZ256rrk;
		case X86.VPCMPWZrmi: equal = X86.VPCMPEQWZrm; greater = X86.VPCMPGTWZrm;
		case X86.VPCMPWZrmik: equal = X86.VPCMPEQWZrmk; greater = X86.VPCMPGTWZrmk;
		case X86.VPCMPWZrri: equal = X86.VPCMPEQWZrr; greater = X86.VPCMPGTWZrr;
		case X86.VPCMPWZrrik: equal = X86.VPCMPEQWZrrk; greater = X86.VPCMPGTWZrrk;
		default: return false;
		}
		switch (inst[inst.NumOperands - 1].Imm)
		{
		case 0: inst.mOpcode = (.)equal;
		case 6: inst.mOpcode = (.)greater;
		default: return false;
		}
		inst.RemoveLast();
		return true;
	}

	/// Uses the forms of sign extensions that work on fixed registers.
	public static bool OptimizeMOVSX(MCInst inst)
	{
		int newOpcode, to, from;
		switch (inst.mOpcode)
		{
		case X86.MOVSX16rr8: newOpcode = X86.CBW; to = X86.AX; from = X86.AL;
		case X86.MOVSX32rr16: newOpcode = X86.CWDE; to = X86.EAX; from = X86.AX;
		case X86.MOVSX64rr32: newOpcode = X86.CDQE; to = X86.RAX; from = X86.EAX;
		default: return false;
		}
		if ((inst[0].Reg != to) || (inst[1].Reg != from))
			return false;
		inst.Clear();
		inst.mOpcode = (.)newOpcode;
		return true;
	}

	/// Uses the forms with one byte, which only exist outside of 64-bit code.
	public static bool OptimizeINCDEC(MCInst inst)
	{
		switch (inst.mOpcode)
		{
		case X86.DEC16r: inst.mOpcode = (.)X86.DEC16r_alt;
		case X86.DEC32r: inst.mOpcode = (.)X86.DEC32r_alt;
		case X86.INC16r: inst.mOpcode = (.)X86.INC16r_alt;
		case X86.INC32r: inst.mOpcode = (.)X86.INC32r_alt;
		default: return false;
		}
		return true;
	}

	/// Uses the forms of moves between the accumulator and an absolute address. In 64-bit code they would be larger.
	public static bool OptimizeMOV(MCInst inst)
	{
		int newOpcode;
		bool isStore = false;
		switch (inst.mOpcode)
		{
		case X86.MOV8mr_NOREX, X86.MOV8mr: newOpcode = X86.MOV8o32a; isStore = true;
		case X86.MOV8rm_NOREX, X86.MOV8rm: newOpcode = X86.MOV8ao32;
		case X86.MOV16mr: newOpcode = X86.MOV16o32a; isStore = true;
		case X86.MOV16rm: newOpcode = X86.MOV16ao32;
		case X86.MOV32mr: newOpcode = X86.MOV32o32a; isStore = true;
		case X86.MOV32rm: newOpcode = X86.MOV32ao32;
		default: return false;
		}
		let address = isStore ? 0 : 1;
		if (!IsARegister(inst[isStore ? 5 : 0].Reg))
			return false;
		// Check whether this is an absolute address.
		if ((inst[address + X86.AddrBaseReg].Reg != 0) || (inst[address + X86.AddrScaleAmt].Imm != 1) || (inst[address + X86.AddrIndexReg].Reg != 0))
			return false;
		let displacement = inst[address + X86.AddrDisp], segment = inst[address + X86.AddrSegmentReg];
		inst.Clear();
		inst.mOpcode = (.)newOpcode;
		inst.Add(displacement);
		inst.Add(segment);
		return true;
	}

	static bool IsARegister(MCRegister register) => (register == X86.AL) || (register == X86.AX) || (register == X86.EAX) || (register == X86.RAX);

	/// Uses the forms with an immediate that work on the fixed registers al, ax, eax and rax.
	static bool OptimizeToFixedRegisterForm(MCInst inst)
	{
		int newOpcode;
		switch (inst.mOpcode)
		{
		case X86.ADC8ri: newOpcode = X86.ADC8i8;
		case X86.ADC16ri: newOpcode = X86.ADC16i16;
		case X86.ADC32ri: newOpcode = X86.ADC32i32;
		case X86.ADC64ri32: newOpcode = X86.ADC64i32;
		case X86.ADD8ri: newOpcode = X86.ADD8i8;
		case X86.ADD16ri: newOpcode = X86.ADD16i16;
		case X86.ADD32ri: newOpcode = X86.ADD32i32;
		case X86.ADD64ri32: newOpcode = X86.ADD64i32;
		case X86.AND8ri: newOpcode = X86.AND8i8;
		case X86.AND16ri: newOpcode = X86.AND16i16;
		case X86.AND32ri: newOpcode = X86.AND32i32;
		case X86.AND64ri32: newOpcode = X86.AND64i32;
		case X86.CMP8ri: newOpcode = X86.CMP8i8;
		case X86.CMP16ri: newOpcode = X86.CMP16i16;
		case X86.CMP32ri: newOpcode = X86.CMP32i32;
		case X86.CMP64ri32: newOpcode = X86.CMP64i32;
		case X86.OR8ri: newOpcode = X86.OR8i8;
		case X86.OR16ri: newOpcode = X86.OR16i16;
		case X86.OR32ri: newOpcode = X86.OR32i32;
		case X86.OR64ri32: newOpcode = X86.OR64i32;
		case X86.SBB8ri: newOpcode = X86.SBB8i8;
		case X86.SBB16ri: newOpcode = X86.SBB16i16;
		case X86.SBB32ri: newOpcode = X86.SBB32i32;
		case X86.SBB64ri32: newOpcode = X86.SBB64i32;
		case X86.SUB8ri: newOpcode = X86.SUB8i8;
		case X86.SUB16ri: newOpcode = X86.SUB16i16;
		case X86.SUB32ri: newOpcode = X86.SUB32i32;
		case X86.SUB64ri32: newOpcode = X86.SUB64i32;
		case X86.TEST8ri: newOpcode = X86.TEST8i8;
		case X86.TEST16ri: newOpcode = X86.TEST16i16;
		case X86.TEST32ri: newOpcode = X86.TEST32i32;
		case X86.TEST64ri32: newOpcode = X86.TEST64i32;
		case X86.XOR8ri: newOpcode = X86.XOR8i8;
		case X86.XOR16ri: newOpcode = X86.XOR16i16;
		case X86.XOR32ri: newOpcode = X86.XOR32i32;
		case X86.XOR64ri32: newOpcode = X86.XOR64i32;
		default: return false;
		}
		if (!IsARegister(inst[0].Reg))
			return false;
		let last = inst[inst.NumOperands - 1];
		inst.Clear();
		inst.mOpcode = (.)newOpcode;
		inst.Add(last);
		return true;
	}

	/// The form of an instruction whose immediate has 8 bits, or the instruction itself.
	public static int GetOpcodeForShortImmediateForm(int opcode)
	{
		switch (opcode)
		{
		case X86.CMP16mi: return X86.CMP16mi8;
		case X86.CMP16ri: return X86.CMP16ri8;
		case X86.CMP32mi: return X86.CMP32mi8;
		case X86.CMP32ri: return X86.CMP32ri8;
		case X86.CMP64mi32: return X86.CMP64mi8;
		case X86.CMP64ri32: return X86.CMP64ri8;
		case X86.CCMP16mi: return X86.CCMP16mi8;
		case X86.CCMP16ri: return X86.CCMP16ri8;
		case X86.CCMP32mi: return X86.CCMP32mi8;
		case X86.CCMP32ri: return X86.CCMP32ri8;
		case X86.CCMP64mi32: return X86.CCMP64mi8;
		case X86.CCMP64ri32: return X86.CCMP64ri8;
		case X86.PUSH16i: return X86.PUSH16i8;
		case X86.PUSH32i: return X86.PUSH32i8;
		case X86.PUSH64i32: return X86.PUSH64i8;
		case X86.ADD16mi: return X86.ADD16mi8;
		case X86.ADD16mi_EVEX: return X86.ADD16mi8_EVEX;
		case X86.ADD16mi_NF: return X86.ADD16mi8_NF;
		case X86.ADD16mi_ND: return X86.ADD16mi8_ND;
		case X86.ADD16mi_NF_ND: return X86.ADD16mi8_NF_ND;
		case X86.ADD16ri: return X86.ADD16ri8;
		case X86.ADD16ri_EVEX: return X86.ADD16ri8_EVEX;
		case X86.ADD16ri_NF: return X86.ADD16ri8_NF;
		case X86.ADD16ri_ND: return X86.ADD16ri8_ND;
		case X86.ADD16ri_NF_ND: return X86.ADD16ri8_NF_ND;
		case X86.ADD32mi: return X86.ADD32mi8;
		case X86.ADD32mi_EVEX: return X86.ADD32mi8_EVEX;
		case X86.ADD32mi_NF: return X86.ADD32mi8_NF;
		case X86.ADD32mi_ND: return X86.ADD32mi8_ND;
		case X86.ADD32mi_NF_ND: return X86.ADD32mi8_NF_ND;
		case X86.ADD32ri: return X86.ADD32ri8;
		case X86.ADD32ri_EVEX: return X86.ADD32ri8_EVEX;
		case X86.ADD32ri_NF: return X86.ADD32ri8_NF;
		case X86.ADD32ri_ND: return X86.ADD32ri8_ND;
		case X86.ADD32ri_NF_ND: return X86.ADD32ri8_NF_ND;
		case X86.ADD64mi32: return X86.ADD64mi8;
		case X86.ADD64mi32_EVEX: return X86.ADD64mi8_EVEX;
		case X86.ADD64mi32_NF: return X86.ADD64mi8_NF;
		case X86.ADD64mi32_ND: return X86.ADD64mi8_ND;
		case X86.ADD64mi32_NF_ND: return X86.ADD64mi8_NF_ND;
		case X86.ADD64ri32: return X86.ADD64ri8;
		case X86.ADD64ri32_EVEX: return X86.ADD64ri8_EVEX;
		case X86.ADD64ri32_NF: return X86.ADD64ri8_NF;
		case X86.ADD64ri32_ND: return X86.ADD64ri8_ND;
		case X86.ADD64ri32_NF_ND: return X86.ADD64ri8_NF_ND;
		case X86.AND16mi: return X86.AND16mi8;
		case X86.AND16mi_EVEX: return X86.AND16mi8_EVEX;
		case X86.AND16mi_NF: return X86.AND16mi8_NF;
		case X86.AND16mi_ND: return X86.AND16mi8_ND;
		case X86.AND16mi_NF_ND: return X86.AND16mi8_NF_ND;
		case X86.AND16ri: return X86.AND16ri8;
		case X86.AND16ri_EVEX: return X86.AND16ri8_EVEX;
		case X86.AND16ri_NF: return X86.AND16ri8_NF;
		case X86.AND16ri_ND: return X86.AND16ri8_ND;
		case X86.AND16ri_NF_ND: return X86.AND16ri8_NF_ND;
		case X86.AND32mi: return X86.AND32mi8;
		case X86.AND32mi_EVEX: return X86.AND32mi8_EVEX;
		case X86.AND32mi_NF: return X86.AND32mi8_NF;
		case X86.AND32mi_ND: return X86.AND32mi8_ND;
		case X86.AND32mi_NF_ND: return X86.AND32mi8_NF_ND;
		case X86.AND32ri: return X86.AND32ri8;
		case X86.AND32ri_EVEX: return X86.AND32ri8_EVEX;
		case X86.AND32ri_NF: return X86.AND32ri8_NF;
		case X86.AND32ri_ND: return X86.AND32ri8_ND;
		case X86.AND32ri_NF_ND: return X86.AND32ri8_NF_ND;
		case X86.AND64mi32: return X86.AND64mi8;
		case X86.AND64mi32_EVEX: return X86.AND64mi8_EVEX;
		case X86.AND64mi32_NF: return X86.AND64mi8_NF;
		case X86.AND64mi32_ND: return X86.AND64mi8_ND;
		case X86.AND64mi32_NF_ND: return X86.AND64mi8_NF_ND;
		case X86.AND64ri32: return X86.AND64ri8;
		case X86.AND64ri32_EVEX: return X86.AND64ri8_EVEX;
		case X86.AND64ri32_NF: return X86.AND64ri8_NF;
		case X86.AND64ri32_ND: return X86.AND64ri8_ND;
		case X86.AND64ri32_NF_ND: return X86.AND64ri8_NF_ND;
		case X86.OR16mi: return X86.OR16mi8;
		case X86.OR16mi_EVEX: return X86.OR16mi8_EVEX;
		case X86.OR16mi_NF: return X86.OR16mi8_NF;
		case X86.OR16mi_ND: return X86.OR16mi8_ND;
		case X86.OR16mi_NF_ND: return X86.OR16mi8_NF_ND;
		case X86.OR16ri: return X86.OR16ri8;
		case X86.OR16ri_EVEX: return X86.OR16ri8_EVEX;
		case X86.OR16ri_NF: return X86.OR16ri8_NF;
		case X86.OR16ri_ND: return X86.OR16ri8_ND;
		case X86.OR16ri_NF_ND: return X86.OR16ri8_NF_ND;
		case X86.OR32mi: return X86.OR32mi8;
		case X86.OR32mi_EVEX: return X86.OR32mi8_EVEX;
		case X86.OR32mi_NF: return X86.OR32mi8_NF;
		case X86.OR32mi_ND: return X86.OR32mi8_ND;
		case X86.OR32mi_NF_ND: return X86.OR32mi8_NF_ND;
		case X86.OR32ri: return X86.OR32ri8;
		case X86.OR32ri_EVEX: return X86.OR32ri8_EVEX;
		case X86.OR32ri_NF: return X86.OR32ri8_NF;
		case X86.OR32ri_ND: return X86.OR32ri8_ND;
		case X86.OR32ri_NF_ND: return X86.OR32ri8_NF_ND;
		case X86.OR64mi32: return X86.OR64mi8;
		case X86.OR64mi32_EVEX: return X86.OR64mi8_EVEX;
		case X86.OR64mi32_NF: return X86.OR64mi8_NF;
		case X86.OR64mi32_ND: return X86.OR64mi8_ND;
		case X86.OR64mi32_NF_ND: return X86.OR64mi8_NF_ND;
		case X86.OR64ri32: return X86.OR64ri8;
		case X86.OR64ri32_EVEX: return X86.OR64ri8_EVEX;
		case X86.OR64ri32_NF: return X86.OR64ri8_NF;
		case X86.OR64ri32_ND: return X86.OR64ri8_ND;
		case X86.OR64ri32_NF_ND: return X86.OR64ri8_NF_ND;
		case X86.SUB16mi: return X86.SUB16mi8;
		case X86.SUB16mi_EVEX: return X86.SUB16mi8_EVEX;
		case X86.SUB16mi_NF: return X86.SUB16mi8_NF;
		case X86.SUB16mi_ND: return X86.SUB16mi8_ND;
		case X86.SUB16mi_NF_ND: return X86.SUB16mi8_NF_ND;
		case X86.SUB16ri: return X86.SUB16ri8;
		case X86.SUB16ri_EVEX: return X86.SUB16ri8_EVEX;
		case X86.SUB16ri_NF: return X86.SUB16ri8_NF;
		case X86.SUB16ri_ND: return X86.SUB16ri8_ND;
		case X86.SUB16ri_NF_ND: return X86.SUB16ri8_NF_ND;
		case X86.SUB32mi: return X86.SUB32mi8;
		case X86.SUB32mi_EVEX: return X86.SUB32mi8_EVEX;
		case X86.SUB32mi_NF: return X86.SUB32mi8_NF;
		case X86.SUB32mi_ND: return X86.SUB32mi8_ND;
		case X86.SUB32mi_NF_ND: return X86.SUB32mi8_NF_ND;
		case X86.SUB32ri: return X86.SUB32ri8;
		case X86.SUB32ri_EVEX: return X86.SUB32ri8_EVEX;
		case X86.SUB32ri_NF: return X86.SUB32ri8_NF;
		case X86.SUB32ri_ND: return X86.SUB32ri8_ND;
		case X86.SUB32ri_NF_ND: return X86.SUB32ri8_NF_ND;
		case X86.SUB64mi32: return X86.SUB64mi8;
		case X86.SUB64mi32_EVEX: return X86.SUB64mi8_EVEX;
		case X86.SUB64mi32_NF: return X86.SUB64mi8_NF;
		case X86.SUB64mi32_ND: return X86.SUB64mi8_ND;
		case X86.SUB64mi32_NF_ND: return X86.SUB64mi8_NF_ND;
		case X86.SUB64ri32: return X86.SUB64ri8;
		case X86.SUB64ri32_EVEX: return X86.SUB64ri8_EVEX;
		case X86.SUB64ri32_NF: return X86.SUB64ri8_NF;
		case X86.SUB64ri32_ND: return X86.SUB64ri8_ND;
		case X86.SUB64ri32_NF_ND: return X86.SUB64ri8_NF_ND;
		case X86.XOR16mi: return X86.XOR16mi8;
		case X86.XOR16mi_EVEX: return X86.XOR16mi8_EVEX;
		case X86.XOR16mi_NF: return X86.XOR16mi8_NF;
		case X86.XOR16mi_ND: return X86.XOR16mi8_ND;
		case X86.XOR16mi_NF_ND: return X86.XOR16mi8_NF_ND;
		case X86.XOR16ri: return X86.XOR16ri8;
		case X86.XOR16ri_EVEX: return X86.XOR16ri8_EVEX;
		case X86.XOR16ri_NF: return X86.XOR16ri8_NF;
		case X86.XOR16ri_ND: return X86.XOR16ri8_ND;
		case X86.XOR16ri_NF_ND: return X86.XOR16ri8_NF_ND;
		case X86.XOR32mi: return X86.XOR32mi8;
		case X86.XOR32mi_EVEX: return X86.XOR32mi8_EVEX;
		case X86.XOR32mi_NF: return X86.XOR32mi8_NF;
		case X86.XOR32mi_ND: return X86.XOR32mi8_ND;
		case X86.XOR32mi_NF_ND: return X86.XOR32mi8_NF_ND;
		case X86.XOR32ri: return X86.XOR32ri8;
		case X86.XOR32ri_EVEX: return X86.XOR32ri8_EVEX;
		case X86.XOR32ri_NF: return X86.XOR32ri8_NF;
		case X86.XOR32ri_ND: return X86.XOR32ri8_ND;
		case X86.XOR32ri_NF_ND: return X86.XOR32ri8_NF_ND;
		case X86.XOR64mi32: return X86.XOR64mi8;
		case X86.XOR64mi32_EVEX: return X86.XOR64mi8_EVEX;
		case X86.XOR64mi32_NF: return X86.XOR64mi8_NF;
		case X86.XOR64mi32_ND: return X86.XOR64mi8_ND;
		case X86.XOR64mi32_NF_ND: return X86.XOR64mi8_NF_ND;
		case X86.XOR64ri32: return X86.XOR64ri8;
		case X86.XOR64ri32_EVEX: return X86.XOR64ri8_EVEX;
		case X86.XOR64ri32_NF: return X86.XOR64ri8_NF;
		case X86.XOR64ri32_ND: return X86.XOR64ri8_ND;
		case X86.XOR64ri32_NF_ND: return X86.XOR64ri8_NF_ND;
		case X86.IMUL16rmi: return X86.IMUL16rmi8;
		case X86.IMUL16rmi_EVEX: return X86.IMUL16rmi8_EVEX;
		case X86.IMUL16rmi_NF: return X86.IMUL16rmi8_NF;
		case X86.IMUL16rri: return X86.IMUL16rri8;
		case X86.IMUL16rri_EVEX: return X86.IMUL16rri8_EVEX;
		case X86.IMUL16rri_NF: return X86.IMUL16rri8_NF;
		case X86.IMUL32rmi: return X86.IMUL32rmi8;
		case X86.IMUL32rmi_EVEX: return X86.IMUL32rmi8_EVEX;
		case X86.IMUL32rmi_NF: return X86.IMUL32rmi8_NF;
		case X86.IMUL32rri: return X86.IMUL32rri8;
		case X86.IMUL32rri_EVEX: return X86.IMUL32rri8_EVEX;
		case X86.IMUL32rri_NF: return X86.IMUL32rri8_NF;
		case X86.IMUL64rmi32: return X86.IMUL64rmi8;
		case X86.IMUL64rmi32_EVEX: return X86.IMUL64rmi8_EVEX;
		case X86.IMUL64rmi32_NF: return X86.IMUL64rmi8_NF;
		case X86.IMUL64rri32: return X86.IMUL64rri8;
		case X86.IMUL64rri32_EVEX: return X86.IMUL64rri8_EVEX;
		case X86.IMUL64rri32_NF: return X86.IMUL64rri8_NF;
		case X86.ADC16mi: return X86.ADC16mi8;
		case X86.ADC16mi_EVEX: return X86.ADC16mi8_EVEX;
		case X86.ADC16mi_ND: return X86.ADC16mi8_ND;
		case X86.ADC16ri: return X86.ADC16ri8;
		case X86.ADC16ri_EVEX: return X86.ADC16ri8_EVEX;
		case X86.ADC16ri_ND: return X86.ADC16ri8_ND;
		case X86.ADC32mi: return X86.ADC32mi8;
		case X86.ADC32mi_EVEX: return X86.ADC32mi8_EVEX;
		case X86.ADC32mi_ND: return X86.ADC32mi8_ND;
		case X86.ADC32ri: return X86.ADC32ri8;
		case X86.ADC32ri_EVEX: return X86.ADC32ri8_EVEX;
		case X86.ADC32ri_ND: return X86.ADC32ri8_ND;
		case X86.ADC64mi32: return X86.ADC64mi8;
		case X86.ADC64mi32_EVEX: return X86.ADC64mi8_EVEX;
		case X86.ADC64mi32_ND: return X86.ADC64mi8_ND;
		case X86.ADC64ri32: return X86.ADC64ri8;
		case X86.ADC64ri32_EVEX: return X86.ADC64ri8_EVEX;
		case X86.ADC64ri32_ND: return X86.ADC64ri8_ND;
		case X86.SBB16mi: return X86.SBB16mi8;
		case X86.SBB16mi_EVEX: return X86.SBB16mi8_EVEX;
		case X86.SBB16mi_ND: return X86.SBB16mi8_ND;
		case X86.SBB16ri: return X86.SBB16ri8;
		case X86.SBB16ri_EVEX: return X86.SBB16ri8_EVEX;
		case X86.SBB16ri_ND: return X86.SBB16ri8_ND;
		case X86.SBB32mi: return X86.SBB32mi8;
		case X86.SBB32mi_EVEX: return X86.SBB32mi8_EVEX;
		case X86.SBB32mi_ND: return X86.SBB32mi8_ND;
		case X86.SBB32ri: return X86.SBB32ri8;
		case X86.SBB32ri_EVEX: return X86.SBB32ri8_EVEX;
		case X86.SBB32ri_ND: return X86.SBB32ri8_ND;
		case X86.SBB64mi32: return X86.SBB64mi8;
		case X86.SBB64mi32_EVEX: return X86.SBB64mi8_EVEX;
		case X86.SBB64mi32_ND: return X86.SBB64mi8_ND;
		case X86.SBB64ri32: return X86.SBB64ri8;
		case X86.SBB64ri32_EVEX: return X86.SBB64ri8_EVEX;
		case X86.SBB64ri32_ND: return X86.SBB64ri8_ND;
		default: return opcode;
		}
	}

	static bool OptimizeToShortImmediateForm(MCInst inst)
	{
		let newOpcode = GetOpcodeForShortImmediateForm(inst.mOpcode);
		if (newOpcode == inst.mOpcode)
			return false;
		let skipOperands = X86AsmBackend.IsCCMP(inst.mOpcode) ? 2 : 0;
		let last = inst[inst.NumOperands - 1 - skipOperands];
		if (last.IsExpr)
		{
			let reference = last.Expr as MCSymbolRefExpr;
			if ((reference == null) || (reference.mSpecifier != X86.S_ABS8))
				return false;
		}
		else if (last.IsImm && !MathExtras.IsIntN(8, last.Imm))
			return false;
		inst.mOpcode = (.)newOpcode;
		return true;
	}

	public static bool OptimizeToFixedRegisterOrShortImmediateForm(MCInst inst)
	{
		// We may optimize twice here.
		let isShort = OptimizeToShortImmediateForm(inst);
		return OptimizeToFixedRegisterForm(inst) || isShort;
	}
}
