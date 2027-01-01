// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of what puts memory operands in place of registers in llvm/lib/Target/X86/X86InstrInfo.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

extension X86InstrInfo
{
	/// Instructions to be away from the last write of a register whose old value an instruction keeps for no reason.

	/// Whether an instruction changes only the lower part of its result, which makes it wait for the former value. A separate load breaks the
	/// dependency: movss (%rdi), %xmm0; cvtss2sd %xmm0, %xmm0 is faster than cvtss2sd (%rdi), %xmm0.
	static bool HasPartialRegUpdate(int opcode, X86Subtarget subtarget, bool forLoadFold = false)
	{
		switch (opcode)
		{
		case X86.CVTSI2SSrr, X86.CVTSI2SSrm, X86.CVTSI642SSrr, X86.CVTSI642SSrm, X86.CVTSI2SDrr, X86.CVTSI2SDrm, X86.CVTSI642SDrr, X86.CVTSI642SDrm:
			return !forLoadFold;
		case X86.CVTSD2SSrr, X86.CVTSD2SSrm, X86.CVTSS2SDrr, X86.CVTSS2SDrm, X86.MOVHPDrm, X86.MOVHPSrm, X86.MOVLPDrm, X86.MOVLPSrm, X86.RCPSSr, X86.RCPSSm,
			X86.RCPSSr_Int, X86.RCPSSm_Int, X86.ROUNDSDri, X86.ROUNDSDmi, X86.ROUNDSSri, X86.ROUNDSSmi, X86.RSQRTSSr, X86.RSQRTSSm, X86.RSQRTSSr_Int,
			X86.RSQRTSSm_Int, X86.SQRTSSr, X86.SQRTSSm, X86.SQRTSSr_Int, X86.SQRTSSm_Int, X86.SQRTSDr, X86.SQRTSDm, X86.SQRTSDr_Int, X86.SQRTSDm_Int:
			return true;
		case X86.VFCMULCPHZ128rm, X86.VFCMULCPHZ128rmb, X86.VFCMULCPHZ128rmbkz, X86.VFCMULCPHZ128rmkz, X86.VFCMULCPHZ128rr, X86.VFCMULCPHZ128rrkz,
			X86.VFCMULCPHZ256rm, X86.VFCMULCPHZ256rmb, X86.VFCMULCPHZ256rmbkz, X86.VFCMULCPHZ256rmkz, X86.VFCMULCPHZ256rr, X86.VFCMULCPHZ256rrkz,
			X86.VFCMULCPHZrm, X86.VFCMULCPHZrmb, X86.VFCMULCPHZrmbkz, X86.VFCMULCPHZrmkz, X86.VFCMULCPHZrr, X86.VFCMULCPHZrrb, X86.VFCMULCPHZrrbkz,
			X86.VFCMULCPHZrrkz, X86.VFMULCPHZ128rm, X86.VFMULCPHZ128rmb, X86.VFMULCPHZ128rmbkz, X86.VFMULCPHZ128rmkz, X86.VFMULCPHZ128rr, X86.VFMULCPHZ128rrkz,
			X86.VFMULCPHZ256rm, X86.VFMULCPHZ256rmb, X86.VFMULCPHZ256rmbkz, X86.VFMULCPHZ256rmkz, X86.VFMULCPHZ256rr, X86.VFMULCPHZ256rrkz, X86.VFMULCPHZrm,
			X86.VFMULCPHZrmb, X86.VFMULCPHZrmbkz, X86.VFMULCPHZrmkz, X86.VFMULCPHZrr, X86.VFMULCPHZrrb, X86.VFMULCPHZrrbkz, X86.VFMULCPHZrrkz, X86.VFCMULCSHZrm,
			X86.VFCMULCSHZrmkz, X86.VFCMULCSHZrr, X86.VFCMULCSHZrrb, X86.VFCMULCSHZrrbkz, X86.VFCMULCSHZrrkz, X86.VFMULCSHZrm, X86.VFMULCSHZrmkz, X86.VFMULCSHZrr,
			X86.VFMULCSHZrrb, X86.VFMULCSHZrrbkz, X86.VFMULCSHZrrkz:
			return subtarget.HasMULCFalseDeps;
		case X86.VPERMDYrm, X86.VPERMDYrr, X86.VPERMQYmi, X86.VPERMQYri, X86.VPERMPSYrm, X86.VPERMPSYrr, X86.VPERMPDYmi, X86.VPERMPDYri, X86.VPERMDZ256rm,
			X86.VPERMDZ256rmb, X86.VPERMDZ256rmbkz, X86.VPERMDZ256rmkz, X86.VPERMDZ256rr, X86.VPERMDZ256rrkz, X86.VPERMDZrm, X86.VPERMDZrmb, X86.VPERMDZrmbkz,
			X86.VPERMDZrmkz, X86.VPERMDZrr, X86.VPERMDZrrkz, X86.VPERMQZ256mbi, X86.VPERMQZ256mbikz, X86.VPERMQZ256mi, X86.VPERMQZ256mikz, X86.VPERMQZ256ri,
			X86.VPERMQZ256rikz, X86.VPERMQZ256rm, X86.VPERMQZ256rmb, X86.VPERMQZ256rmbkz, X86.VPERMQZ256rmkz, X86.VPERMQZ256rr, X86.VPERMQZ256rrkz,
			X86.VPERMQZmbi, X86.VPERMQZmbikz, X86.VPERMQZmi, X86.VPERMQZmikz, X86.VPERMQZri, X86.VPERMQZrikz, X86.VPERMQZrm, X86.VPERMQZrmb, X86.VPERMQZrmbkz,
			X86.VPERMQZrmkz, X86.VPERMQZrr, X86.VPERMQZrrkz, X86.VPERMPSZ256rm, X86.VPERMPSZ256rmb, X86.VPERMPSZ256rmbkz, X86.VPERMPSZ256rmkz, X86.VPERMPSZ256rr,
			X86.VPERMPSZ256rrkz, X86.VPERMPSZrm, X86.VPERMPSZrmb, X86.VPERMPSZrmbkz, X86.VPERMPSZrmkz, X86.VPERMPSZrr, X86.VPERMPSZrrkz, X86.VPERMPDZ256mbi,
			X86.VPERMPDZ256mbikz, X86.VPERMPDZ256mi, X86.VPERMPDZ256mikz, X86.VPERMPDZ256ri, X86.VPERMPDZ256rikz, X86.VPERMPDZ256rm, X86.VPERMPDZ256rmb,
			X86.VPERMPDZ256rmbkz, X86.VPERMPDZ256rmkz, X86.VPERMPDZ256rr, X86.VPERMPDZ256rrkz, X86.VPERMPDZmbi, X86.VPERMPDZmbikz, X86.VPERMPDZmi,
			X86.VPERMPDZmikz, X86.VPERMPDZri, X86.VPERMPDZrikz, X86.VPERMPDZrm, X86.VPERMPDZrmb, X86.VPERMPDZrmbkz, X86.VPERMPDZrmkz, X86.VPERMPDZrr,
			X86.VPERMPDZrrkz:
			return subtarget.HasPERMFalseDeps;
		case X86.VRANGEPDZ128rmbi, X86.VRANGEPDZ128rmbikz, X86.VRANGEPDZ128rmi, X86.VRANGEPDZ128rmikz, X86.VRANGEPDZ128rri, X86.VRANGEPDZ128rrikz,
			X86.VRANGEPDZ256rmbi, X86.VRANGEPDZ256rmbikz, X86.VRANGEPDZ256rmi, X86.VRANGEPDZ256rmikz, X86.VRANGEPDZ256rri, X86.VRANGEPDZ256rrikz,
			X86.VRANGEPDZrmbi, X86.VRANGEPDZrmbikz, X86.VRANGEPDZrmi, X86.VRANGEPDZrmikz, X86.VRANGEPDZrri, X86.VRANGEPDZrrib, X86.VRANGEPDZrribkz,
			X86.VRANGEPDZrrikz, X86.VRANGEPSZ128rmbi, X86.VRANGEPSZ128rmbikz, X86.VRANGEPSZ128rmi, X86.VRANGEPSZ128rmikz, X86.VRANGEPSZ128rri,
			X86.VRANGEPSZ128rrikz, X86.VRANGEPSZ256rmbi, X86.VRANGEPSZ256rmbikz, X86.VRANGEPSZ256rmi, X86.VRANGEPSZ256rmikz, X86.VRANGEPSZ256rri,
			X86.VRANGEPSZ256rrikz, X86.VRANGEPSZrmbi, X86.VRANGEPSZrmbikz, X86.VRANGEPSZrmi, X86.VRANGEPSZrmikz, X86.VRANGEPSZrri, X86.VRANGEPSZrrib,
			X86.VRANGEPSZrribkz, X86.VRANGEPSZrrikz, X86.VRANGESDZrmi, X86.VRANGESDZrmikz, X86.VRANGESDZrri, X86.VRANGESDZrrib, X86.VRANGESDZrribkz,
			X86.VRANGESDZrrikz, X86.VRANGESSZrmi, X86.VRANGESSZrmikz, X86.VRANGESSZrri, X86.VRANGESSZrrib, X86.VRANGESSZrribkz, X86.VRANGESSZrrikz:
			return subtarget.HasRANGEFalseDeps;
		case X86.VGETMANTSSZrmi, X86.VGETMANTSSZrmikz, X86.VGETMANTSSZrri, X86.VGETMANTSSZrrib, X86.VGETMANTSSZrribkz, X86.VGETMANTSSZrrikz,
			X86.VGETMANTSDZrmi, X86.VGETMANTSDZrmikz, X86.VGETMANTSDZrri, X86.VGETMANTSDZrrib, X86.VGETMANTSDZrribkz, X86.VGETMANTSDZrrikz, X86.VGETMANTSHZrmi,
			X86.VGETMANTSHZrmikz, X86.VGETMANTSHZrri, X86.VGETMANTSHZrrib, X86.VGETMANTSHZrribkz, X86.VGETMANTSHZrrikz, X86.VGETMANTPSZ128rmbi,
			X86.VGETMANTPSZ128rmbikz, X86.VGETMANTPSZ128rmi, X86.VGETMANTPSZ128rmikz, X86.VGETMANTPSZ256rmbi, X86.VGETMANTPSZ256rmbikz, X86.VGETMANTPSZ256rmi,
			X86.VGETMANTPSZ256rmikz, X86.VGETMANTPSZrmbi, X86.VGETMANTPSZrmbikz, X86.VGETMANTPSZrmi, X86.VGETMANTPSZrmikz, X86.VGETMANTPDZ128rmbi,
			X86.VGETMANTPDZ128rmbikz, X86.VGETMANTPDZ128rmi, X86.VGETMANTPDZ128rmikz, X86.VGETMANTPDZ256rmbi, X86.VGETMANTPDZ256rmbikz, X86.VGETMANTPDZ256rmi,
			X86.VGETMANTPDZ256rmikz, X86.VGETMANTPDZrmbi, X86.VGETMANTPDZrmbikz, X86.VGETMANTPDZrmi, X86.VGETMANTPDZrmikz:
			return subtarget.HasGETMANTFalseDeps;
		case X86.VPMULLQZ128rm, X86.VPMULLQZ128rmb, X86.VPMULLQZ128rmbkz, X86.VPMULLQZ128rmkz, X86.VPMULLQZ128rr, X86.VPMULLQZ128rrkz, X86.VPMULLQZ256rm,
			X86.VPMULLQZ256rmb, X86.VPMULLQZ256rmbkz, X86.VPMULLQZ256rmkz, X86.VPMULLQZ256rr, X86.VPMULLQZ256rrkz, X86.VPMULLQZrm, X86.VPMULLQZrmb,
			X86.VPMULLQZrmbkz, X86.VPMULLQZrmkz, X86.VPMULLQZrr, X86.VPMULLQZrrkz:
			return subtarget.HasMULLQFalseDeps;
		// GPR
		case X86.POPCNT32rm, X86.POPCNT32rr, X86.POPCNT64rm, X86.POPCNT64rr:
			return subtarget.HasPOPCNTFalseDeps;
		case X86.LZCNT32rm, X86.LZCNT32rr, X86.LZCNT64rm, X86.LZCNT64rr, X86.TZCNT32rm, X86.TZCNT32rr, X86.TZCNT64rm, X86.TZCNT64rr:
			return subtarget.HasLZCNTFalseDeps;
		}
		return false;
	}

	/// Whether an instruction copies the upper part of the operand to the result, or could use the register of another input for an undefined one.
	static bool HasUndefRegUpdate(int opcode, int opNum, bool forLoadFold = false)
	{
		// Set the OpNum parameter to the first source operand.
		switch (opcode)
		{
		case X86.MMX_PUNPCKHBWrr, X86.MMX_PUNPCKHWDrr, X86.MMX_PUNPCKHDQrr, X86.MMX_PUNPCKLBWrr, X86.MMX_PUNPCKLWDrr, X86.MMX_PUNPCKLDQrr, X86.MOVHLPSrr,
			X86.PACKSSWBrr, X86.PACKUSWBrr, X86.PACKSSDWrr, X86.PACKUSDWrr, X86.PUNPCKHBWrr, X86.PUNPCKLBWrr, X86.PUNPCKHWDrr, X86.PUNPCKLWDrr, X86.PUNPCKHDQrr,
			X86.PUNPCKLDQrr, X86.PUNPCKHQDQrr, X86.PUNPCKLQDQrr, X86.SHUFPDrri, X86.SHUFPSrri:
			return (opNum == 2) && !forLoadFold;
		case X86.VMOVLHPSrr, X86.VMOVLHPSZrr, X86.VPACKSSWBrr, X86.VPACKUSWBrr, X86.VPACKSSDWrr, X86.VPACKUSDWrr, X86.VPACKSSWBZ128rr, X86.VPACKUSWBZ128rr,
			X86.VPACKSSDWZ128rr, X86.VPACKUSDWZ128rr, X86.VPERM2F128rri, X86.VPERM2I128rri, X86.VSHUFF32X4Z256rri, X86.VSHUFF32X4Zrri, X86.VSHUFF64X2Z256rri,
			X86.VSHUFF64X2Zrri, X86.VSHUFI32X4Z256rri, X86.VSHUFI32X4Zrri, X86.VSHUFI64X2Z256rri, X86.VSHUFI64X2Zrri, X86.VPUNPCKHBWrr, X86.VPUNPCKLBWrr,
			X86.VPUNPCKHBWYrr, X86.VPUNPCKLBWYrr, X86.VPUNPCKHBWZ128rr, X86.VPUNPCKLBWZ128rr, X86.VPUNPCKHBWZ256rr, X86.VPUNPCKLBWZ256rr, X86.VPUNPCKHBWZrr,
			X86.VPUNPCKLBWZrr, X86.VPUNPCKHWDrr, X86.VPUNPCKLWDrr, X86.VPUNPCKHWDYrr, X86.VPUNPCKLWDYrr, X86.VPUNPCKHWDZ128rr, X86.VPUNPCKLWDZ128rr,
			X86.VPUNPCKHWDZ256rr, X86.VPUNPCKLWDZ256rr, X86.VPUNPCKHWDZrr, X86.VPUNPCKLWDZrr, X86.VPUNPCKHDQrr, X86.VPUNPCKLDQrr, X86.VPUNPCKHDQYrr,
			X86.VPUNPCKLDQYrr, X86.VPUNPCKHDQZ128rr, X86.VPUNPCKLDQZ128rr, X86.VPUNPCKHDQZ256rr, X86.VPUNPCKLDQZ256rr, X86.VPUNPCKHDQZrr, X86.VPUNPCKLDQZrr,
			X86.VPUNPCKHQDQrr, X86.VPUNPCKLQDQrr, X86.VPUNPCKHQDQYrr, X86.VPUNPCKLQDQYrr, X86.VPUNPCKHQDQZ128rr, X86.VPUNPCKLQDQZ128rr, X86.VPUNPCKHQDQZ256rr,
			X86.VPUNPCKLQDQZ256rr, X86.VPUNPCKHQDQZrr, X86.VPUNPCKLQDQZrr:
			return ((opNum == 1) || (opNum == 2)) && !forLoadFold;
		case X86.VCVTSI2SSrr, X86.VCVTSI2SSrm, X86.VCVTSI2SSrr_Int, X86.VCVTSI2SSrm_Int, X86.VCVTSI642SSrr, X86.VCVTSI642SSrm, X86.VCVTSI642SSrr_Int,
			X86.VCVTSI642SSrm_Int, X86.VCVTSI2SDrr, X86.VCVTSI2SDrm, X86.VCVTSI2SDrr_Int, X86.VCVTSI2SDrm_Int, X86.VCVTSI642SDrr, X86.VCVTSI642SDrm,
			X86.VCVTSI642SDrr_Int, X86.VCVTSI642SDrm_Int, X86.VCVTSI2SSZrr, X86.VCVTSI2SSZrm, X86.VCVTSI2SSZrr_Int, X86.VCVTSI2SSZrrb_Int, X86.VCVTSI2SSZrm_Int,
			X86.VCVTSI642SSZrr, X86.VCVTSI642SSZrm, X86.VCVTSI642SSZrr_Int, X86.VCVTSI642SSZrrb_Int, X86.VCVTSI642SSZrm_Int, X86.VCVTSI2SDZrr, X86.VCVTSI2SDZrm,
			X86.VCVTSI2SDZrr_Int, X86.VCVTSI2SDZrm_Int, X86.VCVTSI642SDZrr, X86.VCVTSI642SDZrm, X86.VCVTSI642SDZrr_Int, X86.VCVTSI642SDZrrb_Int,
			X86.VCVTSI642SDZrm_Int, X86.VCVTUSI2SSZrr, X86.VCVTUSI2SSZrm, X86.VCVTUSI2SSZrr_Int, X86.VCVTUSI2SSZrrb_Int, X86.VCVTUSI2SSZrm_Int,
			X86.VCVTUSI642SSZrr, X86.VCVTUSI642SSZrm, X86.VCVTUSI642SSZrr_Int, X86.VCVTUSI642SSZrrb_Int, X86.VCVTUSI642SSZrm_Int, X86.VCVTUSI2SDZrr,
			X86.VCVTUSI2SDZrm, X86.VCVTUSI2SDZrr_Int, X86.VCVTUSI2SDZrm_Int, X86.VCVTUSI642SDZrr, X86.VCVTUSI642SDZrm, X86.VCVTUSI642SDZrr_Int,
			X86.VCVTUSI642SDZrrb_Int, X86.VCVTUSI642SDZrm_Int, X86.VCVTSI2SHZrr, X86.VCVTSI2SHZrm, X86.VCVTSI2SHZrr_Int, X86.VCVTSI2SHZrrb_Int,
			X86.VCVTSI2SHZrm_Int, X86.VCVTSI642SHZrr, X86.VCVTSI642SHZrm, X86.VCVTSI642SHZrr_Int, X86.VCVTSI642SHZrrb_Int, X86.VCVTSI642SHZrm_Int,
			X86.VCVTUSI2SHZrr, X86.VCVTUSI2SHZrm, X86.VCVTUSI2SHZrr_Int, X86.VCVTUSI2SHZrrb_Int, X86.VCVTUSI2SHZrm_Int, X86.VCVTUSI642SHZrr, X86.VCVTUSI642SHZrm,
			X86.VCVTUSI642SHZrr_Int, X86.VCVTUSI642SHZrrb_Int, X86.VCVTUSI642SHZrm_Int:
			return (opNum == 1) && !forLoadFold;
		case X86.VCVTSD2SSrr, X86.VCVTSD2SSrm, X86.VCVTSD2SSrr_Int, X86.VCVTSD2SSrm_Int, X86.VCVTSS2SDrr, X86.VCVTSS2SDrm, X86.VCVTSS2SDrr_Int,
			X86.VCVTSS2SDrm_Int, X86.VRCPSSr, X86.VRCPSSr_Int, X86.VRCPSSm, X86.VRCPSSm_Int, X86.VROUNDSDri, X86.VROUNDSDmi, X86.VROUNDSDri_Int,
			X86.VROUNDSDmi_Int, X86.VROUNDSSri, X86.VROUNDSSmi, X86.VROUNDSSri_Int, X86.VROUNDSSmi_Int, X86.VRSQRTSSr, X86.VRSQRTSSr_Int, X86.VRSQRTSSm,
			X86.VRSQRTSSm_Int, X86.VSQRTSSr, X86.VSQRTSSr_Int, X86.VSQRTSSm, X86.VSQRTSSm_Int, X86.VSQRTSDr, X86.VSQRTSDr_Int, X86.VSQRTSDm, X86.VSQRTSDm_Int,
			X86.VCVTSD2SSZrr, X86.VCVTSD2SSZrr_Int, X86.VCVTSD2SSZrrb_Int, X86.VCVTSD2SSZrm, X86.VCVTSD2SSZrm_Int, X86.VCVTSS2SDZrr, X86.VCVTSS2SDZrr_Int,
			X86.VCVTSS2SDZrrb_Int, X86.VCVTSS2SDZrm, X86.VCVTSS2SDZrm_Int, X86.VGETEXPSDZr, X86.VGETEXPSDZrb, X86.VGETEXPSDZm, X86.VGETEXPSSZr, X86.VGETEXPSSZrb,
			X86.VGETEXPSSZm, X86.VGETMANTSDZrri, X86.VGETMANTSDZrrib, X86.VGETMANTSDZrmi, X86.VGETMANTSSZrri, X86.VGETMANTSSZrrib, X86.VGETMANTSSZrmi,
			X86.VRNDSCALESDZrri, X86.VRNDSCALESDZrri_Int, X86.VRNDSCALESDZrrib_Int, X86.VRNDSCALESDZrmi, X86.VRNDSCALESDZrmi_Int, X86.VRNDSCALESSZrri,
			X86.VRNDSCALESSZrri_Int, X86.VRNDSCALESSZrrib_Int, X86.VRNDSCALESSZrmi, X86.VRNDSCALESSZrmi_Int, X86.VRCP14SDZrr, X86.VRCP14SDZrm, X86.VRCP14SSZrr,
			X86.VRCP14SSZrm, X86.VRCPSHZrr, X86.VRCPSHZrm, X86.VRSQRTSHZrr, X86.VRSQRTSHZrm, X86.VREDUCESHZrmi, X86.VREDUCESHZrri, X86.VREDUCESHZrrib,
			X86.VGETEXPSHZr, X86.VGETEXPSHZrb, X86.VGETEXPSHZm, X86.VGETMANTSHZrri, X86.VGETMANTSHZrrib, X86.VGETMANTSHZrmi, X86.VRNDSCALESHZrri,
			X86.VRNDSCALESHZrri_Int, X86.VRNDSCALESHZrrib_Int, X86.VRNDSCALESHZrmi, X86.VRNDSCALESHZrmi_Int, X86.VSQRTSHZr, X86.VSQRTSHZr_Int, X86.VSQRTSHZrb_Int,
			X86.VSQRTSHZm, X86.VSQRTSHZm_Int, X86.VRCP28SDZr, X86.VRCP28SDZrb, X86.VRCP28SDZm, X86.VRCP28SSZr, X86.VRCP28SSZrb, X86.VRCP28SSZm, X86.VREDUCESSZrmi,
			X86.VREDUCESSZrri, X86.VREDUCESSZrrib, X86.VRSQRT14SDZrr, X86.VRSQRT14SDZrm, X86.VRSQRT14SSZrr, X86.VRSQRT14SSZrm, X86.VRSQRT28SDZr,
			X86.VRSQRT28SDZrb, X86.VRSQRT28SDZm, X86.VRSQRT28SSZr, X86.VRSQRT28SSZrb, X86.VRSQRT28SSZm, X86.VSQRTSSZr, X86.VSQRTSSZr_Int, X86.VSQRTSSZrb_Int,
			X86.VSQRTSSZm, X86.VSQRTSSZm_Int, X86.VSQRTSDZr, X86.VSQRTSDZr_Int, X86.VSQRTSDZrb_Int, X86.VSQRTSDZm, X86.VSQRTSDZm_Int, X86.VCVTSD2SHZrr,
			X86.VCVTSD2SHZrr_Int, X86.VCVTSD2SHZrrb_Int, X86.VCVTSD2SHZrm, X86.VCVTSD2SHZrm_Int, X86.VCVTSS2SHZrr, X86.VCVTSS2SHZrr_Int, X86.VCVTSS2SHZrrb_Int,
			X86.VCVTSS2SHZrm, X86.VCVTSS2SHZrm_Int, X86.VCVTSH2SDZrr, X86.VCVTSH2SDZrr_Int, X86.VCVTSH2SDZrrb_Int, X86.VCVTSH2SDZrm, X86.VCVTSH2SDZrm_Int,
			X86.VCVTSH2SSZrr, X86.VCVTSH2SSZrr_Int, X86.VCVTSH2SSZrrb_Int, X86.VCVTSH2SSZrm, X86.VCVTSH2SSZrm_Int:
			return opNum == 1;
		case X86.VMOVSSZrrk, X86.VMOVSDZrrk:
			return (opNum == 3) && !forLoadFold;
		case X86.VMOVSSZrrkz, X86.VMOVSDZrrkz:
			return (opNum == 2) && !forLoadFold;
		}
		return false;
	}

	/// Whether a load defines only the lower part of a register of which the other instruction uses more, so that it would read more memory.
	static bool IsNonFoldablePartialRegisterLoad(MachineInstr loadMI, MachineInstr userMI)
	{
		let opc = loadMI.Opcode;
		let userOpc = userMI.Opcode;
		let regSize = loadMI.Func.mRegInfo.GetClass(loadMI[0].Reg).mSpillSize;
		if (((opc == X86.MOVSSrm) || (opc == X86.VMOVSSrm) || (opc == X86.VMOVSSZrm) || (opc == X86.MOVSSrm_alt) || (opc == X86.VMOVSSrm_alt) ||
			(opc == X86.VMOVSSZrm_alt)) && (regSize > 32))
		{
			// These instructions only load 32 bits, we can't fold them if the
			// destination register is wider than 32 bits (4 bytes), and its user
			// instruction isn't scalar (SS).
			switch (userOpc)
			{
			case X86.CVTSS2SDrr_Int, X86.VCVTSS2SDrr_Int, X86.VCVTSS2SDZrr_Int, X86.VCVTSS2SDZrrk_Int, X86.VCVTSS2SDZrrkz_Int, X86.CVTSS2SIrr_Int,
				X86.CVTSS2SI64rr_Int, X86.VCVTSS2SIrr_Int, X86.VCVTSS2SI64rr_Int, X86.VCVTSS2SIZrr_Int, X86.VCVTSS2SI64Zrr_Int, X86.CVTTSS2SIrr_Int,
				X86.CVTTSS2SI64rr_Int, X86.VCVTTSS2SIrr_Int, X86.VCVTTSS2SI64rr_Int, X86.VCVTTSS2SIZrr_Int, X86.VCVTTSS2SI64Zrr_Int, X86.VCVTSS2USIZrr_Int,
				X86.VCVTSS2USI64Zrr_Int, X86.VCVTTSS2USIZrr_Int, X86.VCVTTSS2USI64Zrr_Int, X86.RCPSSr_Int, X86.VRCPSSr_Int, X86.RSQRTSSr_Int, X86.VRSQRTSSr_Int,
				X86.ROUNDSSri_Int, X86.VROUNDSSri_Int, X86.COMISSrr_Int, X86.VCOMISSrr_Int, X86.VCOMISSZrr_Int, X86.UCOMISSrr_Int, X86.VUCOMISSrr_Int,
				X86.VUCOMISSZrr_Int, X86.ADDSSrr_Int, X86.VADDSSrr_Int, X86.VADDSSZrr_Int, X86.CMPSSrri_Int, X86.VCMPSSrri_Int, X86.VCMPSSZrri_Int, X86.DIVSSrr_Int,
				X86.VDIVSSrr_Int, X86.VDIVSSZrr_Int, X86.MAXSSrr_Int, X86.VMAXSSrr_Int, X86.VMAXSSZrr_Int, X86.MINSSrr_Int, X86.VMINSSrr_Int, X86.VMINSSZrr_Int,
				X86.MULSSrr_Int, X86.VMULSSrr_Int, X86.VMULSSZrr_Int, X86.SQRTSSr_Int, X86.VSQRTSSr_Int, X86.VSQRTSSZr_Int, X86.SUBSSrr_Int, X86.VSUBSSrr_Int,
				X86.VSUBSSZrr_Int, X86.VADDSSZrrk_Int, X86.VADDSSZrrkz_Int, X86.VCMPSSZrrik_Int, X86.VDIVSSZrrk_Int, X86.VDIVSSZrrkz_Int, X86.VMAXSSZrrk_Int,
				X86.VMAXSSZrrkz_Int, X86.VMINSSZrrk_Int, X86.VMINSSZrrkz_Int, X86.VMULSSZrrk_Int, X86.VMULSSZrrkz_Int, X86.VSQRTSSZrk_Int, X86.VSQRTSSZrkz_Int,
				X86.VSUBSSZrrk_Int, X86.VSUBSSZrrkz_Int, X86.VFMADDSS4rr_Int, X86.VFNMADDSS4rr_Int, X86.VFMSUBSS4rr_Int, X86.VFNMSUBSS4rr_Int, X86.VFMADD132SSr_Int,
				X86.VFNMADD132SSr_Int, X86.VFMADD213SSr_Int, X86.VFNMADD213SSr_Int, X86.VFMADD231SSr_Int, X86.VFNMADD231SSr_Int, X86.VFMSUB132SSr_Int,
				X86.VFNMSUB132SSr_Int, X86.VFMSUB213SSr_Int, X86.VFNMSUB213SSr_Int, X86.VFMSUB231SSr_Int, X86.VFNMSUB231SSr_Int, X86.VFMADD132SSZr_Int,
				X86.VFNMADD132SSZr_Int, X86.VFMADD213SSZr_Int, X86.VFNMADD213SSZr_Int, X86.VFMADD231SSZr_Int, X86.VFNMADD231SSZr_Int, X86.VFMSUB132SSZr_Int,
				X86.VFNMSUB132SSZr_Int, X86.VFMSUB213SSZr_Int, X86.VFNMSUB213SSZr_Int, X86.VFMSUB231SSZr_Int, X86.VFNMSUB231SSZr_Int, X86.VFMADD132SSZrk_Int,
				X86.VFNMADD132SSZrk_Int, X86.VFMADD213SSZrk_Int, X86.VFNMADD213SSZrk_Int, X86.VFMADD231SSZrk_Int, X86.VFNMADD231SSZrk_Int, X86.VFMSUB132SSZrk_Int,
				X86.VFNMSUB132SSZrk_Int, X86.VFMSUB213SSZrk_Int, X86.VFNMSUB213SSZrk_Int, X86.VFMSUB231SSZrk_Int, X86.VFNMSUB231SSZrk_Int, X86.VFMADD132SSZrkz_Int,
				X86.VFNMADD132SSZrkz_Int, X86.VFMADD213SSZrkz_Int, X86.VFNMADD213SSZrkz_Int, X86.VFMADD231SSZrkz_Int, X86.VFNMADD231SSZrkz_Int,
				X86.VFMSUB132SSZrkz_Int, X86.VFNMSUB132SSZrkz_Int, X86.VFMSUB213SSZrkz_Int, X86.VFNMSUB213SSZrkz_Int, X86.VFMSUB231SSZrkz_Int,
				X86.VFNMSUB231SSZrkz_Int, X86.VFIXUPIMMSSZrri, X86.VFIXUPIMMSSZrrik, X86.VFIXUPIMMSSZrrikz, X86.VFPCLASSSSZri, X86.VFPCLASSSSZrik, X86.VGETEXPSSZr,
				X86.VGETEXPSSZrk, X86.VGETEXPSSZrkz, X86.VGETMANTSSZrri, X86.VGETMANTSSZrrik, X86.VGETMANTSSZrrikz, X86.VRANGESSZrri, X86.VRANGESSZrrik,
				X86.VRANGESSZrrikz, X86.VRCP14SSZrr, X86.VRCP14SSZrrk, X86.VRCP14SSZrrkz, X86.VRCP28SSZr, X86.VRCP28SSZrk, X86.VRCP28SSZrkz, X86.VREDUCESSZrri,
				X86.VREDUCESSZrrik, X86.VREDUCESSZrrikz, X86.VRNDSCALESSZrri_Int, X86.VRNDSCALESSZrrik_Int, X86.VRNDSCALESSZrrikz_Int, X86.VRSQRT14SSZrr,
				X86.VRSQRT14SSZrrk, X86.VRSQRT14SSZrrkz, X86.VRSQRT28SSZr, X86.VRSQRT28SSZrk, X86.VRSQRT28SSZrkz, X86.VSCALEFSSZrr, X86.VSCALEFSSZrrk,
				X86.VSCALEFSSZrrkz:
				return false;
			default:
				return true;
			}
		}
		if (((opc == X86.MOVSDrm) || (opc == X86.VMOVSDrm) || (opc == X86.VMOVSDZrm) || (opc == X86.MOVSDrm_alt) || (opc == X86.VMOVSDrm_alt) ||
			(opc == X86.VMOVSDZrm_alt)) && (regSize > 64))
		{
			// These instructions only load 64 bits, we can't fold them if the
			// destination register is wider than 64 bits (8 bytes), and its user
			// instruction isn't scalar (SD).
			switch (userOpc)
			{
			case X86.CVTSD2SSrr_Int, X86.VCVTSD2SSrr_Int, X86.VCVTSD2SSZrr_Int, X86.VCVTSD2SSZrrk_Int, X86.VCVTSD2SSZrrkz_Int, X86.CVTSD2SIrr_Int,
				X86.CVTSD2SI64rr_Int, X86.VCVTSD2SIrr_Int, X86.VCVTSD2SI64rr_Int, X86.VCVTSD2SIZrr_Int, X86.VCVTSD2SI64Zrr_Int, X86.CVTTSD2SIrr_Int,
				X86.CVTTSD2SI64rr_Int, X86.VCVTTSD2SIrr_Int, X86.VCVTTSD2SI64rr_Int, X86.VCVTTSD2SIZrr_Int, X86.VCVTTSD2SI64Zrr_Int, X86.VCVTSD2USIZrr_Int,
				X86.VCVTSD2USI64Zrr_Int, X86.VCVTTSD2USIZrr_Int, X86.VCVTTSD2USI64Zrr_Int, X86.ROUNDSDri_Int, X86.VROUNDSDri_Int, X86.COMISDrr_Int, X86.VCOMISDrr_Int,
				X86.VCOMISDZrr_Int, X86.UCOMISDrr_Int, X86.VUCOMISDrr_Int, X86.VUCOMISDZrr_Int, X86.ADDSDrr_Int, X86.VADDSDrr_Int, X86.VADDSDZrr_Int,
				X86.CMPSDrri_Int, X86.VCMPSDrri_Int, X86.VCMPSDZrri_Int, X86.DIVSDrr_Int, X86.VDIVSDrr_Int, X86.VDIVSDZrr_Int, X86.MAXSDrr_Int, X86.VMAXSDrr_Int,
				X86.VMAXSDZrr_Int, X86.MINSDrr_Int, X86.VMINSDrr_Int, X86.VMINSDZrr_Int, X86.MULSDrr_Int, X86.VMULSDrr_Int, X86.VMULSDZrr_Int, X86.SQRTSDr_Int,
				X86.VSQRTSDr_Int, X86.VSQRTSDZr_Int, X86.SUBSDrr_Int, X86.VSUBSDrr_Int, X86.VSUBSDZrr_Int, X86.VADDSDZrrk_Int, X86.VADDSDZrrkz_Int,
				X86.VCMPSDZrrik_Int, X86.VDIVSDZrrk_Int, X86.VDIVSDZrrkz_Int, X86.VMAXSDZrrk_Int, X86.VMAXSDZrrkz_Int, X86.VMINSDZrrk_Int, X86.VMINSDZrrkz_Int,
				X86.VMULSDZrrk_Int, X86.VMULSDZrrkz_Int, X86.VSQRTSDZrk_Int, X86.VSQRTSDZrkz_Int, X86.VSUBSDZrrk_Int, X86.VSUBSDZrrkz_Int, X86.VFMADDSD4rr_Int,
				X86.VFNMADDSD4rr_Int, X86.VFMSUBSD4rr_Int, X86.VFNMSUBSD4rr_Int, X86.VFMADD132SDr_Int, X86.VFNMADD132SDr_Int, X86.VFMADD213SDr_Int,
				X86.VFNMADD213SDr_Int, X86.VFMADD231SDr_Int, X86.VFNMADD231SDr_Int, X86.VFMSUB132SDr_Int, X86.VFNMSUB132SDr_Int, X86.VFMSUB213SDr_Int,
				X86.VFNMSUB213SDr_Int, X86.VFMSUB231SDr_Int, X86.VFNMSUB231SDr_Int, X86.VFMADD132SDZr_Int, X86.VFNMADD132SDZr_Int, X86.VFMADD213SDZr_Int,
				X86.VFNMADD213SDZr_Int, X86.VFMADD231SDZr_Int, X86.VFNMADD231SDZr_Int, X86.VFMSUB132SDZr_Int, X86.VFNMSUB132SDZr_Int, X86.VFMSUB213SDZr_Int,
				X86.VFNMSUB213SDZr_Int, X86.VFMSUB231SDZr_Int, X86.VFNMSUB231SDZr_Int, X86.VFMADD132SDZrk_Int, X86.VFNMADD132SDZrk_Int, X86.VFMADD213SDZrk_Int,
				X86.VFNMADD213SDZrk_Int, X86.VFMADD231SDZrk_Int, X86.VFNMADD231SDZrk_Int, X86.VFMSUB132SDZrk_Int, X86.VFNMSUB132SDZrk_Int, X86.VFMSUB213SDZrk_Int,
				X86.VFNMSUB213SDZrk_Int, X86.VFMSUB231SDZrk_Int, X86.VFNMSUB231SDZrk_Int, X86.VFMADD132SDZrkz_Int, X86.VFNMADD132SDZrkz_Int, X86.VFMADD213SDZrkz_Int,
				X86.VFNMADD213SDZrkz_Int, X86.VFMADD231SDZrkz_Int, X86.VFNMADD231SDZrkz_Int, X86.VFMSUB132SDZrkz_Int, X86.VFNMSUB132SDZrkz_Int,
				X86.VFMSUB213SDZrkz_Int, X86.VFNMSUB213SDZrkz_Int, X86.VFMSUB231SDZrkz_Int, X86.VFNMSUB231SDZrkz_Int, X86.VFIXUPIMMSDZrri, X86.VFIXUPIMMSDZrrik,
				X86.VFIXUPIMMSDZrrikz, X86.VFPCLASSSDZri, X86.VFPCLASSSDZrik, X86.VGETEXPSDZr, X86.VGETEXPSDZrk, X86.VGETEXPSDZrkz, X86.VGETMANTSDZrri,
				X86.VGETMANTSDZrrik, X86.VGETMANTSDZrrikz, X86.VRANGESDZrri, X86.VRANGESDZrrik, X86.VRANGESDZrrikz, X86.VRCP14SDZrr, X86.VRCP14SDZrrk,
				X86.VRCP14SDZrrkz, X86.VRCP28SDZr, X86.VRCP28SDZrk, X86.VRCP28SDZrkz, X86.VREDUCESDZrri, X86.VREDUCESDZrrik, X86.VREDUCESDZrrikz,
				X86.VRNDSCALESDZrri_Int, X86.VRNDSCALESDZrrik_Int, X86.VRNDSCALESDZrrikz_Int, X86.VRSQRT14SDZrr, X86.VRSQRT14SDZrrk, X86.VRSQRT14SDZrrkz,
				X86.VRSQRT28SDZr, X86.VRSQRT28SDZrk, X86.VRSQRT28SDZrkz, X86.VSCALEFSDZrr, X86.VSCALEFSDZrrk, X86.VSCALEFSDZrrkz:
				return false;
			default:
				return true;
			}
		}
		if (((opc == X86.VMOVSHZrm) || (opc == X86.VMOVSHZrm_alt)) && (regSize > 16))
		{
			// These instructions only load 16 bits, we can't fold them if the
			// destination register is wider than 16 bits (2 bytes), and its user
			// instruction isn't scalar (SH).
			switch (userOpc)
			{
			case X86.VADDSHZrr_Int, X86.VCMPSHZrri_Int, X86.VDIVSHZrr_Int, X86.VMAXSHZrr_Int, X86.VMINSHZrr_Int, X86.VMULSHZrr_Int, X86.VSUBSHZrr_Int,
				X86.VADDSHZrrk_Int, X86.VADDSHZrrkz_Int, X86.VCMPSHZrrik_Int, X86.VDIVSHZrrk_Int, X86.VDIVSHZrrkz_Int, X86.VMAXSHZrrk_Int, X86.VMAXSHZrrkz_Int,
				X86.VMINSHZrrk_Int, X86.VMINSHZrrkz_Int, X86.VMULSHZrrk_Int, X86.VMULSHZrrkz_Int, X86.VSUBSHZrrk_Int, X86.VSUBSHZrrkz_Int, X86.VFMADD132SHZr_Int,
				X86.VFNMADD132SHZr_Int, X86.VFMADD213SHZr_Int, X86.VFNMADD213SHZr_Int, X86.VFMADD231SHZr_Int, X86.VFNMADD231SHZr_Int, X86.VFMSUB132SHZr_Int,
				X86.VFNMSUB132SHZr_Int, X86.VFMSUB213SHZr_Int, X86.VFNMSUB213SHZr_Int, X86.VFMSUB231SHZr_Int, X86.VFNMSUB231SHZr_Int, X86.VFMADD132SHZrk_Int,
				X86.VFNMADD132SHZrk_Int, X86.VFMADD213SHZrk_Int, X86.VFNMADD213SHZrk_Int, X86.VFMADD231SHZrk_Int, X86.VFNMADD231SHZrk_Int, X86.VFMSUB132SHZrk_Int,
				X86.VFNMSUB132SHZrk_Int, X86.VFMSUB213SHZrk_Int, X86.VFNMSUB213SHZrk_Int, X86.VFMSUB231SHZrk_Int, X86.VFNMSUB231SHZrk_Int, X86.VFMADD132SHZrkz_Int,
				X86.VFNMADD132SHZrkz_Int, X86.VFMADD213SHZrkz_Int, X86.VFNMADD213SHZrkz_Int, X86.VFMADD231SHZrkz_Int, X86.VFNMADD231SHZrkz_Int,
				X86.VFMSUB132SHZrkz_Int, X86.VFNMSUB132SHZrkz_Int, X86.VFMSUB213SHZrkz_Int, X86.VFNMSUB213SHZrkz_Int, X86.VFMSUB231SHZrkz_Int, X86.VFNMSUB231SHZrkz_Int:
				return false;
			default:
				return true;
			}
		}
		return false;
	}

	protected override void GetFrameIndexOperands(int slot, List<MachineOperand> operands)
	{
		operands.Add(.Frame(slot));
		operands.Add(.Imm(1));
		operands.Add(.Use(.None));
		operands.Add(.Imm(0));
		operands.Add(.Use(.None));
	}

	static void AddAddress(MachineInstr inst, Span<MachineOperand> address, int offset = 0)
	{
		if (address.Length < X86.AddrNumOperands)
		{
			for (let operand in address)
				inst.Add(operand);
			AddOffset(inst, offset);
			return;
		}
		for (int i < address.Length)
		{
			var operand = address[i];
			if ((i == X86.AddrDisp) && (offset != 0))
			{
				if (operand.IsImm)
					operand.Imm += offset;
				else
					operand.Offset += offset;
			}
			inst.Add(operand);
		}
	}

	/// The registers must fit the operands of the new instruction.
	void ConstrainOperands(MachineInstr inst, MachineRegisterInfo regInfo)
	{
		for (int i < inst.NumOperands)
		{
			if (!inst[i].IsReg || !inst[i].Reg.IsVirtual)
				continue;
			// An operand without a class has no constraint.
			let regClass = GetRegClass(inst.mDesc, i);
			if (regClass != null)
				regInfo.ConstrainClass(inst[i].Reg, regClass);
		}
	}

	/// The instruction with memory that it loads from and stores to in place of the first two operands.
	MachineInstr FuseTwoAddress(int opcode, Span<MachineOperand> address, MachineInstr inst)
	{
		let func = inst.Func;
		// The implicit operands are copied.
		let fused = new MachineInstr(Get(opcode), false, inst.mDebugLoc);
		AddAddress(fused, address);
		for (int i = 2; i < inst.NumOperands; i++)
			fused.Add(inst[i]);
		ConstrainOperands(fused, func.mRegInfo);
		inst.mParent.Insert(fused, inst);
		return fused;
	}

	MachineInstr Fuse(int opcode, int index, Span<MachineOperand> address, MachineInstr inst, int offset = 0)
	{
		let func = inst.Func;
		// The implicit operands are copied.
		let fused = new MachineInstr(Get(opcode), false, inst.mDebugLoc);
		for (int i < inst.NumOperands)
		{
			if (i == index)
				AddAddress(fused, address, offset);
			else
				fused.Add(inst[i]);
		}
		ConstrainOperands(fused, func.mRegInfo);
		if (inst.mFlags.HasFlag(.NoFPExcept))
			fused.mFlags |= .NoFPExcept;
		inst.mParent.Insert(fused, inst);
		return fused;
	}

	/// Instructions that become different ones in memory. The size of the memory is 0 if it is not known.
	MachineInstr FoldCustom(MachineInstr inst, int index, Span<MachineOperand> address, int size, uint64 align)
	{
		bool IsWide() => ((size == 0) || (size >= 16)) && (GetRegClass(inst.mDesc, index).mSpillSize >= 128);
		let opcode = inst.Opcode;
		switch (opcode)
		{
		case X86.INSERTPSrri, X86.VINSERTPSrri, X86.VINSERTPSZrri:
			// The element to load is chosen by the address in place of the immediate.
			if ((index != 2) || !IsWide() || ((opcode == X86.INSERTPSrri) && (align < 4)))
				break;
			let imm = (int)inst[inst.NumOperands - 1].Imm;
			let folded = (opcode == X86.VINSERTPSZrri) ? X86.VINSERTPSZrmi : (opcode == X86.VINSERTPSrri) ? X86.VINSERTPSrmi : X86.INSERTPSrmi;
			let insert = Fuse(folded, index, address, inst, ((imm >> 6) & 3) * 4);
			insert[insert.NumOperands - 1].Imm = imm & 0x3F;
			return insert;
		case X86.MOVHLPSrr, X86.VMOVHLPSrr, X86.VMOVHLPSZrr:
			// The upper half becomes a load of the lower one from 8 bytes further.
			if ((index != 2) || !IsWide() || (align < 8))
				break;
			return Fuse((opcode == X86.VMOVHLPSZrr) ? X86.VMOVLPSZ128rm : (opcode == X86.VMOVHLPSrr) ? X86.VMOVLPSrm : X86.MOVLPSrm, index, address, inst, 8);
		case X86.UNPCKLPDrr:
			// Without the alignment for UNPCKLPDrm, MOVHPDrm does the same.
			if ((index != 2) || !IsWide() || (align >= 16))
				break;
			return Fuse(X86.MOVHPDrm, index, address, inst);
		case X86.MOV32r0:
			let func = inst.Func;
			let store = func.Build(inst.mParent, inst, (size == 4) ? X86.MOV32mi : X86.MOV64mi32, inst.mDebugLoc);
			AddAddress(store, address);
			return store.Imm(0);
		default:
		}
		return null;
	}

	/// Whether a load in its own instruction is better because of the undefined operand that the instruction keeps a part of.
	static bool PreventsUndefUpdateFold(MachineInstr inst)
	{
		if (!HasUndefRegUpdate(inst.Opcode, 1, true) || !inst[1].IsReg)
			return false;
		if (inst[1].IsUndef)
			return true;
		let def = inst[1].Reg.IsVirtual ? inst.Func.mRegInfo.GetUniqueDef(inst[1].Reg) : null;
		return (def != null) && def.IsImplicitDef;
	}

	bool PreventsPartialUpdateFold(MachineInstr inst) =>
		!inst.Func.mSource.HasOptSize && (HasPartialRegUpdate(inst.Opcode, mSubtarget, true) || PreventsUndefUpdateFold(inst));

	/// Swaps an operand with another one so that the other place can be memory. Returns that place, or the same if it is not possible.
	int CommuteForFold(MachineInstr inst, int index)
	{
		int first = index, second = cAnyOperand;
		if (!FindCommutedOperands(inst, ref first, ref second))
			return index;
		let dest = (inst.mDesc.mNumDefs != 0) ? inst[0].Reg : Register.None;
		// A tied operand would have to be both a register and memory.
		if ((inst.mDesc.mNumDefs != 0) &&
			(((dest == inst[first].Reg) && (inst.mDesc.GetTiedTo(first) == 0)) || ((dest == inst[second].Reg) && (inst.mDesc.GetTiedTo(second) == 0))))
			return index;
		return (Commute(inst, false, first, second) != null) ? second : index;
	}

	/// Makes an instruction that has the memory at an address in place of an operand, or returns null.
	public MachineInstr FoldAddress(MachineInstr inst, int index, Span<MachineOperand> address, int size, uint64 align) => Fold(inst, index, address, size, align, true);

	MachineInstr Fold(MachineInstr inst, int index, Span<MachineOperand> address, int size, uint64 align, bool canCommute)
	{
		var opcode = inst.Opcode;
		// Atom favors register form of call and push.
		if (mSubtarget.SlowTwoMemOps && !inst.Func.mSource.HasMinSize)
		{
			switch (opcode)
			{
			case X86.CALL32r, X86.CALL64r, X86.CALL64r_ImpCall, X86.PUSH16r, X86.PUSH32r, X86.PUSH64r:
				return null;
			default:
			}
		}
		// Avoid partial and undefined register update stalls unless optimizing for size.
		if (PreventsPartialUpdateFold(inst))
			return null;
		let isTwoAddress = (inst.mDesc.NumOperands > 1) && (index < 2) && inst[0].IsReg && inst[1].IsReg && (inst[0].Reg == inst[1].Reg);
		if ((opcode == X86.ADD32ri) && (inst[2].TargetFlags == X86II.MO_GOT_ABSOLUTE_ADDRESS))
			return null;
		// The linker relaxes GOTTPOFF only in certain instructions.
		if ((address.Length == X86.AddrNumOperands) && (address[X86.AddrDisp].TargetFlags == X86II.MO_GOTTPOFF) && (opcode != X86.ADD64rr))
			return null;
		// The check of the type of the function needs the target in a register.
		if (inst.IsCall && (inst.CFIType != 0))
			return null;
		let custom = FoldCustom(inst, index, address, size, align);
		if (custom != null)
			return custom;
		X86FoldTableEntry entry = default;
		// The form with one register for both changes memory.
		let withoutNewDest = mSubtarget.HasNDD ? X86InstrMapping.GetWithoutNewDest(opcode) : 0;
		let isFoldable = isTwoAddress ? X86FoldTables.FindTwoAddress((withoutNewDest != 0) ? withoutNewDest : opcode, out entry) : X86FoldTables.FindOperand(opcode, index, out entry);
		if (isFoldable)
		{
			opcode = entry.mOpcode;
			if (align < entry.MinAlign)
				return null;
			bool narrows = false;
			if (size != 0)
			{
				let regSize = GetRegClass(inst.mDesc, index).mSpillSize / 8;
				if (entry.FoldsLoad && (size < regSize))
				{
					// A 64-bit value that was spilled as 32 bits has zeros above.
					if ((opcode != X86.MOV64rm) || (regSize != 8) || (size != 4) || (inst[0].SubReg != 0) || (inst[1].SubReg != 0))
						return null;
					opcode = X86.MOV32rm;
					narrows = true;
				}
				if (entry.FoldsStore && (size != regSize))
					return null;
			}
			let folded = isTwoAddress ? FuseTwoAddress(opcode, address, inst) : Fuse(opcode, index, address, inst);
			if (narrows)
			{
				let dest = folded[0].Reg;
				if (dest.IsPhysical)
					folded[0].Reg = mRegisterInfo.GetSubReg(dest.Physical, X86.sub_32bit);
				else
					folded[0].SubReg = X86.sub_32bit;
			}
			return folded;
		}
		if (!canCommute)
			return null;
		let other = CommuteForFold(inst, index);
		if (other == index)
			return null;
		let folded = Fold(inst, other, address, size, align, false);
		// Undo the change.
		if (folded == null)
			Commute(inst, false, index, other);
		return folded;
	}

	MachineInstr FoldBroadcast(MachineInstr inst, int index, Span<MachineOperand> address, int bits, bool canCommute)
	{
		if (X86FoldTables.FindBroadcast(inst.Opcode, index, let entry))
			return (entry.BroadcastBits == bits) ? Fuse(entry.mOpcode, index, address, inst) : null;
		if (!canCommute)
			return null;
		let other = CommuteForFold(inst, index);
		if (other == index)
			return null;
		let folded = FoldBroadcast(inst, other, address, bits, false);
		if (folded == null)
			Commute(inst, false, index, other);
		return folded;
	}

	/// TESTrr of a register with itself becomes a comparison of memory with 0. Returns whether the operands can be memory now.
	bool ChangeTestToCompare(MachineInstr inst, int maxSize)
	{
		int opcode, size;
		switch (inst.Opcode)
		{
		case X86.TEST8rr: (opcode, size) = (X86.CMP8ri, 1);
		case X86.TEST16rr: (opcode, size) = (X86.CMP16ri, 2);
		case X86.TEST32rr: (opcode, size) = (X86.CMP32ri, 4);
		case X86.TEST64rr: (opcode, size) = (X86.CMP64ri32, 8);
		default: return false;
		}
		if (maxSize < size)
			return false;
		inst.mDesc = Get(opcode);
		inst[1].ChangeToImmediate(0);
		return true;
	}

	protected override MachineInstr FoldMemoryOperandImpl(MachineInstr inst, Span<int> operands, int slot)
	{
		if (PreventsPartialUpdateFold(inst))
			return null;
		for (let i in operands)
		{
			let subReg = inst[i].SubReg;
			// MOV32r0 is special: it can clear a whole 64-bit slot.
			if ((inst.Opcode == X86.MOV32r0) && (subReg == X86.sub_32bit))
				continue;
			// The upper byte would need an offset.
			if ((subReg != 0) && (inst[i].IsDef || (subReg == X86.sub_8bit_hi)))
				return null;
		}
		let func = inst.Func;
		let size = (int)func.mFrame[slot].mSize;
		var align = func.mFrame[slot].mAlign;
		// Without realignment the slot is only as aligned as the stack is.
		if (!mRegisterInfo.HasStackRealignment(func))
			align = Math.Min(align, func.mFrameLowering.mStackAlign);
		if ((operands.Length == 2) && (operands[0] == 0) && (operands[1] == 1))
		{
			// A new data destination can be folded although it is not tied to the source.
			if ((!mSubtarget.HasNDD || (X86InstrMapping.GetWithoutNewDest(inst.Opcode) == 0)) && !ChangeTestToCompare(inst, size))
				return null;
		}
		else if (operands.Length != 1)
			return null;
		MachineOperand[1] address = .(.Frame(slot));
		return Fold(inst, operands[0], address, size, align, true);
	}

	/// Whether a linker can relax the instruction if its address is in the global offset table.
	public static bool IsRelaxableMemInstr(MachineInstr inst)
	{
		switch (inst.Opcode)
		{
		case X86.TEST32mr, X86.TEST64mr, X86.CMP32rm, X86.CMP64rm, X86.MOV32rm, X86.MOV64rm, X86.ADC32rm, X86.ADD32rm, X86.AND32rm, X86.OR32rm, X86.SBB32rm, X86.SUB32rm,
			X86.XOR32rm, X86.ADC64rm, X86.ADD64rm, X86.AND64rm, X86.OR64rm, X86.SBB64rm, X86.SUB64rm, X86.XOR64rm:
			return true;
		default: return false;
		}
	}

	/// Whether the linker may change the instruction for thread-local storage. (isAddMemInstrWithRelocation)
	public static bool IsAddMemInstrWithRelocation(MachineInstr inst) => ((inst.Opcode == X86.ADD64rm) || (inst.Opcode == X86.ADD64mr_ND) ||
		(inst.Opcode == X86.ADD64rm_ND)) && (inst[X86II.GetMemoryOperandNo(inst.mDesc.mTSFlags) + X86II.GetOperandBias(inst.mDesc) + X86.AddrDisp].TargetFlags == X86II.MO_GOTTPOFF);

	/// The mask register of a load, or none.
	Register GetLoadMask(MachineInstr load)
	{
		if (load.mDesc.NumOperands < 3)
			return .None;
		for (int i in 1...2)
		{
			if (!load[i].IsReg)
				continue;
			let regClass = GetRegClass(load.mDesc, i);
			if (regClass == null)
				continue;
			switch ((int)regClass.mID)
			{
			case X86RegClass.VK2WM, X86RegClass.VK4WM, X86RegClass.VK8WM, X86RegClass.VK16WM, X86RegClass.VK32WM, X86RegClass.VK64WM:
				return load[i].Reg;
			default:
			}
		}
		return .None;
	}

	/// The type of a constant that an instruction without operands makes, or null, and whether all of its bits are set.
	static IRType GetMadeConstant(int opcode, Context context, out uint64 align, out bool isAllOnes)
	{
		IRType Vector(uint64 count) => context.GetVector(context.GetInt(32), count);
		isAllOnes = false;
		switch (opcode)
		{
		case X86.AVX512_512_SETALLONES, X86.AVX512_512_SET0:
			isAllOnes = opcode == X86.AVX512_512_SETALLONES;
			align = 64;
			return Vector(16);
		case X86.AVX2_SETALLONES, X86.AVX1_SETALLONES, X86.AVX512_256_SETALLONES, X86.AVX_SET0, X86.AVX512_256_SET0:
			isAllOnes = (opcode != X86.AVX_SET0) && (opcode != X86.AVX512_256_SET0);
			align = 32;
			return Vector(8);
		case X86.V_SETALLONES, X86.AVX512_128_SETALLONES, X86.V_SET0, X86.AVX512_128_SET0:
			isAllOnes = (opcode == X86.V_SETALLONES) || (opcode == X86.AVX512_128_SETALLONES);
			align = 16;
			return Vector(4);
		case X86.FsFLD0F128, X86.AVX512_FsFLD0F128:
			align = 16;
			return context.FP128Type;
		case X86.MMX_SET0:
			align = 8;
			return Vector(2);
		case X86.FsFLD0SD, X86.AVX512_FsFLD0SD:
			align = 8;
			return context.DoubleType;
		case X86.FsFLD0SS, X86.AVX512_FsFLD0SS:
			align = 4;
			return context.FloatType;
		case X86.FsFLD0SH, X86.AVX512_FsFLD0SH:
			align = 2;
			return context.GetSimple(.Half);
		default:
			align = 0;
			return null;
		}
	}

	protected override MachineInstr FoldMemoryOperandImpl(MachineInstr inst, Span<int> operands, MachineInstr load)
	{
		let numOperands = load.mDesc.NumOperands;
		// A load with a mask can only be folded into an instruction with the same one.
		let mask = GetLoadMask(load);
		if (mask.IsValid)
		{
			bool hasMask = false;
			for (int i = 1; i < inst.mDesc.NumOperands; i++)
				hasMask |= inst[i].IsReg && (inst[i].Reg == mask);
			if (!hasMask)
				return null;
		}
		for (let i in operands)
		{
			if (inst[i].SubReg != 0)
				return null;
		}
		if (IsLoadFromStackSlot(load, let slot).IsValid)
			return IsNonFoldablePartialRegisterLoad(load, inst) ? null : FoldMemoryOperandImpl(inst, operands, slot);
		if (PreventsPartialUpdateFold(inst))
			return null;
		// Do not make a relocation of APX.
		if (!CodeGenTuning.sEnableAPXForRelocation && X86II.HasNewDataDest(inst.mDesc.mTSFlags) && IsRelaxableMemInstr(load) &&
			(load[X86II.GetMemoryOperandNo(load.mDesc.mTSFlags) + X86II.GetOperandBias(load.mDesc) + X86.AddrDisp].TargetFlags == X86II.MO_GOTPCREL))
			return null;
		let func = inst.Func;
		let constantType = GetMadeConstant(load.Opcode, func.mSource.mModule.mContext, var align, let isAllOnes);
		if (load.HasOneMemOperand)
			align = load.MemOperands[0].Align;
		else if (constantType == null)
			return null;
		if ((operands.Length == 2) && (operands[0] == 0) && (operands[1] == 1))
		{
			if (!ChangeTestToCompare(inst, 8))
				return null;
		}
		else if (operands.Length != 1)
			return null;
		// The registers may be different parts.
		if (load[0].SubReg != inst[operands[0]].SubReg)
			return null;
		let address = scope List<MachineOperand>();
		if (constantType != null)
		{
			// Load the constant from the constant pool. The large code model cannot address it directly.
			if (func.TargetMachine.mCodeModel == .Large)
				return null;
			// 32-bit code would need the register with the base of the GOT. TODO: Use it.
			if (!mSubtarget.Is64Bit && func.TargetMachine.IsPositionIndependent)
				return null;
			let constant = isAllOnes ? Constant.AllOnesValue(constantType) : Constant.NullValue(constantType);
			let index = func.mConstantPool.GetIndex(constant, align);
			address.Add(.Use(mSubtarget.Is64Bit ? (MCRegister)X86.RIP : .None));
			address.Add(.Imm(1));
			address.Add(.Use(.None));
			address.Add(.ConstantPool(index));
			address.Add(.Use(.None));
			return Fold(inst, operands[0], address, 0, align, true);
		}
		int bits = 0;
		switch (load.Opcode)
		{
		case X86.VPBROADCASTBZ128rm, X86.VPBROADCASTBZ256rm, X86.VPBROADCASTBZrm, X86.VBROADCASTF32X2Z256rm, X86.VBROADCASTF32X2Zrm,
			X86.VBROADCASTI32X2Z128rm, X86.VBROADCASTI32X2Z256rm, X86.VBROADCASTI32X2Zrm:
			// No instructions have an operand like that.
			return null;
		case X86.VPBROADCASTWZ128rm, X86.VPBROADCASTWZ256rm, X86.VPBROADCASTWZrm:
			bits = 16;
		case X86.VPBROADCASTDZ128rm, X86.VPBROADCASTDZ256rm, X86.VPBROADCASTDZrm, X86.VBROADCASTSSZ128rm, X86.VBROADCASTSSZ256rm, X86.VBROADCASTSSZrm:
			bits = 32;
		case X86.VPBROADCASTQZ128rm, X86.VPBROADCASTQZ256rm, X86.VPBROADCASTQZrm, X86.VBROADCASTSDZ256rm, X86.VBROADCASTSDZrm:
			bits = 64;
		default:
			if (IsNonFoldablePartialRegisterLoad(load, inst))
				return null;
		}
		for (int i = numOperands - X86.AddrNumOperands; i < numOperands; i++)
			address.Add(load[i]);
		return (bits != 0) ? FoldBroadcast(inst, operands[0], address, bits, true) : Fold(inst, operands[0], address, 0, align, true);
	}
}
