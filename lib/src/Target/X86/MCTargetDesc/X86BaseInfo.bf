// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/MCTargetDesc/X86BaseInfo.h
using System;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// What the code runs in, the value of MCInst.mMode and MCStreamer.mMode.
static class X86Mode
{
	public const uint8 Is64Bit = 0;
	public const uint8 Is32Bit = 1;
	public const uint8 Is16Bit = 2;
}

/// The size of registers and pointers of a target.
enum X86Width
{
	case LP64;
	/// 64-bit registers and 32-bit pointers, as in x32.
	case ILP32;
	case I386;

	public bool Is64Bit => this != .I386;
}

/// Registers (X86.RAX), sub-register indices (X86.sub_32bit), opcodes (X86.ADD64rr) and small enumerations of the target.
/// The generated part is in X86Enums.bf.
static class X86
{
	/// Positions of the parts of a memory operand, relative to its first one.
	public const int AddrBaseReg = 0;
	public const int AddrScaleAmt = 1;
	public const int AddrIndexReg = 2;
	public const int AddrDisp = 3;
	public const int AddrSegmentReg = 4;
	public const int AddrNumOperands = 5;

	/// Static rounding modes, the values of rounding control operands.
	public const int TO_NEAREST_INT = 0;
	public const int TO_NEG_INF = 1;
	public const int TO_POS_INF = 2;
	public const int TO_ZERO = 3;
	public const int CUR_DIRECTION = 4;
	public const int NO_EXC = 8;

	/// Flags of an MCInst.
	public const uint32 IP_NO_PREFIX = 0;
	public const uint32 IP_HAS_OP_SIZE = 1 << 0;
	public const uint32 IP_HAS_AD_SIZE = 1 << 1;
	public const uint32 IP_HAS_REPEAT_NE = 1 << 2;
	public const uint32 IP_HAS_REPEAT = 1 << 3;
	public const uint32 IP_HAS_LOCK = 1 << 4;
	public const uint32 IP_HAS_NOTRACK = 1 << 5;
	public const uint32 IP_USE_REX = 1 << 6;
	public const uint32 IP_USE_REX2 = 1 << 7;
	public const uint32 IP_USE_VEX = 1 << 8;
	public const uint32 IP_USE_VEX2 = 1 << 9;
	public const uint32 IP_USE_VEX3 = 1 << 10;
	public const uint32 IP_USE_EVEX = 1 << 11;
	public const uint32 IP_USE_DISP8 = 1 << 12;
	public const uint32 IP_USE_DISP32 = 1 << 13;

	/// Condition codes, the values of condition code operands.
	public const int COND_O = 0;
	public const int COND_NO = 1;
	public const int COND_B = 2;
	public const int COND_AE = 3;
	public const int COND_E = 4;
	public const int COND_NE = 5;
	public const int COND_BE = 6;
	public const int COND_A = 7;
	public const int COND_S = 8;
	public const int COND_NS = 9;
	public const int COND_P = 10;
	public const int COND_NP = 11;
	public const int COND_L = 12;
	public const int COND_GE = 13;
	public const int COND_LE = 14;
	public const int COND_G = 15;
	/// The remaining ones exist only before code emission.
	public const int COND_NE_OR_P = 16;
	public const int COND_E_AND_NP = 17;
	public const int COND_INVALID = 18;

	public static uint8 GetSegmentOverridePrefixForReg(MCRegister reg)
	{
		switch (reg)
		{
		case CS: return 0x2E;
		case DS: return 0x3E;
		case ES: return 0x26;
		case FS: return 0x64;
		case GS: return 0x65;
		case SS: return 0x36;
		default: Runtime.FatalError(scope $"register {reg} is not a segment register");
		}
	}

	public static bool IsXMMReg(MCRegister reg) => ((reg >= XMM0) && (reg <= XMM15)) || ((reg >= XMM16) && (reg <= XMM31));
	public static bool IsYMMReg(MCRegister reg) => ((reg >= YMM0) && (reg <= YMM15)) || ((reg >= YMM16) && (reg <= YMM31));
	public static bool IsZMMReg(MCRegister reg) => (reg >= ZMM0) && (reg <= ZMM31);

	/// r16 to r31 and their parts.
	public static bool IsApxExtendedReg(MCRegister reg) => (reg >= R16) && (reg <= R31WH);

	/// The vector registers only EVEX can encode.
	public static bool Is32ExtendedReg(MCRegister reg) => ((reg >= XMM16) && (reg <= XMM31)) || ((reg >= YMM16) && (reg <= YMM31)) ||
		((reg >= ZMM16) && (reg <= ZMM31));

	/// The low byte registers that need a REX prefix.
	public static bool IsX86_64NonExtLowByteReg(MCRegister reg) => (reg == SPL) || (reg == BPL) || (reg == SIL) || (reg == DIL);

	public static bool IsHighByteReg(MCRegister reg) => (reg == AH) || (reg == BH) || (reg == CH) || (reg == DH);
}

/// Contents of MCInstrDesc.mTSFlags.
static class X86II
{
	public const uint64 Pseudo = 0;
	public const uint64 RawFrm = 1;
	public const uint64 AddRegFrm = 2;
	public const uint64 RawFrmMemOffs = 3;
	public const uint64 RawFrmSrc = 4;
	public const uint64 RawFrmDst = 5;
	public const uint64 RawFrmDstSrc = 6;
	public const uint64 RawFrmImm8 = 7;
	public const uint64 RawFrmImm16 = 8;
	public const uint64 AddCCFrm = 9;
	public const uint64 PrefixByte = 10;
	public const uint64 MRMDestRegCC = 18;
	public const uint64 MRMDestMemCC = 19;
	public const uint64 MRMDestMem4VOp3CC = 20;
	public const uint64 MRMr0 = 21;
	public const uint64 MRMSrcMemFSIB = 22;
	public const uint64 MRMDestMemFSIB = 23;
	public const uint64 MRMDestMem = 24;
	public const uint64 MRMSrcMem = 25;
	public const uint64 MRMSrcMem4VOp3 = 26;
	public const uint64 MRMSrcMemOp4 = 27;
	public const uint64 MRMSrcMemCC = 28;
	public const uint64 MRMXmCC = 30;
	public const uint64 MRMXm = 31;
	public const uint64 MRM0m = 32;
	public const uint64 MRM1m = 33;
	public const uint64 MRM2m = 34;
	public const uint64 MRM3m = 35;
	public const uint64 MRM4m = 36;
	public const uint64 MRM5m = 37;
	public const uint64 MRM6m = 38;
	public const uint64 MRM7m = 39;
	public const uint64 MRMDestReg = 40;
	public const uint64 MRMSrcReg = 41;
	public const uint64 MRMSrcReg4VOp3 = 42;
	public const uint64 MRMSrcRegOp4 = 43;
	public const uint64 MRMSrcRegCC = 44;
	public const uint64 MRMXrCC = 46;
	public const uint64 MRMXr = 47;
	public const uint64 MRM0r = 48;
	public const uint64 MRM1r = 49;
	public const uint64 MRM2r = 50;
	public const uint64 MRM3r = 51;
	public const uint64 MRM4r = 52;
	public const uint64 MRM5r = 53;
	public const uint64 MRM6r = 54;
	public const uint64 MRM7r = 55;
	public const uint64 MRM0X = 56;
	public const uint64 MRM1X = 57;
	public const uint64 MRM2X = 58;
	public const uint64 MRM3X = 59;
	public const uint64 MRM4X = 60;
	public const uint64 MRM5X = 61;
	public const uint64 MRM6X = 62;
	public const uint64 MRM7X = 63;
	public const uint64 MRM_C0 = 64;
	public const uint64 MRM_C1 = 65;
	public const uint64 MRM_C2 = 66;
	public const uint64 MRM_C3 = 67;
	public const uint64 MRM_C4 = 68;
	public const uint64 MRM_C5 = 69;
	public const uint64 MRM_C6 = 70;
	public const uint64 MRM_C7 = 71;
	public const uint64 MRM_C8 = 72;
	public const uint64 MRM_C9 = 73;
	public const uint64 MRM_CA = 74;
	public const uint64 MRM_CB = 75;
	public const uint64 MRM_CC = 76;
	public const uint64 MRM_CD = 77;
	public const uint64 MRM_CE = 78;
	public const uint64 MRM_CF = 79;
	public const uint64 MRM_D0 = 80;
	public const uint64 MRM_D1 = 81;
	public const uint64 MRM_D2 = 82;
	public const uint64 MRM_D3 = 83;
	public const uint64 MRM_D4 = 84;
	public const uint64 MRM_D5 = 85;
	public const uint64 MRM_D6 = 86;
	public const uint64 MRM_D7 = 87;
	public const uint64 MRM_D8 = 88;
	public const uint64 MRM_D9 = 89;
	public const uint64 MRM_DA = 90;
	public const uint64 MRM_DB = 91;
	public const uint64 MRM_DC = 92;
	public const uint64 MRM_DD = 93;
	public const uint64 MRM_DE = 94;
	public const uint64 MRM_DF = 95;
	public const uint64 MRM_E0 = 96;
	public const uint64 MRM_E1 = 97;
	public const uint64 MRM_E2 = 98;
	public const uint64 MRM_E3 = 99;
	public const uint64 MRM_E4 = 100;
	public const uint64 MRM_E5 = 101;
	public const uint64 MRM_E6 = 102;
	public const uint64 MRM_E7 = 103;
	public const uint64 MRM_E8 = 104;
	public const uint64 MRM_E9 = 105;
	public const uint64 MRM_EA = 106;
	public const uint64 MRM_EB = 107;
	public const uint64 MRM_EC = 108;
	public const uint64 MRM_ED = 109;
	public const uint64 MRM_EE = 110;
	public const uint64 MRM_EF = 111;
	public const uint64 MRM_F0 = 112;
	public const uint64 MRM_F1 = 113;
	public const uint64 MRM_F2 = 114;
	public const uint64 MRM_F3 = 115;
	public const uint64 MRM_F4 = 116;
	public const uint64 MRM_F5 = 117;
	public const uint64 MRM_F6 = 118;
	public const uint64 MRM_F7 = 119;
	public const uint64 MRM_F8 = 120;
	public const uint64 MRM_F9 = 121;
	public const uint64 MRM_FA = 122;
	public const uint64 MRM_FB = 123;
	public const uint64 MRM_FC = 124;
	public const uint64 MRM_FD = 125;
	public const uint64 MRM_FE = 126;
	public const uint64 MRM_FF = 127;
	public const uint64 FormMask = 127;
	public const uint64 OpSizeShift = 7;
	public const uint64 OpSizeMask = 0x180;
	public const uint64 OpSizeFixed = 0;
	public const uint64 OpSize16 = 0x80;
	public const uint64 OpSize32 = 0x100;
	public const uint64 AdSizeShift = 9;
	public const uint64 AdSizeMask = 0x600;
	public const uint64 AdSizeX = 0;
	public const uint64 AdSize16 = 0x200;
	public const uint64 AdSize32 = 0x400;
	public const uint64 AdSize64 = 0x600;
	public const uint64 OpPrefixShift = 11;
	public const uint64 OpPrefixMask = 0x1800;
	public const uint64 PD = 0x800;
	public const uint64 XS = 0x1000;
	public const uint64 XD = 0x1800;
	public const uint64 OpMapShift = 13;
	public const uint64 OpMapMask = 0x1e000;
	public const uint64 OB = 0;
	public const uint64 TB = 0x2000;
	public const uint64 T8 = 0x4000;
	public const uint64 TA = 0x6000;
	public const uint64 XOP8 = 0x8000;
	public const uint64 XOP9 = 0xa000;
	public const uint64 XOPA = 0xc000;
	public const uint64 ThreeDNow = 0xe000;
	public const uint64 T_MAP4 = 0x10000;
	public const uint64 T_MAP5 = 0x12000;
	public const uint64 T_MAP6 = 0x14000;
	public const uint64 T_MAP7 = 0x16000;
	public const uint64 REXShift = 17;
	public const uint64 REX_W = 0x20000;
	public const uint64 ImmShift = 18;
	public const uint64 Imm8 = 0x40000;
	public const uint64 Imm8PCRel = 0x80000;
	public const uint64 Imm8Reg = 0xc0000;
	public const uint64 Imm16 = 0x100000;
	public const uint64 Imm16PCRel = 0x140000;
	public const uint64 Imm32 = 0x180000;
	public const uint64 Imm32PCRel = 0x1c0000;
	public const uint64 Imm32S = 0x200000;
	public const uint64 Imm64 = 0x240000;
	public const uint64 ImmMask = 0x3c0000;
	public const uint64 FPTypeShift = 22;
	public const uint64 FPTypeMask = 0x01c00000;
	public const uint64 NotFP = 0;
	public const uint64 ZeroArgFP = 0x400000;
	public const uint64 OneArgFP = 0x800000;
	public const uint64 OneArgFPRW = 0xc00000;
	public const uint64 TwoArgFP = 0x01000000;
	public const uint64 CompareFP = 0x01400000;
	public const uint64 CondMovFP = 0x01800000;
	public const uint64 SpecialFP = 0x01c00000;
	public const uint64 LOCKShift = 25;
	public const uint64 LOCK = 0x02000000;
	public const uint64 REPShift = 26;
	public const uint64 REP = 0x04000000;
	public const uint64 SSEDomainShift = 27;
	public const uint64 EncodingShift = 29;
	public const uint64 EncodingMask = 0x60000000;
	public const uint64 LEGACY = 0;
	public const uint64 VEX = 0x20000000;
	public const uint64 XOP = 0x40000000;
	public const uint64 EVEX = 0x60000000;
	public const uint64 OpcodeShift = 31;
	public const uint64 VEX_4VShift = 39;
	public const uint64 VEX_4V = 0x8000000000;
	public const uint64 VEX_LShift = 40;
	public const uint64 VEX_L = 0x10000000000;
	public const uint64 EVEX_KShift = 41;
	public const uint64 EVEX_K = 0x20000000000;
	public const uint64 EVEX_ZShift = 42;
	public const uint64 EVEX_Z = 0x40000000000;
	public const uint64 EVEX_L2Shift = 43;
	public const uint64 EVEX_L2 = 0x80000000000;
	public const uint64 EVEX_BShift = 44;
	public const uint64 EVEX_B = 0x100000000000;
	public const uint64 CD8_Scale_Shift = 45;
	public const uint64 CD8_Scale_Mask = 0xe00000000000;
	public const uint64 EVEX_RCShift = 48;
	public const uint64 EVEX_RC = 0x1000000000000;
	public const uint64 NoTrackShift = 49;
	public const uint64 NOTRACK = 0x2000000000000;
	public const uint64 ExplicitOpPrefixShift = 50;
	public const uint64 ExplicitREX2Prefix = 0x4000000000000;
	public const uint64 ExplicitVEXPrefix = 0x8000000000000;
	public const uint64 ExplicitEVEXPrefix = 0xc000000000000;
	public const uint64 ExplicitOpPrefixMask = 0xc000000000000;
	public const uint64 EVEX_NFShift = 52;
	public const uint64 EVEX_NF = 0x10000000000000;
	public const uint64 TwoConditionalOps_Shift = 53;
	public const uint64 TwoConditionalOps = 0x20000000000000;
	public const uint64 EVEX_UShift = 54;
	public const uint64 EVEX_U = 0x40000000000000;
	public static bool IsPrefix(uint64 tsFlags) => (tsFlags & FormMask) == PrefixByte;
	public static bool IsPseudo(uint64 tsFlags) => (tsFlags & FormMask) == Pseudo;
	public static uint8 GetBaseOpcodeFor(uint64 tsFlags) => (uint8)(tsFlags >> (int)OpcodeShift);
	public static bool HasImm(uint64 tsFlags) => (tsFlags & ImmMask) != 0;

	/// Size in bytes of the immediate.
	public static int GetSizeOfImm(uint64 tsFlags)
	{
		switch (tsFlags & ImmMask)
		{
		case Imm8, Imm8PCRel, Imm8Reg: return 1;
		case Imm16, Imm16PCRel: return 2;
		case Imm32, Imm32S, Imm32PCRel: return 4;
		case Imm64: return 8;
		default: Runtime.FatalError("instruction without an immediate");
		}
	}

	public static bool IsImmPCRel(uint64 tsFlags)
	{
		switch (tsFlags & ImmMask)
		{
		case Imm8PCRel, Imm16PCRel, Imm32PCRel: return true;
		case 0: Runtime.FatalError("instruction without an immediate");
		default: return false;
		}
	}

	public static bool IsImmSigned(uint64 tsFlags) => (tsFlags & ImmMask) == Imm32S;

	/// The number of leading operands that repeat a destination as a source and are not encoded.
	public static int GetOperandBias(MCInstrDesc desc)
	{
		let numOps = desc.NumOperands;
		switch (desc.mNumDefs)
		{
		case 0:
			return 0;
		case 1:
			if ((numOps > 1) && (desc.GetTiedTo(1) == 0))
				return 1;
			// AVX-512 scatter has the mask tied to the first definition.
			if ((numOps == 8) && (desc.GetTiedTo(6) == 0))
				return 1;
			return 0;
		case 2:
			if ((numOps >= 4) && (desc.GetTiedTo(2) == 0) && (desc.GetTiedTo(3) == 1))
				return 2;
			// Gather
			if ((numOps == 9) && (desc.GetTiedTo(2) == 0) && ((desc.GetTiedTo(3) == 1) || (desc.GetTiedTo(8) == 1)))
				return 2;
			return 0;
		default:
			Runtime.FatalError(scope $"opcode {desc.mOpcode} has an unexpected number of definitions");
		}
	}

	/// APX: a destination in EVEX.vvvv that is not one of the sources.
	public static bool HasNewDataDest(uint64 tsFlags) => ((tsFlags & OpMapMask) == T_MAP4) && ((tsFlags & EVEX_B) != 0) && ((tsFlags & VEX_4V) != 0);

	/// Index of the first part of the memory operand, not counting GetOperandBias, or -1.
	public static int GetMemoryOperandNo(uint64 tsFlags)
	{
		let hasVEX4V = ((tsFlags & VEX_4V) != 0) ? 1 : 0;
		let hasEVEXK = ((tsFlags & EVEX_K) != 0) ? 1 : 0;
		let hasNDD = HasNewDataDest(tsFlags) ? 1 : 0;
		switch (tsFlags & FormMask)
		{
		case MRMDestMem, MRMDestMemFSIB, MRMDestMemCC: return hasNDD;
		case MRMSrcMem, MRMSrcMemFSIB: return 1 + hasVEX4V + hasEVEXK;
		case MRMSrcMem4VOp3: return 1 + hasEVEXK;
		case MRMSrcMemOp4: return 3;
		case MRMSrcMemCC: return 1 + hasNDD;
		case MRMDestMem4VOp3CC: return 1;
		case MRMXmCC, MRMXm, MRM0m, MRM1m, MRM2m, MRM3m, MRM4m, MRM5m, MRM6m, MRM7m: return hasVEX4V + hasEVEXK;
		default: return -1;
		}
	}

	public static bool IsKMasked(uint64 tsFlags) => (tsFlags & EVEX_K) != 0;
	public static bool IsKMergeMasked(uint64 tsFlags) => IsKMasked(tsFlags) && ((tsFlags & EVEX_Z) == 0);

	/// Whether a memory operand of 64-bit code needs a SIB byte.
	public static bool NeedSIB(MCRegister baseReg, MCRegister indexReg, bool is64Bit)
	{
		if (indexReg != 0)
			return true;
		switch (baseReg)
		{
		// Without registers, 32-bit code has a shorter form.
		case X86.NoRegister: return is64Bit;
		case X86.ESP, X86.RSP, X86.R12, X86.R12D, X86.R20, X86.R20D, X86.R28, X86.R28D: return true;
		default: return false;
		}
	}

	/// Whether r16 to r31 can be operands. False for all pseudo instructions but MOV32r0.
	public static bool CanUseApxExtendedReg(MCInstrDesc desc)
	{
		let encoding = desc.mTSFlags & EncodingMask;
		if (encoding == EVEX)
			return true;
		if (desc.mOpcode == X86.MOV32r0)
			return true;
		if (IsPseudo(desc.mTSFlags))
			return false;
		switch (desc.mOpcode)
		{
		case X86.XSAVE, X86.XSAVE64, X86.XSAVEOPT, X86.XSAVEOPT64, X86.XSAVEC, X86.XSAVEC64, X86.XSAVES, X86.XSAVES64, X86.XRSTOR, X86.XRSTOR64,
			X86.XRSTORS, X86.XRSTORS64:
			return false;
		}
		let opMap = desc.mTSFlags & OpMapMask;
		return (encoding == 0) && ((opMap == OB) || (opMap == TB));
	}
}
