// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/MCTargetDesc/{X86ATTInstPrinter,X86InstPrinterCommon}.cpp
using System;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Prints instructions of 64-bit code in AT&T syntax.
class X86ATTInstPrinter : MCInstPrinter
{
	protected enum VecCompareKind : uint8
	{
		case None, CMP, VCMP, VPCOM, VPCMP;
	}

	protected MCAsmInfo mAsmInfo;
	protected MCInstrInfo mInstrInfo;
	protected MCRegisterInfo mRegisterInfo;
	bool mHasInstComment;

	/// Number of the syntax in the assembly strings.
	protected virtual int Variant => 0;

	public this(MCAsmInfo asmInfo, MCInstrInfo instrInfo, MCRegisterInfo registerInfo)
	{
		mAsmInfo = asmInfo;
		mInstrInfo = instrInfo;
		mRegisterInfo = registerInfo;
	}

	public override void PrintRegName(String strBuffer, MCRegister register) => strBuffer.Append("%", mRegisterInfo.GetAsmName(register));

	/// Expressions starting with '$' are put in parentheses because '$' starts an immediate.
	protected virtual void PrintExprOperand(String strBuffer, MCExpr expr)
	{
		let text = scope String();
		expr.Print(text, mAsmInfo);
		if (text.StartsWith('$'))
			strBuffer.Append("(", text, ")");
		else
			strBuffer.Append(text);
	}

	public override void PrintInst(MCInst inst, String strBuffer)
	{
		let desc = mInstrInfo.Get(inst.mOpcode);
		if ((inst.NumOperands != desc.NumOperands) && !(desc.IsVariadic && (inst.NumOperands > desc.NumOperands)))
			Runtime.FatalError(scope $"{mInstrInfo.GetName(inst.mOpcode)} has {inst.NumOperands} operands instead of {desc.NumOperands}");
		// If verbose assembly is enabled, we can print some informative comments.
		mHasInstComment = (mComments != null) && X86InstComments.Print(inst, mComments);
		PrintInstFlags(inst, desc, strBuffer);
		// The prefix has the other meaning in 16-bit mode.
		if ((inst.mOpcode == X86.DATA16_PREFIX) && (inst.mMode == X86Mode.Is16Bit))
		{
			strBuffer.Append("\tdata32");
			return;
		}
		if ((inst.mOpcode == X86.CALLpcrel32) && (Variant == 0) && (inst.mMode == X86Mode.Is64Bit))
		{
			strBuffer.Append("\tcallq\t");
			PrintPCRelImm(inst[0], strBuffer);
			return;
		}
		if (PrintAlias(inst, strBuffer) || PrintVecCompare(inst, desc, strBuffer))
			return;

		let asmString = mInstrInfo.GetAsmString(desc, Variant);
		if (asmString.IsEmpty)
			Runtime.FatalError(scope $"{mInstrInfo.GetName(inst.mOpcode)} has no assembly syntax");
		strBuffer.Append('\t');
		int pos = 0;
		while (true)
		{
			let next = asmString.IndexOf('$', pos);
			if (next < 0)
				break;
			strBuffer.Append(asmString.Substring(pos, next - pos));
			let method = asmString[next + 1];
			if (method == '$')
			{
				strBuffer.Append('$');
				pos = next + 2;
				continue;
			}
			PrintOperandWith(method, inst, asmString[next + 2] - '0', desc, strBuffer);
			pos = next + 3;
		}
		strBuffer.Append(asmString.Substring(pos));
	}

	/// The aliases upstream's printer prefers over the instruction itself.
	static bool PrintAlias(MCInst inst, String strBuffer)
	{
		switch (inst.mOpcode)
		{
		case X86.AAD8i8 when inst[0].IsImm && (inst[0].Imm == 10): strBuffer.Append("\taad");
		case X86.AAM8i8 when inst[0].IsImm && (inst[0].Imm == 10): strBuffer.Append("\taam");
		case X86.XSTORE: strBuffer.Append("\txstorerng");
		default: return false;
		}
		return true;
	}

	/// The letters scripts/gen/x86.py gives to the print methods, see data/x86-operands.txt.
	protected virtual void PrintOperandWith(char8 method, MCInst inst, int op, MCInstrDesc desc, String strBuffer)
	{
		switch (method)
		{
		case 'a': PrintOperand(inst[op], strBuffer);
		case 'b', 'd', 'e', 'f', 'h', 'i', 'j', 'v', 'w': PrintMemReference(inst, op, strBuffer);
		case 'c': PrintPCRelImm(inst[op], strBuffer);
		case 'g':
			if (inst[op].IsImm)
				strBuffer.AppendF("${}", inst[op].Imm & 0xFF);
			else
				PrintOperand(inst[op], strBuffer);
		case 'k':
			if (inst[op].Reg == X86.ST0)
				strBuffer.Append("%st(0)");
			else
				PrintRegName(strBuffer, inst[op].Reg);
		case 'l': PrintCondFlags(inst[op].Imm, strBuffer);
		case 'm': PrintCondCode(inst[op].Imm, (desc.mTSFlags & X86II.TwoConditionalOps) != 0, strBuffer);
		case 'n', 'p', 'r', 't':
			strBuffer.Append("%es:(");
			PrintOperand(inst[op], strBuffer);
			strBuffer.Append(')');
		case 'o', 'q', 's', 'u':
			PrintOptionalSegReg(inst[op + 1], strBuffer);
			strBuffer.Append('(');
			PrintOperand(inst[op], strBuffer);
			strBuffer.Append(')');
		case 'x', 'y', 'z', '{':
			PrintOptionalSegReg(inst[op + 1], strBuffer);
			if (inst[op].IsImm)
				inst[op].Imm.ToString(strBuffer);
			else
				PrintExprOperand(strBuffer, inst[op].Expr);
		case '|': PrintRoundingControl(inst[op].Imm, strBuffer);
		case '}': PrintVKPair(inst[op].Reg, strBuffer);
		default: Runtime.FatalError(scope $"{mInstrInfo.GetName(inst.mOpcode)}: unknown print method '{method}'");
		}
	}

	protected virtual void PrintOperand(MCOperand operand, String strBuffer)
	{
		if (operand.IsReg)
			PrintRegName(strBuffer, operand.Reg);
		else if (operand.IsImm)
		{
			let imm = operand.Imm;
			strBuffer.AppendF("${}", imm);
			// If there are no instruction-specific comments, add a comment clarifying the hex value of the immediate operand when it isn't in the range
			// [-256,255].
			if ((mComments != null) && !mHasInstComment && ((imm > 255) || (imm < -256)))
			{
				// Don't print unnecessary hex sign bits.
				let bits = (imm == (int16)imm) ? (uint16)imm : ((imm == (int32)imm) ? (uint32)imm : (uint64)imm);
				mComments.AppendF("imm = 0x{:X}\n", bits);
			}
		}
		else
		{
			strBuffer.Append('$');
			operand.Expr.Print(strBuffer, mAsmInfo);
		}
	}

	protected void PrintOptionalSegReg(MCOperand operand, String strBuffer)
	{
		if (operand.Reg == 0)
			return;
		PrintRegName(strBuffer, operand.Reg);
		strBuffer.Append(':');
	}

	protected virtual void PrintMemReference(MCInst inst, int op, String strBuffer)
	{
		let baseReg = inst[op + X86.AddrBaseReg].Reg;
		let indexReg = inst[op + X86.AddrIndexReg].Reg;
		let disp = inst[op + X86.AddrDisp];
		PrintOptionalSegReg(inst[op + X86.AddrSegmentReg], strBuffer);
		if (disp.IsImm)
		{
			if ((disp.Imm != 0) || ((indexReg == 0) && (baseReg == 0)))
				disp.Imm.ToString(strBuffer);
		}
		else
			PrintExprOperand(strBuffer, disp.Expr);
		if ((indexReg == 0) && (baseReg == 0))
			return;
		strBuffer.Append('(');
		if (baseReg != 0)
			PrintRegName(strBuffer, baseReg);
		if (indexReg != 0)
		{
			strBuffer.Append(',');
			PrintRegName(strBuffer, indexReg);
			let scale = inst[op + X86.AddrScaleAmt].Imm;
			if (scale != 1)
				strBuffer.AppendF(",{}", scale);
		}
		strBuffer.Append(')');
	}

	void PrintPCRelImm(MCOperand operand, String strBuffer)
	{
		if (operand.IsImm)
			operand.Imm.ToString(strBuffer);
		else if (let constant = operand.Expr as MCConstantExpr)
			strBuffer.AppendF("0x{:x}", (uint64)constant.mValue);
		else
			PrintExprOperand(strBuffer, operand.Expr);
	}

	static void PrintCondCode(int64 condition, bool isCCMPOrCTEST, String strBuffer)
	{
		const StringView[16] cNames = .("o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g");
		if ((condition < 0) || (condition > 15))
			Runtime.FatalError(scope $"invalid condition code {condition}");
		if (isCCMPOrCTEST && (condition == X86.COND_P))
			strBuffer.Append('t');
		else if (isCCMPOrCTEST && (condition == X86.COND_NP))
			strBuffer.Append('f');
		else
			strBuffer.Append(cNames[condition]);
	}

	static void PrintCondFlags(int64 flags, String strBuffer)
	{
		if ((flags < 0) || (flags > 15))
			Runtime.FatalError(scope $"invalid condition flags {flags}");
		const StringView[4] cNames = .("of", "sf", "zf", "cf");
		strBuffer.Append("{dfv=");
		var isFirst = true;
		for (int i < 4)
		{
			if ((flags & (8 >> i)) == 0)
				continue;
			if (!isFirst)
				strBuffer.Append(',');
			isFirst = false;
			strBuffer.Append(cNames[i]);
		}
		strBuffer.Append('}');
	}

	static void PrintRoundingControl(int64 mode, String strBuffer)
	{
		switch (mode)
		{
		case X86.TO_NEAREST_INT: strBuffer.Append("{rn-sae}");
		case X86.TO_NEG_INF: strBuffer.Append("{rd-sae}");
		case X86.TO_POS_INF: strBuffer.Append("{ru-sae}");
		case X86.TO_ZERO: strBuffer.Append("{rz-sae}");
		default: Runtime.FatalError(scope $"invalid rounding control {mode}");
		}
	}

	void PrintVKPair(MCRegister register, String strBuffer)
	{
		switch (register)
		{
		case X86.K0_K1: PrintRegName(strBuffer, X86.K0);
		case X86.K2_K3: PrintRegName(strBuffer, X86.K2);
		case X86.K4_K5: PrintRegName(strBuffer, X86.K4);
		case X86.K6_K7: PrintRegName(strBuffer, X86.K6);
		default: Runtime.FatalError(scope $"{mRegisterInfo.GetName(register)} is not a pair of mask registers");
		}
	}

	void PrintInstFlags(MCInst inst, MCInstrDesc desc, String strBuffer)
	{
		let tsFlags = desc.mTSFlags;
		let flags = inst.mFlags;
		if (((tsFlags & X86II.LOCK) != 0) || ((flags & X86.IP_HAS_LOCK) != 0))
			strBuffer.Append("\tlock\t");
		if (((tsFlags & X86II.NOTRACK) != 0) || ((flags & X86.IP_HAS_NOTRACK) != 0))
			strBuffer.Append("\tnotrack\t");
		if ((flags & X86.IP_HAS_REPEAT_NE) != 0)
			strBuffer.Append("\trepne\t");
		else if ((flags & X86.IP_HAS_REPEAT) != 0)
			strBuffer.Append("\trep\t");
		let isCFCMOV = (inst.mOpcode >= X86.CFCMOV16mr) && (inst.mOpcode <= X86.CFCMOV64rr_REV);
		if (((tsFlags & X86II.EVEX_NF) != 0) && !isCFCMOV)
			strBuffer.Append("\t{nf}");

		let explicitPrefix = tsFlags & X86II.ExplicitOpPrefixMask;
		if (((flags & X86.IP_USE_VEX) != 0) || (explicitPrefix == X86II.ExplicitVEXPrefix))
			strBuffer.Append("\t{vex}");
		else if ((flags & X86.IP_USE_VEX2) != 0)
			strBuffer.Append("\t{vex2}");
		else if ((flags & X86.IP_USE_VEX3) != 0)
			strBuffer.Append("\t{vex3}");
		else if (((flags & X86.IP_USE_EVEX) != 0) || (explicitPrefix == X86II.ExplicitEVEXPrefix))
			strBuffer.Append("\t{evex}");

		if ((flags & X86.IP_USE_DISP8) != 0)
			strBuffer.Append("\t{disp8}");
		else if ((flags & X86.IP_USE_DISP32) != 0)
			strBuffer.Append("\t{disp32}");

		if ((flags & X86.IP_HAS_AD_SIZE) != 0)
		{
			var memOperand = X86II.GetMemoryOperandNo(tsFlags);
			if (memOperand != -1)
				memOperand += X86II.GetOperandBias(desc);
			if (!X86MCTargetDesc.NeedsAddressSizeOverride(inst, memOperand, tsFlags))
				strBuffer.Append((inst.mMode == X86Mode.Is32Bit) ? "\taddr16\t" : "\taddr32\t");
		}
	}

	/// Names of the comparisons the immediates of CMP and VCMP select. VPCMP uses the first ones.
	const StringView[32] cCompareNames = .("eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord", "eq_uq", "nge", "ngt", "false", "neq_oq", "ge", "gt",
		"true", "eq_os", "lt_oq", "le_oq", "unord_s", "neq_us", "nlt_uq", "nle_uq", "ord_s", "eq_us", "nge_uq", "ngt_uq", "false_os", "neq_os",
		"ge_oq", "gt_oq", "true_us");
	const StringView[8] cVPCOMNames = .("lt", "le", "gt", "ge", "eq", "neq", "false", "true");

	/// Prints the mnemonic of a comparison. Returns false if the comparison has no name.
	protected static bool PrintVecCompareMnemonic(VecCompareKind kind, StringView suffix, int64 imm, String strBuffer)
	{
		switch (kind)
		{
		case .None:
			return false;
		case .CMP:
			if ((imm < 0) || (imm > 7))
				return false;
			strBuffer.AppendF("\tcmp{}{}\t", cCompareNames[imm], suffix);
		case .VPCOM:
			if ((imm < 0) || (imm > 7))
				return false;
			strBuffer.AppendF("\tvpcom{}{}\t", cVPCOMNames[imm], suffix);
		case .VCMP:
			if ((imm < 0) || (imm > 31))
				return false;
			strBuffer.AppendF("\tvcmp{}{}\t", cCompareNames[imm], suffix);
		case .VPCMP:
			if ((imm < 0) || (imm > 6) || (imm == 3))
				return false;
			strBuffer.AppendF("\tvpcmp{}{}\t", cCompareNames[imm], suffix);
		}
		return true;
	}

	/// Prints how often an element of memory is repeated.
	protected static void PrintBroadcast(VecCompareKind kind, uint64 flags, String strBuffer)
	{
		var numElements = ((flags & X86II.EVEX_L2) != 0) ? 16 : (((flags & X86II.VEX_L) != 0) ? 8 : 4);
		if ((flags & X86II.REX_W) != 0)
			numElements /= 2;
		// The half precision comparisons are in this map.
		if ((kind == .VCMP) && ((flags & X86II.OpMapMask) == X86II.TA))
			numElements *= 2;
		strBuffer.AppendF("{{1to{}}}", numElements);
	}

	/// Prints vector comparisons with the comparison in the mnemonic, if it has a name.
	protected virtual bool PrintVecCompare(MCInst inst, MCInstrDesc desc, String strBuffer)
	{
		let numOps = inst.NumOperands;
		if ((numOps == 0) || !inst[numOps - 1].IsImm)
			return false;
		let (kind, suffix) = GetVecCompare(inst.mOpcode);
		if (!PrintVecCompareMnemonic(kind, suffix, inst[numOps - 1].Imm, strBuffer))
			return false;
		let isMem = (desc.mTSFlags & X86II.FormMask) == X86II.MRMSrcMem;
		if ((kind == .CMP) || (kind == .VPCOM))
		{
			PrintRegOrMem(inst, 2, isMem, strBuffer);
			strBuffer.Append(", ");
			if (kind == .VPCOM)
			{
				PrintOperand(inst[1], strBuffer);
				strBuffer.Append(", ");
			}
			PrintOperand(inst[0], strBuffer);
			return true;
		}

		let hasMask = (desc.mTSFlags & X86II.EVEX_K) != 0;
		var op = hasMask ? 3 : 2;
		let hasB = (desc.mTSFlags & X86II.EVEX_B) != 0;
		if (!isMem && hasB)
			strBuffer.Append("{sae}, ");
		PrintRegOrMem(inst, op--, isMem, strBuffer);
		if (isMem && hasB)
			PrintBroadcast(kind, desc.mTSFlags, strBuffer);
		strBuffer.Append(", ");
		PrintOperand(inst[op--], strBuffer);
		strBuffer.Append(", ");
		PrintOperand(inst[0], strBuffer);
		if (hasMask)
		{
			strBuffer.Append(" {");
			PrintOperand(inst[op], strBuffer);
			strBuffer.Append('}');
		}
		return true;
	}

	void PrintRegOrMem(MCInst inst, int op, bool isMem, String strBuffer)
	{
		if (isMem)
			PrintMemReference(inst, op, strBuffer);
		else
			PrintOperand(inst[op], strBuffer);
	}

	protected static (VecCompareKind, StringView) GetVecCompare(int opcode)
	{
		switch (opcode)
		{
		case X86.CMPPDrmi, X86.CMPPDrri:
			return (.CMP, "pd");
		case X86.CMPPSrmi, X86.CMPPSrri:
			return (.CMP, "ps");
		case X86.CMPSDrmi, X86.CMPSDrri, X86.CMPSDrmi_Int, X86.CMPSDrri_Int:
			return (.CMP, "sd");
		case X86.CMPSSrmi, X86.CMPSSrri, X86.CMPSSrmi_Int, X86.CMPSSrri_Int:
			return (.CMP, "ss");
		case X86.VCMPPDrmi, X86.VCMPPDrri, X86.VCMPPDYrmi, X86.VCMPPDYrri, X86.VCMPPDZ128rmi, X86.VCMPPDZ128rri, X86.VCMPPDZ256rmi,
			X86.VCMPPDZ256rri, X86.VCMPPDZrmi, X86.VCMPPDZrri, X86.VCMPPDZ128rmik, X86.VCMPPDZ128rrik, X86.VCMPPDZ256rmik, X86.VCMPPDZ256rrik,
			X86.VCMPPDZrmik, X86.VCMPPDZrrik, X86.VCMPPDZ128rmbi, X86.VCMPPDZ128rmbik, X86.VCMPPDZ256rmbi, X86.VCMPPDZ256rmbik, X86.VCMPPDZrmbi,
			X86.VCMPPDZrmbik, X86.VCMPPDZrrib, X86.VCMPPDZrribk:
			return (.VCMP, "pd");
		case X86.VCMPPSrmi, X86.VCMPPSrri, X86.VCMPPSYrmi, X86.VCMPPSYrri, X86.VCMPPSZ128rmi, X86.VCMPPSZ128rri, X86.VCMPPSZ256rmi,
			X86.VCMPPSZ256rri, X86.VCMPPSZrmi, X86.VCMPPSZrri, X86.VCMPPSZ128rmik, X86.VCMPPSZ128rrik, X86.VCMPPSZ256rmik, X86.VCMPPSZ256rrik,
			X86.VCMPPSZrmik, X86.VCMPPSZrrik, X86.VCMPPSZ128rmbi, X86.VCMPPSZ128rmbik, X86.VCMPPSZ256rmbi, X86.VCMPPSZ256rmbik, X86.VCMPPSZrmbi,
			X86.VCMPPSZrmbik, X86.VCMPPSZrrib, X86.VCMPPSZrribk:
			return (.VCMP, "ps");
		case X86.VCMPSDrmi, X86.VCMPSDrri, X86.VCMPSDZrmi, X86.VCMPSDZrri, X86.VCMPSDrmi_Int, X86.VCMPSDrri_Int, X86.VCMPSDZrmi_Int,
			X86.VCMPSDZrri_Int, X86.VCMPSDZrmik_Int, X86.VCMPSDZrrik_Int, X86.VCMPSDZrrib_Int, X86.VCMPSDZrribk_Int:
			return (.VCMP, "sd");
		case X86.VCMPSSrmi, X86.VCMPSSrri, X86.VCMPSSZrmi, X86.VCMPSSZrri, X86.VCMPSSrmi_Int, X86.VCMPSSrri_Int, X86.VCMPSSZrmi_Int,
			X86.VCMPSSZrri_Int, X86.VCMPSSZrmik_Int, X86.VCMPSSZrrik_Int, X86.VCMPSSZrrib_Int, X86.VCMPSSZrribk_Int:
			return (.VCMP, "ss");
		case X86.VCMPPHZ128rmi, X86.VCMPPHZ128rri, X86.VCMPPHZ256rmi, X86.VCMPPHZ256rri, X86.VCMPPHZrmi, X86.VCMPPHZrri, X86.VCMPPHZ128rmik,
			X86.VCMPPHZ128rrik, X86.VCMPPHZ256rmik, X86.VCMPPHZ256rrik, X86.VCMPPHZrmik, X86.VCMPPHZrrik, X86.VCMPPHZ128rmbi, X86.VCMPPHZ128rmbik,
			X86.VCMPPHZ256rmbi, X86.VCMPPHZ256rmbik, X86.VCMPPHZrmbi, X86.VCMPPHZrmbik, X86.VCMPPHZrrib, X86.VCMPPHZrribk:
			return (.VCMP, "ph");
		case X86.VCMPSHZrmi, X86.VCMPSHZrri, X86.VCMPSHZrmi_Int, X86.VCMPSHZrri_Int, X86.VCMPSHZrmik_Int, X86.VCMPSHZrrik_Int,
			X86.VCMPSHZrrib_Int, X86.VCMPSHZrribk_Int:
			return (.VCMP, "sh");
		case X86.VCMPBF16Z128rmi, X86.VCMPBF16Z128rri, X86.VCMPBF16Z256rmi, X86.VCMPBF16Z256rri, X86.VCMPBF16Zrmi, X86.VCMPBF16Zrri,
			X86.VCMPBF16Z128rmik, X86.VCMPBF16Z128rrik, X86.VCMPBF16Z256rmik, X86.VCMPBF16Z256rrik, X86.VCMPBF16Zrmik, X86.VCMPBF16Zrrik,
			X86.VCMPBF16Z128rmbi, X86.VCMPBF16Z128rmbik, X86.VCMPBF16Z256rmbi, X86.VCMPBF16Z256rmbik, X86.VCMPBF16Zrmbi, X86.VCMPBF16Zrmbik:
			return (.VCMP, "bf16");
		case X86.VPCOMBmi, X86.VPCOMBri:
			return (.VPCOM, "b");
		case X86.VPCOMDmi, X86.VPCOMDri:
			return (.VPCOM, "d");
		case X86.VPCOMQmi, X86.VPCOMQri:
			return (.VPCOM, "q");
		case X86.VPCOMUBmi, X86.VPCOMUBri:
			return (.VPCOM, "ub");
		case X86.VPCOMUDmi, X86.VPCOMUDri:
			return (.VPCOM, "ud");
		case X86.VPCOMUQmi, X86.VPCOMUQri:
			return (.VPCOM, "uq");
		case X86.VPCOMUWmi, X86.VPCOMUWri:
			return (.VPCOM, "uw");
		case X86.VPCOMWmi, X86.VPCOMWri:
			return (.VPCOM, "w");
		case X86.VPCMPBZ128rmi, X86.VPCMPBZ128rri, X86.VPCMPBZ256rmi, X86.VPCMPBZ256rri, X86.VPCMPBZrmi, X86.VPCMPBZrri, X86.VPCMPBZ128rmik,
			X86.VPCMPBZ128rrik, X86.VPCMPBZ256rmik, X86.VPCMPBZ256rrik, X86.VPCMPBZrmik, X86.VPCMPBZrrik:
			return (.VPCMP, "b");
		case X86.VPCMPDZ128rmi, X86.VPCMPDZ128rri, X86.VPCMPDZ256rmi, X86.VPCMPDZ256rri, X86.VPCMPDZrmi, X86.VPCMPDZrri, X86.VPCMPDZ128rmik,
			X86.VPCMPDZ128rrik, X86.VPCMPDZ256rmik, X86.VPCMPDZ256rrik, X86.VPCMPDZrmik, X86.VPCMPDZrrik, X86.VPCMPDZ128rmbi, X86.VPCMPDZ128rmbik,
			X86.VPCMPDZ256rmbi, X86.VPCMPDZ256rmbik, X86.VPCMPDZrmbi, X86.VPCMPDZrmbik:
			return (.VPCMP, "d");
		case X86.VPCMPQZ128rmi, X86.VPCMPQZ128rri, X86.VPCMPQZ256rmi, X86.VPCMPQZ256rri, X86.VPCMPQZrmi, X86.VPCMPQZrri, X86.VPCMPQZ128rmik,
			X86.VPCMPQZ128rrik, X86.VPCMPQZ256rmik, X86.VPCMPQZ256rrik, X86.VPCMPQZrmik, X86.VPCMPQZrrik, X86.VPCMPQZ128rmbi, X86.VPCMPQZ128rmbik,
			X86.VPCMPQZ256rmbi, X86.VPCMPQZ256rmbik, X86.VPCMPQZrmbi, X86.VPCMPQZrmbik:
			return (.VPCMP, "q");
		case X86.VPCMPUBZ128rmi, X86.VPCMPUBZ128rri, X86.VPCMPUBZ256rmi, X86.VPCMPUBZ256rri, X86.VPCMPUBZrmi, X86.VPCMPUBZrri,
			X86.VPCMPUBZ128rmik, X86.VPCMPUBZ128rrik, X86.VPCMPUBZ256rmik, X86.VPCMPUBZ256rrik, X86.VPCMPUBZrmik, X86.VPCMPUBZrrik:
			return (.VPCMP, "ub");
		case X86.VPCMPUDZ128rmi, X86.VPCMPUDZ128rri, X86.VPCMPUDZ256rmi, X86.VPCMPUDZ256rri, X86.VPCMPUDZrmi, X86.VPCMPUDZrri,
			X86.VPCMPUDZ128rmik, X86.VPCMPUDZ128rrik, X86.VPCMPUDZ256rmik, X86.VPCMPUDZ256rrik, X86.VPCMPUDZrmik, X86.VPCMPUDZrrik,
			X86.VPCMPUDZ128rmbi, X86.VPCMPUDZ128rmbik, X86.VPCMPUDZ256rmbi, X86.VPCMPUDZ256rmbik, X86.VPCMPUDZrmbi, X86.VPCMPUDZrmbik:
			return (.VPCMP, "ud");
		case X86.VPCMPUQZ128rmi, X86.VPCMPUQZ128rri, X86.VPCMPUQZ256rmi, X86.VPCMPUQZ256rri, X86.VPCMPUQZrmi, X86.VPCMPUQZrri,
			X86.VPCMPUQZ128rmik, X86.VPCMPUQZ128rrik, X86.VPCMPUQZ256rmik, X86.VPCMPUQZ256rrik, X86.VPCMPUQZrmik, X86.VPCMPUQZrrik,
			X86.VPCMPUQZ128rmbi, X86.VPCMPUQZ128rmbik, X86.VPCMPUQZ256rmbi, X86.VPCMPUQZ256rmbik, X86.VPCMPUQZrmbi, X86.VPCMPUQZrmbik:
			return (.VPCMP, "uq");
		case X86.VPCMPUWZ128rmi, X86.VPCMPUWZ128rri, X86.VPCMPUWZ256rmi, X86.VPCMPUWZ256rri, X86.VPCMPUWZrmi, X86.VPCMPUWZrri,
			X86.VPCMPUWZ128rmik, X86.VPCMPUWZ128rrik, X86.VPCMPUWZ256rmik, X86.VPCMPUWZ256rrik, X86.VPCMPUWZrmik, X86.VPCMPUWZrrik:
			return (.VPCMP, "uw");
		case X86.VPCMPWZ128rmi, X86.VPCMPWZ128rri, X86.VPCMPWZ256rmi, X86.VPCMPWZ256rri, X86.VPCMPWZrmi, X86.VPCMPWZrri, X86.VPCMPWZ128rmik,
			X86.VPCMPWZ128rrik, X86.VPCMPWZ256rmik, X86.VPCMPWZ256rrik, X86.VPCMPWZrmik, X86.VPCMPWZrrik:
			return (.VPCMP, "w");
		default:
			return (.None, default);
		}
	}
}
