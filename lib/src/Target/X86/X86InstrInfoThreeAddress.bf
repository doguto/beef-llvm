// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the conversion to three-address instructions in llvm/lib/Target/X86/X86InstrInfo.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86InstrInfo
{
	static bool HasLiveCondCodeDef(MachineInstr inst)
	{
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.IsDef && (operand.Reg == X86.EFLAGS) && !operand.IsDead)
				return true;
		}
		return false;
	}

	static int GetTruncatedShiftCount(MachineInstr inst, int operand) => inst[operand].Imm & (((inst.mDesc.mTSFlags & X86II.REX_W) != 0) ? 63 : 31);
	static bool IsTruncatedShiftCountForLEA(int amount) => (amount < 4) && (amount > 0);

	/// Finds the register for an operand of a LEA, of which LEA64_32r wants 64 bits. Returns false if there is none.
	bool ClassifyLEAReg(MachineInstr mi, MachineOperand src, int opc, bool allowSP, ref Register newSrc, ref int newSrcSubReg, ref bool isKill,
		ref MachineOperand implicitOp, LiveVariables lv)
	{
		let func = mi.mParent.mFunc;
		TargetRegisterClass rc = null;
		if (allowSP)
			rc = (opc != X86.LEA32r) ? Class(X86RegClass.GR64) : Class(X86RegClass.GR32);
		else
			rc = (opc != X86.LEA32r) ? Class(X86RegClass.GR64_NOSP) : Class(X86RegClass.GR32_NOSP);
		let srcReg = src.Reg;
		let subReg = src.SubReg;
		isKill = mi.KillsRegister(srcReg, null);
		newSrcSubReg = 0;
		// For both LEA64 and LEA32 the register already has essentially the right
		// type (32-bit or 64-bit) we may just need to forbid SP.
		if (opc != X86.LEA64_32r)
		{
			newSrc = srcReg;
			newSrcSubReg = subReg;
			if (newSrc.IsVirtual && (func.mRegInfo.ConstrainClass(newSrc, rc) == null))
				return false;
			return true;
		}
		// This is for an LEA64_32r and incoming registers are 32-bit. One way or
		// another we need to add 64-bit registers to the final MI.
		if (srcReg.IsPhysical)
		{
			implicitOp = src;
			implicitOp.IsImplicit = true;
			newSrc = X86Operand.GetSubSuperRegister(srcReg.Physical, 64);
		}
		else
		{
			// Virtual register of the wrong class, we have to create a temporary 64-bit
			// vreg to feed into the LEA.
			newSrc = func.mRegInfo.CreateVirtual(rc);
			newSrcSubReg = 0;
			let copy = func.Build(mi.mParent, mi, TargetOpcode.COPY, mi.mDebugLoc).Def(newSrc, .Undef, X86.sub_32bit).Reg(srcReg,
				Kill(isKill), subReg);
			// Which is obviously going to be dead after we're done with it.
			isKill = true;
			if (lv != null)
				lv.ReplaceKill(srcReg, mi, copy);
		}
		// We've set all the parameters without issue.
		return true;
	}

	MachineInstr ConvertToThreeAddressWithLEA(int miOpc, MachineInstr mi, LiveVariables lv, bool is8BitOp)
	{
		// We handle 8-bit adds and various 16-bit opcodes in the switch below.
		let mbb = mi.mParent;
		let func = mbb.mFunc;
		let regInfo = mbb.mFunc.mRegInfo;
		// TODO: For a 32-bit target, we need to adjust the LEA variables with
		// something like this:
		//   Opcode = X86::LEA32r;
		//   InRegLEA = RegInfo.createVirtualRegister(&X86::GR32_NOSPRegClass);
		//   OutRegLEA =
		//       Is8BitOp ? RegInfo.createVirtualRegister(&X86::GR32ABCD_RegClass)
		//                : RegInfo.createVirtualRegister(&X86::GR32RegClass);
		if (!mSubtarget.Is64Bit)
			return null;
		var opcode = X86.LEA64_32r;
		let inRegLEA = regInfo.CreateVirtual(Class(X86RegClass.GR64_NOSP));
		let outRegLEA = regInfo.CreateVirtual(Class(X86RegClass.GR32));
		Register inRegLEA2 = default;
		// Build and insert into an implicit UNDEF value. This is OK because
		// we will be shifting and then extracting the lower 8/16-bits.
		// This has the potential to cause partial register stall. e.g.
		//   movw    (%rbp,%rcx,2), %dx
		//   leal    -65(%rdx), %esi
		// But testing has shown this *does* help performance in 64-bit mode (at
		// least on modern x86 machines).
		let mi = mi;
		let dest = mi[0].Reg;
		let src = mi[1].Reg;
		let srcSubReg = mi[1].SubReg;
		Register src2 = default;
		int src2SubReg = 0;
		let isDead = mi[0].IsDead;
		let isKill = mi[1].IsKill;
		int subReg = is8BitOp ? X86.sub_8bit : X86.sub_16bit;
		let impDef = func.Build(mbb, mi, X86.IMPLICIT_DEF, mi.mDebugLoc).Def(inRegLEA);
		let insMI = func.Build(mbb, mi, TargetOpcode.COPY, mi.mDebugLoc).Def(inRegLEA, .None, subReg).Reg(src, Kill(isKill), srcSubReg);
		MachineInstr impDef2 = null;
		MachineInstr insMI2 = null;
		let mib = func.Build(mbb, mi, opcode, mi.mDebugLoc).Def(outRegLEA);
		switch (miOpc)
		{
		case X86.SHL8ri, X86.SHL8ri_NF, X86.SHL16ri, X86.SHL16ri_NF:
			int shAmt = mi[2].Imm;
			mib.Use(.None).Imm(1 << shAmt).Reg(inRegLEA, .Kill).Imm(0).Use(.None);
		case X86.INC8r, X86.INC8r_NF, X86.INC16r, X86.INC16r_NF:
			AddRegOffset(mib, inRegLEA, true, 1);
		case X86.DEC8r, X86.DEC8r_NF, X86.DEC16r, X86.DEC16r_NF:
			AddRegOffset(mib, inRegLEA, true, -1);
		case X86.ADD8ri, X86.ADD8ri_NF, X86.ADD16ri, X86.ADD16ri_NF, X86.ADD8ri_DB, X86.ADD16ri_DB:
			AddRegOffset(mib, inRegLEA, true, mi[2].Imm);
		case X86.ADD8rr, X86.ADD8rr_NF, X86.ADD16rr, X86.ADD16rr_NF, X86.ADD8rr_DB, X86.ADD16rr_DB:
			src2 = mi[2].Reg;
			src2SubReg = mi[2].SubReg;
			let isKill2 = mi[2].IsKill;
			if (src == src2)
			{
				// ADD8rr/ADD16rr killed %reg1028, %reg1028
				// just a single insert_subreg.
				AddRegReg(mib, inRegLEA, true, 0, inRegLEA, false, 0);
			}
			else
			{
				if (mSubtarget.Is64Bit)
					inRegLEA2 = regInfo.CreateVirtual(Class(X86RegClass.GR64_NOSP));
				else
					inRegLEA2 = regInfo.CreateVirtual(Class(X86RegClass.GR32_NOSP));
				// Build and insert into an implicit UNDEF value. This is OK because
				// we will be shifting and then extracting the lower 8/16-bits.
				impDef2 = func.Build(mbb, mib, X86.IMPLICIT_DEF, mi.mDebugLoc).Def(inRegLEA2);
				insMI2 = func.Build(mbb, mib, TargetOpcode.COPY, mi.mDebugLoc).Def(inRegLEA2, .None, subReg).Reg(src2, Kill(isKill2), src2SubReg);
				AddRegReg(mib, inRegLEA, true, 0, inRegLEA2, true, 0);
			}
			if ((lv != null) && isKill2 && (insMI2 != null))
				lv.ReplaceKill(src2, mi, insMI2);
		default:
			Runtime.FatalError();
		}
		let newMI = mib;
		let extMI = func.Build(mbb, mi, TargetOpcode.COPY, mi.mDebugLoc).Reg(dest, .Define | Dead(isDead)).Reg(outRegLEA, .Kill, subReg);
		if (lv != null)
		{
			// Update live variables.
			lv[inRegLEA].mKills.Add(newMI);
			if (inRegLEA2.IsValid)
				lv[inRegLEA2].mKills.Add(newMI);
			lv[outRegLEA].mKills.Add(extMI);
			if (isKill)
				lv.ReplaceKill(src, mi, insMI);
			if (isDead)
				lv.ReplaceKill(dest, mi, extMI);
		}
		return extMI;
	}

	/// This method must be implemented by targets that
	/// set the M_CONVERTIBLE_TO_3_ADDR flag.  When this flag is set, the target
	/// may be able to convert a two-address instruction into a true
	/// three-address instruction on demand.  This allows the X86 target (for
	/// example) to convert ADD and SHL instructions into LEA instructions if they
	/// would require register copies due to two-addressness.
	/// This method returns a null pointer if the transformation cannot be
	/// performed, otherwise it returns the new instruction.
	public override MachineInstr ConvertToThreeAddress(MachineInstr mi, LiveVariables lv)
	{
		// The following opcodes also sets the condition code register(s). Only
		// convert them to equivalent lea if the condition code register def's
		// are dead!
		if (HasLiveCondCodeDef(mi))
			return null;
		let func = mi.mParent.mFunc;
		// All instructions input are two-addr instructions.  Get the known operands.
		let dest = mi[0];
		let src = mi[1];
		// Ideally, operations with undef should be folded before we get here, but we
		// can't guarantee it. Bail out because optimizing undefs is a waste of time.
		// Without this, we have to forward undef state to new register operands to
		// avoid machine verifier errors.
		if (src.IsUndef)
			return null;
		if (mi.NumOperands > 2)
		{
			if (mi[2].IsReg && mi[2].IsUndef)
				return null;
		}
		MachineInstr newMI = null;
		Register srcReg = default;
		Register srcReg2 = default;
		int srcSubReg = 0;
		int srcSubReg2 = 0;
		let is64Bit = mSubtarget.Is64Bit;
		var is8BitOp = false;
		int numRegOperands = 2;
		var miOpc = mi.Opcode;
		switch (miOpc)
		{
		case X86.SHL64ri, X86.SHL64ri_NF:
			let shAmt = GetTruncatedShiftCount(mi, 2);
			if (!IsTruncatedShiftCountForLEA(shAmt))
				return null;
			// LEA can't handle RSP.
			if (src.Reg.IsVirtual && (func.mRegInfo.ConstrainClass(src.Reg, Class(X86RegClass.GR64_NOSP)) == null))
				return null;
			newMI = func.CreateInstr(X86.LEA64r, mi.mDebugLoc).Add(dest).Use(.None).Imm(1 << shAmt).Add(src).Imm(0).Use(.None);
		case X86.SHL32ri, X86.SHL32ri_NF:
			let shAmt = GetTruncatedShiftCount(mi, 2);
			if (!IsTruncatedShiftCountForLEA(shAmt))
				return null;
			var opc = is64Bit ? X86.LEA64_32r : X86.LEA32r;
			// LEA can't handle ESP.
			bool isKill = false;
			var implicitOp = MachineOperand.Use(.None);
			if (!ClassifyLEAReg(mi, src, opc, false, ref srcReg, ref srcSubReg, ref isKill, ref implicitOp, lv))
				return null;
			let mib = func.CreateInstr(opc, mi.mDebugLoc).Add(dest).Use(.None).Imm(1 << shAmt).Reg(srcReg, Kill(isKill), srcSubReg).Imm(0).Use(.None);
			if (implicitOp.Reg.IsValid)
				mib.Add(implicitOp);
			newMI = mib;
			// Add kills if classifyLEAReg created a new register.
			if ((lv != null) && (srcReg != src.Reg))
				lv[srcReg].mKills.Add(newMI);
		case X86.SHL8ri, X86.SHL8ri_NF:
			is8BitOp = true;
			fallthrough;
		case X86.SHL16ri, X86.SHL16ri_NF:
			let shAmt = GetTruncatedShiftCount(mi, 2);
			if (!IsTruncatedShiftCountForLEA(shAmt))
				return null;
			return ConvertToThreeAddressWithLEA(miOpc, mi, lv, is8BitOp);
		case X86.INC64r, X86.INC64r_NF, X86.INC32r, X86.INC32r_NF:
			var opc = ((miOpc == X86.INC64r) || (miOpc == X86.INC64r_NF)) ? X86.LEA64r : (is64Bit ? X86.LEA64_32r : X86.LEA32r);
			bool isKill = false;
			var implicitOp = MachineOperand.Use(.None);
			if (!ClassifyLEAReg(mi, src, opc, false, ref srcReg, ref srcSubReg, ref isKill, ref implicitOp, lv))
				return null;
			let mib = func.CreateInstr(opc, mi.mDebugLoc).Add(dest).Reg(srcReg, Kill(isKill));
			if (implicitOp.Reg.IsValid)
				mib.Add(implicitOp);
			newMI = AddOffset(mib, 1);
			// Add kills if classifyLEAReg created a new register.
			if ((lv != null) && (srcReg != src.Reg))
				lv[srcReg].mKills.Add(newMI);
		case X86.DEC64r, X86.DEC64r_NF, X86.DEC32r, X86.DEC32r_NF:
			var opc = ((miOpc == X86.DEC64r) || (miOpc == X86.DEC64r_NF)) ? X86.LEA64r : (is64Bit ? X86.LEA64_32r : X86.LEA32r);
			bool isKill = false;
			var implicitOp = MachineOperand.Use(.None);
			if (!ClassifyLEAReg(mi, src, opc, false, ref srcReg, ref srcSubReg, ref isKill, ref implicitOp, lv))
				return null;
			let mib = func.CreateInstr(opc, mi.mDebugLoc).Add(dest).Reg(srcReg, Kill(isKill));
			if (implicitOp.Reg.IsValid)
				mib.Add(implicitOp);
			newMI = AddOffset(mib, -1);
			// Add kills if classifyLEAReg created a new register.
			if ((lv != null) && (srcReg != src.Reg))
				lv[srcReg].mKills.Add(newMI);
		case X86.DEC8r, X86.DEC8r_NF, X86.INC8r, X86.INC8r_NF:
			is8BitOp = true;
			fallthrough;
		case X86.DEC16r, X86.DEC16r_NF, X86.INC16r, X86.INC16r_NF:
			return ConvertToThreeAddressWithLEA(miOpc, mi, lv, is8BitOp);
		case X86.ADD64rr, X86.ADD64rr_NF, X86.ADD32rr, X86.ADD32rr_NF, X86.ADD64rr_DB, X86.ADD32rr_DB:
			var opc = 0;
			if ((miOpc == X86.ADD64rr) || (miOpc == X86.ADD64rr_NF) || (miOpc == X86.ADD64rr_DB))
				opc = X86.LEA64r;
			else
				opc = is64Bit ? X86.LEA64_32r : X86.LEA32r;
			let src2 = mi[2];
			bool isKill2 = false;
			var implicitOp2 = MachineOperand.Use(.None);
			if (!ClassifyLEAReg(mi, src2, opc, false, ref srcReg2, ref srcSubReg2, ref isKill2, ref implicitOp2, lv))
				return null;
			bool isKill = false;
			var implicitOp = MachineOperand.Use(.None);
			if (src.Reg == src2.Reg)
			{
				// Don't call classify LEAReg a second time on the same register, in case
				// the first call inserted a COPY from Src2 and marked it as killed.
				isKill = isKill2;
				srcReg = srcReg2;
				srcSubReg = srcSubReg2;
			}
			else
			{
				if (!ClassifyLEAReg(mi, src, opc, true, ref srcReg, ref srcSubReg, ref isKill, ref implicitOp, lv))
					return null;
			}
			let mib = func.CreateInstr(opc, mi.mDebugLoc).Add(dest);
			if (implicitOp.Reg.IsValid)
				mib.Add(implicitOp);
			if (implicitOp2.Reg.IsValid)
				mib.Add(implicitOp2);
			newMI = AddRegReg(mib, srcReg, isKill, srcSubReg, srcReg2, isKill2, srcSubReg2);
			// Add kills if classifyLEAReg created a new register.
			if (lv != null)
			{
				if (srcReg2 != src2.Reg)
					lv[srcReg2].mKills.Add(newMI);
				if ((srcReg != srcReg2) && (srcReg != src.Reg))
					lv[srcReg].mKills.Add(newMI);
			}
			numRegOperands = 3;
		case X86.ADD8rr, X86.ADD8rr_NF, X86.ADD8rr_DB:
			is8BitOp = true;
			fallthrough;
		case X86.ADD16rr, X86.ADD16rr_NF, X86.ADD16rr_DB:
			return ConvertToThreeAddressWithLEA(miOpc, mi, lv, is8BitOp);
		case X86.ADD64ri32, X86.ADD64ri32_NF, X86.ADD64ri32_DB:
			newMI = AddOffset(func.CreateInstr(X86.LEA64r, mi.mDebugLoc).Add(dest).Add(src), mi[2]);
		case X86.ADD32ri, X86.ADD32ri_NF, X86.ADD32ri_DB:
			var opc = is64Bit ? X86.LEA64_32r : X86.LEA32r;
			bool isKill = false;
			var implicitOp = MachineOperand.Use(.None);
			if (!ClassifyLEAReg(mi, src, opc, true, ref srcReg, ref srcSubReg, ref isKill, ref implicitOp, lv))
				return null;
			let mib = func.CreateInstr(opc, mi.mDebugLoc).Add(dest).Reg(srcReg, Kill(isKill), srcSubReg);
			if (implicitOp.Reg.IsValid)
				mib.Add(implicitOp);
			newMI = AddOffset(mib, mi[2]);
			// Add kills if classifyLEAReg created a new register.
			if ((lv != null) && (srcReg != src.Reg))
				lv[srcReg].mKills.Add(newMI);
		case X86.ADD8ri, X86.ADD8ri_NF, X86.ADD8ri_DB:
			is8BitOp = true;
			fallthrough;
		case X86.ADD16ri, X86.ADD16ri_NF, X86.ADD16ri_DB:
			return ConvertToThreeAddressWithLEA(miOpc, mi, lv, is8BitOp);
		case X86.SUB8ri, X86.SUB8ri_NF, X86.SUB16ri, X86.SUB16ri_NF:
			return null;
		case X86.SUB32ri, X86.SUB32ri_NF:
			if (!mi[2].IsImm)
				return null;
			let imm = mi[2].Imm;
			if (!MathExtras.IsIntN(32, -imm))
				return null;
			var opc = is64Bit ? X86.LEA64_32r : X86.LEA32r;
			bool isKill = false;
			var implicitOp = MachineOperand.Use(.None);
			if (!ClassifyLEAReg(mi, src, opc, true, ref srcReg, ref srcSubReg, ref isKill, ref implicitOp, lv))
				return null;
			let mib = func.CreateInstr(opc, mi.mDebugLoc).Add(dest).Reg(srcReg, Kill(isKill), srcSubReg);
			if (implicitOp.Reg.IsValid)
				mib.Add(implicitOp);
			newMI = AddOffset(mib, -imm);
			// Add kills if classifyLEAReg created a new register.
			if ((lv != null) && (srcReg != src.Reg))
				lv[srcReg].mKills.Add(newMI);
		case X86.SUB64ri32, X86.SUB64ri32_NF:
			if (!mi[2].IsImm)
				return null;
			let imm = mi[2].Imm;
			if (!MathExtras.IsIntN(32, -imm))
				return null;
			let mib = func.CreateInstr(X86.LEA64r, mi.mDebugLoc).Add(dest).Add(src);
			newMI = AddOffset(mib, -imm);
		case X86.VMOVDQU8Z128rmk, X86.VMOVDQU8Z256rmk, X86.VMOVDQU8Zrmk, X86.VMOVDQU16Z128rmk, X86.VMOVDQU16Z256rmk, X86.VMOVDQU16Zrmk, X86.VMOVDQU32Z128rmk,
			X86.VMOVDQA32Z128rmk, X86.VMOVDQU32Z256rmk, X86.VMOVDQA32Z256rmk, X86.VMOVDQU32Zrmk, X86.VMOVDQA32Zrmk, X86.VMOVDQU64Z128rmk, X86.VMOVDQA64Z128rmk,
			X86.VMOVDQU64Z256rmk, X86.VMOVDQA64Z256rmk, X86.VMOVDQU64Zrmk, X86.VMOVDQA64Zrmk, X86.VMOVUPDZ128rmk, X86.VMOVAPDZ128rmk, X86.VMOVUPDZ256rmk,
			X86.VMOVAPDZ256rmk, X86.VMOVUPDZrmk, X86.VMOVAPDZrmk, X86.VMOVUPSZ128rmk, X86.VMOVAPSZ128rmk, X86.VMOVUPSZ256rmk, X86.VMOVAPSZ256rmk, X86.VMOVUPSZrmk,
			X86.VMOVAPSZrmk, X86.VBROADCASTSDZ256rmk, X86.VBROADCASTSDZrmk, X86.VBROADCASTSSZ128rmk, X86.VBROADCASTSSZ256rmk, X86.VBROADCASTSSZrmk,
			X86.VPBROADCASTDZ128rmk, X86.VPBROADCASTDZ256rmk, X86.VPBROADCASTDZrmk, X86.VPBROADCASTQZ128rmk, X86.VPBROADCASTQZ256rmk, X86.VPBROADCASTQZrmk:
			var opc = 0;
			switch (miOpc)
			{
			case X86.VMOVDQU8Z128rmk:
				opc = X86.VPBLENDMBZ128rmk;
			case X86.VMOVDQU8Z256rmk:
				opc = X86.VPBLENDMBZ256rmk;
			case X86.VMOVDQU8Zrmk:
				opc = X86.VPBLENDMBZrmk;
			case X86.VMOVDQU16Z128rmk:
				opc = X86.VPBLENDMWZ128rmk;
			case X86.VMOVDQU16Z256rmk:
				opc = X86.VPBLENDMWZ256rmk;
			case X86.VMOVDQU16Zrmk:
				opc = X86.VPBLENDMWZrmk;
			case X86.VMOVDQU32Z128rmk:
				opc = X86.VPBLENDMDZ128rmk;
			case X86.VMOVDQU32Z256rmk:
				opc = X86.VPBLENDMDZ256rmk;
			case X86.VMOVDQU32Zrmk:
				opc = X86.VPBLENDMDZrmk;
			case X86.VMOVDQU64Z128rmk:
				opc = X86.VPBLENDMQZ128rmk;
			case X86.VMOVDQU64Z256rmk:
				opc = X86.VPBLENDMQZ256rmk;
			case X86.VMOVDQU64Zrmk:
				opc = X86.VPBLENDMQZrmk;
			case X86.VMOVUPDZ128rmk:
				opc = X86.VBLENDMPDZ128rmk;
			case X86.VMOVUPDZ256rmk:
				opc = X86.VBLENDMPDZ256rmk;
			case X86.VMOVUPDZrmk:
				opc = X86.VBLENDMPDZrmk;
			case X86.VMOVUPSZ128rmk:
				opc = X86.VBLENDMPSZ128rmk;
			case X86.VMOVUPSZ256rmk:
				opc = X86.VBLENDMPSZ256rmk;
			case X86.VMOVUPSZrmk:
				opc = X86.VBLENDMPSZrmk;
			case X86.VMOVDQA32Z128rmk:
				opc = X86.VPBLENDMDZ128rmk;
			case X86.VMOVDQA32Z256rmk:
				opc = X86.VPBLENDMDZ256rmk;
			case X86.VMOVDQA32Zrmk:
				opc = X86.VPBLENDMDZrmk;
			case X86.VMOVDQA64Z128rmk:
				opc = X86.VPBLENDMQZ128rmk;
			case X86.VMOVDQA64Z256rmk:
				opc = X86.VPBLENDMQZ256rmk;
			case X86.VMOVDQA64Zrmk:
				opc = X86.VPBLENDMQZrmk;
			case X86.VMOVAPDZ128rmk:
				opc = X86.VBLENDMPDZ128rmk;
			case X86.VMOVAPDZ256rmk:
				opc = X86.VBLENDMPDZ256rmk;
			case X86.VMOVAPDZrmk:
				opc = X86.VBLENDMPDZrmk;
			case X86.VMOVAPSZ128rmk:
				opc = X86.VBLENDMPSZ128rmk;
			case X86.VMOVAPSZ256rmk:
				opc = X86.VBLENDMPSZ256rmk;
			case X86.VMOVAPSZrmk:
				opc = X86.VBLENDMPSZrmk;
			case X86.VBROADCASTSDZ256rmk:
				opc = X86.VBLENDMPDZ256rmbk;
			case X86.VBROADCASTSDZrmk:
				opc = X86.VBLENDMPDZrmbk;
			case X86.VBROADCASTSSZ128rmk:
				opc = X86.VBLENDMPSZ128rmbk;
			case X86.VBROADCASTSSZ256rmk:
				opc = X86.VBLENDMPSZ256rmbk;
			case X86.VBROADCASTSSZrmk:
				opc = X86.VBLENDMPSZrmbk;
			case X86.VPBROADCASTDZ128rmk:
				opc = X86.VPBLENDMDZ128rmbk;
			case X86.VPBROADCASTDZ256rmk:
				opc = X86.VPBLENDMDZ256rmbk;
			case X86.VPBROADCASTDZrmk:
				opc = X86.VPBLENDMDZrmbk;
			case X86.VPBROADCASTQZ128rmk:
				opc = X86.VPBLENDMQZ128rmbk;
			case X86.VPBROADCASTQZ256rmk:
				opc = X86.VPBLENDMQZ256rmbk;
			case X86.VPBROADCASTQZrmk:
				opc = X86.VPBLENDMQZrmbk;
			default:
				Runtime.FatalError();
			}
			newMI = func.CreateInstr(opc, mi.mDebugLoc).Add(dest).Add(mi[2]).Add(src).Add(mi[3]).Add(mi[4]).Add(mi[5]).Add(mi[6]).Add(mi[7]);
			numRegOperands = 4;
		case X86.VMOVDQU8Z128rrk, X86.VMOVDQU8Z256rrk, X86.VMOVDQU8Zrrk, X86.VMOVDQU16Z128rrk, X86.VMOVDQU16Z256rrk, X86.VMOVDQU16Zrrk, X86.VMOVDQU32Z128rrk,
			X86.VMOVDQA32Z128rrk, X86.VMOVDQU32Z256rrk, X86.VMOVDQA32Z256rrk, X86.VMOVDQU32Zrrk, X86.VMOVDQA32Zrrk, X86.VMOVDQU64Z128rrk, X86.VMOVDQA64Z128rrk,
			X86.VMOVDQU64Z256rrk, X86.VMOVDQA64Z256rrk, X86.VMOVDQU64Zrrk, X86.VMOVDQA64Zrrk, X86.VMOVUPDZ128rrk, X86.VMOVAPDZ128rrk, X86.VMOVUPDZ256rrk,
			X86.VMOVAPDZ256rrk, X86.VMOVUPDZrrk, X86.VMOVAPDZrrk, X86.VMOVUPSZ128rrk, X86.VMOVAPSZ128rrk, X86.VMOVUPSZ256rrk, X86.VMOVAPSZ256rrk, X86.VMOVUPSZrrk,
			X86.VMOVAPSZrrk:
			var opc = 0;
			switch (miOpc)
			{
			case X86.VMOVDQU8Z128rrk:
				opc = X86.VPBLENDMBZ128rrk;
			case X86.VMOVDQU8Z256rrk:
				opc = X86.VPBLENDMBZ256rrk;
			case X86.VMOVDQU8Zrrk:
				opc = X86.VPBLENDMBZrrk;
			case X86.VMOVDQU16Z128rrk:
				opc = X86.VPBLENDMWZ128rrk;
			case X86.VMOVDQU16Z256rrk:
				opc = X86.VPBLENDMWZ256rrk;
			case X86.VMOVDQU16Zrrk:
				opc = X86.VPBLENDMWZrrk;
			case X86.VMOVDQU32Z128rrk:
				opc = X86.VPBLENDMDZ128rrk;
			case X86.VMOVDQU32Z256rrk:
				opc = X86.VPBLENDMDZ256rrk;
			case X86.VMOVDQU32Zrrk:
				opc = X86.VPBLENDMDZrrk;
			case X86.VMOVDQU64Z128rrk:
				opc = X86.VPBLENDMQZ128rrk;
			case X86.VMOVDQU64Z256rrk:
				opc = X86.VPBLENDMQZ256rrk;
			case X86.VMOVDQU64Zrrk:
				opc = X86.VPBLENDMQZrrk;
			case X86.VMOVUPDZ128rrk:
				opc = X86.VBLENDMPDZ128rrk;
			case X86.VMOVUPDZ256rrk:
				opc = X86.VBLENDMPDZ256rrk;
			case X86.VMOVUPDZrrk:
				opc = X86.VBLENDMPDZrrk;
			case X86.VMOVUPSZ128rrk:
				opc = X86.VBLENDMPSZ128rrk;
			case X86.VMOVUPSZ256rrk:
				opc = X86.VBLENDMPSZ256rrk;
			case X86.VMOVUPSZrrk:
				opc = X86.VBLENDMPSZrrk;
			case X86.VMOVDQA32Z128rrk:
				opc = X86.VPBLENDMDZ128rrk;
			case X86.VMOVDQA32Z256rrk:
				opc = X86.VPBLENDMDZ256rrk;
			case X86.VMOVDQA32Zrrk:
				opc = X86.VPBLENDMDZrrk;
			case X86.VMOVDQA64Z128rrk:
				opc = X86.VPBLENDMQZ128rrk;
			case X86.VMOVDQA64Z256rrk:
				opc = X86.VPBLENDMQZ256rrk;
			case X86.VMOVDQA64Zrrk:
				opc = X86.VPBLENDMQZrrk;
			case X86.VMOVAPDZ128rrk:
				opc = X86.VBLENDMPDZ128rrk;
			case X86.VMOVAPDZ256rrk:
				opc = X86.VBLENDMPDZ256rrk;
			case X86.VMOVAPDZrrk:
				opc = X86.VBLENDMPDZrrk;
			case X86.VMOVAPSZ128rrk:
				opc = X86.VBLENDMPSZ128rrk;
			case X86.VMOVAPSZ256rrk:
				opc = X86.VBLENDMPSZ256rrk;
			case X86.VMOVAPSZrrk:
				opc = X86.VBLENDMPSZrrk;
			default:
				Runtime.FatalError();
			}
			newMI = func.CreateInstr(opc, mi.mDebugLoc).Add(dest).Add(mi[2]).Add(src).Add(mi[3]);
			numRegOperands = 4;
		default:
			Runtime.FatalError();
		}
		if (newMI == null)
			return null;
		if (lv != null)
		{
			// Update live variables
			for (int i < numRegOperands)
			{
				let op = mi[i];
				if (op.IsReg && (op.IsDead || op.IsKill))
					lv.ReplaceKill(op.Reg, mi, newMI);
			}
		}
		let mbb = mi.mParent;
		mbb.Insert(newMI, mi);
		// Insert the new inst
		return newMI;
	}

	/// This determines which of three possible cases of a three source commute
	/// the source indexes correspond to taking into account any mask operands.
	/// All prevents commuting a passthru operand. Returns -1 if the commute isn't
	/// possible.
	/// Case 0 - Possible to commute the first and second operands.
	/// Case 1 - Possible to commute the first and third operands.
	/// Case 2 - Possible to commute the second and third operands.
	static int GetThreeSrcCommuteCase(uint64 tsFlags, int srcOpIdx1, int srcOpIdx2)
	{
		var srcOpIdx1;
		var srcOpIdx2;
		// Put the lowest index to SrcOpIdx1 to simplify the checks below.
		if (srcOpIdx1 > srcOpIdx2)
			Swap!(ref srcOpIdx1, ref srcOpIdx2);
		int op1 = 1;
		int op2 = 2;
		int op3 = 3;
		if (X86II.IsKMasked(tsFlags))
		{
			op2++;
			op3++;
		}
		if ((srcOpIdx1 == op1) && (srcOpIdx2 == op2))
			return 0;
		if ((srcOpIdx1 == op1) && (srcOpIdx2 == op3))
			return 1;
		if ((srcOpIdx1 == op2) && (srcOpIdx2 == op3))
			return 2;
		Runtime.FatalError("Unknown three src commute case.");
	}
}
