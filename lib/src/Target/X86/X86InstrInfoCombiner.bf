// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86InstrInfo.cpp (the part for the machine combiner)
using System;
using System.Collections;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

extension X86InstrInfo
{
	/// Splits a dot product that adds to its first operand into a multiplication and an addition.
	const MachineCombinerPattern cDotProduct = .FirstTarget;

	static readonly HashSet<int> sAssociative = new .() ~ delete _;
	/// Those that need flags for floating point.
	static readonly HashSet<int> sAssociativeFloat = new .() ~ delete _;

	static this()
	{
		for (let opcode in uint16[?](
			X86.ADD8rr, X86.ADD8rr_ND, X86.ADD16rr, X86.ADD16rr_ND, X86.ADD32rr, X86.ADD32rr_ND, X86.ADD64rr, X86.ADD64rr_ND, X86.AND8rr, X86.AND8rr_ND, X86.AND16rr,
			X86.AND16rr_ND, X86.AND32rr, X86.AND32rr_ND, X86.AND64rr, X86.AND64rr_ND, X86.OR8rr, X86.OR8rr_ND, X86.OR16rr, X86.OR16rr_ND, X86.OR32rr, X86.OR32rr_ND,
			X86.OR64rr, X86.OR64rr_ND, X86.XOR8rr, X86.XOR8rr_ND, X86.XOR16rr, X86.XOR16rr_ND, X86.XOR32rr, X86.XOR32rr_ND, X86.XOR64rr, X86.XOR64rr_ND, X86.IMUL16rr,
			X86.IMUL16rr_ND, X86.IMUL32rr, X86.IMUL32rr_ND, X86.IMUL64rr, X86.IMUL64rr_ND, X86.PANDrr, X86.PORrr, X86.PXORrr, X86.ANDPDrr, X86.ANDPSrr, X86.ORPDrr,
			X86.ORPSrr, X86.XORPDrr, X86.XORPSrr, X86.PADDBrr, X86.PADDWrr, X86.PADDDrr, X86.PADDQrr, X86.PMULLWrr, X86.PMULLDrr, X86.PMAXSBrr, X86.PMAXSDrr,
			X86.PMAXSWrr, X86.PMAXUBrr, X86.PMAXUDrr, X86.PMAXUWrr, X86.PMINSBrr, X86.PMINSDrr, X86.PMINSWrr, X86.PMINUBrr, X86.PMINUDrr, X86.PMINUWrr, X86.VPANDrr,
			X86.VPANDYrr, X86.VPANDDZ128rr, X86.VPANDDZ256rr, X86.VPANDDZrr, X86.VPANDQZ128rr, X86.VPANDQZ256rr, X86.VPANDQZrr, X86.VPORrr, X86.VPORYrr,
			X86.VPORDZ128rr, X86.VPORDZ256rr, X86.VPORDZrr, X86.VPORQZ128rr, X86.VPORQZ256rr, X86.VPORQZrr, X86.VPXORrr, X86.VPXORYrr, X86.VPXORDZ128rr,
			X86.VPXORDZ256rr, X86.VPXORDZrr, X86.VPXORQZ128rr, X86.VPXORQZ256rr, X86.VPXORQZrr, X86.VANDPDrr, X86.VANDPSrr, X86.VANDPDYrr, X86.VANDPSYrr,
			X86.VANDPDZ128rr, X86.VANDPSZ128rr, X86.VANDPDZ256rr, X86.VANDPSZ256rr, X86.VANDPDZrr, X86.VANDPSZrr, X86.VORPDrr, X86.VORPSrr, X86.VORPDYrr, X86.VORPSYrr,
			X86.VORPDZ128rr, X86.VORPSZ128rr, X86.VORPDZ256rr, X86.VORPSZ256rr, X86.VORPDZrr, X86.VORPSZrr, X86.VXORPDrr, X86.VXORPSrr, X86.VXORPDYrr, X86.VXORPSYrr,
			X86.VXORPDZ128rr, X86.VXORPSZ128rr, X86.VXORPDZ256rr, X86.VXORPSZ256rr, X86.VXORPDZrr, X86.VXORPSZrr, X86.KADDBkk, X86.KADDWkk, X86.KADDDkk, X86.KADDQkk,
			X86.KANDBkk, X86.KANDWkk, X86.KANDDkk, X86.KANDQkk, X86.KORBkk, X86.KORWkk, X86.KORDkk, X86.KORQkk, X86.KXORBkk, X86.KXORWkk, X86.KXORDkk, X86.KXORQkk,
			X86.VPADDBrr, X86.VPADDWrr, X86.VPADDDrr, X86.VPADDQrr, X86.VPADDBYrr, X86.VPADDWYrr, X86.VPADDDYrr, X86.VPADDQYrr, X86.VPADDBZ128rr, X86.VPADDWZ128rr,
			X86.VPADDDZ128rr, X86.VPADDQZ128rr, X86.VPADDBZ256rr, X86.VPADDWZ256rr, X86.VPADDDZ256rr, X86.VPADDQZ256rr, X86.VPADDBZrr, X86.VPADDWZrr, X86.VPADDDZrr,
			X86.VPADDQZrr, X86.VPMULLWrr, X86.VPMULLWYrr, X86.VPMULLWZ128rr, X86.VPMULLWZ256rr, X86.VPMULLWZrr, X86.VPMULLDrr, X86.VPMULLDYrr, X86.VPMULLDZ128rr,
			X86.VPMULLDZ256rr, X86.VPMULLDZrr, X86.VPMULLQZ128rr, X86.VPMULLQZ256rr, X86.VPMULLQZrr, X86.VPMAXSBrr, X86.VPMAXSBYrr, X86.VPMAXSBZ128rr,
			X86.VPMAXSBZ256rr, X86.VPMAXSBZrr, X86.VPMAXSDrr, X86.VPMAXSDYrr, X86.VPMAXSDZ128rr, X86.VPMAXSDZ256rr, X86.VPMAXSDZrr, X86.VPMAXSQZ128rr,
			X86.VPMAXSQZ256rr, X86.VPMAXSQZrr, X86.VPMAXSWrr, X86.VPMAXSWYrr, X86.VPMAXSWZ128rr, X86.VPMAXSWZ256rr, X86.VPMAXSWZrr, X86.VPMAXUBrr, X86.VPMAXUBYrr,
			X86.VPMAXUBZ128rr, X86.VPMAXUBZ256rr, X86.VPMAXUBZrr, X86.VPMAXUDrr, X86.VPMAXUDYrr, X86.VPMAXUDZ128rr, X86.VPMAXUDZ256rr, X86.VPMAXUDZrr,
			X86.VPMAXUQZ128rr, X86.VPMAXUQZ256rr, X86.VPMAXUQZrr, X86.VPMAXUWrr, X86.VPMAXUWYrr, X86.VPMAXUWZ128rr, X86.VPMAXUWZ256rr, X86.VPMAXUWZrr, X86.VPMINSBrr,
			X86.VPMINSBYrr, X86.VPMINSBZ128rr, X86.VPMINSBZ256rr, X86.VPMINSBZrr, X86.VPMINSDrr, X86.VPMINSDYrr, X86.VPMINSDZ128rr, X86.VPMINSDZ256rr, X86.VPMINSDZrr,
			X86.VPMINSQZ128rr, X86.VPMINSQZ256rr, X86.VPMINSQZrr, X86.VPMINSWrr, X86.VPMINSWYrr, X86.VPMINSWZ128rr, X86.VPMINSWZ256rr, X86.VPMINSWZrr, X86.VPMINUBrr,
			X86.VPMINUBYrr, X86.VPMINUBZ128rr, X86.VPMINUBZ256rr, X86.VPMINUBZrr, X86.VPMINUDrr, X86.VPMINUDYrr, X86.VPMINUDZ128rr, X86.VPMINUDZ256rr, X86.VPMINUDZrr,
			X86.VPMINUQZ128rr, X86.VPMINUQZ256rr, X86.VPMINUQZrr, X86.VPMINUWrr, X86.VPMINUWYrr, X86.VPMINUWZ128rr, X86.VPMINUWZ256rr, X86.VPMINUWZrr, X86.MAXCPDrr,
			X86.MAXCPSrr, X86.MAXCSDrr, X86.MAXCSSrr, X86.MINCPDrr, X86.MINCPSrr, X86.MINCSDrr, X86.MINCSSrr, X86.VMAXCPDrr, X86.VMAXCPSrr, X86.VMAXCPDYrr,
			X86.VMAXCPSYrr, X86.VMAXCPDZ128rr, X86.VMAXCPSZ128rr, X86.VMAXCPDZ256rr, X86.VMAXCPSZ256rr, X86.VMAXCPDZrr, X86.VMAXCPSZrr, X86.VMAXCSDrr, X86.VMAXCSSrr,
			X86.VMAXCSDZrr, X86.VMAXCSSZrr, X86.VMINCPDrr, X86.VMINCPSrr, X86.VMINCPDYrr, X86.VMINCPSYrr, X86.VMINCPDZ128rr, X86.VMINCPSZ128rr, X86.VMINCPDZ256rr,
			X86.VMINCPSZ256rr, X86.VMINCPDZrr, X86.VMINCPSZrr, X86.VMINCSDrr, X86.VMINCSSrr, X86.VMINCSDZrr, X86.VMINCSSZrr, X86.VMAXCPHZ128rr, X86.VMAXCPHZ256rr,
			X86.VMAXCPHZrr, X86.VMAXCSHZrr, X86.VMINCPHZ128rr, X86.VMINCPHZ256rr, X86.VMINCPHZrr, X86.VMINCSHZrr))
			sAssociative.Add(opcode);
		for (let opcode in uint16[?](
			X86.ADDPDrr, X86.ADDPSrr, X86.ADDSDrr, X86.ADDSSrr, X86.MULPDrr, X86.MULPSrr, X86.MULSDrr, X86.MULSSrr, X86.VADDPDrr, X86.VADDPSrr, X86.VADDPDYrr,
			X86.VADDPSYrr, X86.VADDPDZ128rr, X86.VADDPSZ128rr, X86.VADDPDZ256rr, X86.VADDPSZ256rr, X86.VADDPDZrr, X86.VADDPSZrr, X86.VADDSDrr, X86.VADDSSrr,
			X86.VADDSDZrr, X86.VADDSSZrr, X86.VMULPDrr, X86.VMULPSrr, X86.VMULPDYrr, X86.VMULPSYrr, X86.VMULPDZ128rr, X86.VMULPSZ128rr, X86.VMULPDZ256rr,
			X86.VMULPSZ256rr, X86.VMULPDZrr, X86.VMULPSZrr, X86.VMULSDrr, X86.VMULSSrr, X86.VMULSDZrr, X86.VMULSSZrr, X86.VADDPHZ128rr, X86.VADDPHZ256rr,
			X86.VADDPHZrr, X86.VADDSHZrr, X86.VMULPHZ128rr, X86.VMULPHZ256rr, X86.VMULPHZrr, X86.VMULSHZrr))
			sAssociativeFloat.Add(opcode);
	}

	public override bool UsesMachineCombiner => true;

	public override bool IsAssociativeAndCommutative(MachineInstr inst) => sAssociative.Contains(inst.Opcode) ||
		(sAssociativeFloat.Contains(inst.Opcode) && inst.HasFlag(.FmReassoc) && inst.HasFlag(.FmNsz));

	public override bool HasReassociableOperands(MachineInstr inst, MachineBasicBlock block)
	{
		// The flags would be other ones.
		let flags = inst.FindDef(X86.EFLAGS, null);
		return ((flags < 0) || inst[flags].IsDead) && base.HasReassociableOperands(inst, block);
	}

	public override void GetCombinerPatterns(MachineInstr root, List<MachineCombinerPattern> patterns)
	{
		let features = ((X86CodeGenSubtarget)root.Func.mSubtarget).mFeatures;
		switch (root.Opcode)
		{
		case X86.VPDPWSSDrr, X86.VPDPWSSDrm, X86.VPDPWSSDYrr, X86.VPDPWSSDYrm:
			if (!features.HasFastDPWSSD)
			{
				patterns.Add(cDotProduct);
				return;
			}
		case X86.VPDPWSSDZ128rr, X86.VPDPWSSDZ128rm, X86.VPDPWSSDZ256rr, X86.VPDPWSSDZ256rm, X86.VPDPWSSDZrr, X86.VPDPWSSDZrm:
			if (features.HasBWI && !features.HasFastDPWSSD)
			{
				patterns.Add(cDotProduct);
				return;
			}
		}
		base.GetCombinerPatterns(root, patterns);
	}

	static (int mMultiply, int mAdd) SplitDotProduct(int opcode)
	{
		switch (opcode)
		{
		case X86.VPDPWSSDrr: return (X86.VPMADDWDrr, X86.VPADDDrr);
		case X86.VPDPWSSDrm: return (X86.VPMADDWDrm, X86.VPADDDrr);
		case X86.VPDPWSSDYrr: return (X86.VPMADDWDYrr, X86.VPADDDYrr);
		case X86.VPDPWSSDYrm: return (X86.VPMADDWDYrm, X86.VPADDDYrr);
		case X86.VPDPWSSDZ128rr: return (X86.VPMADDWDZ128rr, X86.VPADDDZ128rr);
		case X86.VPDPWSSDZ128rm: return (X86.VPMADDWDZ128rm, X86.VPADDDZ128rr);
		case X86.VPDPWSSDZ256rr: return (X86.VPMADDWDZ256rr, X86.VPADDDZ256rr);
		case X86.VPDPWSSDZ256rm: return (X86.VPMADDWDZ256rm, X86.VPADDDZ256rr);
		case X86.VPDPWSSDZrr: return (X86.VPMADDWDZrr, X86.VPADDDZrr);
		default: return (X86.VPMADDWDZrm, X86.VPADDDZrr);
		}
	}

	public override void GenerateAlternative(MachineInstr root, MachineCombinerPattern pattern, List<MachineInstr> added, List<MachineInstr> removed)
	{
		if (pattern != cDotProduct)
		{
			base.GenerateAlternative(root, pattern, added, removed);
			return;
		}
		let regInfo = root.Func.mRegInfo;
		let (multiply, add) = SplitDotProduct(root.Opcode);
		let product = regInfo.CreateVirtual(regInfo.GetClass(root[0].Reg));
		let first = root.Clone();
		first.mDesc = Get(multiply);
		first.UntieOperand(1);
		first.RemoveOperand(1);
		first[0].Reg = product;
		added.Add(first);
		added.Add(new MachineInstr(Get(add), true, root.mDebugLoc).Def(root[0].Reg).Reg(root[1].Reg, root[1].IsKill ? .Kill : .None).Reg(product, .Kill));
		removed.Add(root);
	}
}
