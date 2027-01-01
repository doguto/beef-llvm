// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ExpandPseudo.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Replaces the pseudo instructions that are still there after the frame has been laid out: returns and tail calls, spills of mask pairs, the tile
/// instructions, and instructions that need a register saved around them.
static class X86ExpandPseudo
{
	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		for (var inst = func.FirstBlock?.mFirst; inst != null; inst = inst.mNext)
		{
			if (inst.Opcode == X86.VASTART_SAVE_XMM_REGS)
			{
				ExpandVAStart(func, inst);
				break;
			}
		}
		for (let block in func.Blocks)
		{
			MachineInstr next = null;
			for (var inst = block.mFirst; inst != null; inst = next)
			{
				next = inst.NextBundle;
				Expand(func, block, inst);
			}
		}
	}

	/// Stores the vector registers with variable arguments if there are any, which al says.
	static void ExpandVAStart(MachineFunction func, MachineInstr inst)
	{
		let features = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		let block = inst.mParent;
		let live = scope LivePhysRegs(func.mRegisterInfo);
		live.AddLiveIns(block);
		let clobbers = scope List<(MCRegister register, MachineOperand* operand)>();
		for (var before = block.mFirst; before != inst; before = before.NextBundle)
			live.StepForward(before, clobbers);

		let next = block.mNext;
		let stores = func.CreateBlock(block.mSource);
		let rest = func.CreateBlock(block.mSource);
		func.InsertBlock(stores, next);
		func.InsertBlock(rest, next);
		rest.Splice(null, block, inst.NextBundle, null);
		rest.TransferSuccessorsAndUpdatePHIs(block);

		let offset = inst[4].Imm + inst[6].Imm;
		for (int i = 7; i < inst.NumOperands - 1; i++)
		{
			let store = func.Build(stores, null, features.HasAVX ? X86.VMOVAPSmr : X86.MOVAPSmr, inst.mDebugLoc);
			for (int part < X86.AddrNumOperands)
			{
				if (part == X86.AddrDisp)
					store.Imm(offset + (i - 7) * 16);
				else
					store.Add(inst[part + 1]);
			}
			store.Use(inst[i].Reg);
		}
		block.AddSuccessor(stores);
		stores.AddSuccessor(rest);
		if (!features.IsCallingConvWin64(func.mSource.mCallingConv))
		{
			func.Build(block, null, X86.TEST8rr, inst.mDebugLoc).Use(inst[0].Reg).Use(inst[0].Reg);
			func.Build(block, null, X86.JCC_1, inst.mDebugLoc).Block(rest).Imm(X86.COND_E);
			block.AddSuccessor(rest);
		}
		live.AddToLiveIns(stores);
		live.AddToLiveIns(rest);
		inst.Erase();
	}

	static void Expand(MachineFunction func, MachineBasicBlock block, MachineInstr inst)
	{
		let features = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		let instrInfo = func.mInstrInfo;
		let loc = inst.mDebugLoc;
		let hasEGPR = features.HasEGPR;
		let lowering = (X86FrameLowering)func.mFrameLowering;
		let is64Bit = lowering.mIs64Bit;
		switch (inst.Opcode)
		{
		case X86.TCRETURNdi, X86.TCRETURNdicc, X86.TCRETURNri, X86.TCRETURN_HIPE32ri, X86.TCRETURNmi, X86.TCRETURNdi64, X86.TCRETURNdi64cc, X86.TCRETURNri64, X86.TCRETURNri64_ImpCall, X86.TCRETURNmi64,
			X86.TCRETURN_WIN64ri, X86.TCRETURN_WINmi64:
			ExpandTailCall(func, block, inst);
		case X86.EH_RETURN, X86.EH_RETURN64:
			// The register holds the new stack pointer.
			func.Build(block, inst, lowering.Adapt(X86.MOV64rr), loc).Def(lowering.mStackPointer).Use(inst[0].Reg);
		case X86.IRET:
			X86FrameBuilder((.)func.mFrameLowering, block, inst, loc).Update(inst[0].Imm, true);
			func.Build(block, inst, !is64Bit ? X86.IRET32 : (features.HasUINTR && (func.TargetMachine.mCodeModel != .Kernel)) ? X86.UIRET : X86.IRET64, loc);
			inst.Erase();
		case X86.RET:
			let popped = inst[0].Imm;
			MachineInstr result;
			if (popped == 0)
				result = func.Build(block, inst, is64Bit ? X86.RET64 : X86.RET32, loc);
			else if ((uint64)popped <= uint16.MaxValue)
				result = func.Build(block, inst, is64Bit ? X86.RETI64 : X86.RETI32, loc).Imm(popped);
			else
			{
				// The return cannot remove that much from the stack, so we must do it manually.
				Runtime.Assert(!is64Bit, "shouldn't need to do this for x86_64 targets!");
				func.Build(block, inst, X86.POP32r, loc).Def(X86.ECX);
				X86FrameBuilder(lowering, block, inst, loc).Update(popped, true);
				func.Build(block, inst, X86.PUSH32r, loc).Use(X86.ECX);
				result = func.Build(block, inst, X86.RET32, loc);
			}
			for (int i = 1; i < inst.NumOperands; i++)
				result.Add(inst[i]);
			inst.Erase();
		case X86.LCMPXCHG16B_SAVE_RBX:
			// rbx is the base pointer, which an earlier copy has saved.
			let saved = inst[7].Reg.Physical;
			instrInfo.CopyPhysReg(block, inst, loc, X86.RBX, inst[6].Reg.Physical, false);
			let exchange = func.Build(block, inst, X86.LCMPXCHG16B, loc);
			switch (inst[1].IsReg ? inst[1].Reg : Register.None)
			{
			case X86.RBX: exchange.Use(saved);
			case X86.EBX: exchange.Use(func.mRegisterInfo.GetSubReg(saved, X86.sub_32bit));
			default: exchange.Add(inst[1]);
			}
			for (int i = 2; i < 1 + X86.AddrNumOperands; i++)
				exchange.Add(inst[i]);
			instrInfo.CopyPhysReg(block, inst, loc, X86.RBX, saved, true);
			inst.Erase();
		case X86.MWAITX_SAVE_RBX:
			instrInfo.CopyPhysReg(block, inst, loc, X86.EBX, inst[1].Reg.Physical, inst[1].IsKill);
			func.Build(block, inst, X86.MWAITXrrr, loc);
			instrInfo.CopyPhysReg(block, inst, loc, X86.RBX, inst[2].Reg.Physical, true);
			inst.Erase();
		case X86.MASKPAIR16LOAD: ExpandMaskPair(func, block, inst, true, hasEGPR ? X86.KMOVWkm_EVEX : X86.KMOVWkm);
		case X86.MASKPAIR16STORE: ExpandMaskPair(func, block, inst, false, hasEGPR ? X86.KMOVWmk_EVEX : X86.KMOVWmk);
		case X86.CALL64r_ImpCall: inst.mDesc = instrInfo.Get(X86.CALL64r);

		// The shapes of tiles have been configured already.
		case X86.PLDTILECFGV: inst.mDesc = instrInfo.Get(hasEGPR ? X86.LDTILECFG_EVEX : X86.LDTILECFG);
		case X86.PTILELOADDV: RemoveShape(inst, 1, 2, hasEGPR ? X86.TILELOADD_EVEX : X86.TILELOADD);
		case X86.PTILELOADDT1V: RemoveShape(inst, 1, 2, hasEGPR ? X86.TILELOADDT1_EVEX : X86.TILELOADDT1);
		case X86.PTILELOADDRSV: RemoveShape(inst, 1, 2, hasEGPR ? X86.TILELOADDRS_EVEX : X86.TILELOADDRS);
		case X86.PTILELOADDRST1V: RemoveShape(inst, 1, 2, hasEGPR ? X86.TILELOADDRST1_EVEX : X86.TILELOADDRST1);
		case X86.PTCVTROWD2PSrreV: RemoveShape(inst, 1, 2, X86.TCVTROWD2PSrte);
		case X86.PTCVTROWD2PSrriV: RemoveShape(inst, 1, 2, X86.TCVTROWD2PSrti);
		case X86.PTCVTROWPS2BF16HrreV: RemoveShape(inst, 1, 2, X86.TCVTROWPS2BF16Hrte);
		case X86.PTCVTROWPS2BF16HrriV: RemoveShape(inst, 1, 2, X86.TCVTROWPS2BF16Hrti);
		case X86.PTCVTROWPS2BF16LrreV: RemoveShape(inst, 1, 2, X86.TCVTROWPS2BF16Lrte);
		case X86.PTCVTROWPS2BF16LrriV: RemoveShape(inst, 1, 2, X86.TCVTROWPS2BF16Lrti);
		case X86.PTCVTROWPS2PHHrreV: RemoveShape(inst, 1, 2, X86.TCVTROWPS2PHHrte);
		case X86.PTCVTROWPS2PHHrriV: RemoveShape(inst, 1, 2, X86.TCVTROWPS2PHHrti);
		case X86.PTCVTROWPS2PHLrreV: RemoveShape(inst, 1, 2, X86.TCVTROWPS2PHLrte);
		case X86.PTCVTROWPS2PHLrriV: RemoveShape(inst, 1, 2, X86.TCVTROWPS2PHLrti);
		case X86.PTILEMOVROWrreV: RemoveShape(inst, 1, 2, X86.TILEMOVROWrte);
		case X86.PTILEMOVROWrriV: RemoveShape(inst, 1, 2, X86.TILEMOVROWrti);
		case X86.PTILESTOREDV: RemoveShape(inst, 0, 2, hasEGPR ? X86.TILESTORED_EVEX : X86.TILESTORED);
		case X86.PTILEZEROV: RemoveShape(inst, 1, 2, X86.TILEZERO);
		case X86.PTCMMIMFP16PSV: ExpandTileProduct(inst, X86.TCMMIMFP16PS);
		case X86.PTCMMRLFP16PSV: ExpandTileProduct(inst, X86.TCMMRLFP16PS);
		case X86.PTDPBSSDV: ExpandTileProduct(inst, X86.TDPBSSD);
		case X86.PTDPBSUDV: ExpandTileProduct(inst, X86.TDPBSUD);
		case X86.PTDPBUSDV: ExpandTileProduct(inst, X86.TDPBUSD);
		case X86.PTDPBUUDV: ExpandTileProduct(inst, X86.TDPBUUD);
		case X86.PTDPBF16PSV: ExpandTileProduct(inst, X86.TDPBF16PS);
		case X86.PTDPFP16PSV: ExpandTileProduct(inst, X86.TDPFP16PS);
		case X86.PTMMULTF32PSV: ExpandTileProduct(inst, X86.TMMULTF32PS);
		case X86.PTDPBF8PSV: ExpandTileProduct(inst, X86.TDPBF8PS);
		case X86.PTDPBHF8PSV: ExpandTileProduct(inst, X86.TDPBHF8PS);
		case X86.PTDPHBF8PSV: ExpandTileProduct(inst, X86.TDPHBF8PS);
		case X86.PTDPHF8PSV: ExpandTileProduct(inst, X86.TDPHF8PS);

		case X86.ADD32mi_ND: SplitLongInstr(func, inst, X86.ADD32ri, X86.MOV32rm);
		case X86.SUB32mi_ND: SplitLongInstr(func, inst, X86.SUB32ri, X86.MOV32rm);
		case X86.AND32mi_ND: SplitLongInstr(func, inst, X86.AND32ri, X86.MOV32rm);
		case X86.OR32mi_ND: SplitLongInstr(func, inst, X86.OR32ri, X86.MOV32rm);
		case X86.XOR32mi_ND: SplitLongInstr(func, inst, X86.XOR32ri, X86.MOV32rm);
		case X86.ADC32mi_ND: SplitLongInstr(func, inst, X86.ADC32ri, X86.MOV32rm);
		case X86.SBB32mi_ND: SplitLongInstr(func, inst, X86.SBB32ri, X86.MOV32rm);
		case X86.ADD64mi32_ND: SplitLongInstr(func, inst, X86.ADD64ri32, X86.MOV64rm);
		case X86.SUB64mi32_ND: SplitLongInstr(func, inst, X86.SUB64ri32, X86.MOV64rm);
		case X86.AND64mi32_ND: SplitLongInstr(func, inst, X86.AND64ri32, X86.MOV64rm);
		case X86.OR64mi32_ND: SplitLongInstr(func, inst, X86.OR64ri32, X86.MOV64rm);
		case X86.XOR64mi32_ND: SplitLongInstr(func, inst, X86.XOR64ri32, X86.MOV64rm);
		case X86.ADC64mi32_ND: SplitLongInstr(func, inst, X86.ADC64ri32, X86.MOV64rm);
		case X86.SBB64mi32_ND: SplitLongInstr(func, inst, X86.SBB64ri32, X86.MOV64rm);

		case TargetOpcode.ICALL_BRANCH_FUNNEL, X86.CALL64pcrel32_RVMARKER, X86.CALL64r_RVMARKER, X86.CALL64m_RVMARKER:
			CodeGenError.Fatal(scope $"the pseudo instruction {instrInfo.GetName(inst.Opcode)} is not supported yet");
		}
	}

	static void ExpandTailCall(MachineFunction func, MachineBasicBlock block, MachineInstr inst)
	{
		let isMemory = (inst.Opcode == X86.TCRETURNmi64) || (inst.Opcode == X86.TCRETURNmi) || (inst.Opcode == X86.TCRETURN_WINmi64);
		// Indirect jumps out of functions have a REX prefix there, but direct ones have not.
		let subtarget = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		let needsREX = subtarget.IsTargetWin64 || subtarget.IsTargetUEFI64;
		// The caller's arguments took less or more space than those of the callee.
		var adjustment = inst[isMemory ? X86.AddrNumOperands : 1].Imm - ((X86MachineFunctionInfo)func.mInfo).mTailCallReturnAddressDelta;
		var builder = X86FrameBuilder((.)func.mFrameLowering, block, inst, inst.mDebugLoc);
		if (adjustment != 0)
		{
			adjustment = builder.Merge(adjustment, 1, true);
			builder.Update(adjustment, true);
		}
		MachineInstr call;
		switch (inst.Opcode)
		{
		case X86.TCRETURNmi, X86.TCRETURNmi64, X86.TCRETURN_WINmi64:
			call = builder.Build((inst.Opcode == X86.TCRETURNmi) ? X86.TAILJMPm : needsREX ? X86.TAILJMPm64_REX : X86.TAILJMPm64);
			for (int i < X86.AddrNumOperands)
				call.Add(inst[i]);
		case X86.TCRETURNdi: call = builder.Build(X86.TAILJMPd).Add(inst[0]);
		case X86.TCRETURNdicc: call = builder.Build(X86.TAILJMPd_CC).Add(inst[0]).Imm(inst[2].Imm);
		case X86.TCRETURNdi64: call = builder.Build(X86.TAILJMPd64).Add(inst[0]);
		case X86.TCRETURNdi64cc: call = builder.Build(X86.TAILJMPd64_CC).Add(inst[0]).Imm(inst[2].Imm);
		default:
			inst[0].IsKill = true;
			call = builder.Build(((inst.Opcode == X86.TCRETURNri) || (inst.Opcode == X86.TCRETURN_HIPE32ri)) ? X86.TAILJMPr : needsREX ? X86.TAILJMPr64_REX : X86.TAILJMPr64).Add(inst[0]);
		}
		call.CopyImplicitOperands(inst);
		call.CFIType = inst.CFIType;
		if (inst.IsCandidateForAdditionalCallInfo())
			func.MoveCallSite(inst, call);
		inst.Erase();
	}

	/// A pair of mask registers needs two instructions.
	static void ExpandMaskPair(MachineFunction func, MachineBasicBlock block, MachineInstr inst, bool isLoad, int opcode)
	{
		let address = isLoad ? 1 : 0;
		let pair = inst[isLoad ? 0 : X86.AddrNumOperands];
		for (int half < 2)
		{
			let register = func.mRegisterInfo.GetSubReg(pair.Reg.Physical, (half == 0) ? X86.sub_mask_0 : X86.sub_mask_1);
			let part = func.Build(block, inst, opcode, inst.mDebugLoc);
			if (isLoad)
				part.Def(register, pair.IsDead ? .Dead : .None);
			for (int i < X86.AddrNumOperands)
			{
				if (i == X86.AddrDisp)
					part.Imm(inst[address + i].Imm + 2 * half);
				else
					part.Add(inst[address + i]);
			}
			if (!isLoad)
				part.Use(register, pair.IsKill ? .Kill : .None);
			part.With(func.CreateMemOperand(inst.MemOperands[0], 2 * half, .Scalar(16)), func);
		}
		inst.Erase();
	}

	static void RemoveShape(MachineInstr inst, int first, int count, int opcode)
	{
		for (int i = first + count - 1; i >= first; i--)
			inst.RemoveOperand(i);
		inst.mDesc = inst.Func.mInstrInfo.Get(opcode);
	}

	/// A product that is added to the destination.
	static void ExpandTileProduct(MachineInstr inst, int opcode)
	{
		inst.UntieOperand(4);
		RemoveShape(inst, 1, 3, opcode);
		inst.TieOperands(0, 1);
	}

	/// An instruction with a new destination, an address and an immediate can be longer than the 15 bytes that are allowed. Then a load has to do a part.
	static void SplitLongInstr(MachineFunction func, MachineInstr inst, int opcode, int loadOpcode)
	{
		let immediate = inst[inst.NumExplicitOperands - 1];
		if (immediate.IsImm && ((int8)immediate.Imm == immediate.Imm))
			return;
		let address = X86II.GetMemoryOperandNo(inst.mDesc.mTSFlags) + X86II.GetOperandBias(inst.mDesc);
		let baseReg = inst[address + X86.AddrBaseReg].Reg;
		let indexReg = inst[address + X86.AddrIndexReg].Reg;
		let displacement = ref inst[address + X86.AddrDisp];
		if (baseReg.IsValid && displacement.IsImm && ((int8)displacement.Imm == displacement.Imm))
			return;
		let addresses32 = func.mRegisterInfo.GetRegClass(X86RegClass.GR32);
		int count = inst[address + X86.AddrSegmentReg].Reg.IsValid ? 1 : 0;
		if (X86II.NeedSIB((.)baseReg.mID, (.)indexReg.mID, true))
			count++;
		if ((baseReg.IsValid && addresses32.Contains(baseReg.Physical)) || (indexReg.IsValid && addresses32.Contains(indexReg.Physical)))
			count++;
		if (count < 2)
			return;
		let dest = inst[0].Reg;
		func.Build(inst.mParent, inst.NextBundle, opcode, inst.mDebugLoc).Def(dest).Use(dest).Add(immediate);
		for (int i = inst.NumOperands - inst.NumExplicitOperands + 1; i > 0; i--)
			inst.RemoveOperand(inst.NumOperands - 1);
		inst.mDesc = func.mInstrInfo.Get(loadOpcode);
	}
}
