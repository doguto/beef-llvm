// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86MacroFusion.cpp and of the macro fusion in llvm/lib/Target/X86/MCTargetDesc/X86BaseInfo.h
using System;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

/// Which instructions decode to a single micro operation together with the conditional branch behind them.
static class X86MacroFusion
{
	public enum First
	{
		case Test, And, Cmp, AddSub, IncDec, Invalid;
	}

	public static First Classify(int opcode)
	{
		switch (opcode)
		{
		case X86.TEST16i16, X86.TEST16mr, X86.TEST16ri, X86.TEST16rr, X86.TEST32i32, X86.TEST32mr, X86.TEST32ri, X86.TEST32rr, X86.TEST64i32,
			X86.TEST64mr, X86.TEST64ri32, X86.TEST64rr, X86.TEST8i8, X86.TEST8mr, X86.TEST8ri, X86.TEST8rr: return .Test;
		case X86.AND16i16, X86.AND16ri, X86.AND16ri8, X86.AND16rm, X86.AND16rr, X86.AND32i32, X86.AND32ri, X86.AND32ri8, X86.AND32rm, X86.AND32rr,
			X86.AND64i32, X86.AND64ri32, X86.AND64ri8, X86.AND64rm, X86.AND64rr, X86.AND8i8, X86.AND8ri, X86.AND8ri8, X86.AND8rm, X86.AND8rr: return .And;
		case X86.CMP16i16, X86.CMP16mr, X86.CMP16ri, X86.CMP16ri8, X86.CMP16rm, X86.CMP16rr, X86.CMP32i32, X86.CMP32mr, X86.CMP32ri, X86.CMP32ri8,
			X86.CMP32rm, X86.CMP32rr, X86.CMP64i32, X86.CMP64mr, X86.CMP64ri32, X86.CMP64ri8, X86.CMP64rm, X86.CMP64rr, X86.CMP8i8, X86.CMP8mr,
			X86.CMP8ri, X86.CMP8ri8, X86.CMP8rm, X86.CMP8rr: return .Cmp;
		case X86.ADD16i16, X86.ADD16ri, X86.ADD16ri8, X86.ADD16rm, X86.ADD16rr, X86.ADD32i32, X86.ADD32ri, X86.ADD32ri8, X86.ADD32rm, X86.ADD32rr,
			X86.ADD64i32, X86.ADD64ri32, X86.ADD64ri8, X86.ADD64rm, X86.ADD64rr, X86.ADD8i8, X86.ADD8ri, X86.ADD8ri8, X86.ADD8rm, X86.ADD8rr,
			X86.SUB16i16, X86.SUB16ri, X86.SUB16ri8, X86.SUB16rm, X86.SUB16rr, X86.SUB32i32, X86.SUB32ri, X86.SUB32ri8, X86.SUB32rm, X86.SUB32rr,
			X86.SUB64i32, X86.SUB64ri32, X86.SUB64ri8, X86.SUB64rm, X86.SUB64rr, X86.SUB8i8, X86.SUB8ri, X86.SUB8ri8, X86.SUB8rm, X86.SUB8rr: return .AddSub;
		case X86.INC16r, X86.INC16r_alt, X86.INC32r, X86.INC32r_alt, X86.INC64r, X86.INC8r, X86.DEC16r, X86.DEC16r_alt, X86.DEC32r, X86.DEC32r_alt,
			X86.DEC64r, X86.DEC8r: return .IncDec;
		default: return .Invalid;
		}
	}

	public static bool CanFuse(X86Subtarget subtarget, MachineInstr first, MachineInstr branch)
	{
		if (!subtarget.HasBranchFusion && !subtarget.HasMacroFusion)
			return false;
		let condition = X86InstrInfo.GetBranchCondition(branch);
		switch (condition)
		{
		case X86.COND_E, X86.COND_NE, X86.COND_L, X86.COND_LE, X86.COND_G, X86.COND_GE:
		case X86.COND_B, X86.COND_BE, X86.COND_A, X86.COND_AE:
		case X86.COND_S, X86.COND_NS, X86.COND_P, X86.COND_NP, X86.COND_O, X86.COND_NO:
		default: return false;
		}
		if (first == null)
			return true;
		let kind = Classify(first.Opcode);
		if (subtarget.HasBranchFusion)
			return (kind == .Cmp) || (kind == .Test);
		return AreFused(kind, condition);
	}

	/// condition is that of the branch.
	public static bool AreFused(First kind, int condition)
	{
		bool isUnsigned = false, isSigned = false;
		switch (condition)
		{
		case X86.COND_E, X86.COND_NE, X86.COND_L, X86.COND_LE, X86.COND_G, X86.COND_GE: isSigned = true;
		case X86.COND_B, X86.COND_BE, X86.COND_A, X86.COND_AE: isUnsigned = true;
		default:
		}
		switch (kind)
		{
		case .Test, .And: return true;
		case .Cmp, .AddSub: return isUnsigned || isSigned;
		case .IncDec: return isSigned;
		case .Invalid: return false;
		}
	}
}
