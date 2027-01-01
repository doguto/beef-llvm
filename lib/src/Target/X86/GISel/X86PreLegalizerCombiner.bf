// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/GISel/X86PreLegalizerCombiner.cpp and of the predicates and actions in X86GenPreLegalizeGICombiner.inc, which is made
// from llvm/lib/Target/X86/X86Combine.td; see scripts/gen/x86_globalisel.py
using System;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Simplifies generic instructions before the legalizer.
class X86PreLegalizerCombiner : Combiner
{
	const String cMatchTable = Compiler.ReadText("data/x86-prelegalizer-combiner.txt");
	static uint8[] sTable ~ delete _;

	static uint8[] Table
	{
		get
		{
			if (sTable == null)
				sTable = X86DAGToDAGISel.DecodeTable(cMatchTable);
			return sTable;
		}
	}

	public this() : base(Table, default)
	{
	}

	public static void Run(MachineFunction func)
	{
		if (func.Has(.FailedISel))
			return;
		scope X86PreLegalizerCombiner().Combine(func);
	}

	protected override bool TestInstr(int predicate, MachineInstr inst)
	{
		switch (predicate)
		{
		case 1: return mHelper.MatchConstantFPOp(inst[2], 1);
		case 2: return mHelper.MatchConstantFPOp(inst[2], -0.0);
		case 3: return mHelper.MatchConstantFPOp(inst[2], 0);
		case 4: return mHelper.MatchConstantFPOp(inst[2], -1);
		default: Runtime.FatalError("unknown predicate");
		}
	}

	protected override bool RunCustomAction(int action)
	{
		let inst = mInsts[0];
		Register source;
		switch (action)
		{
		case 1:
			if (!mHelper.MatchSelectSameVal(inst))
				return false;
			mHelper.ReplaceSingleDefInstWithOperand(inst, 2);
			return true;
		case 2:
			if (!mHelper.MatchOperandIsZero(inst, 1))
				return false;
			mHelper.ReplaceSingleDefInstWithOperand(inst, 1);
			return true;
		case 3: return mHelper.TryCombineI2PToP2I(inst);
		case 4:
			mHelper.ApplyCombineP2IToI2P(inst, mInsts[1][1].Reg);
			return true;
		case 5:
			if (!mHelper.MatchCombineAnyExtTrunc(inst, out source))
				return false;
		case 6:
			if (!mHelper.MatchBuildVectorIdentityFold(inst, out source))
				return false;
		case 7:
			if (!mHelper.MatchTruncBuildVectorFold(inst, out source))
				return false;
		case 8:
			if (!mHelper.MatchTruncLshrBuildVectorFold(inst, out source))
				return false;
		case 9:
			source = mInsts[1][1].Reg;
			if (mRegInfo.GetType(source) != mRegInfo.GetType(inst[0].Reg))
				return false;
		case 10: return mHelper.TryReassocPtrAdd(inst);
		case 11: return mHelper.TryReassocCommBinOp(inst);
		case 12: return mHelper.TrySimplifyAddToSub(inst);
		default: Runtime.FatalError("unknown action");
		}
		mHelper.ReplaceSingleDefInstWithReg(inst, source);
		return true;
	}
}
