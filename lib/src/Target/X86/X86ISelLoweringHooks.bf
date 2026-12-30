// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (what the builder of graphs asks)
using System;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	const int cBrMergingBaseCost = 2;
	const int cBrMergingCcmpBias = 6;
	const int cBrMergingLikelyBias = 0;
	const int cBrMergingUnlikelyBias = -1;

	public override CondMergingParams GetJumpConditionMergingParams(bool isAnd, Value lhs, Value rhs)
	{
		var baseCost = cBrMergingBaseCost;
		// Conditional comparisons merge better.
		if (mSubtarget.HasCCMP)
			baseCost += cBrMergingCcmpBias;
		bool IsEqual(Value value) => ((value as CmpInst)?.mOpcode == .ICmp) && (((CmpInst)value).mPredicate == .IEQ);
		if (IsEqual(lhs) && IsEqual(rhs))
		{
			// a == b && a == c is fast here.
			if (isAnd)
				baseCost++;
			// An or of == does not become an operation with bits, unlike one of !=.
			else if (!mSubtarget.HasCCMP)
				return .(-1, -1, -1);
		}
		return .(baseCost, cBrMergingLikelyBias, cBrMergingUnlikelyBias);
	}

	public override MachineJumpTableInfo.EntryKind GetJumpTableEncoding()
	{
		// Offsets from the GOT.
		if (mSubtarget.IsPICStyleGOT)
			return .Custom32;
		// The text can be too large for 32 bits.
		if (mTM.IsPositionIndependent && (mTM.mCodeModel == .Large) && !mSubtarget.IsTargetCOFF)
			return .LabelDifference64;
		return base.GetJumpTableEncoding();
	}
}
