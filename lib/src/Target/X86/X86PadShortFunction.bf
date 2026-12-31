// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86PadShortFunction.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

/// Delays returns that may be reached too fast, as some processors predict the return address only after a few cycles.
class X86PadShortFunction
{
	const int cThreshold = 4;

	TargetSchedModel mModel ~ delete _;
	/// The cycles after which a block is left, and whether that is by a return.
	Dictionary<MachineBasicBlock, (int32 mCycles, bool mReturns)> mVisited = new .() ~ delete _;
	/// Blocks with a return, and after how many cycles that is reached at most.
	Dictionary<MachineBasicBlock, int32> mReturns = new .() ~ delete _;

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations || func.mSource.HasOptSize || !((X86CodeGenSubtarget)func.mSubtarget).mFeatures.PadShortFunctions)
			return;
		let pass = scope X86PadShortFunction();
		pass.mModel = new .(func.mSubtarget);
		pass.FindReturns(func.FirstBlock, 0);
		for (let (block, cycles) in pass.mReturns)
		{
			if (block.ShouldOptimizeForSize(manager.ProfileFrequencies))
				continue;
			let position = block.LastNonDebug;
			for (int _ < pass.mModel.mModel.mIssueWidth * (cThreshold - cycles))
				func.Build(block, position, X86.NOOP, position.mDebugLoc);
		}
	}

	void FindReturns(MachineBasicBlock block, int32 before)
	{
		if (mVisited.TryAdd(block, ?, let info))
			*info = Measure(block);
		let (own, returns) = mVisited[block];
		let cycles = before + own;
		if (cycles >= cThreshold)
			return;
		if (returns)
		{
			if (mReturns.TryAdd(block, ?, let known))
				*known = 0;
			mReturns[block] = Math.Max(mReturns[block], cycles);
			return;
		}
		for (let successor in block.mSuccessors)
		{
			if (successor != block)
				FindReturns(successor, cycles);
		}
	}

	(int32, bool) Measure(MachineBasicBlock block)
	{
		int32 cycles = 0;
		for (let inst in block.Instructions)
		{
			if (inst.IsReturn && !inst.IsCall)
				return (cycles, true);
			cycles += mModel.GetLatency(inst);
		}
		return (cycles, false);
	}
}
