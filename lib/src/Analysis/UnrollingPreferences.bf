// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the unrolling preferences in llvm/include/llvm/Analysis/TargetTransformInfo.h and
// llvm/include/llvm/CodeGen/BasicTTIImpl.h
using System;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

struct UnrollingPreferences
{
	/// Sizes up to which loops are unrolled completely.
	public uint32 mThreshold, mOptSizeThreshold;
	/// How far the first can be exceeded in percent when many instructions go away.
	public uint32 mMaxPercentThresholdBoost = 400;
	public uint32 mPartialThreshold = 150, mPartialOptSizeThreshold;
	/// The number of copies, or 0 if there is no wish.
	public int mCount;
	public int mDefaultRuntimeCount = 8;
	public int mMaxCount = uint32.MaxValue, mFullMaxCount = uint32.MaxValue;
	public int mMaxUpperBound = 8;
	/// The instructions that only the last copy needs.
	public int mBackedgeInsts = 2;
	public bool mPartial, mRuntime, mUpperBound;
	public bool mAllowRemainder = true;
	public bool mUnrollRemainder, mAllowExpensiveTripCount, mForce;
	public int mMaxIterationsToAnalyze = 10;

	/// Lets the target change the preferences for a loop.
	public void ApplyTarget(Loop loop, TargetTransformInfo target) mut
	{
		let maxSize = target.LoopBufferSize;
		if (maxSize == 0)
			return;
		for (let block in loop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if ((inst.mOpcode != .Call) && (inst.mOpcode != .Invoke))
					continue;
				let callee = ((CallBase)inst).CalledFunction;
				if ((callee == null) || target.IsLoweredToCall(callee))
					return;
			}
		}
		mPartial = mRuntime = mUpperBound = true;
		mPartialThreshold = maxSize;
		mOptSizeThreshold = mPartialOptSizeThreshold = 0;
	}
}
