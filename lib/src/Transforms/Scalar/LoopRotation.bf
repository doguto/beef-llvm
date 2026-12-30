// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopRotation.cpp
using System;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// loop-rotate
class LoopRotatePass : LoopPass
{
	readonly bool mDuplicateHeader, mPrepareForLTO;

	public this(bool duplicateHeader = true, bool prepareForLTO = false)
	{
		mDuplicateHeader = duplicateHeader;
		mPrepareForLTO = prepareForLTO;
	}

	public override bool Run(Loop loop, LoopPassContext context)
	{
		let func = context.mFunc;
		let analyses = context.mAnalyses;
		let assumptions = analyses.Get<AssumptionCache>(func);
		let rotation = scope LoopRotation()
			{
				mTree = context.mTree,
				mLoops = context.mLoops,
				mEvolution = context.mEvolution,
				mMemory = (context.mMemory != null) ? scope:: MemorySSAUpdater(context.mMemory) : null,
				mAssumptions = assumptions,
				mTarget = analyses.Get<TargetTransformInfo>(func),
				mQuery = .(func.mModule.mDataLayout, analyses.Get<TargetLibraryInfo>(func), context.mTree, assumptions),
				mPrepareForLTO = mPrepareForLTO || (analyses.GetOption("rotation-prepare-for-lto", 0) != 0) || analyses.HasFlag("rotation-prepare-for-lto")
			};
		let mayDuplicate = (mDuplicateHeader && !func.mAttributes.HasFn(.MinSize)) || loop.IsVectorizeForced;
		rotation.mMaxHeaderSize = mayDuplicate ? analyses.GetOption("rotation-max-header-size", 16) : 0;
		return rotation.Run(loop);
	}
}
