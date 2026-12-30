// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/BranchProbabilityInfo.h (only what the code generator asks)
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

/// How likely the edges of the control flow graph are taken. The estimates of BranchProbabilityInfo.cpp are not there yet, so nothing derives from this so far.
abstract class BranchProbabilityInfo
{
	/// Of all edges between the two blocks together.
	public abstract BranchProbability GetEdgeProbability(BasicBlock source, BasicBlock dest);
	/// Of one edge, by the number of the successor.
	public abstract BranchProbability GetEdgeProbability(BasicBlock source, int successor);
	/// Whether at least four of five times the edge is taken.
	public bool IsEdgeHot(BasicBlock source, BasicBlock dest) => GetEdgeProbability(source, dest).Numerator > BranchProbability.Get(4, 5).Numerator;
}
