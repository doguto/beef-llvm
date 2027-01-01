// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/BlockFrequencyInfo.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

/// How often each block of a function is executed, relative to the entry.
class BlockFrequencyInfo : GenericBlockFrequencyInfo<BasicBlock, Loop>, IAnalysis<BlockFrequencyInfo>
{
	IRFunction mFunc;
	BranchProbabilityInfo mProbabilities;

	public static BlockFrequencyInfo Run(IRFunction func, AnalysisManager analyses) =>
		new .(func, analyses.Get<BranchProbabilityInfo>(func), analyses.Get<LoopInfo>(func));
	public static bool DependsOnlyOnCFG => true;
	public static bool IsStateless => false;

	public this(IRFunction func, BranchProbabilityInfo probabilities, LoopInfo loops) : base(loops)
	{
		mFunc = func;
		mProbabilities = probabilities;
		Calculate(func.mFirst);
	}

	protected override BranchProbability GetEdgeProbability(BasicBlock block, int successor) => mProbabilities.GetEdgeProbability(block, successor);
	protected override uint64? GetIrreducibleHeaderWeight(BasicBlock block) => block.IrrLoopHeaderWeight;
	protected override bool HasProfile => mFunc.HasProfileData;

	protected override void GetLayout(List<BasicBlock> blocks)
	{
		for (let block in mFunc.Blocks)
			blocks.Add(block);
	}

	/// How often a block of this frequency ran, if the profile has a count for the function.
	public uint64? GetProfileCount(BlockFrequency frequency)
	{
		let entryCount = mFunc.EntryCount;
		if (entryCount == null)
			return null;
		let entry = APInt(128, Entry.mValue);
		return (APInt(128, entryCount.mValue.ZExtValue) * APInt(128, frequency.mValue) + entry.LShr(1)).UDiv(entry).LimitedValue();
	}

	public uint64? GetProfileCount(BasicBlock block) => GetProfileCount(this[block]);

	public override void ToString(String strBuffer)
	{
		strBuffer.AppendF($"block-frequency-info: {mFunc.Name}\n");
		for (let block in mFunc.Blocks)
		{
			strBuffer.Append(" - ");
			strBuffer.Append(block.mName ?? "");
			strBuffer.Append(": float = ");
			GetScaled(block).ToString(strBuffer, 5);
			strBuffer.AppendF($", int = {this[block].mValue}");
			if (let count = GetProfileCount(block))
				strBuffer.AppendF($", count = {count}");
			if (let weight = block.IrrLoopHeaderWeight)
				strBuffer.AppendF($", irr_loop_header_weight = {weight}");
			strBuffer.Append("\n");
		}
		strBuffer.Append("\n");
	}
}
