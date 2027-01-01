// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineBlockFrequencyInfo.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

class MachineBlockFrequencyInfo : GenericBlockFrequencyInfo<MachineBasicBlock, MachineLoop>
{
	MachineFunction mFunc;

	public this(MachineFunction func, MachineLoopInfo loops) : base(loops)
	{
		mFunc = func;
		Calculate(func.FirstBlock);
	}

	protected override BranchProbability GetEdgeProbability(MachineBasicBlock block, int successor) => block.GetSuccessorProbability(successor);
	protected override uint64? GetIrreducibleHeaderWeight(MachineBasicBlock block) => block.mIrrLoopHeaderWeight;
	protected override bool HasProfile => mFunc.mSource.HasProfileData;

	protected override void GetLayout(List<MachineBasicBlock> blocks)
	{
		for (let block in mFunc.Blocks)
			blocks.Add(block);
	}

	/// Sets the frequency of a new block on the only edge from another one.
	public void OnEdgeSplit(MachineBasicBlock pred, MachineBasicBlock added) =>
		this[added] = this[pred] * pred.GetSuccessorProbability(pred.mSuccessors.IndexOf(added));

	/// The frequency of a block if that of the entry is 1.
	public float GetRelative(MachineBasicBlock block) => (float)this[block].mValue * (1.0f / (float)Entry.mValue);

	/// How often a block of this frequency ran, if the profile has a count for the function.
	public Result<uint64> GetProfileCount(BlockFrequency frequency)
	{
		let entryCount = mFunc.mSource.EntryCount;
		if (entryCount == null)
			return .Err;
		let entry = APInt(128, Entry.mValue);
		return (APInt(128, entryCount.mValue.ZExtValue) * APInt(128, frequency.mValue) + entry.LShr(1)).UDiv(entry).LimitedValue();
	}

	public override void ToString(String strBuffer)
	{
		strBuffer.AppendF($"block-frequency-info: {mFunc.mSource.mName}\n");
		for (let block in mFunc.Blocks)
		{
			strBuffer.AppendF($" - BB{block.mNumber}");
			if (block.mSource != null)
				strBuffer..Append("[")..Append(StringView(block.mSource.mName))..Append("]");
			strBuffer.Append(": float = ");
			GetScaled(block).ToString(strBuffer, 5);
			strBuffer.AppendF($", int = {this[block].mValue}");
			if (GetProfileCount(this[block]) case .Ok(let count))
				strBuffer.AppendF($", count = {count}");
			if (block.mIrrLoopHeaderWeight.HasValue)
				strBuffer.AppendF($", irr_loop_header_weight = {block.mIrrLoopHeaderWeight.Value}");
			strBuffer.Append("\n");
		}
		strBuffer.Append("\n");
	}
}
