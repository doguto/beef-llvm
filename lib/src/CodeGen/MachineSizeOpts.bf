// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineSizeOpts.cpp
using System;
using BeefLLVM.Analysis;

namespace BeefLLVM.CodeGen;

extension MachineFunction
{
	/// What the profile says about the whole program. Computed when it is needed first.
	ProfileSummaryInfo mProfile ~ delete _;

	public ProfileSummaryInfo Profile => mProfile ?? (mProfile = new .(mSource.mModule));

	/// Whether small code is better than fast code in the whole function. The frequencies may be null.
	public bool ShouldOptimizeForSize(MachineBlockFrequencyInfo frequencies)
	{
		if (mSource.HasOptSize)
			return true;
		if ((frequencies == null) || !Profile.HasProfileSummary)
			return false;
		return Profile.ShouldOptimizeForSize(mSource.EntryCount?.mValue.ZExtValue, scope (visit) =>
			{
				for (let block in Blocks)
				{
					if (!visit(frequencies.GetProfileCount(block)))
						return;
				}
			});
	}
}

extension MachineBasicBlock
{
	/// Whether small code is better than fast code here. The frequencies may be null.
	public bool ShouldOptimizeForSize(MachineBlockFrequencyInfo frequencies) => mFunc.mSource.HasOptSize ||
		((frequencies != null) && mFunc.Profile.HasProfileSummary && mFunc.Profile.ShouldOptimizeForSize(frequencies.GetProfileCount(this)));
}

extension MachineBlockFrequencyInfo
{
	/// How often a block ran, or null.
	public uint64? GetProfileCount(MachineBasicBlock block)
	{
		if (GetProfileCount(this[block]) case .Ok(let count))
			return count;
		return null;
	}
}
