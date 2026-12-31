// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineFunctionSplitter.cpp and llvm/include/llvm/Analysis/EHUtils.h
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Moves the blocks that a profile knows as cold into a section of their own.
static class MachineFunctionSplitter
{
	enum Status : uint8
	{
		case Unknown, EH, NonEH;
	}

	/// Marks landing pads and what only they lead to as cold.
	static void MarkExceptionBlocks(MachineFunction func)
	{
		let work = scope List<MachineBasicBlock>();
		let statuses = scope Dictionary<MachineBasicBlock, Status>();
		void AddSuccessors(MachineBasicBlock block)
		{
			for (let successor in block.mSuccessors)
			{
				if (!successor.mIsEHPad)
					work.Add(successor);
			}
		}
		statuses[func.FirstBlock] = .NonEH;
		AddSuccessors(func.FirstBlock);
		for (let block in func.Blocks)
		{
			if (!block.mIsEHPad)
				continue;
			AddSuccessors(block);
			statuses[block] = .EH;
		}
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			let old = statuses.GetValueOrDefault(block);
			var status = old;
			for (let predecessor in block.mPredecessors)
			{
				let other = statuses.GetValueOrDefault(predecessor);
				if (other.Underlying > status.Underlying)
					status = other;
			}
			if (status == old)
				continue;
			AddSuccessors(block);
			statuses[block] = status;
		}
		for (let (block, status) in statuses)
		{
			if (status == .EH)
				block.mSection = .(.Cold);
		}
	}

	static void Finish(MachineFunction func)
	{
		BasicBlockSections.SortBlocks(func, scope (a, b) => a.mSection.mType.Underlying <=> b.mSection.mType.Underlying);
		BasicBlockSections.AvoidZeroOffsetLandingPad(func);
	}

	static bool IsCold(uint64? count, ProfileSummaryInfo summary)
	{
		if (summary.HasInstrumentationProfile)
		{
			// If using instrument profile, which is deemed "accurate", no count means cold.
			if (count == null)
				return true;
			if (CodeGenTuning.sSplitterCutoff > 0)
				return summary.IsColdCount((.)CodeGenTuning.sSplitterCutoff, count);
		}
		else if (summary.HasSampleProfile && (count == null))
			// For sample profile, no count means "do not judge coldness".
			return false;
		return (count ?? 0) < (.)CodeGenTuning.sSplitterColdCount;
	}

	static bool IsSafeToSplit(IRFunction func)
	{
		if ((func.mSection != null) && !func.mSection.IsEmpty)
			return false;
		// We don't want to proceed further for cold functions or functions of unknown hotness. Lukewarm functions have no prefix.
		let prefix = func.GetMetadata((.)MDKind.SectionPrefix);
		if (prefix == null)
			return true;
		let name = (prefix.mOperands[1] as MDString)?.mString;
		return (name != "unlikely") && (name != "unknown");
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let source = func.mSource;
		let options = func.TargetMachine.mOptions;
		let usesProfile = source.HasProfileData;
		if (source.HasFnAttribute(.OptimizeNone) || (options.mBlockSections == .All) || (!usesProfile && !CodeGenTuning.sSplitsExceptionCode) || !IsSafeToSplit(source))
			return;
		// Do not split functions with BasicBlockSections profiles as they will be split by the BasicBlockSections pass.
		if ((options.mBlockSections == .List) && func.TargetMachine.GetBlockSectionsProfile(source.mModule).IsFunctionHot(source.Name))
			return;
		func.RenumberBlocks();
		func.mHasSections = true;

		let summary = scope ProfileSummaryInfo(source.mModule);
		uint64? GetCount(MachineBasicBlock block)
		{
			let count = manager.Frequencies.GetProfileCount(manager.Frequencies[block]);
			if (count case .Ok(let value))
				return value;
			return null;
		}
		if (usesProfile && summary.HasSampleProfile)
		{
			// We can only trust hot functions when profile quality is not good.
			bool isHot = summary.IsHotCount(source.EntryCount.mValue.ZExtValue);
			for (let block in func.Blocks)
				isHot |= summary.IsHotCount(GetCount(block));
			if (!isHot)
			{
				if (CodeGenTuning.sSplitsExceptionCode)
					MarkExceptionBlocks(func);
				Finish(func);
				return;
			}
		}

		let pads = scope List<MachineBasicBlock>();
		bool hasHotPads = false;
		for (let block in func.Blocks)
		{
			if (block.IsEntry)
				continue;
			let isCold = usesProfile && IsCold(GetCount(block), summary) && func.mInstrInfo.IsSafeToSplitToCold(block);
			if (block.mIsEHPad)
			{
				pads.Add(block);
				hasHotPads |= !isCold;
			}
			else if (isCold && !CodeGenTuning.sSplitsExceptionCode)
				block.mSection = .(.Cold);
		}
		if (CodeGenTuning.sSplitsExceptionCode)
			MarkExceptionBlocks(func);
		// We only split out eh pads if all of them are cold.
		else if (!hasHotPads)
		{
			for (let block in pads)
				block.mSection = .(.Cold);
		}
		Finish(func);
	}
}
