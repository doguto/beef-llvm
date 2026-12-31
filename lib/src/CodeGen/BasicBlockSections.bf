// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/BasicBlockSections.cpp and InsertCodePrefetch.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Splits functions into clusters of blocks that the linker can move, each in a section of its own.
static class BasicBlockSections
{
	/// Makes the branches fit to a new order. The blocks that were behind others are by number.
	static void UpdateBranches(MachineFunction func, MachineBasicBlock[] fallThroughs)
	{
		let instrInfo = func.mInstrInfo;
		let condition = scope List<MachineOperand>();
		for (let block in func.Blocks)
		{
			let next = fallThroughs[block.mNumber];
			// If this block had a fallthrough before we need an explicit unconditional branch to that block if either
			//     1- the block ends a section, which means its next block may be reorderd by the linker, or
			//     2- the fallthrough block is not adjacent to the block in the new order.
			if ((next != null) && (block.mIsEndSection || (block.mNext != next)))
				instrInfo.InsertBranch(block, next, null, .(), block.FindBranchDebugLoc());
			// We do not optimize branches for machine basic blocks ending sections, as their adjacent block might be reordered by the linker.
			if (block.mIsEndSection)
				continue;
			// It might be possible to optimize branches by flipping the branch condition.
			condition.Clear();
			if (!instrInfo.AnalyzeBranch(block, ?, ?, condition))
				block.UpdateTerminator(next);
		}
	}

	/// Sorts the blocks, whose numbers have to be their places, and marks where sections start and end.
	public static void SortBlocks(MachineFunction func, Comparison<MachineBasicBlock> compare)
	{
		let fallThroughs = scope MachineBasicBlock[func.NumBlockIDs];
		let blocks = scope List<MachineBasicBlock>();
		for (let block in func.Blocks)
		{
			fallThroughs[block.mNumber] = block.GetFallThrough(false);
			blocks.Add(block);
		}
		blocks.Sort(scope (a, b) =>
			{
				let order = compare(a, b);
				return (order != 0) ? order : a.mNumber <=> b.mNumber;
			});
		for (let block in blocks)
			func.MoveBlock(block, null);
		func.AssignSectionEnds();
		UpdateBranches(func, fallThroughs);
	}

	/// If the exception section begins with a landing pad, that landing pad will assume a zero offset (relative to @LPStart) in the LSDA. However, a value
	/// of zero implies "no landing pad." This function inserts a NOP just before the EH pad label to ensure a nonzero offset.
	public static void AvoidZeroOffsetLandingPad(MachineFunction func)
	{
		MBBSectionID? current = null;
		for (let block in func.Blocks)
		{
			if (block.IsEmpty || ((current != null) && (current.Value == block.mSection)))
				continue;
			current = block.mSection;
			if (!block.mIsEHPad)
				continue;
			var inst = block.mFirst;
			while (inst.Opcode != TargetOpcode.EH_LABEL)
				inst = inst.mNext;
			func.mInstrInfo.InsertNoop(block, inst);
		}
	}

	/// Whether the source has changed since its profile was made.
	public static bool HasProfileMismatch(MachineFunction func)
	{
		if (!CodeGenTuning.sDetectSourceDrift)
			return false;
		let annotations = func.mSource.GetMetadata((.)MDKind.Annotation);
		if (annotations == null)
			return false;
		for (let operand in annotations.mOperands)
		{
			let text = operand as MDString;
			if ((text != null) && (text.mString == "instr_prof_hash_mismatch"))
				return true;
		}
		return false;
	}

	/// All explicitly specified clusters of basic blocks will be ordered accordingly. All non-specified BBs go into a separate "Cold" section. Additionally,
	/// if exception handling landing pads end up in more than one clusters, they are moved into a single "Exception" section.
	static void AssignSections(MachineFunction func, Dictionary<UniqueBBID, (int32 mCluster, int32 mPosition)> clusters)
	{
		// The section of the cluster with all landing pads, or that for exceptions if there are several.
		MBBSectionID? padSection = null;
		for (let block in func.Blocks)
		{
			if (func.TargetMachine.mOptions.mBlockSections == .All)
				// The number is the original place, which gives the sections this order.
				block.mSection = .(.Default, block.mNumber);
			else if (clusters.TryGetValue(block.mUniqueID.Value, let place))
				block.mSection = .(.Default, place.mCluster);
			else if (func.mInstrInfo.IsSafeToSplitToCold(block))
				block.mSection = .(.Cold);
			if (!block.mIsEHPad)
				continue;
			if (padSection == null)
				padSection = block.mSection;
			else if (padSection.Value != block.mSection)
				padSection = MBBSectionID(.Exception);
		}
		if ((padSection == null) || (padSection.Value.mType != .Exception))
			return;
		for (let block in func.Blocks)
		{
			if (block.mIsEHPad)
				block.mSection = padSection.Value;
		}
	}

	static void MakeSections(MachineFunction func)
	{
		let machine = func.TargetMachine;
		let kind = machine.mOptions.mBlockSections;
		// Clusters are for the blocks of the source that the profile was made with.
		if ((kind == .None) || ((kind == .List) && HasProfileMismatch(func)))
			return;
		let clusters = scope Dictionary<UniqueBBID, (int32 mCluster, int32 mPosition)>();
		if (kind == .List)
		{
			let profile = machine.GetBlockSectionsProfile(func.mSource.mModule).Get(func.mSource.Name);
			if ((profile == null) || profile.mClusters.IsEmpty)
				return;
			for (let entry in profile.mClusters)
				clusters.TryAdd(entry.mBlock, (mCluster: entry.mCluster, mPosition: entry.mPosition));
		}
		func.RenumberBlocks();
		func.mHasSections = true;
		AssignSections(func, clusters);

		let entry = func.FirstBlock;
		SortBlocks(func, scope (a, b) =>
			{
				if (a == b)
					return 0;
				let first = a.mSection, second = b.mSection;
				if (first != second)
				{
					// The section with the entry comes first, then the others by number, then that for exceptions, and the cold one.
					if (first == entry.mSection)
						return -1;
					if (second == entry.mSection)
						return 1;
					return (first.mType == second.mType) ? first.mNumber <=> second.mNumber : first.mType.Underlying <=> second.mType.Underlying;
				}
				// Make sure that the entry block is placed at the beginning.
				if (a == entry)
					return -1;
				if (b == entry)
					return 1;
				// If the two basic block are in the same section, the order is decided by their position within the section.
				if ((first.mType == .Default) && (kind == .List))
					return clusters.GetValueOrDefault(a.mUniqueID.Value).mPosition <=> clusters.GetValueOrDefault(b.mUniqueID.Value).mPosition;
				return a.mNumber <=> b.mNumber;
			});
		AvoidZeroOffsetLandingPad(func);
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		MakeSections(func);
		// The address map has the blocks in the order of their numbers.
		if (func.TargetMachine.mOptions.mBlockAddressMap)
			func.RenumberBlocks();
	}

	/// Remembers the places that something else prefetches, which get symbols.
	public static void RunInsertPrefetch(MachineFunction func, MachinePassManager manager)
	{
		let machine = func.TargetMachine;
		if ((machine.mOptions.mBlockSections != .List) || HasProfileMismatch(func))
			return;
		let profile = machine.GetBlockSectionsProfile(func.mSource.mModule).Get(func.mSource.Name);
		if (profile == null)
			return;
		for (let block in func.Blocks)
		{
			for (let target in profile.mPrefetchTargets)
			{
				if (target.mBlock != block.mUniqueID.Value)
					continue;
				if (block.mPrefetchTargets == null)
					block.mPrefetchTargets = new .();
				if (!block.mPrefetchTargets.Contains(target.mCall))
					block.mPrefetchTargets.Add(target.mCall);
			}
			block.mPrefetchTargets?.Sort();
		}
	}
}
