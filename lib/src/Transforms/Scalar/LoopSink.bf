// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopSink.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Scalar;

/// loop-sink: moves instructions from in front of a loop to blocks in it that run less often.
class LoopSinkPass : FunctionPass
{
	int mFrequencyThreshold, mMaxUses;
	DominatorTree mTree;
	BlockFrequencyInfo mFrequencies;
	MemorySSA mMemory;

	BlockFrequency Sum(List<BasicBlock> blocks)
	{
		var sum = BlockFrequency(0);
		for (let block in blocks)
			sum += mFrequencies[block];
		// Several copies cost code size.
		return (blocks.Count > 1) ? sum / BranchProbability.Get((.)mFrequencyThreshold, 100) : sum;
	}

	void FindTargets(Loop loop, List<BasicBlock> users, List<BasicBlock> cold, List<BasicBlock> targets)
	{
		if (users.IsEmpty)
			return;
		targets.AddRange(users);
		let dominated = scope List<BasicBlock>();
		for (let block in cold)
		{
			dominated.Clear();
			for (let target in targets)
			{
				if (mTree.Dominates(block, target))
					dominated.Add(target);
			}
			if (dominated.IsEmpty)
				continue;
			if (Sum(dominated) > mFrequencies[block])
			{
				for (let target in dominated)
					targets.Remove(target);
				if (!targets.Contains(block))
					targets.Add(block);
				continue;
			}
			// All that follow are more frequent.
			if (Sum(targets) <= mFrequencies[block])
				break;
		}
		for (let target in targets)
		{
			if (!target.HasInsertionPt)
			{
				targets.Clear();
				break;
			}
		}
		if (Sum(targets) > mFrequencies[loop.Preheader])
			targets.Clear();
	}

	bool Sink(Loop loop, Instruction inst, List<BasicBlock> cold, Dictionary<BasicBlock, int> numbers, LoopInfo loops, MemorySSAUpdater updater)
	{
		let users = scope List<BasicBlock>();
		for (let use in inst.Uses)
		{
			let user = (Instruction)use.mUser;
			let userLoop = loops.GetLoop(user.mParent);
			if ((userLoop == null) || !loop.Contains(userLoop))
				return false;
			var block = user.mParent;
			if (let phi = user as PHINode)
			{
				block = phi.GetIncomingBlock(use);
				if (loop.Preheader == block)
					return false;
			}
			if (!users.Contains(block))
				users.Add(block);
		}
		if (users.Count > mMaxUses)
			return false;
		let targets = scope List<BasicBlock>();
		FindTargets(loop, users, cold, targets);
		if (targets.IsEmpty)
			return false;
		if (targets.Count > 1)
		{
			for (let target in targets)
			{
				if (!numbers.ContainsKey(target))
					return false;
			}
			targets.Sort(scope (a, b) => numbers[a] <=> numbers[b]);
		}
		for (int i = 1; i < targets.Count; i++)
		{
			let target = targets[i];
			let copy = inst.Clone();
			target.Insert(copy, target.FirstInsertionPt.mInst, target.FirstInsertionPt.mAtHead);
			copy.SetName(inst.Name);
			if (mMemory.GetAccess(inst) != null)
			{
				let access = updater.CreateInBlock(copy, null, target, .Beginning);
				if (let def = access as MemoryDef)
					updater.InsertDef(def, true);
				else if (let use = access as MemoryUse)
					updater.InsertUse(use, true);
			}
			inst.ReplaceUsesWithIf(copy, scope (use) => (((Instruction)use.mUser).mParent == target) && !(use.mUser is PHINode));
			inst.ReplaceUsesWithIf(copy, scope (use) => mTree.Dominates(target, DominatorTree.GetUseBlock(use)));
		}
		let first = targets[0];
		inst.MoveTo(first, first.FirstInsertionPt.mInst, false, first.FirstInsertionPt.mAtHead);
		if (let access = mMemory.GetAccess(inst))
			updater.MoveToPlace(access, first, .Beginning);
		return true;
	}

	bool RunOnLoop(Loop loop, LoopInfo loops, IRFunction func, AnalysisManager analyses)
	{
		let preheader = loop.Preheader;
		if (preheader == null)
			return false;
		let frequency = mFrequencies[preheader];
		let cold = scope List<BasicBlock>();
		let numbers = scope Dictionary<BasicBlock, int>();
		bool isAlwaysHot = true;
		for (let block in loop.mBlocks)
		{
			isAlwaysHot &= mFrequencies[block] > frequency;
			if (mFrequencies[block] < frequency)
			{
				cold.Add(block);
				numbers[block] = cold.Count;
			}
		}
		if (isAlwaysHot)
			return false;
		StableSort.Sort(cold, scope (a, b) => mFrequencies[a] <=> mFrequencies[b]);
		let licm = scope LICMPass(false);
		licm.StartSinking(loop, func, analyses, mMemory);
		let updater = scope MemorySSAUpdater(mMemory);
		bool changed = false;
		for (Instruction inst = preheader.mLast; inst != null;)
		{
			let previous = inst.mPrev;
			if (!(inst is PHINode) && licm.CanSinkOrHoist(inst))
				changed |= Sink(loop, inst, cold, numbers, loops, updater);
			inst = previous;
		}
		return changed;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		if (!func.HasProfileData)
			return .All();
		let loops = analyses.Get<LoopInfo>(func);
		if (loops.mTopLevel.IsEmpty)
			return .All();
		mFrequencyThreshold = analyses.GetOption("sink-freq-percent-threshold", 90);
		mMaxUses = analyses.GetOption("max-uses-for-sinking", 30);
		mTree = analyses.Get<DominatorTree>(func);
		mFrequencies = analyses.Get<BlockFrequencyInfo>(func);
		mMemory = analyses.Get<MemorySSA>(func);
		let order = loops.GetLoopsInPreorder(.. scope .());
		bool changed = false;
		for (int i = order.Count - 1; i >= 0; i--)
			changed |= RunOnLoop(order[i], loops, func, analyses);
		return changed ? .CFG()..Preserve<MemorySSA>() : .All();
	}
}
