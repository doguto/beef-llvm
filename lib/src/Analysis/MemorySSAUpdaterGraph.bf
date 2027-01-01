// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/MemorySSAUpdater.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Analysis;

/// Updates for copied blocks and for new and deleted edges.
extension MemorySSAUpdater
{
	typealias PhiMap = Dictionary<MemoryPhi, MemoryAccess>;

	// Copies

	/// What the copy of an access that depends on this one depends on.
	MemoryAccess GetDefiningForClone(MemoryAccess access, ValueMap map, PhiMap phis, HashSet<BasicBlock> region)
	{
		if (let phi = access as MemoryPhi)
			return phis.TryGetValue(phi, let mapped) ? mapped : phi;
		let def = (MemoryDef)access;
		if ((def == mMemory.mLiveOnEntry) || !region.Contains(def.mInst.mParent))
			return def;
		let copy = map.Find(def.mInst) as Instruction;
		let mapped = (copy != null) ? mMemory.GetAccess(copy) : null;
		if (mapped is MemoryDef)
			return mapped;
		// The copy was simplified away or does not write any more.
		return GetDefiningForClone(def.Defining, map, phis, region);
	}

	void CloneAccesses(BasicBlock block, BasicBlock copy, ValueMap map, PhiMap phis, HashSet<BasicBlock> region, bool isSimplified)
	{
		for (var access = mMemory.GetBlock(block)?.mFirst; access != null; access = access.mNext)
		{
			let original = access as MemoryUseOrDef;
			if (original == null)
				continue;
			let inst = map.Find(original.mInst) as Instruction;
			if (inst == null)
				continue;
			let cloned = mMemory.CreateDefinedAccess(inst, GetDefiningForClone(original.Defining, map, phis, region), isSimplified ? null : original);
			if (cloned != null)
				mMemory.Insert(cloned, copy, MemorySSA.Place.End);
		}
	}

	/// The blocks of a loop, in reverse post order, and some of its exits were copied. Edges that enter the copies must have
	/// copies themselves if ignoreOutside is set.
	public void UpdateForClonedLoop(Span<BasicBlock> loopBlocks, Span<BasicBlock> exits, ValueMap map, bool ignoreOutside = false)
	{
		let region = scope HashSet<BasicBlock>();
		let blocks = scope List<BasicBlock>();
		for (let block in loopBlocks)
		{
			if (region.Add(block))
				blocks.Add(block);
		}
		for (let block in exits)
		{
			if (region.Add(block))
				blocks.Add(block);
		}
		let phis = scope PhiMap();
		for (let block in blocks)
		{
			let copy = map.Find(block) as BasicBlock;
			if (copy == null)
				continue;
			if (let phi = mMemory.GetPhi(block))
				phis[phi] = mMemory.CreatePhi(copy);
			CloneAccesses(block, copy, map, phis, region, false);
		}
		for (let block in blocks)
		{
			let phi = mMemory.GetPhi(block);
			if (phi == null)
				continue;
			if (!phis.TryGetValue(phi, let mapped))
				continue;
			let copy = (MemoryPhi)mapped;
			let preds = copy.mBlock.GetPredecessors(.. scope .());
			for (int i < phi.NumIncoming)
			{
				var source = phi.mBlocks[i];
				if (let mappedSource = map.Find(source) as BasicBlock)
					source = mappedSource;
				else if (ignoreOutside)
					continue;
				if (preds.Contains(source))
					copy.AddIncoming(GetDefiningForClone(phi.GetIncomingValue(i), map, phis, region), source);
			}
			let single = copy.SingleValue;
			if (single != null)
			{
				phis[phi] = single;
				Remove(copy);
			}
		}
	}

	/// The instructions of a block were copied to the end of its predecessor.
	public void UpdateForClonedBlockIntoPred(BasicBlock block, BasicBlock pred, ValueMap map)
	{
		let phis = scope PhiMap();
		if (let phi = mMemory.GetPhi(block))
			phis[phi] = phi.GetValueFor(pred);
		CloneAccesses(block, pred, map, phis, scope HashSet<BasicBlock>()..Add(block), true);
	}

	/// Exit blocks of a loop were copied, and their copies branch to the same blocks.
	public void UpdateExitsForClonedLoop(Span<BasicBlock> exits, Span<ValueMap> maps, DominatorTree tree)
	{
		let updates = scope List<CFGUpdate>();
		for (let exit in exits)
		{
			for (let map in maps)
			{
				if (let copy = map.Find(exit) as BasicBlock)
					updates.Add(.Insert(copy, copy.Terminator.GetSuccessor(0)));
			}
		}
		ApplyInsertUpdates(updates, tree, default);
	}

	// Edges

	/// Follows new and deleted edges, together with the dominator tree if updateTree is set.
	public void ApplyUpdates(Span<CFGUpdate> updates, DominatorTree tree, bool updateTree = false)
	{
		let inserted = scope List<CFGUpdate>(), deleted = scope List<CFGUpdate>();
		for (let update in updates)
			(update.mIsInsert ? inserted : deleted).Add(update);
		if (updateTree)
			tree.ApplyUpdates(updates);
		if (!inserted.IsEmpty)
			ApplyInsertUpdates(inserted, tree, deleted);
		for (let update in deleted)
			RemoveEdge(update.mFrom, update.mTo);
	}

	/// The predecessors as if the edges in deleted still existed.
	static void GetPredecessors(BasicBlock block, Span<CFGUpdate> deleted, List<BasicBlock> result)
	{
		block.GetPredecessors(result);
		for (int i = deleted.Length - 1; i >= 0; i--)
		{
			if (deleted[i].mTo == block)
				result.Add(deleted[i].mFrom);
		}
	}

	/// The last state in a block, which may come from blocks before it.
	MemoryAccess FindLastDef(BasicBlock start, DominatorTree tree, Span<CFGUpdate> deleted)
	{
		var block = start;
		let preds = scope List<BasicBlock>();
		while (true)
		{
			if (let def = mMemory.GetLastDef(block))
				return def;
			let node = tree.GetNode(block);
			if (node == null)
				return mMemory.mLiveOnEntry;
			preds.Clear();
			GetPredecessors(block, deleted, preds);
			if (preds.Count == 1)
				block = preds[0];
			else if (node.mIDom != null)
				block = node.mIDom.mBlock;
			else
				return mMemory.mLiveOnEntry;
		}
	}

	class PredInfo
	{
		public BasicBlock mBlock;
		public SetVector<BasicBlock> mAdded = new .() ~ delete _;
		public SetVector<BasicBlock> mPrevious = new .() ~ delete _;
		public Dictionary<BasicBlock, int> mCounts = new .() ~ delete _;
	}

	void ApplyInsertUpdates(List<CFGUpdate> updates, DominatorTree tree, Span<CFGUpdate> deleted)
	{
		let infos = scope List<PredInfo>();
		defer { ClearAndDeleteItems!(infos); }
		let byBlock = scope Dictionary<BasicBlock, PredInfo>();
		for (let update in updates)
		{
			if (!byBlock.TryGetValue(update.mTo, var info))
			{
				info = new PredInfo() { mBlock = update.mTo };
				byBlock[update.mTo] = info;
				infos.Add(info);
			}
			info.mAdded.Add(update.mFrom);
		}
		let preds = scope List<BasicBlock>();
		for (int i = infos.Count - 1; i >= 0; i--)
		{
			let info = infos[i];
			preds.Clear();
			GetPredecessors(info.mBlock, deleted, preds);
			for (let pred in preds)
			{
				if (!info.mAdded.Contains(pred))
					info.mPrevious.Add(pred);
				info.mCounts[pred] = info.mCounts.GetValueOrDefault(pred) + 1;
			}
			// The accesses of a new block are right already.
			if (info.mPrevious.IsEmpty)
			{
				byBlock.Remove(info.mBlock);
				infos.RemoveAt(i);
				delete info;
			}
		}

		let inserted = scope List<MemoryPhi>();
		for (let update in updates)
		{
			if (byBlock.ContainsKey(update.mTo) && (mMemory.GetPhi(update.mTo) == null))
				inserted.Add(mMemory.CreatePhi(update.mTo));
		}
		// The blocks that no longer dominate the ends of new edges.
		let lost = scope List<BasicBlock>();
		for (let info in infos)
		{
			let phi = mMemory.GetPhi(info.mBlock);
			let defs = scope List<MemoryAccess>();
			for (let pred in info.mAdded)
				defs.Add(FindLastDef(pred, tree, deleted));
			MemoryAccess previousDef = null;
			if (phi.NumIncoming == 0)
			{
				// All others have the same state, or there would have been a phi node.
				previousDef = FindLastDef(info.mPrevious[0], tree, deleted);
				bool isNeeded = false;
				for (let def in defs)
					isNeeded |= def != previousDef;
				if (!isNeeded)
				{
					phi.ReplaceWith(previousDef);
					mMemory.Remove(phi);
					continue;
				}
			}
			for (let pred in info.mAdded)
			{
				for (int i < info.mCounts.GetValueOrDefault(pred))
					phi.AddIncoming(defs[@pred.Index], pred);
			}
			if (previousDef != null)
			{
				for (let pred in info.mPrevious)
				{
					for (int i < info.mCounts[pred])
						phi.AddIncoming(previousDef, pred);
				}
			}

			var oldDominator = info.mPrevious[0];
			for (let pred in info.mPrevious)
				oldDominator = tree.FindNearestCommonDominator(oldDominator, pred);
			let newDominator = tree.GetNode(info.mBlock).mIDom.mBlock;
			for (var block = oldDominator; block != newDominator; block = tree.GetNode(block).mIDom.mBlock)
				lost.Add(block);
		}

		RemoveTrivialPhis(inserted);
		let defBlocks = scope HashSet<BasicBlock>();
		for (let phi in inserted)
		{
			if (!phi.mIsRemoved)
				defBlocks.Add(phi.mBlock);
		}
		if (!defBlocks.IsEmpty)
		{
			let frontier = scope List<BasicBlock>();
			IteratedDominanceFrontier.Calculate<BasicBlock>(tree, defBlocks, null, frontier);
			let toFill = scope HashSet<MemoryPhi>();
			for (let block in frontier)
			{
				if (mMemory.GetPhi(block) != null)
					continue;
				let phi = mMemory.CreatePhi(block);
				inserted.Add(phi);
				toFill.Add(phi);
			}
			for (let block in frontier)
			{
				let phi = mMemory.GetPhi(block);
				if (!toFill.Contains(phi))
				{
					for (int i < phi.NumIncoming)
						phi.SetIncomingValue(i, FindLastDef(phi.mBlocks[i], tree, deleted));
					continue;
				}
				preds.Clear();
				GetPredecessors(block, deleted, preds);
				for (let pred in preds)
					phi.AddIncoming(FindLastDef(pred, tree, deleted), pred);
			}
		}

		// Uses that a state no longer dominates get the closest one that does.
		for (let block in lost)
		{
			for (var def = mMemory.GetFirstDef(block); def != null; def = def.mNextDef)
			{
				let toReset = scope List<MemoryUseOrDef>();
				let uses = scope List<Use*>();
				for (let use in def.Uses)
					uses.Add(use);
				for (let use in uses)
				{
					if (let phi = use.mUser as MemoryPhi)
					{
						let source = phi.mBlocks[use.OperandIndex];
						if (!tree.Dominates(block, source))
							use.Set(FindLastDef(source, tree, deleted));
						continue;
					}
					let user = (MemoryUseOrDef)use.mUser;
					if (tree.Dominates(block, user.mBlock))
						continue;
					if (let phi = mMemory.GetPhi(user.mBlock))
						use.Set(phi);
					else
						use.Set(FindLastDef(tree.GetNode(user.mBlock).mIDom.mBlock, tree, deleted));
					toReset.Add(user);
				}
				for (let user in toReset)
					user.ResetOptimized();
			}
		}
		RemoveTrivialPhis(inserted);
	}

	void RemoveTrivialPhis(List<MemoryPhi> phis)
	{
		for (let phi in phis)
		{
			if (!phi.mIsRemoved)
				TryRemoveTrivialPhi(phi);
		}
	}
}
