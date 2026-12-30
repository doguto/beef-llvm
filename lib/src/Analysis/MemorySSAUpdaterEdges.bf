// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/MemorySSAUpdater.cpp (cloned blocks and new edges)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

extension MemorySSAUpdater
{
	/// Adds accesses for the instructions of a block that were cloned to the end of one of its predecessors. The map
	/// holds only clones that are still there.
	public void UpdateForClonedBlockIntoPredecessor(BasicBlock block, BasicBlock pred, Dictionary<Value, Value> clones)
	{
		let phi = mMemory.GetPhi(block);
		let phiValue = phi?.GetValueFor(pred);

		MemoryAccess GetForClone(MemoryAccess access)
		{
			var current = access;
			while (true)
			{
				if (current == phi)
					return phiValue;
				let def = current as MemoryDef;
				if ((def == null) || (def == mMemory.mLiveOnEntry) || (def.mBlock != block))
					return current;
				if (clones.TryGetValue(def.mInst, let clone))
				{
					let found = mMemory.GetAccess((Instruction)clone);
					if ((found != null) && !(found is MemoryUse))
						return found;
				}
				// The clone does not write any more.
				current = def.Defining;
			}
		}

		for (var access = mMemory.GetBlock(block)?.mFirst; access != null; access = access.mNext)
		{
			let original = access as MemoryUseOrDef;
			if ((original != null) && clones.TryGetValue(original.mInst, let clone))
				CreateInBlock((Instruction)clone, GetForClone(original.Defining), pred, .End);
		}
	}

	/// What the blocks behind new edges see. The edges are in the function and in the dominator tree already.
	public void InsertEdges(Span<BasicBlockEdge> edges)
	{
		let tree = mMemory.mTree;
		let targets = scope SetVector<BasicBlock>();
		for (let edge in edges)
			targets.Add(edge.mEnd);

		bool IsNew(BasicBlock from, BasicBlock to)
		{
			for (let edge in edges)
			{
				if ((edge.mStart == from) && (edge.mEnd == to))
					return true;
			}
			return false;
		}

		MemoryAccess GetLastDef(BasicBlock start)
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
				block.GetPredecessors(preds);
				if (preds.Count == 1)
					block = preds[0];
				else if (node.mIDom != null)
					block = node.mIDom.mBlock;
				else
					return mMemory.mLiveOnEntry;
			}
		}

		let inserted = scope List<MemoryPhi>();
		let isEmpty = scope HashSet<BasicBlock>();
		for (let block in targets)
		{
			if (mMemory.GetPhi(block) == null)
			{
				inserted.Add(mMemory.CreatePhi(block));
				isEmpty.Add(block);
			}
		}
		// The blocks that dominated a target before and no longer do.
		let formerDominators = scope List<BasicBlock>();
		for (let block in targets)
		{
			let preds = block.GetPredecessors(.. scope .());
			BasicBlock oldDominator = null, oldPred = null;
			for (let pred in preds)
			{
				if (IsNew(pred, block))
					continue;
				oldPred = oldPred ?? pred;
				oldDominator = (oldDominator == null) ? pred : tree.FindNearestCommonDominator(oldDominator, pred);
			}
			let phi = mMemory.GetPhi(block);
			MemoryAccess before = null;
			if (isEmpty.Contains(block))
			{
				before = GetLastDef(oldPred);
				bool differs = false;
				for (let pred in preds)
					differs |= IsNew(pred, block) && (GetLastDef(pred) != before);
				if (!differs)
				{
					phi.ReplaceWith(before);
					Remove(phi);
					continue;
				}
			}
			for (let pred in preds)
			{
				if (IsNew(pred, block))
					phi.AddIncoming(GetLastDef(pred), pred);
			}
			if (before != null)
			{
				for (let pred in preds)
				{
					if (!IsNew(pred, block))
						phi.AddIncoming(before, pred);
				}
			}
			let newDominator = tree.GetNode(block).mIDom.mBlock;
			for (var dominator = oldDominator; dominator != newDominator; dominator = tree.GetNode(dominator).mIDom.mBlock)
				formerDominators.Add(dominator);
		}
		TryRemoveTrivialPhis(inserted);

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
			let toFill = scope HashSet<BasicBlock>();
			for (let block in frontier)
			{
				if (mMemory.GetPhi(block) == null)
				{
					inserted.Add(mMemory.CreatePhi(block));
					toFill.Add(block);
				}
			}
			for (let block in frontier)
			{
				let phi = mMemory.GetPhi(block);
				if (toFill.Contains(block))
				{
					for (let pred in block.GetPredecessors(.. scope .()))
						phi.AddIncoming(GetLastDef(pred), pred);
				}
				else
				{
					for (int i < phi.NumIncoming)
						phi.SetIncomingValue(i, GetLastDef(phi.mBlocks[i]));
				}
			}
		}

		let changed = scope List<MemoryUseOrDef>();
		for (let block in formerDominators)
		{
			for (var def = mMemory.GetFirstDef(block); def != null; def = def.mNextDef)
			{
				Use* next;
				for (var use = def.mUseList; use != null; use = next)
				{
					next = use.mNext;
					let user = (MemoryAccess)use.mUser;
					if (let phi = user as MemoryPhi)
					{
						let pred = phi.mBlocks[use.OperandIndex];
						if (!tree.Dominates(block, pred))
							use.Set(GetLastDef(pred));
						continue;
					}
					if (tree.Dominates(block, user.mBlock))
						continue;
					use.Set(mMemory.GetPhi(user.mBlock) ?? GetLastDef(tree.GetNode(user.mBlock).mIDom.mBlock));
					changed.Add((MemoryUseOrDef)user);
				}
				// Not earlier, since that changes the list of uses.
				for (let user in changed)
					user.ResetOptimized();
				changed.Clear();
			}
		}
		TryRemoveTrivialPhis(inserted);
	}
}
