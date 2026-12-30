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

namespace BeefLLVM.Analysis;

/// Keeps MemorySSA right while a pass changes the function.
///
/// Inserting follows "Simple and Efficient Construction of Static Single Assignment Form" by Braun et al.: the
/// previous definition is looked up on demand, with phi nodes where paths meet, and trivial phi nodes are removed.
class MemorySSAUpdater
{
	typealias PreviousDefs = Dictionary<BasicBlock, MemoryAccess>;

	public readonly MemorySSA mMemory;
	/// Phi nodes made by the current insertion.
	List<MemoryPhi> mInsertedPhis = new .() ~ delete _;
	HashSet<BasicBlock> mVisited = new .() ~ delete _;
	/// Phi nodes that must stay for now, even if they are trivial.
	HashSet<MemoryAccess> mFixedPhis = new .() ~ delete _;

	public this(MemorySSA memory)
	{
		mMemory = memory;
	}

	// Looking up definitions

	MemoryAccess GetPreviousDef(MemoryAccess access)
	{
		if (let local = GetPreviousDefInBlock(access))
			return local;
		return GetPreviousDefRecursive(access.mBlock, scope .());
	}

	/// The definition that reaches the end of a block. May add phi nodes.
	public MemoryAccess GetDefAtEnd(BasicBlock block) => GetPreviousDefFromEnd(block, scope .());

	static MemoryAccess GetPreviousDefInBlock(MemoryAccess access)
	{
		if (!(access is MemoryUse))
			return access.mPrevDef;
		var previous = access.mPrev;
		while (previous is MemoryUse)
			previous = previous.mPrev;
		return previous;
	}

	MemoryAccess GetPreviousDefFromEnd(BasicBlock block, PreviousDefs cache)
	{
		if (let last = mMemory.GetLastDef(block))
		{
			cache.TryAdd(block, last);
			return last;
		}
		return GetPreviousDefRecursive(block, cache);
	}

	/// The state at the start of a block.
	MemoryAccess GetPreviousDefRecursive(BasicBlock block, PreviousDefs cache)
	{
		if (cache.TryGetValue(block, let cached))
			return cached.Current;
		if (!mMemory.mTree.IsReachable(block))
			return mMemory.mLiveOnEntry;
		if (let pred = block.UniquePredecessor)
		{
			mVisited.Add(block);
			let result = GetPreviousDefFromEnd(pred, cache);
			cache.TryAdd(block, result);
			return result;
		}
		if (!mVisited.Add(block))
		{
			// Around a loop to a block that is still being looked at. An empty phi node stands for the result.
			let phi = mMemory.CreatePhi(block);
			cache.TryAdd(block, phi);
			return phi;
		}

		let preds = scope List<BasicBlock>();
		block.GetPredecessors(preds);
		let values = scope List<MemoryAccess>();
		bool isUnique = true;
		MemoryAccess single = null;
		for (let pred in preds)
		{
			if (!mMemory.mTree.IsReachable(pred))
			{
				values.Add(mMemory.mLiveOnEntry);
				continue;
			}
			let value = GetPreviousDefFromEnd(pred, cache);
			if (single == null)
				single = value;
			else if (value != single)
				isUnique = false;
			values.Add(value);
		}
		// Phi nodes that later lookups removed.
		for (var value in ref values)
			value = value.Current;
		if (single != null)
			single = single.Current;

		var phi = mMemory.GetPhi(block);
		var result = TryRemoveTrivialPhi(phi, values);
		if (result == phi)
		{
			if (isUnique && (single != null))
			{
				if (phi != null)
				{
					phi.ReplaceWith(single);
					Remove(phi);
				}
				result = single;
			}
			else
			{
				if (phi == null)
					phi = mMemory.CreatePhi(block);
				if (phi.NumIncoming != 0)
				{
					bool isSame = phi.NumIncoming == values.Count;
					for (int i = 0; isSame && (i < values.Count); i++)
						isSame = phi.GetIncomingValue(i) == values[i];
					if (!isSame)
					{
						for (int i < values.Count)
						{
							phi.SetIncomingValue(i, values[i]);
							phi.mBlocks[i] = preds[i];
						}
					}
				}
				else
				{
					for (int i < values.Count)
						phi.AddIncoming(values[i], preds[i]);
					mInsertedPhis.Add(phi);
				}
				result = phi;
			}
		}
		mVisited.Remove(block);
		cache.TryAdd(block, result);
		return result;
	}

	// Trivial phi nodes

	/// Removes phi nodes among the users that got trivial.
	MemoryAccess RemoveTrivialUsers(MemoryAccess access)
	{
		let users = scope List<MemoryAccess>();
		for (let use in access.Uses)
			users.Add((MemoryAccess)use.mUser);
		for (let user in users)
		{
			if (let phi = user.Current as MemoryPhi)
				TryRemoveTrivialPhi(phi);
		}
		return access.Current;
	}

	MemoryAccess TryRemoveTrivialPhi(MemoryPhi phi)
	{
		let values = scope List<MemoryAccess>();
		for (int i < phi.NumIncoming)
			values.Add(phi.GetIncomingValue(i));
		return TryRemoveTrivialPhi(phi, values);
	}

	/// Returns what replaces a phi node with these operands, or the phi node if it is needed. It may not exist yet.
	MemoryAccess TryRemoveTrivialPhi(MemoryPhi phi, List<MemoryAccess> values)
	{
		if ((phi != null) && mFixedPhis.Contains(phi))
			return phi;
		MemoryAccess same = null;
		for (let value in values)
		{
			if ((value == phi) || (value == same))
				continue;
			if (same != null)
				return phi;
			same = value;
		}
		// Nothing but itself: only reached from unreachable code.
		if (same == null)
			return mMemory.mLiveOnEntry;
		if (phi != null)
		{
			phi.ReplaceWith(same);
			Remove(phi);
		}
		return RemoveTrivialUsers(same);
	}

	void TryRemoveTrivialPhis(Span<MemoryPhi> phis)
	{
		for (let phi in phis)
		{
			if (!phi.mIsRemoved)
				TryRemoveTrivialPhi(phi);
		}
	}

	// Inserting

	/// Connects a use that was put into its block. With renameUses, also corrects the uses below it, which is needed
	/// if definitions of the function are not up to date.
	public void InsertUse(MemoryUse use, bool renameUses = false)
	{
		mVisited.Clear();
		mInsertedPhis.Clear();
		use.Defining = GetPreviousDef(use);
		if (renameUses && !mInsertedPhis.IsEmpty)
			RenameBelow(use.mBlock, null);
	}

	/// Renames below the block and below the new phi nodes.
	void RenameBelow(BasicBlock block, List<MemoryPhi> existingPhis)
	{
		let visited = scope HashSet<BasicBlock>();
		var first = mMemory.GetFirstDef(block);
		if (first != null)
		{
			if (let def = first as MemoryDef)
				first = def.Defining;
			mMemory.RenameFrom(block, first, visited);
		}
		void RenamePhis(List<MemoryPhi> phis)
		{
			for (let phi in phis)
			{
				if (!phi.mIsRemoved)
					mMemory.RenameFrom(phi.mBlock, null, visited);
			}
		}
		RenamePhis(mInsertedPhis);
		if (existingPhis != null)
			RenamePhis(existingPhis);
	}

	static void SetPhiValue(MemoryPhi phi, BasicBlock pred, MemoryAccess value)
	{
		for (int i = phi.mBlocks.IndexOf(pred); (i < phi.NumIncoming) && (phi.mBlocks[i] == pred); i++)
			phi.SetIncomingValue(i, value);
	}

	/// Connects a definition that was put into its block. Later definitions and phi nodes then follow on it. Uses only
	/// do so with renameUses.
	public void InsertDef(MemoryDef def, bool renameUses = false)
	{
		let block = def.mBlock;
		if (!mMemory.mTree.IsReachable(block))
		{
			def.Defining = mMemory.mLiveOnEntry;
			return;
		}
		mVisited.Clear();
		mInsertedPhis.Clear();
		let before = GetPreviousDef(def);
		let isLocal = (before.mBlock == block) && !((before is MemoryPhi) && mInsertedPhis.Contains((MemoryPhi)before));
		if (isLocal)
		{
			// Everything that is not a use follows on the new definition instead.
			Use* use = before.mUseList;
			while (use != null)
			{
				let next = use.mNext;
				if (!(use.mUser is MemoryUse) && (use.mUser != def))
					use.Set(def);
				use = next;
			}
		}
		def.Defining = before;

		let fixups = scope List<MemoryAccess>();
		for (let phi in mInsertedPhis)
			fixups.Add(phi);
		let existingPhis = scope List<MemoryPhi>();
		var firstNewPhi = mInsertedPhis.Count;
		if (!isLocal)
		{
			// The definition reaches new places, so there may have to be more phi nodes.
			let defBlocks = scope HashSet<BasicBlock>();
			defBlocks.Add(block);
			for (let phi in mInsertedPhis)
			{
				if (!phi.mIsRemoved)
					defBlocks.Add(phi.mBlock);
			}
			let phiBlocks = scope List<BasicBlock>();
			IteratedDominanceFrontier.Calculate<BasicBlock>(mMemory.mTree, defBlocks, null, phiBlocks);
			let newPhis = scope List<MemoryPhi>();
			for (let phiBlock in phiBlocks)
			{
				var phi = mMemory.GetPhi(phiBlock);
				if (phi == null)
				{
					phi = mMemory.CreatePhi(phiBlock);
					newPhis.Add(phi);
				}
				else if (!existingPhis.Contains(phi))
					existingPhis.Add(phi);
				// The phi nodes are not complete until all are filled.
				mFixedPhis.Add(phi);
			}
			let preds = scope List<BasicBlock>();
			for (let phi in newPhis)
			{
				preds.Clear();
				phi.mBlock.GetPredecessors(preds);
				for (let pred in preds)
					phi.AddIncoming(GetPreviousDefFromEnd(pred, scope .()), pred);
			}
			firstNewPhi = mInsertedPhis.Count;
			for (let phi in newPhis)
			{
				mInsertedPhis.Add(phi);
				fixups.Add(phi);
			}
			fixups.Add(def);
		}

		let endOfNewPhis = mInsertedPhis.Count;
		FixupDefs(fixups);
		if (endOfNewPhis != firstNewPhi)
		{
			let phis = scope List<MemoryPhi>();
			phis.AddRange(Span<MemoryPhi>(mInsertedPhis.Ptr + firstNewPhi, endOfNewPhis - firstNewPhi));
			TryRemoveTrivialPhis(phis);
		}
		if (renameUses)
			RenameBelow(block, existingPhis);
	}

	/// Makes the next definitions on all paths follow on the given ones.
	void FixupDefs(List<MemoryAccess> defs)
	{
		let seen = scope HashSet<BasicBlock>();
		let work = scope List<BasicBlock>();
		let successors = scope List<BasicBlock>();
		for (let def in defs)
		{
			if (def.mIsRemoved)
				continue;
			if (def is MemoryPhi)
				mFixedPhis.Remove(def);
			if (let next = def.mNextDef as MemoryDef)
			{
				next.Defining = def;
				continue;
			}
			successors.Clear();
			def.mBlock.GetSuccessors(successors);
			for (let successor in successors)
			{
				if (let phi = mMemory.GetPhi(successor))
					SetPhiValue(phi, def.mBlock, def);
				else
					work.Add(successor);
			}
			while (!work.IsEmpty)
			{
				let block = work.PopBack();
				if (let first = mMemory.GetFirstDef(block))
				{
					((MemoryDef)first).Defining = def;
					continue;
				}
				successors.Clear();
				block.GetSuccessors(successors);
				for (let successor in successors)
				{
					if (let phi = mMemory.GetPhi(successor))
						SetPhiValue(phi, block, def);
					else if (seen.Add(successor))
						work.Add(successor);
				}
			}
		}
	}

	/// Makes an access for a new instruction. It has to be connected with InsertUse or InsertDef unless the defining
	/// access is right. Null if the instruction does not touch memory.
	public MemoryUseOrDef CreateInBlock(Instruction inst, MemoryAccess defining, BasicBlock block, MemorySSA.Place place)
	{
		let access = mMemory.CreateDefinedAccess(inst, defining);
		if (access != null)
			mMemory.Insert(access, block, place);
		return access;
	}

	public MemoryUseOrDef CreateBefore(Instruction inst, MemoryAccess defining, MemoryAccess next)
	{
		let access = mMemory.CreateDefinedAccess(inst, defining);
		mMemory.InsertBefore(access, next.mBlock, next);
		return access;
	}

	public MemoryUseOrDef CreateAfter(Instruction inst, MemoryAccess defining, MemoryAccess previous)
	{
		let access = mMemory.CreateDefinedAccess(inst, defining);
		mMemory.InsertBefore(access, previous.mBlock, previous.mNext);
		return access;
	}

	// Moving

	void Detach(MemoryUseOrDef access)
	{
		for (let use in access.Uses)
		{
			if (let phi = use.mUser as MemoryPhi)
				mFixedPhis.Add(phi);
		}
		if (access.HasUses)
			access.ReplaceAllUsesWith(access.Defining);
	}

	void Attach(MemoryUseOrDef access)
	{
		if (let def = access as MemoryDef)
			InsertDef(def, true);
		else
			InsertUse((MemoryUse)access, true);
		mFixedPhis.Clear();
	}

	void MoveTo(MemoryUseOrDef access, BasicBlock block, MemoryAccess next)
	{
		Detach(access);
		mMemory.Move(access, block, next);
		Attach(access);
	}

	public void MoveBefore(MemoryUseOrDef access, MemoryUseOrDef next) => MoveTo(access, next.mBlock, next);
	public void MoveAfter(MemoryUseOrDef access, MemoryUseOrDef previous) => MoveTo(access, previous.mBlock, (previous.mNext == access) ? access.mNext : previous.mNext);

	public void MoveToPlace(MemoryUseOrDef access, BasicBlock block, MemorySSA.Place place)
	{
		if (place == .BeforeTerminator)
		{
			if (let termAccess = mMemory.GetAccess(block.Terminator))
			{
				MoveBefore(access, termAccess);
				return;
			}
		}
		Detach(access);
		mMemory.Move(access, block, (place == .BeforeTerminator) ? .End : place);
		Attach(access);
	}

	/// The instructions from start on were moved from one block to the end of another.
	void MoveAllAccesses(BasicBlock from, BasicBlock to, Instruction start)
	{
		if (mMemory.GetBlock(from) == null)
			return;
		MemoryAccess next = null;
		for (var inst = start; (inst != null) && (next == null); inst = inst.mNext)
			next = mMemory.GetAccess(inst);
		while (next != null)
		{
			let access = (MemoryUseOrDef)next;
			next = access.mNext;
			mMemory.Move(access, to, MemorySSA.Place.End);
		}
		// A phi node of an otherwise empty block may be left over.
		if (let phi = mMemory.GetPhi(from))
			TryRemoveTrivialPhi(phi);
	}

	void ReplaceIncomingBlock(BasicBlock of, BasicBlock from, BasicBlock to)
	{
		let successors = scope List<BasicBlock>();
		of.GetSuccessors(successors);
		for (let successor in successors)
		{
			let phi = mMemory.GetPhi(successor);
			if (phi != null)
				phi.mBlocks[phi.mBlocks.IndexOf(from)] = to;
		}
	}

	/// A block was split: the instructions from start on, including the terminator, are now in the new block.
	public void MoveAllAfterSplit(BasicBlock from, BasicBlock to, Instruction start)
	{
		MoveAllAccesses(from, to, start);
		ReplaceIncomingBlock(to, from, to);
	}

	/// The instructions of a block, start being the first, were moved to its only predecessor, including the terminator.
	public void MoveAllAfterMerge(BasicBlock from, BasicBlock to, Instruction start)
	{
		MoveAllAccesses(from, to, start);
		ReplaceIncomingBlock(to, from, to);
	}

	/// The instructions of a block, start being the first, if there are any, were moved to its only predecessor, except for
	/// the jump to successor. The branch of the predecessor will lead there.
	public void MoveAllAfterHoist(BasicBlock from, BasicBlock to, Instruction start, BasicBlock successor)
	{
		MoveAllAccesses(from, to, start);
		if (let phi = mMemory.GetPhi(successor))
			phi.mBlocks[phi.mBlocks.IndexOf(from)] = to;
	}

	/// The edges from some predecessors of a block now go through a new block. With mergedEdges, several edges from one
	/// block may have become one.
	public void WireOldPredecessorsToNewBlock(BasicBlock old, BasicBlock newBlock, Span<BasicBlock> preds, bool mergedEdges = true)
	{
		let phi = mMemory.GetPhi(old);
		if (phi == null)
			return;
		let oldPreds = scope List<BasicBlock>();
		old.GetPredecessors(oldPreds);
		if (oldPreds.Count == 1)
		{
			mMemory.Move(phi, newBlock, MemorySSA.Place.Beginning);
			return;
		}
		let newPhi = mMemory.CreatePhi(newBlock);
		let moved = scope HashSet<BasicBlock>();
		for (let pred in preds)
			moved.Add(pred);
		phi.RemoveIncomingIf(scope (value, pred) =>
			{
				if (!moved.Contains(pred))
					return false;
				newPhi.AddIncoming(value, pred);
				if (!mergedEdges)
					moved.Remove(pred);
				return true;
			});
		phi.AddIncoming(newPhi, newBlock);
		TryRemoveTrivialPhi(newPhi);
	}

	/// All back edges of a loop now go through one new block.
	public void InsertUniqueBackedge(BasicBlock header, BasicBlock preheader, BasicBlock backedge)
	{
		let phi = mMemory.GetPhi(header);
		if (phi == null)
			return;
		let newPhi = mMemory.CreatePhi(backedge);
		for (int i < phi.NumIncoming)
		{
			if (phi.mBlocks[i] != preheader)
				newPhi.AddIncoming(phi.GetIncomingValue(i), phi.mBlocks[i]);
		}
		let outside = phi.GetValueFor(preheader);
		phi.SetIncomingValue(0, outside);
		phi.mBlocks[0] = preheader;
		for (int i = phi.NumIncoming - 1; i >= 1; i--)
			phi.RemoveIncoming(i);
		phi.AddIncoming(newPhi, backedge);
		TryRemoveTrivialPhi(newPhi);
	}

	// Removing

	/// Removes the access of an instruction that is about to be erased. Users then follow on its defining access. With
	/// optimizePhis, phi nodes that become trivial go, too.
	public void Remove(MemoryAccess access, bool optimizePhis = false)
	{
		MemoryAccess target;
		if (let phi = access as MemoryPhi)
			target = phi.SingleValue;
		else
			target = ((MemoryUseOrDef)access).Defining;
		let phis = scope SetVector<MemoryPhi>();
		if (!(access is MemoryUse) && access.HasUses)
		{
			Debug.Assert((target != null) && (target != access));
			access.mReplacement = target;
			while (access.HasUses)
			{
				let use = access.mUseList;
				let user = use.mUser;
				if (let useOrDef = user as MemoryUseOrDef)
					useOrDef.ResetOptimized();
				else if (optimizePhis)
					phis.Add((MemoryPhi)user);
				use.Set(target);
			}
		}
		mMemory.Remove(access);
		for (int i = phis.Count - 1; i >= 0; i--)
		{
			if (!phis[i].mIsRemoved)
				TryRemoveTrivialPhi(phis[i]);
		}
	}

	/// Also for instructions without an access.
	public void Remove(Instruction inst, bool optimizePhis = false)
	{
		if (let access = mMemory.GetAccess(inst))
			Remove(access, optimizePhis);
	}

	/// Drops the accesses of blocks that are about to be deleted. Their terminators still exist.
	public void RemoveBlocks(HashSet<BasicBlock> order, Span<BasicBlock> blocks)
	{
		let successors = scope List<BasicBlock>();
		for (let block in blocks)
		{
			successors.Clear();
			block.GetSuccessors(successors);
			for (let successor in successors)
			{
				if (order.Contains(successor))
					continue;
				let phi = mMemory.GetPhi(successor);
				if (phi == null)
					continue;
				phi.RemoveIncomingBlock(block);
				TryRemoveTrivialPhi(phi);
			}
			for (var access = mMemory.GetBlock(block)?.mFirst; access != null; access = access.mNext)
				access.DropAllReferences();
		}
		for (let block in blocks)
		{
			while (mMemory.GetBlock(block) != null)
				mMemory.Remove(mMemory.GetBlock(block).mFirst);
		}
	}

	public void RemoveEdge(BasicBlock from, BasicBlock to)
	{
		let phi = mMemory.GetPhi(to);
		if (phi == null)
			return;
		phi.RemoveIncomingBlock(from);
		TryRemoveTrivialPhi(phi);
	}

	/// Several edges between two blocks became one.
	public void RemoveDuplicateEdges(BasicBlock from, BasicBlock to)
	{
		let phi = mMemory.GetPhi(to);
		if (phi == null)
			return;
		bool found = false;
		phi.RemoveIncomingIf(scope [&](value, pred) =>
			{
				if (pred != from)
					return false;
				let isDuplicate = found;
				found = true;
				return isDuplicate;
			});
		TryRemoveTrivialPhi(phi);
	}

	/// The instruction is about to become unreachable, together with everything behind it in its block.
	public void ChangeToUnreachable(Instruction inst)
	{
		let block = inst.mParent;
		for (var next = inst; next != null; next = next.mNext)
			Remove(next);
		let successors = scope List<BasicBlock>();
		block.GetSuccessors(successors);
		let phis = scope List<MemoryPhi>();
		for (let successor in successors)
		{
			RemoveDuplicateEdges(block, successor);
			if (let phi = mMemory.GetPhi(successor))
			{
				phi.RemoveIncomingBlock(block);
				phis.Add(phi);
			}
		}
		TryRemoveTrivialPhis(phis);
	}
}
