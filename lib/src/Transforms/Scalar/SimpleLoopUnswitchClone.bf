// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/SimpleLoopUnswitch.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Scalar;

/// Copies of the loop
extension LoopUnswitch
{
	/// Replaces the branch in the preheader by one on copies of the instructions that compute the condition.
	void BuildPartiallyInvariantBranch(BasicBlock block, List<Value> toCopy, bool direction, BasicBlock toUnswitched, BasicBlock toNormal,
		Instruction old)
	{
		let map = scope ValueMap();
		let end = block.Terminator;
		for (int i = toCopy.Count - 1; i >= 0; i--)
		{
			let inst = (Instruction)toCopy[i];
			let copy = inst.Clone();
			map.AddAtom(inst.DebugLoc);
			copy.InsertBefore(end);
			map.Remap(copy);
			map.Set(inst, copy);
			let use = mMemory?.mMemory.GetAccess(inst) as MemoryUse;
			if (use == null)
				continue;
			var defining = use.Defining;
			while (mLoop.Contains(defining.mBlock))
			{
				if (let phi = defining as MemoryPhi)
					defining = phi.GetValueFor(mLoop.Preheader);
				else
					defining = ((MemoryDef)defining).Defining;
			}
			mMemory.CreateInBlock(copy, defining, block, .BeforeTerminator);
		}
		let weights = (toCopy[0] == SkipTrivialSelect(old.GetOperand(0))) ? old.GetMetadata((.)MDKind.Prof) : null;
		ReplaceByBranch(end, map.Find(toCopy[0]), direction ? toUnswitched : toNormal, direction ? toNormal : toUnswitched, weights, true);
	}

	/// Copies what is reached in the loop if the terminator of decision goes to unswitched, together with the preheader and the
	/// exits. Exits are split so that the originals and copies lead to common blocks.
	BasicBlock CloneBlocks(BasicBlock preheader, List<BasicBlock> exits, BasicBlock decision, BasicBlock unswitched,
		Dictionary<BasicBlock, BasicBlock> dominating, ValueMap map, List<CFGUpdate> updates)
	{
		let newBlocks = scope List<BasicBlock>();
		BasicBlock Clone(BasicBlock block)
		{
			let copy = Cloning.CloneBasicBlock(block, map, ".us");
			BasicBlockUtils.MoveBefore(copy, preheader);
			newBlocks.Add(copy);
			map.Set(block, copy);
			return copy;
		}
		bool IsSkipped(BasicBlock block) => dominating.TryGetValue(block, let successor) && (successor != unswitched);
		let symbols = mFunc.mSymbols;

		let newPreheader = Clone(preheader);
		for (let block in mLoop.mBlocks)
		{
			if (!IsSkipped(block))
				Clone(block);
		}
		for (let exit in exits)
		{
			if (IsSkipped(exit))
				continue;
			let merged = SplitExit(exit);
			Local.TakeName(merged, exit);
			symbols.SetName(exit, scope $"{merged.Name}.split");
			let copy = Clone(exit);
			var clone = copy.mFirst;
			for (var inst = exit.mFirst; inst != exit.mLast; inst = inst.mNext)
			{
				if (let phi = inst as PHINode)
					mEvolution.ForgetLcssaPhiWithNewPredecessor(mLoop, phi);
				let position = merged.FirstInsertionPoint;
				let phi = new PHINode(inst.mType, 2);
				merged.Insert(phi, position);
				symbols.SetName(phi, ".us-phi");
				phi.DebugLoc = position.DebugLoc;
				inst.ReplaceAllUsesWith(phi);
				phi.AddIncoming(inst, exit);
				phi.AddIncoming(clone, copy);
				clone = clone.mNext;
			}
		}
		let assumptions = mContext.mAnalyses.Get<AssumptionCache>(mFunc);
		for (let block in newBlocks)
		{
			for (let inst in block.Instructions)
			{
				map.RemapWithRecords(inst);
				if (inst.IntrinsicID == .Assume)
					assumptions.Register((CallBase)inst);
			}
		}
		// Edges from blocks without a copy
		for (let block in mLoop.mBlocks)
		{
			if (!IsSkipped(block))
				continue;
			for (let successor in block.GetSuccessors(.. scope .()))
			{
				if (let copy = map.Find(successor) as BasicBlock)
				{
					for (let phi in copy.Phis)
					{
						int i = 0;
						while (phi.GetIncomingBlock(i) != block)
							i++;
						phi.RemoveIncoming(i);
					}
				}
			}
		}
		let newDecision = (BasicBlock)map.Find(decision);
		for (let successor in decision.GetSuccessors(.. scope .()))
		{
			if (successor == unswitched)
				continue;
			if (let copy = map.Find(successor) as BasicBlock)
				copy.RemovePredecessor(newDecision);
		}
		let newSuccessor = (BasicBlock)map.Find(unswitched);
		let end = newDecision.Terminator;
		let condition = end.GetOperand(0);
		Jump(newDecision, newSuccessor, end.DebugLoc);
		map.Remove(decision.Terminator);
		end.EraseFromParent();
		// The map must not keep copies that go away.
		let gone = scope HashSet<Value>();
		Local.RecursivelyDeleteTriviallyDeadInstructions(condition, null, scope (inst) => { gone.Add(inst); });
		if (!gone.IsEmpty)
		{
			for (let block in mLoop.mBlocks)
			{
				for (let inst in block.Instructions)
				{
					if (gone.Contains(map.Find(inst)))
						map.Remove(inst);
				}
			}
		}
		for (let phi in newSuccessor.Phis)
		{
			bool found = false;
			for (int i = phi.NumIncoming - 1; i >= 0; i--)
			{
				if (phi.GetIncomingBlock(i) != newDecision)
					continue;
				if (found)
					phi.RemoveIncoming(i);
				found = true;
			}
		}
		let successors = scope HashSet<BasicBlock>();
		for (let block in newBlocks)
		{
			successors.Clear();
			for (let successor in block.GetSuccessors(.. scope .()))
			{
				if (successors.Add(successor))
					updates.Add(.Insert(block, successor));
			}
		}
		return newPreheader;
	}

	void FillClonedLoop(Loop old, Loop copy, ValueMap map)
	{
		for (let block in old.mBlocks)
		{
			let clone = (BasicBlock)map.Find(block);
			copy.AddBlockEntry(clone);
			if (mLoops.GetLoop(block) == old)
				mLoops.mLoops[clone] = copy;
		}
	}

	/// All blocks of the loops have been copied.
	Loop CloneNest(Loop root, Loop parent, ValueMap map)
	{
		let result = new Loop();
		AddLoop(result, parent);
		FillClonedLoop(root, result, map);
		let work = scope List<(Loop parent, Loop loop)>();
		void AddChildren(Loop loop, Loop copy)
		{
			for (int i = loop.mSubLoops.Count - 1; i >= 0; i--)
				work.Add((copy, (Loop)loop.mSubLoops[i]));
		}
		AddChildren(root, result);
		while (!work.IsEmpty)
		{
			let (newParent, loop) = work.PopBack();
			let copy = new Loop();
			newParent.AddChild(copy);
			FillClonedLoop(loop, copy, map);
			AddChildren(loop, copy);
		}
		return result;
	}

	/// Finds out which of the copied blocks form loops and where these belong.
	void BuildClonedLoops(List<BasicBlock> exits, ValueMap map, List<Loop> newLoops)
	{
		let newPreheader = (BasicBlock)map.Find(mLoop.Preheader), newHeader = (BasicBlock)map.Find(mLoop.Header);
		Loop parent = null;
		let newExits = scope List<BasicBlock>();
		let exitLoops = scope Dictionary<BasicBlock, Loop>();
		for (let exit in exits)
		{
			let copy = map.Find(exit) as BasicBlock;
			let loop = mLoops.GetLoop(exit);
			if ((copy == null) || (loop == null))
				continue;
			exitLoops[copy] = loop;
			newExits.Add(copy);
			if ((parent == null) || ((parent != loop) && parent.Contains(loop)))
				parent = loop;
		}
		let copies = scope SetVector<BasicBlock>();
		for (let block in mLoop.mBlocks)
		{
			if (let copy = map.Find(block) as BasicBlock)
				copies.Add(copy);
		}
		// The new loop consists of what leads back to the header.
		let work = scope List<BasicBlock>();
		let inside = scope HashSet<BasicBlock>();
		for (let pred in newHeader.GetPredecessors(.. scope .()))
		{
			if ((pred != newPreheader) && inside.Add(pred) && (pred != newHeader))
				work.Add(pred);
		}
		if (!inside.IsEmpty)
		{
			inside.Add(newHeader);
			while (!work.IsEmpty)
			{
				for (let pred in work.PopBack().GetPredecessors(.. scope .()))
				{
					if (copies.Contains(pred) && inside.Add(pred))
						work.Add(pred);
				}
			}
			let loop = new Loop();
			if (parent != null)
				mLoops.AddBlock(newPreheader, parent);
			AddLoop(loop, parent);
			newLoops.Add(loop);
			for (let block in mLoop.mBlocks)
			{
				let copy = map.Find(block) as BasicBlock;
				if ((copy == null) || !inside.Contains(copy))
					continue;
				if (mLoops.GetLoop(block) == mLoop)
				{
					mLoops.AddBlock(copy, loop);
					continue;
				}
				// Those of inner loops get their loop below.
				for (var outer = loop; outer != null; outer = outer.Parent)
					outer.AddBlockEntry(copy);
			}
			for (let child in mLoop.mSubLoops)
			{
				let header = map.Find(child.Header) as BasicBlock;
				if ((header != null) && inside.Contains(header))
					CloneNest((Loop)child, loop, map);
			}
		}
		// The rest belongs to the loops that it exits to.
		let unlooped = scope HashSet<BasicBlock>();
		if (inside.IsEmpty)
			unlooped.Add(newPreheader);
		for (let copy in copies)
		{
			if (!inside.Contains(copy))
				unlooped.Add(copy);
		}
		let ordered = scope List<BasicBlock>(newExits.GetEnumerator());
		SortByDepth(ordered, scope (block) => exitLoops[block].Depth);
		while (!unlooped.IsEmpty && !ordered.IsEmpty)
		{
			let exit = ordered.PopBack();
			let loop = exitLoops[exit];
			work.Add(exit);
			while (!work.IsEmpty)
			{
				let block = work.PopBack();
				if (block == newPreheader)
					continue;
				for (let pred in block.GetPredecessors(.. scope .()))
				{
					if (!unlooped.Remove(pred))
						continue;
					exitLoops[pred] = loop;
					work.Add(pred);
				}
			}
		}
		void AddToExitLoop(BasicBlock block)
		{
			if (exitLoops.TryGetValue(block, let loop))
				mLoops.AddBlock(block, loop);
		}
		AddToExitLoop(newPreheader);
		for (let copy in copies)
			AddToExitLoop(copy);
		for (let exit in newExits)
			AddToExitLoop(exit);
		for (let child in mLoop.mSubLoops)
		{
			let header = map.Find(child.Header) as BasicBlock;
			if ((header == null) || inside.Contains(header))
				continue;
			// The blocks were put into the loops around it one by one above.
			newLoops.Add(CloneNest((Loop)child, exitLoops.TryGetValue(header, let loop) ? loop : null, map));
		}
	}

	/// Keeps the order of equals.
	static void SortByDepth(List<BasicBlock> blocks, delegate int(BasicBlock) getDepth)
	{
		for (int i = 1; i < blocks.Count; i++)
		{
			let block = blocks[i];
			let depth = getDepth(block);
			int j = i;
			for (; (j > 0) && (getDepth(blocks[j - 1]) > depth); j--)
				blocks[j] = blocks[j - 1];
			blocks[j] = block;
		}
	}

	void EraseBlocks(List<BasicBlock> dead)
	{
		if (mMemory != null)
		{
			let set = scope HashSet<BasicBlock>();
			for (let block in dead)
				set.Add(block);
			mMemory.RemoveBlocks(set, dead);
		}
		for (let block in dead)
		{
			for (let inst in block.Instructions)
			{
				if (inst.HasUses)
					inst.ReplaceAllUsesWith(PoisonValue.Get(inst.mType));
			}
		}
		for (let block in dead)
		{
			while (block.mFirst != null)
				block.mFirst.EraseFromParent();
		}
		BasicBlockUtils.EraseDetachedBlocks(dead);
	}

	void EraseDeadClones(List<BasicBlock> exits, List<ValueMap> maps)
	{
		let dead = scope List<BasicBlock>();
		void Check(BasicBlock block)
		{
			for (let map in maps)
			{
				let copy = map.Find(block) as BasicBlock;
				if ((copy == null) || mTree.IsReachable(copy))
					continue;
				for (let successor in copy.GetSuccessors(.. scope .()))
					successor.RemovePredecessor(copy, true);
				dead.Add(copy);
				map.Remove(block);
			}
		}
		for (let block in mLoop.mBlocks)
			Check(block);
		for (let exit in exits)
			Check(exit);
		EraseBlocks(dead);
	}

	/// Erases blocks of the original loop that cannot be reached any more, and behind it.
	void EraseDeadBlocks(List<BasicBlock> exits)
	{
		let dead = scope SetVector<BasicBlock>();
		let work = scope List<BasicBlock>(exits.GetEnumerator());
		work.AddRange(mLoop.mBlocks);
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			if (dead.Contains(block) || mTree.IsReachable(block))
				continue;
			for (let successor in block.GetSuccessors(.. scope .()))
			{
				successor.RemovePredecessor(block, true);
				work.Add(successor);
			}
			dead.Add(block);
		}
		if (dead.IsEmpty)
			return;
		exits.RemoveAll(scope (block) => dead.Contains(block));
		for (var loop = mLoop; loop != null; loop = loop.Parent)
			RemoveBlocks(loop, scope (block) => dead.Contains(block));
		for (int i = 0; i < mLoop.mSubLoops.Count; i++)
		{
			let child = (Loop)mLoop.mSubLoops[i];
			if (!dead.Contains(child.Header))
				continue;
			mContext.MarkDeleted(child);
			mEvolution.ForgetBlockAndLoopDispositions();
			mLoop.mSubLoops.RemoveAt(i--);
			delete child;
		}
		for (let block in dead)
			mLoops.mLoops.Remove(block);
		EraseBlocks(dead.mItems);
	}

	/// The blocks that still lead back to the header. Empty if it is no loop any more.
	void FindLoopBlocks(HashSet<BasicBlock> result)
	{
		let preheader = mLoop.Preheader, header = mLoop.Header;
		let work = scope List<BasicBlock>();
		for (let pred in header.GetPredecessors(.. scope .()))
		{
			if ((pred != preheader) && result.Add(pred) && (pred != header))
				work.Add(pred);
		}
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			if (block == header)
				continue;
			let inner = mLoops.GetLoop(block);
			if ((inner != null) && (inner != mLoop))
			{
				let innerPreheader = inner.Preheader;
				if (!result.Add(innerPreheader))
					continue;
				for (let innerBlock in inner.mBlocks)
					result.Add(innerBlock);
				work.Add(innerPreheader);
				continue;
			}
			for (let pred in block.GetPredecessors(.. scope .()))
			{
				if (mLoop.Contains(pred) && result.Add(pred))
					work.Add(pred);
			}
		}
	}

	/// Corrects the original loop after it lost edges. Returns whether it is still there.
	bool RebuildLoop(List<BasicBlock> exits, List<Loop> hoisted)
	{
		let preheader = mLoop.Preheader;
		Loop parent = null;
		let exitsInLoops = scope List<BasicBlock>();
		for (let exit in exits)
		{
			let loop = mLoops.GetLoop(exit);
			if (loop == null)
				continue;
			exitsInLoops.Add(exit);
			if ((parent == null) || ((parent != loop) && parent.Contains(loop)))
				parent = loop;
		}
		let kept = FindLoopBlocks(.. scope .());
		if (!kept.IsEmpty && (mLoop.Parent != parent))
		{
			for (var loop = mLoop.Parent; loop != parent; loop = loop.Parent)
				RemoveBlocks(loop, scope (block) => (block == preheader) || mLoop.Contains(block));
			SetLoop(preheader, parent);
			mLoop.Parent.RemoveChild(mLoop);
			AddLoop(mLoop, parent);
		}

		let unlooped = scope HashSet<BasicBlock>();
		for (let block in mLoop.mBlocks)
		{
			if (!kept.Contains(block))
				unlooped.Add(block);
		}
		if (kept.IsEmpty)
			unlooped.Add(preheader);
		RemoveBlocks(mLoop, scope (block) => !kept.Contains(block));

		void Assign(BasicBlock block, Loop loop)
		{
			let old = mLoops.GetLoop(block);
			if ((old != null) && ((old == mLoop) || !mLoop.Contains(old)))
				SetLoop(block, loop);
		}
		SortByDepth(exitsInLoops, scope (block) => mLoops.GetDepth(block));
		var previous = mLoop.Parent;
		let work = scope List<BasicBlock>();
		let found = scope List<BasicBlock>();
		while (!unlooped.IsEmpty && !exitsInLoops.IsEmpty)
		{
			let exit = exitsInLoops.PopBack();
			let loop = mLoops.GetLoop(exit);
			// What does not even lead to this exit is in none of the loops passed.
			for (; previous != loop; previous = previous.Parent)
				RemoveBlocks(previous, scope (block) => unlooped.Contains(block));
			work.Add(exit);
			while (!work.IsEmpty)
			{
				let block = work.PopBack();
				if (block == preheader)
					continue;
				for (let pred in block.GetPredecessors(.. scope .()))
				{
					if (!unlooped.Remove(pred))
						continue;
					found.Add(pred);
					work.Add(pred);
				}
			}
			for (let block in found)
				Assign(block, loop);
			found.Clear();
		}
		for (; previous != null; previous = previous.Parent)
			RemoveBlocks(previous, scope (block) => unlooped.Contains(block));
		for (let block in unlooped)
			Assign(block, null);

		// Inner loops may be behind it now.
		for (int i = 0; i < mLoop.mSubLoops.Count; i++)
		{
			let child = (Loop)mLoop.mSubLoops[i];
			if (kept.Contains(child.Header))
				continue;
			mLoop.mSubLoops.RemoveAt(i--);
			hoisted.Add(child);
			child.mParent = null;
			AddLoop(child, mLoops.GetLoop(child.Preheader));
		}
		if (!mLoop.mBlocks.IsEmpty)
			return true;
		if (mLoop.Parent != null)
			mLoop.Parent.RemoveChild(mLoop);
		else
			mLoops.mTopLevel.Remove(mLoop);
		mEvolution.ForgetBlockAndLoopDispositions();
		mContext.MarkDeleted(mLoop);
		delete mLoop;
		mLoop = null;
		return false;
	}

	/// Puts the decision in front of the loop and gives each result but one its own copy.
	void Unswitch(Instruction inst, List<Value> invariants, bool freeze, bool isInjected)
	{
		let decision = inst.mParent;
		let isBranch = inst.mOpcode == .Br;
		let isPartial = !mPartial.IsEmpty;
		let condition = SkipTrivialSelect(inst.GetOperand(0));
		let isFull = !isBranch || ((condition == invariants[0]) && !isPartial);
		// Which result of the invariants gets the copy?
		bool direction = true;
		if (!isFull && !Match(condition, m_LogicalOr()) && (Match(condition, m_LogicalAnd()) || (isPartial && !mPartialResult)))
			direction = false;
		let clonedIndex = direction ? 0 : 1;
		let retained = isBranch ? inst.GetSuccessor(1 - clonedIndex) : inst.SwitchDefault;
		let unswitched = scope SetVector<BasicBlock>();
		if (isBranch)
			unswitched.Add(inst.GetSuccessor(clonedIndex));
		else
		{
			for (int i < inst.NumCases)
			{
				if (inst.GetCaseBlock(i) != retained)
					unswitched.Add(inst.GetCaseBlock(i));
			}
		}

		let original = mLoop, parent = mLoop.Parent;
		let order = scope List<BasicBlock>();
		if (mMemory != null)
		{
			let search = scope LoopBlocksDFS(mLoop, mLoops);
			for (int i < search.Count)
				order.Add(search.GetRPO(i));
		}
		var outer = mLoop;
		let exits = mLoop.GetUniqueExitBlocks(.. scope .());
		for (let exit in exits)
		{
			let loop = GetTopMostExitingLoop(exit);
			if (loop == null)
			{
				outer = null;
				break;
			}
			if ((loop != outer) && loop.Contains(outer))
				outer = loop;
		}
		if (outer != null)
			mEvolution.ForgetLoop(outer);
		else
			mEvolution.ForgetTopmostLoop(mLoop);
		mEvolution.ForgetBlockAndLoopDispositions();

		let dominating = scope Dictionary<BasicBlock, BasicBlock>();
		void AddDominated(BasicBlock successor)
		{
			if (!IsOnlyEntry(decision, successor))
				return;
			for (let block in mTree.GetDescendants(successor, .. scope .()))
				dominating[block] = successor;
		}
		AddDominated(retained);
		for (let successor in unswitched)
			AddDominated(successor);

		let split = mLoop.Preheader;
		let preheader = BasicBlockUtils.SplitEdge(split, mLoop.Header, mTree, mLoops, mMemory);
		let updates = scope List<CFGUpdate>();
		let maps = scope List<ValueMap>();
		defer { for (let map in maps) delete map; }
		let newPreheaders = scope Dictionary<BasicBlock, BasicBlock>();
		for (let successor in unswitched)
		{
			let map = new ValueMap();
			maps.Add(map);
			newPreheaders[successor] = CloneBlocks(preheader, exits, decision, successor, dominating, map, updates);
		}
		if ((inst.GetMetadata((.)MDKind.MakeImplicit) != null) && !scope LoopSafetyInfo(mLoop).IsGuaranteedToExecute(inst, mTree, mLoop))
			inst.SetMetadata((.)MDKind.MakeImplicit, null);

		void UpdateMemoryForClones()
		{
			mTree.ApplyUpdates(updates);
			updates.Clear();
			if (isFull)
			{
				mMemory.RemoveDuplicateEdges(decision, retained);
				for (let successor in unswitched)
					mMemory.RemoveDuplicateEdges(decision, successor);
			}
			for (let map in maps)
				mMemory.UpdateForClonedLoop(order, exits, map, true);
			mMemory.UpdateExitsForClonedLoop(exits, maps, mTree);
		}
		if (isFull)
		{
			split.Terminator.EraseFromParent();
			let location = inst.DebugLoc;
			// Keeps the edges until MemorySSA has seen the copies.
			let temporary = inst.Clone();
			decision.Insert(temporary);
			inst.MoveTo(split, null);
			DebugInfo.DropLocation(inst);
			for (int i < inst.NumSuccessors)
			{
				let successor = inst.GetSuccessor(i);
				let isRetained = isBranch ? (i != clonedIndex) : (successor == retained);
				inst.SetSuccessor(i, isRetained ? preheader : newPreheaders[successor]);
			}
			let value = isBranch ? condition : inst.GetOperand(0);
			inst.SetOperand(0, freeze ? Freeze(value, inst) : value);
			for (let successor in unswitched)
				updates.Add(.Insert(split, newPreheaders[successor]));
			if (mMemory != null)
			{
				UpdateMemoryForClones();
				for (let successor in unswitched)
					mMemory.RemoveEdge(decision, successor);
			}
			if (isBranch)
				unswitched[0].RemovePredecessor(decision);
			else
			{
				for (int i < temporary.NumCases)
					temporary.GetCaseBlock(i).RemovePredecessor(decision);
			}
			for (let successor in unswitched)
				updates.Add(.Delete(decision, successor));
			Jump(decision, retained, location);
			temporary.EraseFromParent();
		}
		else
		{
			let newPreheader = newPreheaders[unswitched[0]];
			if (isPartial)
				BuildPartiallyInvariantBranch(split, invariants, direction, newPreheader, preheader, inst);
			else
				BuildPartialBranch(split, invariants, direction, newPreheader, preheader, inst, inst);
			updates.Add(.Insert(split, newPreheader));
			if (mMemory != null)
				UpdateMemoryForClones();
		}
		mTree.ApplyUpdates(updates);

		EraseDeadClones(exits, maps);
		let newLoops = scope List<Loop>(), hoisted = scope List<Loop>();
		for (let map in maps)
			BuildClonedLoops(exits, map, newLoops);
		EraseDeadBlocks(exits);
		let isStillLoop = RebuildLoop(exits, hoisted);

		// The invariants are known in both versions.
		if (isBranch && !isPartial)
		{
			let newPreheader = newPreheaders[unswitched[0]];
			let isKnownInCopy = isFull || (invariants.Count == 1);
			let context = mFunc.Context;
			for (let invariant in invariants)
			{
				for (let use in invariant.Uses)
				{
					let user = use.mUser as Instruction;
					if (user == null)
						continue;
					if (mTree.Dominates(preheader, user.mParent))
						use.Set(context.GetBool(!direction));
					else if (isKnownInCopy && mTree.Dominates(newPreheader, user.mParent))
						use.Set(context.GetBool(direction));
				}
			}
		}

		newLoops.AddRange(hoisted);
		for (let loop in newLoops)
		{
			UpdateLoop(loop);
			if (loop.Parent == null)
				outer = null;
		}
		if (isStillLoop)
		{
			UpdateLoop(mLoop);
			if (mLoop.Parent == null)
				outer = null;
		}
		if (outer != original)
		{
			for (var loop = parent; loop != outer; loop = loop.Parent)
				UpdateLoop(loop);
		}
		newLoops.RemoveAll(scope (loop) => loop.Parent != parent);
		Finish(isStillLoop, isPartial, isInjected, newLoops);
	}
}
