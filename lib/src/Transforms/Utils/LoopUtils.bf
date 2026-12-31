// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/LoopUtils.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

static class LoopUtils
{
	/// Makes sure that the exits of a loop are only entered from inside.
	public static bool FormDedicatedExitBlocks(Loop loop, DominatorTree tree, LoopInfo loops, bool preserveLCSSA, MemorySSAUpdater memory = null)
	{
		bool changed = false;
		let visited = scope HashSet<BasicBlock>();
		// A split may add blocks to this loop only if it is around an inner one, never at its exits.
		for (let block in loop.mBlocks)
		{
			for (let exit in block.GetSuccessors(.. scope .()))
			{
				if (!loop.Contains(exit) && visited.Add(exit))
					changed |= DedicateExit(loop, exit, tree, loops, preserveLCSSA, memory);
			}
		}
		return changed;
	}

	/// Deletes a loop that has a preheader and at most one exit block, which only it enters, and whose values are not used
	/// elsewhere except through phi nodes with one value each in the exit block. The preheader then leads to the exit.
	public static void DeleteDeadLoop(Loop loop, DominatorTree tree, ScalarEvolution evolution, LoopInfo loops, MemorySSA memory)
	{
		let preheader = loop.Preheader;
		let header = loop.Header;
		let exit = loop.UniqueExitBlock;
		if (evolution != null)
		{
			evolution.ForgetLoop(loop);
			evolution.ForgetBlockAndLoopDispositions();
		}

		if (memory != null)
			ForgetMemory(loop, preheader, exit, memory);
		let old = preheader.Terminator;
		let builder = scope IRBuilder(old);
		if (exit != null)
		{
			for (let phi in exit.Phis)
			{
				phi.SetIncomingBlock(0, preheader);
				for (int i = phi.NumIncoming - 1; i > 0; i--)
					phi.RemoveIncoming(i);
			}
			builder.Br(exit).DebugLoc = old.DebugLoc;
		}
		else
			builder.Unreachable().DebugLoc = old.DebugLoc;
		old.EraseFromParent();
		if (exit != null)
			tree.InsertEdge(preheader, exit);
		tree.DeleteEdge(preheader, header);

		// Unreachable blocks may still use values of the loop.
		let records = scope List<DbgRecord>();
		let seen = scope HashSet<DebugVariable>();
		for (let block in loop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.HasUses)
				{
					let poison = PoisonValue.Get(inst.mType);
					Local.ReplaceUsesWithIf(inst, poison, scope (use) =>
						{
							let user = use.mUser as Instruction;
							return (user == null) || !loop.Contains(user.mParent);
						});
				}
				if ((exit == null) || (inst.mDbgRecords == null))
					continue;
				// One record for each variable ends its locations behind the loop.
				for (let record in inst.mDbgRecords)
				{
					if (record.IsLabel || !seen.Add(.(record, true)))
						continue;
					record.Untrack();
					@record.Remove();
					records.Add(record);
				}
			}
		}
		for (int i = records.Count - 1; i >= 0; i--)
			exit.FirstInsertionPoint.AddDbgRecord(records[i], true);

		for (let block in loop.mBlocks)
		{
			for (let inst in block.Instructions)
				inst.DropAllReferences();
		}
		let blocks = scope List<BasicBlock>(loop.mBlocks.GetEnumerator());
		for (let block in blocks)
			loops.RemoveBlock(block);
		loops.Delete(loop);
		for (let block in blocks)
		{
			BasicBlockUtils.ForgetAddress(block);
			block.EraseFromParent();
		}
	}

	/// What follows a dead loop sees memory as it is before the loop.
	static void ForgetMemory(Loop loop, BasicBlock preheader, BasicBlock exit, MemorySSA memory)
	{
		let updater = scope MemorySSAUpdater(memory);
		let before = updater.GetDefAtEnd(preheader);
		void ReplaceOutside(MemoryAccess access)
		{
			if ((access == null) || (access is MemoryUse))
				return;
			for (var use = access.mUseList; use != null;)
			{
				let next = use.mNext;
				let user = (MemoryAccess)use.mUser;
				if (!loop.Contains(user.mBlock))
				{
					(user as MemoryUseOrDef)?.ResetOptimized();
					use.Set(before);
				}
				use = next;
			}
		}
		if (exit != null)
		{
			if (let phi = memory.GetPhi(exit))
			{
				ReplaceOutside(phi);
				memory.Remove(phi);
			}
		}
		let dead = scope HashSet<BasicBlock>();
		for (let block in loop.mBlocks)
		{
			dead.Add(block);
			for (var access = memory.GetBlock(block)?.mFirst; access != null; access = access.mNext)
				ReplaceOutside(access);
		}
		updater.RemoveBlocks(dead, loop.mBlocks);
	}

	/// Cuts the edge from the only latch to the header and dissolves the loop.
	public static void BreakLoopBackedge(Loop loop, DominatorTree tree, ScalarEvolution evolution, LoopInfo loops, MemorySSA memory)
	{
		let latch = loop.Latch;
		let header = loop.Header;
		let outermost = (Loop)loop.Outermost;
		evolution.ForgetLoop(loop);
		evolution.ForgetBlockAndLoopDispositions();
		let updater = (memory != null) ? scope:: MemorySSAUpdater(memory) : null;
		let branch = latch.Terminator;
		if ((branch.mOpcode == .Br) && (branch.NumSuccessors == 1))
			ChangeToUnreachable(branch, tree, updater);
		else if ((branch.mOpcode == .Br) && loop.IsExiting(latch))
		{
			let exit = branch.GetSuccessor(loop.Contains(branch.GetSuccessor(0)) ? 1 : 0);
			header.RemovePredecessor(latch);
			updater?.RemoveEdge(latch, header);
			let replacement = scope IRBuilder(branch).Br(exit);
			replacement.DebugLoc = null;
			replacement.CopyMetadata(branch, .Dbg, .Annotation);
			branch.EraseFromParent();
			tree.DeleteEdge(latch, header);
		}
		else
			ChangeToUnreachable(BasicBlockUtils.SplitEdge(latch, header, tree, loops, updater).Terminator, tree, updater);
		loops.Erase(loop);
		if (outermost != loop)
			scope LCSSA(tree, loops) { mEvolution = evolution }.FormRecursively(outermost);
	}

	/// Phi nodes with one value left stay, for LCSSA form.
	static void ChangeToUnreachable(Instruction inst, DominatorTree tree, MemorySSAUpdater updater)
	{
		let block = inst.mParent;
		let successors = block.GetSuccessors(.. scope .());
		updater?.ChangeToUnreachable(inst);
		Local.ChangeToUnreachable(inst, true);
		for (let successor in successors)
			tree.DeleteEdge(block, successor);
	}

	static bool DedicateExit(Loop loop, BasicBlock exit, DominatorTree tree, LoopInfo loops, bool preserveLCSSA, MemorySSAUpdater memory)
	{
		let inside = scope List<BasicBlock>();
		bool isDedicated = true;
		for (let pred in exit.GetPredecessors(.. scope .()))
		{
			if (!loop.Contains(pred))
			{
				isDedicated = false;
				continue;
			}
			if (pred.Terminator.mOpcode == .IndirectBr)
				return false;
			inside.Add(pred);
		}
		if (isDedicated)
			return false;
		BasicBlockUtils.SplitBlockPredecessors(exit, inside, ".loopexit", tree, loops, preserveLCSSA, memory);
		return true;
	}
}
