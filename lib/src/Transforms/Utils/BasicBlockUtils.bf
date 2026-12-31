// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/BasicBlockUtils.cpp and of splitBasicBlock in llvm/lib/IR/BasicBlock.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Utils;

static class BasicBlockUtils
{
	/// A location without what ties it to one key instruction.
	public static MDNode WithoutAtom(MDNode location)
	{
		if ((location == null) || (location.GetField("atomGroup") == null))
			return location;
		return DebugInfo.GetLocation(location.mContext, DebugInfo.GetNumber(location, "line"), DebugInfo.GetNumber(location, "column"),
			DebugInfo.GetNode(location, "scope"), DebugInfo.GetNode(location, "inlinedAt"), location.GetField("isImplicitCode") != null);
	}

	/// Phi nodes in the successors of block name to in place of from.
	public static void ReplaceSuccessorsPhiUses(BasicBlock block, BasicBlock from, BasicBlock to)
	{
		for (let successor in block.GetSuccessors(.. scope .()))
		{
			for (var inst = successor.mFirst; (inst != null) && (inst.mOpcode == .PHI); inst = inst.mNext)
				inst.ReplaceUsesOfWith(from, to);
		}
	}

	/// Moves start and everything behind it into a new block, which the old one jumps to.
	/// Debug records in front of start stay behind unless they are to move with it.
	public static BasicBlock SplitBasicBlock(Instruction start, StringView name = "", bool moveRecords = false)
	{
		let block = start.mParent, func = block.mFunc;
		let result = new BasicBlock(block.Context);
		func.Insert(result, block.mNext);
		func.mSymbols.SetName(result, name);
		let location = WithoutAtom(start.DebugLoc);
		block.MoveTail(start, result);
		let branch = new Instruction(.Br, block.Context.VoidType, result);
		block.Insert(branch);
		if (!moveRecords)
			branch.AbsorbDbgRecords(start.mDbgRecords, false);
		branch.DebugLoc = location;
		ReplaceSuccessorsPhiUses(result, block, result);
		return result;
	}

	/// Splits block in front of start or, when these come there, behind phi nodes and exception pads. The analyses given
	/// are updated.
	public static BasicBlock SplitBlock(BasicBlock block, Instruction start, DominatorTree tree = null, LoopInfo loops = null, StringView name = "")
	{
		var point = start;
		while ((point.mOpcode == .PHI) || point.IsEHPad)
			point = point.mNext;
		let result = SplitBasicBlock(point, name.IsEmpty ? scope:: $"{block.Name}.split" : name);
		let loop = loops?.GetLoop(block);
		if (loop != null)
			loops.AddBlock(result, loop);
		let node = tree?.GetNode(block);
		if (node != null)
		{
			let children = scope List<DomTreeNode<BasicBlock>>(node.mChildren.GetEnumerator());
			let newNode = tree.AddNewBlock(result, block);
			for (let child in children)
				tree.ChangeImmediateDominator(child.mBlock, newNode.mBlock);
		}
		return result;
	}

	/// Puts a block on an edge. LCSSA form is kept.
	public static BasicBlock SplitEdge(BasicBlock block, BasicBlock successor, DominatorTree tree = null, LoopInfo loops = null, MemorySSAUpdater memory = null,
		StringView name = "")
	{
		let terminator = block.Terminator;
		int index = 0;
		while (terminator.GetSuccessor(index) != successor)
			index++;
		if (CriticalEdges.IsCritical(terminator, index))
		{
			var options = CriticalEdgeOptions(tree, loops, memory);
			options.mPreserveLCSSA = true;
			let result = CriticalEdges.Split(terminator, index, options);
			if ((result != null) && !name.IsEmpty)
				result.SetName(name);
			return result;
		}
		if (terminator.NumSuccessors == 1)
		{
			let result = SplitBlock(block, terminator, tree, loops, name);
			memory?.MoveAllAfterSplit(block, result, result.mFirst);
			return result;
		}
		var pred = block;
		let result = SplitBlockPredecessors(successor, .(&pred, 1), "");
		tree?.ApplyUpdates(scope CFGUpdate[](.Insert(result, successor), .Insert(block, result), .Delete(block, successor)));
		if (let loop = loops?.GetLoop(successor))
			loops.AddBlock(result, loop);
		// Upstream splits the successor behind its debug records.
		result.Terminator.AbsorbDbgRecords(successor.FirstNonPhi.mDbgRecords, false);
		result.SetName(name.IsEmpty ? scope:: $"{successor.Name}.split" : name);
		return result;
	}

	static BasicBlock AddBranchBlock(BasicBlock tail, MDNode location)
	{
		let block = new BasicBlock(tail.Context);
		tail.mFunc.Insert(block, tail);
		let branch = new Instruction(.Br, tail.Context.VoidType, tail);
		block.Insert(branch);
		branch.DebugLoc = location;
		return block;
	}

	/// Splits the block in front of an instruction. When the condition holds, control passes a new block on the way, or
	/// another new one otherwise if withElse is set. Dominator trees must be recalculated.
	public static void SplitBlockAndInsertIfThenElse(Value condition, Instruction before, bool withElse, MDNode weights, out BasicBlock ifTrue,
		out BasicBlock ifFalse, DomTreeUpdater updater = null)
	{
		let head = before.mParent;
		let successors = scope List<BasicBlock>();
		if (updater != null)
		{
			for (let successor in head.GetSuccessors(.. scope .()))
			{
				if (!successors.Contains(successor))
					successors.Add(successor);
			}
		}
		let tail = SplitBasicBlock(before);
		ifTrue = AddBranchBlock(tail, before.DebugLoc);
		ifFalse = withElse ? AddBranchBlock(tail, before.DebugLoc) : tail;
		let old = head.mLast;
		let branch = new Instruction(.Br, head.Context.VoidType, condition, ifTrue, ifFalse);
		branch.SetMetadata((.)MDKind.Prof, weights);
		branch.DebugLoc = old.DebugLoc;
		branch.InsertBefore(old);
		old.EraseFromParent();
		if (updater == null)
			return;
		let updates = scope List<CFGUpdate>() { .Insert(head, ifTrue), .Insert(head, ifFalse), .Insert(ifTrue, tail) };
		if (withElse)
			updates.Add(.Insert(ifFalse, tail));
		for (let successor in successors)
			updates.Add(.Insert(tail, successor));
		for (let successor in successors)
			updates.Add(.Delete(head, successor));
		updater.ApplyUpdates(updates);
	}

	static Instruction AddBranch(BasicBlock from, BasicBlock to, MDNode location)
	{
		let branch = new Instruction(.Br, to.Context.VoidType, to);
		from.Insert(branch);
		branch.DebugLoc = location;
		return branch;
	}

	// Redirecting edges

	/// Gives some predecessors of block a new one to branch to, which goes on to block. Returns null for exception pads
	/// that cannot be split. In front of a landing pad a second new block takes the other predecessors.
	public static BasicBlock SplitBlockPredecessors(BasicBlock block, Span<BasicBlock> preds, StringView suffix, DominatorTree tree = null,
		LoopInfo loops = null, bool preserveLCSSA = false, MemorySSAUpdater memory = null)
	{
		let first = block.FirstNonPhi;
		if (first is LandingPadInst)
			return SplitLandingPadPredecessors(block, preds, suffix, scope $"{suffix}.split-lp", tree, loops, preserveLCSSA, memory);
		if (first.IsEHPad)
			return null;

		Loop loop = null;
		BasicBlock oldLatch = null;
		var location = first.DebugLoc;
		if ((loops != null) && loops.IsHeader(block))
		{
			loop = loops.GetLoop(block);
			location = loop.StartLocation;
			oldLatch = loop.Latch;
		}
		let result = MovePredecessors(block, preds, suffix, location, tree, loops, preserveLCSSA, memory);
		if (oldLatch != null)
		{
			// The options of the loop belong on its latch.
			let kind = block.Context.GetMDKind("llvm.loop");
			let newLatch = loop.Latch;
			if (newLatch != oldLatch)
			{
				newLatch.Terminator.SetMetadata(kind, oldLatch.Terminator.GetMetadata(kind));
				let inner = loops.GetLoop(oldLatch);
				if ((inner != null) && (inner.Latch != oldLatch))
					oldLatch.Terminator.SetMetadata(kind, null);
			}
		}
		return result;
	}

	static BasicBlock MovePredecessors(BasicBlock block, Span<BasicBlock> preds, StringView suffix, MDNode location, DominatorTree tree,
		LoopInfo loops, bool preserveLCSSA, MemorySSAUpdater memory)
	{
		let result = new BasicBlock(block.Context);
		block.mFunc.Insert(result, block);
		block.mFunc.mSymbols.SetName(result, scope $"{block.Name}{suffix}");
		let branch = AddBranch(result, block, location);
		for (let pred in preds)
		{
			Debug.Assert(pred.Terminator.mOpcode != .IndirectBr);
			pred.Terminator.ReplaceUsesOfWith(block, result);
		}
		let hasLoopExit = UpdateAnalyses(block, result, preds, tree, loops, preserveLCSSA, memory);
		if (preds.IsEmpty)
		{
			for (var inst = block.mFirst; inst.mOpcode == .PHI; inst = inst.mNext)
				((PHINode)inst).AddIncoming(block.Context.GetPoison(inst.mType), result);
		}
		else
			SplitPhis(block, result, preds, branch, hasLoopExit);
		return result;
	}

	/// Returns whether one of the edges leaves a loop and phi nodes must remain for it.
	static bool UpdateAnalyses(BasicBlock old, BasicBlock newBlock, Span<BasicBlock> preds, DominatorTree tree, LoopInfo loops, bool preserveLCSSA,
		MemorySSAUpdater memory)
	{
		if (tree != null)
		{
			if (old == tree.mRootNode.mBlock)
				tree.SetNewRoot(newBlock);
			else
				tree.SplitBlock(newBlock);
		}
		memory?.WireOldPredecessorsToNewBlock(old, newBlock, preds);
		if (loops == null)
			return false;

		let loop = loops.GetLoop(old);
		bool isLoopEntry = loop != null, isNewHeader = false, hasLoopExit = false;
		for (let pred in preds)
		{
			// Unreachable predecessors are in no loop.
			if (!tree.IsReachable(pred))
				continue;
			let predLoop = loops.GetLoop(pred);
			if (preserveLCSSA && (predLoop != null) && !predLoop.Contains(old))
				hasLoopExit = true;
			if (loop == null)
				continue;
			if (loop.Contains(pred))
				isLoopEntry = false;
			else
				isNewHeader = true;
		}
		if (loop == null)
			return hasLoopExit;
		if (!isLoopEntry)
		{
			loops.AddBlock(newBlock, loop);
			if (isNewHeader)
				loop.MoveToHeader(newBlock);
			return hasLoopExit;
		}
		// The new block belongs to the innermost loop around both a predecessor and the old block.
		Loop innermost = null;
		for (let pred in preds)
		{
			var predLoop = loops.GetLoop(pred);
			while ((predLoop != null) && !predLoop.Contains(old))
				predLoop = predLoop.Parent;
			if ((predLoop != null) && ((innermost == null) || (innermost.Depth < predLoop.Depth)))
				innermost = predLoop;
		}
		if (innermost != null)
			loops.AddBlock(newBlock, innermost);
		return hasLoopExit;
	}

	/// Moves the phi entries for preds into newBlock, where a phi node merges them if they differ or must have one.
	static void SplitPhis(BasicBlock old, BasicBlock newBlock, Span<BasicBlock> preds, Instruction branch, bool hasLoopExit)
	{
		let moved = scope HashSet<BasicBlock>();
		for (let pred in preds)
			moved.Add(pred);
		for (var inst = old.mFirst; inst.mOpcode == .PHI; inst = inst.mNext)
		{
			let phi = (PHINode)inst;
			Value common = null;
			if (!hasLoopExit)
			{
				common = phi.GetValueFor(preds[0]);
				for (int i < phi.NumIncoming)
				{
					if (moved.Contains(phi.GetIncomingBlock(i)) && (phi.GetIncomingValue(i) != common))
					{
						common = null;
						break;
					}
				}
			}
			PHINode merged = null;
			if (common == null)
			{
				merged = new PHINode(phi.mType, moved.Count);
				merged.InsertBefore(branch);
				old.mFunc.mSymbols.SetName(merged, scope $"{phi.Name}.ph");
			}
			for (int i = phi.NumIncoming - 1; i >= 0; i--)
			{
				let pred = phi.GetIncomingBlock(i);
				if (!moved.Contains(pred))
					continue;
				let value = phi.GetIncomingValue(i);
				phi.RemoveIncoming(i);
				merged?.AddIncoming(value, pred);
			}
			phi.AddIncoming(common ?? merged, newBlock);
		}
	}

	/// Puts the landing pad into two new blocks, one for preds and one for the others, if there are any.
	public static BasicBlock SplitLandingPadPredecessors(BasicBlock block, Span<BasicBlock> preds, StringView suffix, StringView otherSuffix,
		DominatorTree tree, LoopInfo loops, bool preserveLCSSA, MemorySSAUpdater memory)
	{
		let symbols = block.mFunc.mSymbols;
		let pad = block.LandingPad;
		let first = MovePredecessors(block, preds, suffix, pad.DebugLoc, tree, loops, preserveLCSSA, memory);
		let others = block.GetPredecessors(.. scope .());
		others.Remove(first);
		BasicBlock second = null;
		if (!others.IsEmpty)
			second = MovePredecessors(block, others, otherSuffix, pad.DebugLoc, tree, loops, preserveLCSSA, memory);

		Instruction ClonePad(BasicBlock into, StringView name)
		{
			let clone = pad.Clone();
			into.Insert(clone, into.FirstInsertionPoint, true);
			symbols.SetName(clone, scope $"lpad{name}");
			return clone;
		}
		let firstPad = ClonePad(first, suffix);
		if (second == null)
			pad.ReplaceAllUsesWith(firstPad);
		else
		{
			let secondPad = ClonePad(second, otherSuffix);
			if (pad.HasUses)
			{
				let phi = new PHINode(pad.mType, 2);
				phi.InsertBefore(pad);
				symbols.SetName(phi, "lpad.phi");
				phi.AddIncoming(firstPad, first);
				phi.AddIncoming(secondPad, second);
				pad.ReplaceAllUsesWith(phi);
			}
		}
		pad.EraseFromParent();
		return first;
	}

	/// Adds phi nodes to a new block on the edges from preds, which leave a loop, to dest.
	public static void CreatePhisForSplitLoopExit(Span<BasicBlock> preds, BasicBlock split, BasicBlock dest)
	{
		for (var inst = dest.mFirst; inst.mOpcode == .PHI; inst = inst.mNext)
		{
			let phi = (PHINode)inst;
			int index = 0;
			while (phi.GetIncomingBlock(index) != split)
				index++;
			let value = phi.GetIncomingValue(index);
			if ((value is PHINode) && (((PHINode)value).mParent == split))
				continue;
			let merged = new PHINode(phi.mType, preds.Count);
			merged.InsertBefore((split.LandingPad != null) ? split.mFirst : split.Terminator);
			split.mFunc.mSymbols.SetName(merged, "split");
			for (let pred in preds)
				merged.AddIncoming(value, pred);
			phi.SetIncomingValue(index, merged);
		}
	}

	// Merging and deleting blocks

	/// Replaces the phi nodes of a block with one predecessor by what arrives from there.
	public static void FoldSingleEntryPhis(BasicBlock block)
	{
		while (block.mFirst.mOpcode == .PHI)
		{
			let phi = (PHINode)block.mFirst;
			let value = phi.GetIncomingValue(0);
			phi.ReplaceAllUsesWith((value != phi) ? value : phi.Context.GetPoison(phi.mType));
			phi.EraseFromParent();
		}
	}

	static bool HasLoopOrEntryConvergenceToken(BasicBlock block)
	{
		for (let inst in block.Instructions)
		{
			if (let call = inst as CallBase)
			{
				switch (call.IntrinsicBase)
				{
				case "llvm.experimental.convergence.loop", "llvm.experimental.convergence.entry": return true;
				}
			}
		}
		return false;
	}

	/// Appends block to its only predecessor if that goes nowhere else, and erases it.
	public static bool MergeBlockIntoPredecessor(BasicBlock block, DominatorTree tree = null, LoopInfo loops = null, MemorySSAUpdater memory = null,
		DomTreeUpdater updater = null)
	{
		let pred = block.UniquePredecessor;
		if ((pred == null) || (pred == block) || (pred.UniqueSuccessor != block))
			return false;
		// Uses other than edges come from blockaddress.
		for (let use in block.Uses)
		{
			if (use.mUser is Constant)
				return false;
		}
		let jump = pred.Terminator;
		if (jump.IsSpecialTerminator || jump.MayHaveSideEffects)
			return false;
		for (var inst = block.mFirst; inst.mOpcode == .PHI; inst = inst.mNext)
		{
			let phi = (PHINode)inst;
			for (int i < phi.NumIncoming)
			{
				if (phi.GetIncomingValue(i) == phi)
					return false;
			}
		}
		if (HasLoopOrEntryConvergenceToken(block) && HasLoopOrEntryConvergenceToken(pred))
			return false;

		FoldSingleEntryPhis(block);
		if (tree?.GetNode(pred) != null)
		{
			let children = scope List<DomTreeNode<BasicBlock>>(tree.GetNode(block).mChildren.GetEnumerator());
			for (let child in children)
				tree.ChangeImmediateDominator(child.mBlock, pred);
		}
		let updates = scope List<CFGUpdate>();
		if (updater != null)
		{
			let successors = scope List<BasicBlock>();
			for (let successor in block.GetSuccessors(.. scope .()))
			{
				if (!successors.Contains(successor))
					successors.Add(successor);
			}
			for (let successor in successors)
			{
				if (successor != block)
					updates.Add(.Insert(pred, successor));
			}
			for (let successor in successors)
				updates.Add(.Delete(block, successor));
			updates.Add(.Delete(pred, block));
		}
		// Records in front of the jump go to the first instruction moved here.
		jump.EraseFromParent();
		let first = block.mFirst;
		block.MoveTail(first, pred);
		memory?.MoveAllAfterMerge(block, pred, first);
		block.ReplaceAllUsesWith(pred);
		if (pred.Name.IsEmpty && !block.Name.IsEmpty)
		{
			let name = scope String(block.Name);
			block.mFunc.mSymbols.SetName(block, "");
			pred.mFunc.mSymbols.SetName(pred, name);
		}
		loops?.RemoveBlock(block);
		if (tree?.GetNode(block) != null)
			tree.EraseNode(block);
		if (updater != null)
		{
			block.Insert(new Instruction(.Unreachable, block.Context.VoidType));
			updater.ApplyUpdates(updates);
			updater.DeleteBlock(block);
		}
		else
			block.EraseFromParent();
		return true;
	}

	/// Moves the instructions of a block that ends in an unconditional branch in front of the branch of its only
	/// predecessor, which may have another successor, and erases the block.
	/// (MergeBlockIntoPredecessor with PredecessorWithTwoSuccessors)
	public static bool HoistBlockIntoPredecessor(BasicBlock block, DominatorTree tree, LoopInfo loops, MemorySSAUpdater memory)
	{
		let pred = block.UniquePredecessor;
		if ((pred == null) || (pred == block))
			return false;
		for (let use in block.Uses)
		{
			if (use.mUser is Constant)
				return false;
		}
		let branch = pred.Terminator;
		let jump = block.Terminator;
		if ((branch.mOpcode != .Br) || (jump.mOpcode != .Br) || (jump.NumSuccessors != 1))
			return false;
		for (let phi in block.Phis)
		{
			for (int i < phi.NumIncoming)
			{
				if (phi.GetIncomingValue(i) == phi)
					return false;
			}
		}
		if (HasLoopOrEntryConvergenceToken(block) && HasLoopOrEntryConvergenceToken(pred))
			return false;

		FoldSingleEntryPhis(block);
		if (tree.GetNode(pred) != null)
		{
			let children = scope List<DomTreeNode<BasicBlock>>(tree.GetNode(block).mChildren.GetEnumerator());
			for (let child in children)
				tree.ChangeImmediateDominator(child.mBlock, pred);
		}
		let first = (block.mFirst != jump) ? block.mFirst : null;
		if (first != null)
			first.AbsorbDbgRecords(branch.mDbgRecords, true);
		while (block.mFirst != jump)
			block.mFirst.MoveBefore(branch, true);
		branch.AbsorbDbgRecords(jump.mDbgRecords, false);
		let successor = jump.GetSuccessor(0);
		memory?.MoveAllAfterHoist(block, pred, first, successor);
		let index = (branch.GetSuccessor(0) == block) ? 0 : 1;
		block.ReplaceAllUsesWith(pred);
		branch.SetSuccessor(index, successor);
		if (pred.Name.IsEmpty && !block.Name.IsEmpty)
		{
			let name = scope String(block.Name);
			block.mFunc.mSymbols.SetName(block, "");
			pred.mFunc.mSymbols.SetName(pred, name);
		}
		loops?.RemoveBlock(block);
		if (tree.GetNode(block) != null)
			tree.EraseNode(block);
		block.EraseFromParent();
		return true;
	}

	/// Erases the blocks that cannot be reached from the entry.
	public static bool EliminateUnreachableBlocks(IRFunction func)
	{
		let reachable = scope HashSet<BasicBlock>();
		let work = scope List<BasicBlock>() { func.mFirst };
		reachable.Add(func.mFirst);
		let successors = scope List<BasicBlock>();
		while (!work.IsEmpty)
		{
			successors.Clear();
			work.PopBack().GetSuccessors(successors);
			for (let next in successors)
			{
				if (reachable.Add(next))
					work.Add(next);
			}
		}
		let dead = scope List<BasicBlock>();
		for (var block = func.mFirst; block != null; block = block.mNext)
		{
			if (!reachable.Contains(block))
				dead.Add(block);
		}
		if (dead.IsEmpty)
			return false;
		DeleteDeadBlocks(dead, true);
		return true;
	}

	/// Erases blocks that only branch to each other. Phi nodes left with one entry are folded if foldPhis is set.
	/// Deletes a block without predecessors.
	public static void DeleteDeadBlock(BasicBlock block, DomTreeUpdater updater)
	{
		let updates = scope List<CFGUpdate>();
		var block;
		DetachDeadBlocks(.(&block, 1), true, updates);
		ForgetAddress(block);
		updater.ApplyUpdates(updates);
		updater.DeleteBlock(block);
	}

	public static void DeleteDeadBlocks(Span<BasicBlock> blocks, bool foldPhis = true)
	{
		DetachDeadBlocks(blocks, foldPhis);
		EraseDetachedBlocks(blocks);
	}

	/// Leaves nothing but unreachable in the blocks. The edges that are gone are added to updates.
	public static void DetachDeadBlocks(Span<BasicBlock> blocks, bool foldPhis = true, List<CFGUpdate> updates = null)
	{
		for (let block in blocks)
		{
			let pad = block.FirstNonPhi;
			if ((pad != null) && ((pad.mOpcode == .CleanupPad) || (pad.mOpcode == .CatchPad)))
			{
				// Returns from the funclet may be in other blocks and would not be valid without the pad.
				let returns = scope List<BasicBlock>();
				for (let use in pad.Uses)
				{
					let user = (Instruction)use.mUser;
					if (((user.mOpcode == .CleanupRet) || (user.mOpcode == .CatchRet)) && !returns.Contains(user.mParent))
						returns.Add(user.mParent);
				}
				for (let other in returns)
					ReplaceByUnreachable(other, foldPhis, updates);
			}
			ReplaceByUnreachable(block, foldPhis, updates);
		}
	}

	public static void EraseDetachedBlocks(Span<BasicBlock> blocks)
	{
		for (let block in blocks)
		{
			ForgetAddress(block);
			block.EraseFromParent();
		}
	}

	/// Examine each PHI in the given block and delete it if it is dead. Also recursively delete any operands that become
	/// dead as a result. This includes tracing the def-use list from the PHI to see if it is ultimately unused or if it
	/// reaches an unused cycle. Return true if any PHIs were deleted.
	public static bool DeleteDeadPHIs(BasicBlock block, TargetLibraryInfo library = null, delegate void(Instruction) aboutToDelete = null)
	{
		// Recursively deleting a PHI may cause multiple PHIs to be deleted
		// or RAUW'd undef.
		let phis = scope List<WeakValue>();
		defer { ClearAndDeleteItems!(phis); }
		for (let phi in block.Phis)
			phis.Add(new WeakValue(phi));
		bool changed = false;
		for (let handle in phis)
		{
			if (let phi = handle.Value as PHINode)
				changed |= Local.RecursivelyDeleteDeadPHINode(phi, library, aboutToDelete);
		}
		return changed;
	}

	/// This method duplicates the specified return instruction into a predecessor which ends in an unconditional branch. If
	/// the return instruction returns a value defined by a PHI, propagate the right value into the return. It returns the
	/// new return instruction in the predecessor.
	public static Instruction FoldReturnIntoUncondBranch(Instruction ret, BasicBlock block, BasicBlock pred)
	{
		let jump = pred.Terminator;
		// Clone the return and add it to the end of the predecessor.
		let newRet = ret.Clone();
		pred.Insert(newRet);
		// If the return instruction returns a value, and if the value was a
		// PHI node in the block, propagate the right value into the return.
		for (int i < newRet.NumOperands)
		{
			var value = newRet.GetOperand(i);
			Instruction newCast = null;
			if (let cast = InstCast.AsBitCastInst(value))
			{
				// Return value might be bitcasted. Clone and insert it before the
				// return instruction.
				value = cast.GetOperand(0);
				newCast = cast.Clone();
				pred.Insert(newCast, newRet);
				newRet.SetOperand(i, newCast);
			}
			Instruction newExtract = null;
			if (let extract = InstCast.AsExtractValueInst(value))
			{
				value = extract.GetOperand(0);
				newExtract = extract.Clone();
				if (newCast != null)
				{
					newCast.SetOperand(0, newExtract);
					pred.Insert(newExtract, newCast);
				}
				else
				{
					pred.Insert(newExtract, newRet);
					newRet.SetOperand(i, newExtract);
				}
			}
			if (let phi = value as PHINode)
			{
				if (phi.mParent == block)
				{
					let incoming = phi.GetValueFor(pred);
					if (newExtract != null)
						newExtract.SetOperand(0, incoming);
					else if (newCast != null)
						newCast.SetOperand(0, incoming);
					else
						newRet.SetOperand(i, incoming);
				}
			}
		}
		// Update any PHI nodes in the returning block to realize that we no
		// longer branch to them.
		block.RemovePredecessor(pred, true);
		jump.EraseFromParent();
		return newRet;
	}

	/// Leaves nothing of a block that cannot be reached but its end.
	static void ReplaceByUnreachable(BasicBlock block, bool foldPhis, List<CFGUpdate> updates)
	{
		for (let successor in block.GetSuccessors(.. scope .()))
		{
			successor.RemovePredecessor(block, foldPhis);
			if ((updates != null) && !updates.Contains(.Delete(block, successor)))
				updates.Add(.Delete(block, successor));
		}
		while (block.mLast != null)
		{
			let inst = block.mLast;
			if (inst.HasUses)
				inst.ReplaceAllUsesWith(block.Context.GetPoison(inst.mType));
			inst.EraseFromParent();
		}
		block.Insert(new Instruction(.Unreachable, block.Context.VoidType));
	}

	/// Replaces blockaddress constants of a block that is about to go by some value that is not null.
	public static void ForgetAddress(BasicBlock block)
	{
		while (true)
		{
			BlockAddress address = null;
			for (let use in block.Uses)
			{
				if (let found = use.mUser as BlockAddress)
					address = found;
			}
			if (address == null)
				return;
			let context = block.Context;
			address.ReplaceAllUsesWith(ConstantFold.GetCast(.IntToPtr, context.GetInt(context.Int32Type, 1), address.mType));
			address.SetOperand(0, null);
		}
	}

	/// Moves a block to the place behind another one.
	public static void MoveAfter(BasicBlock block, BasicBlock after)
	{
		if (after.mNext == block)
			return;
		let func = block.mFunc;
		func.Unlink(block);
		func.Insert(block, after.mNext);
	}

	/// Moves a block to the place in front of another one.
	public static void MoveBefore(BasicBlock block, BasicBlock before)
	{
		if (block.mNext == before)
			return;
		let func = block.mFunc;
		func.Unlink(block);
		func.Insert(block, before);
	}

	// Debug records

	/// Removes records that a later or an equal earlier one makes pointless. The ids are those of DebugInfo.GetLinkedIDs.
	public static bool RemoveRedundantDbgRecords(BasicBlock block, HashSet<MDNode> linkedIDs)
	{
		bool changed = RemoveShadowedRecords(block, linkedIDs);
		if (block.IsEntry && DebugInfo.IsAssignmentTrackingEnabled(block.mFunc.mModule))
			changed |= RemoveUndefAssignsFromEntry(block, linkedIDs);
		return RemoveRepeatedRecords(block, linkedIDs) || changed;
	}

	static bool IsLinkedAssign(DbgRecord record, HashSet<MDNode> linkedIDs) => record.IsAssign && linkedIDs.Contains(record.AssignID);

	/// Of records about the same part of a variable in front of one instruction, the last wins.
	static bool RemoveShadowedRecords(BasicBlock block, HashSet<MDNode> linkedIDs)
	{
		let removed = scope List<DbgRecord>();
		let seen = scope HashSet<DebugVariable>();
		for (var inst = block.mLast; inst != null; inst = inst.mPrev)
		{
			if (!inst.HasDbgRecords)
				continue;
			for (int i = inst.mDbgRecords.Count - 1; i >= 0; i--)
			{
				let record = inst.mDbgRecords[i];
				if (record.IsLabel || seen.Add(.(record, true)))
					continue;
				if (!IsLinkedAssign(record, linkedIDs))
					removed.Add(record);
			}
			seen.Clear();
		}
		for (let record in removed)
			record.EraseFromParent();
		return !removed.IsEmpty;
	}

	/// Removes records that say again what the last one about the variable said.
	static bool RemoveRepeatedRecords(BasicBlock block, HashSet<MDNode> linkedIDs)
	{
		bool changed = false;
		let last = scope Dictionary<DebugVariable, (List<Value> mValues, MDNode mExpression)>();
		defer { for (let entry in last.Values) delete entry.mValues; }
		for (let inst in block.Instructions)
		{
			if (!inst.HasDbgRecords)
				continue;
			for (int i = 0; i < inst.mDbgRecords.Count; i++)
			{
				let record = inst.mDbgRecords[i];
				if (record.IsLabel || record.IsDeclare)
					continue;
				let linked = IsLinkedAssign(record, linkedIDs);
				let values = record.GetLocationValues(.. scope .());
				if (last.TryAdd(.(record, false), let _, let entry))
					entry.mValues = new .();
				else
				{
					bool same = (entry.mValues.Count == values.Count) && (entry.mExpression == record.Expression);
					for (int j = 0; same && (j < values.Count); j++)
						same = values[j] == entry.mValues[j];
					if (same)
					{
						if (!linked)
						{
							record.EraseFromParent();
							i--;
							changed = true;
						}
						continue;
					}
				}
				entry.mValues.Clear();
				entry.mValues.AddRange(values);
				entry.mExpression = linked ? null : record.Expression;
			}
		}
		return changed;
	}

	/// A variable has no value where the function starts, so saying so is pointless.
	static bool RemoveUndefAssignsFromEntry(BasicBlock block, HashSet<MDNode> linkedIDs)
	{
		bool changed = false;
		let defined = scope HashSet<DebugVariable>();
		for (let inst in block.Instructions)
		{
			if (!inst.HasDbgRecords)
				continue;
			for (int i = 0; i < inst.mDbgRecords.Count; i++)
			{
				let record = inst.mDbgRecords[i];
				if (record.IsLabel || record.IsDeclare || defined.Contains(.(record, false)))
					continue;
				if (!record.IsKillLocation || IsLinkedAssign(record, linkedIDs))
					defined.Add(.(record, false));
				else if (record.IsAssign)
				{
					record.EraseFromParent();
					i--;
					changed = true;
				}
			}
		}
		return changed;
	}
}
