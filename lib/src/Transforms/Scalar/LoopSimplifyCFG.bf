// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopSimplifyCFG.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// loop-simplifycfg: folds branches of a loop on constants and merges blocks that follow each other.
class LoopSimplifyCFGPass : LoopPass
{
	/// The successor that a terminator always goes to, if a constant decides.
	static BasicBlock GetOnlyLiveSuccessor(BasicBlock block)
	{
		let end = block.Terminator;
		if (end.IsConditional)
		{
			if (end.GetSuccessor(0) == end.GetSuccessor(1))
				return end.GetSuccessor(0);
			let condition = end.GetOperand(0) as ConstantInt;
			return (condition == null) ? null : end.GetSuccessor(condition.mValue.IsZero ? 1 : 0);
		}
		if (end.mOpcode == .Switch)
		{
			let condition = end.GetOperand(0) as ConstantInt;
			return (condition == null) ? null : end.GetSuccessor(end.FindCaseValue(condition) + 1);
		}
		return null;
	}

	/// Takes the block out of the loops from first up to, but not including, last.
	static void RemoveFromLoops(BasicBlock block, Loop first, Loop last)
	{
		for (var loop = first; loop != last; loop = loop.Parent)
			loop.RemoveBlockEntry(block);
	}

	class Folder
	{
		readonly Loop mLoop;
		readonly LoopPassContext mContext;
		readonly LoopInfo mLoops;
		readonly DominatorTree mTree;
		readonly ScalarEvolution mEvolution;
		readonly MemorySSAUpdater mUpdater;
		List<CFGUpdate> mUpdates = new .() ~ delete _;
		HashSet<BasicBlock> mLive = new .() ~ delete _;
		List<BasicBlock> mDead = new .() ~ delete _;
		List<BasicBlock> mLiveExits = new .() ~ delete _;
		List<BasicBlock> mDeadExits = new .() ~ delete _;
		HashSet<BasicBlock> mRemaining = new .() ~ delete _;
		List<BasicBlock> mCandidates = new .() ~ delete _;

		public this(Loop loop, LoopPassContext context, MemorySSAUpdater updater)
		{
			mLoop = loop;
			mContext = context;
			mLoops = context.mLoops;
			mTree = context.mTree;
			mEvolution = context.mEvolution;
			mUpdater = updater;
		}

		static bool HasIrreducibleCFG(Loop loop, LoopInfo loops, LoopBlocksDFS order)
		{
			let numbers = scope Dictionary<BasicBlock, int>();
			for (int i < order.Count)
				numbers[order.GetRPO(i)] = i;
			for (int i < order.Count)
			{
				for (let successor in order.GetRPO(i).GetSuccessors(.. scope .()))
				{
					if (loop.Contains(successor) && !loops.IsLoopHeader(successor) && (i > numbers[successor]))
						return true;
				}
			}
			return false;
		}

		bool IsEdgeLive(BasicBlock from, BasicBlock to)
		{
			if (!mLive.Contains(from))
				return false;
			let only = GetOnlyLiveSuccessor(from);
			return (only == null) || (only == to) || (mLoops.GetLoop(from) != mLoop);
		}

		/// Returns whether folding is possible.
		bool Analyze()
		{
			let order = scope LoopBlocksDFS(mLoop, mLoops);
			if (HasIrreducibleCFG(mLoop, mLoops, order))
				return false;
			// Loops entered by indirectbr have none.
			if (mLoop.Preheader == null)
				return false;
			mLive.Add(mLoop.Header);
			for (int i < order.Count)
			{
				let block = order.GetRPO(i);
				if (!mLive.Contains(block))
				{
					mDead.Add(block);
					continue;
				}
				let only = GetOnlyLiveSuccessor(block);
				let isCandidate = (only != null) && (mLoops.GetLoop(block) == mLoop);
				if (isCandidate)
					mCandidates.Add(block);
				for (let successor in block.GetSuccessors(.. scope .()))
				{
					if (isCandidate && (only != successor))
						continue;
					if (mLoop.Contains(successor))
						mLive.Add(successor);
					else if (!mLiveExits.Contains(successor))
						mLiveExits.Add(successor);
				}
			}
			for (let exit in mLoop.GetExitBlocks(.. scope .()))
			{
				if (mLiveExits.Contains(exit) || mDeadExits.Contains(exit))
					continue;
				bool isOnlyFromLoop = true;
				for (let pred in exit.GetPredecessors(.. scope .()))
					isOnlyFromLoop &= mLoop.Contains(pred);
				if (isOnlyFromLoop)
					mDeadExits.Add(exit);
			}
			if (mCandidates.IsEmpty)
				return false;
			// Loops that would be gone are left to others.
			let latch = mLoop.Latch;
			if (!IsEdgeLive(latch, mLoop.Header))
				return false;
			mRemaining.Add(latch);
			for (let block in order.mPostOrder)
			{
				for (let successor in block.GetSuccessors(.. scope .()))
				{
					if (mRemaining.Contains(successor) && IsEdgeLive(block, successor))
					{
						mRemaining.Add(block);
						break;
					}
				}
			}
			if (mRemaining.Count + mDead.Count != mLoop.mBlocks.Count)
				return false;
			return mDeadExits.IsEmpty || !HasTokenUsedOutside();
		}

		/// Tokens are the only values that need not be in LCSSA form.
		bool HasTokenUsedOutside()
		{
			for (let block in mLoop.mBlocks)
			{
				for (let inst in block.Instructions)
				{
					if (!inst.mType.IsToken)
						continue;
					for (let use in inst.Uses)
					{
						let user = DominatorTree.GetUseBlock(use);
						if ((user != block) && !mLoop.Contains(user) && mTree.IsReachable(user))
							return true;
					}
				}
			}
			return false;
		}

		/// The innermost loop around this one that one of the blocks is in.
		Loop FindInnermostLoop(List<BasicBlock> blocks)
		{
			Loop innermost = null;
			for (let block in blocks)
			{
				var loop = mLoops.GetLoop(block);
				while ((loop != null) && !loop.Contains(mLoop.Header))
					loop = loop.Parent;
				if (loop == mLoop)
					loop = loop.Parent;
				if ((loop != null) && ((innermost == null) || (loop.Depth > innermost.Depth)))
					innermost = loop;
			}
			return innermost;
		}

		void FlushUpdates()
		{
			if (mUpdater != null)
				mUpdater.ApplyUpdates(mUpdates, mTree, true);
			else
				mTree.ApplyUpdates(mUpdates);
			mUpdates.Clear();
		}

		/// Exits that cannot be reached any more get an edge from a switch in front of the loop, for others to remove. Deleting them
		/// would change much outside of the loop.
		void HandleDeadExits()
		{
			if (mDeadExits.IsEmpty)
				return;
			let context = mContext.mFunc.mModule.mContext;
			let preheader = mLoop.Preheader;
			let newPreheader = BasicBlockUtils.SplitBlock(preheader, preheader.Terminator, mTree, mLoops);
			mUpdater?.MoveAllAfterSplit(preheader, newPreheader, newPreheader.mFirst);
			let end = preheader.Terminator;
			let dispatch = new Instruction(.Switch, context.VoidType, context.GetInt32(0), newPreheader);
			dispatch.ReserveCases(10);
			dispatch.InsertBefore(end);
			dispatch.DebugLoc = end.DebugLoc;
			end.EraseFromParent();
			for (let block in mDeadExits)
			{
				while (true)
				{
					var inst = block.mFirst;
					if (inst.mOpcode != .PHI)
						inst = block.LandingPad;
					if (inst == null)
						break;
					mEvolution.ForgetValue(inst);
					inst.ReplaceAllUsesWith(context.GetPoison(inst.mType));
					inst.EraseFromParent();
				}
				dispatch.AddCase((ConstantInt)context.GetInt32((.)@block.Index + 1), block);
				mUpdates.Add(.Insert(preheader, block));
			}
			if (mContext.mFunc.HasProfileData)
			{
				let weights = scope List<uint64>();
				weights.Add(1);
				for (let _ in mDeadExits)
					weights.Add(0);
				ProfData.Set(dispatch, weights);
			}

			let outer = mLoops.GetLoop(preheader);
			if (outer != null)
			{
				// The loop may no longer be a part of the loops that only dead exits led back to.
				let reachable = FindInnermostLoop(mLiveExits);
				if (reachable != outer)
				{
					if (reachable != null)
						mLoops.mLoops[newPreheader] = reachable;
					else
						mLoops.mLoops.Remove(newPreheader);
					RemoveFromLoops(newPreheader, outer, reachable);
					for (let block in mLoop.mBlocks)
						RemoveFromLoops(block, outer, reachable);
					outer.RemoveChild(mLoop);
					if (reachable != null)
						reachable.AddChild(mLoop);
					else
						mLoops.mTopLevel.Add(mLoop);
					var toFix = outer;
					while (toFix.Parent != reachable)
						toFix = toFix.Parent;
					FlushUpdates();
					scope LCSSA(mTree, mLoops) { mEvolution = mEvolution }.FormRecursively(toFix);
					mEvolution.ForgetBlockAndLoopDispositions();
				}
			}
			if (mUpdater != null)
				FlushUpdates();
		}

		void FoldTerminators()
		{
			for (let block in mCandidates)
			{
				let only = GetOnlyLiveSuccessor(block);
				int numEdges = 0;
				let dead = scope List<BasicBlock>();
				for (let successor in block.GetSuccessors(.. scope .()))
				{
					if (successor == only)
					{
						numEdges++;
						continue;
					}
					if (!dead.Contains(successor))
						dead.Add(successor);
					successor.RemovePredecessor(block, mLoop.Contains(successor));
					mUpdater?.RemoveEdge(block, successor);
				}
				for (int i = 1; i < numEdges; i++)
					only.RemovePredecessor(block, mLoop.Contains(only));
				if (numEdges > 1)
					mUpdater?.RemoveDuplicateEdges(block, only);
				let end = block.Terminator;
				let branch = new Instruction(.Br, mContext.mFunc.mModule.mContext.VoidType, only);
				branch.InsertBefore(end);
				branch.DebugLoc = end.DebugLoc;
				end.EraseFromParent();
				for (let successor in dead)
					mUpdates.Add(.Delete(block, successor));
			}
		}

		static void BlockSet(List<BasicBlock> blocks, HashSet<BasicBlock> set)
		{
			for (let block in blocks)
				set.Add(block);
		}

		void DeleteDeadBlocks()
		{
			mUpdater?.RemoveBlocks(BlockSet(mDead, .. scope .()), mDead);
			for (let block in mDead)
			{
				if (!mLoops.IsLoopHeader(block))
					continue;
				let loop = mLoops.GetLoop(block);
				if (loop.mParent != null)
				{
					for (let inner in loop.mBlocks)
						RemoveFromLoops(inner, loop.Parent, null);
					loop.mParent.RemoveChild(loop);
					mLoops.mTopLevel.Add(loop);
				}
				mContext.MarkDeleted(loop);
				mLoops.Erase(loop);
			}
			for (let block in mDead)
				mLoops.RemoveBlock(block);
			for (let block in mDead)
			{
				let seen = scope HashSet<BasicBlock>();
				for (let successor in block.GetSuccessors(.. scope .()))
				{
					if (seen.Add(successor))
						mUpdates.Add(.Delete(block, successor));
				}
			}
			BasicBlockUtils.DetachDeadBlocks(mDead, false);
			mTree.ApplyUpdates(mUpdates);
			mUpdates.Clear();
			BasicBlockUtils.EraseDetachedBlocks(mDead);
		}

		public bool Run()
		{
			if (!Analyze())
				return false;
			mEvolution.ForgetTopmostLoop(mLoop);
			if (!mDead.IsEmpty)
				mEvolution.ForgetBlockAndLoopDispositions();
			HandleDeadExits();
			FoldTerminators();
			if (!mDead.IsEmpty)
				DeleteDeadBlocks();
			else
			{
				mTree.ApplyUpdates(mUpdates);
				mUpdates.Clear();
			}
			return true;
		}
	}

	static bool MergeBlocks(Loop loop, LoopPassContext context, MemorySSAUpdater updater)
	{
		bool changed = false;
		for (let block in scope List<BasicBlock>(loop.mBlocks.GetEnumerator()))
		{
			let pred = block.SinglePredecessor;
			if ((pred == null) || (pred.SingleSuccessor == null) || (context.mLoops.GetLoop(pred) != loop))
				continue;
			BasicBlockUtils.MergeBlockIntoPredecessor(block, context.mTree, context.mLoops, updater);
			changed = true;
		}
		if (changed)
			context.mEvolution.ForgetBlockAndLoopDispositions();
		return changed;
	}

	public override bool Run(Loop loop, LoopPassContext context)
	{
		let updater = (context.mMemory != null) ? scope MemorySSAUpdater(context.mMemory) : null;
		bool changed = (loop.Latch != null) && scope Folder(loop, context, updater).Run();
		changed |= MergeBlocks(loop, context, updater);
		if (changed)
			context.mEvolution.ForgetTopmostLoop(loop);
		return changed;
	}
}
