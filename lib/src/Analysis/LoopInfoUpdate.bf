// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/LoopInfo.cpp (UnloopUpdater, LoopInfo::erase, Loop::makeLoopInvariant)
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

extension Loop
{
	/// Attaches the !llvm.loop node to every latch.
	public void SetLoopID(MDNode id)
	{
		for (let pred in Header.GetPredecessors(.. scope .()))
		{
			if (Contains(pred))
				pred.Terminator.SetMetadata((.)MDKind.Loop, id);
		}
	}

	/// Moves the value in front of a place outside of the loop, by default the end of the preheader, together with
	/// what it needs. Returns whether it is invariant now; changed may be set in any case.
	public bool MakeInvariant(Value value, ref bool changed, Instruction before = null, MemorySSAUpdater memory = null, ScalarEvolution evolution = null)
	{
		if (IsInvariant(value))
			return true;
		let inst = (Instruction)value;
		if (!ValueTracking.IsSafeToSpeculativelyExecute(inst) || inst.MayReadMemory || inst.IsEHPad)
			return false;
		var before;
		if (before == null)
		{
			let preheader = Preheader;
			if (preheader == null)
				return false;
			before = preheader.Terminator;
		}
		for (int i < inst.NumOperands)
		{
			if (!MakeInvariant(inst.GetOperand(i), ref changed, before, memory, evolution))
				return false;
		}
		inst.MoveBefore(before);
		if (let access = memory?.mMemory.GetAccess(inst))
			memory.MoveToPlace(access, before.mParent, .BeforeTerminator);
		// Metadata may only hold under the conditions in the loop.
		inst.DropMetadataExcept();
		evolution?.ForgetBlockAndLoopDispositions(inst);
		changed = true;
		return true;
	}
}

extension LoopInfo
{
	/// Dissolves a loop that is no longer one: its blocks and inner loops go to the loops that still contain them.
	public void Erase(Loop loop)
	{
		if (loop.mParent == null)
		{
			for (let block in loop.mBlocks)
			{
				if (GetLoop(block) == loop)
					mLoops.Remove(block);
			}
			mTopLevel.Remove(loop);
			while (!loop.mSubLoops.IsEmpty)
			{
				let inner = (Loop)loop.mSubLoops.Back;
				loop.RemoveChild(inner);
				mTopLevel.Add(inner);
			}
		}
		else
		{
			scope Unloop(this, loop).Run();
			loop.mParent.RemoveChild(loop);
		}
		delete loop;
	}

	/// Deletes a loop with all those inside it. Its blocks must be gone from the loops already.
	public void Delete(Loop loop)
	{
		if (loop.mParent != null)
			loop.mParent.RemoveChild(loop);
		else
			mTopLevel.Remove(loop);
		delete loop;
	}

	/// Finds the new places of what is in a loop to be dissolved.
	class Unloop
	{
		LoopInfo mInfo;
		Loop mLoop;
		/// The new parents of the loops directly inside; mLoop where not known yet.
		Dictionary<Loop, Loop> mParents = new .() ~ delete _;
		/// An irreducible back edge was found, so that one pass over the blocks is not enough.
		bool mIsIrreducible;

		public this(LoopInfo info, Loop loop)
		{
			mInfo = info;
			mLoop = loop;
		}

		public void Run()
		{
			let order = scope LoopBlocksDFS(mLoop, mInfo);
			bool changed;
			repeat
			{
				changed = false;
				for (let block in order.mPostOrder)
				{
					let old = mInfo.GetLoop(block);
					let nearest = GetNearest(block, old);
					if (nearest == old)
						continue;
					if (nearest != null)
						mInfo.mLoops[block] = nearest;
					else
						mInfo.mLoops.Remove(block);
					changed = true;
				}
			}
			while (mIsIrreducible && changed);

			for (let block in mLoop.mBlocks)
			{
				var outer = mInfo.GetLoop(block);
				if ((outer != null) && mLoop.Contains(outer))
				{
					while (outer.mParent != mLoop)
						outer = outer.Parent;
					outer = mParents[outer];
				}
				for (var former = mLoop.mParent; former != outer; former = former.mParent)
					former.RemoveBlockEntry(block);
			}

			while (!mLoop.mSubLoops.IsEmpty)
			{
				let inner = (Loop)mLoop.mSubLoops.Back;
				mLoop.RemoveChild(inner);
				if (let parent = mParents[inner])
					parent.AddChild(inner);
				else
					mInfo.mTopLevel.Add(inner);
			}
		}

		/// The innermost loop among those the successors belong to. For a block of an inner loop, that is noted as
		/// the parent of the inner loop, and the block stays where it is.
		Loop GetNearest(BasicBlock block, Loop blockLoop)
		{
			var nearest = blockLoop;
			Loop inner = null;
			if ((nearest != mLoop) && mLoop.Contains(nearest))
			{
				inner = nearest;
				while (inner.mParent != mLoop)
					inner = inner.Parent;
				mParents.TryAdd(inner, mLoop);
				nearest = mParents[inner];
			}
			let terminator = block.Terminator;
			let numSuccessors = terminator.NumSuccessors;
			if (numSuccessors == 0)
				nearest = null;
			for (int i < numSuccessors)
			{
				let successor = terminator.GetSuccessor(i);
				if (successor == block)
					continue;
				var loop = mInfo.GetLoop(successor);
				if (loop == mLoop)
					mIsIrreducible = true;
				else if ((loop != null) && mLoop.Contains(loop))
				{
					if (inner != null)
						continue;
					// The edge leads to the header of an inner loop.
					loop = mParents.TryGetValue(loop, let parent) ? parent : null;
				}
				if (loop == mLoop)
					continue;
				if ((loop != null) && !loop.Contains(mLoop))
					loop = loop.Parent;
				if ((nearest == mLoop) || (nearest == null) || ((loop != null) && nearest.Contains(loop)))
					nearest = loop;
			}
			if (inner != null)
			{
				mParents[inner] = nearest;
				return blockLoop;
			}
			return nearest;
		}
	}
}
