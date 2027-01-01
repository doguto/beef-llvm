// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/LoopSimplify.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Transforms.Utils;

/// Gives loops a preheader, a single latch and exits of their own.
class LoopSimplify
{
	DominatorTree mTree;
	LoopInfo mLoops;
	AssumptionCache mAssumptions;
	bool mPreserveLCSSA;
	/// Told what to forget, if there is one.
	public ScalarEvolution mEvolution;

	public this(DominatorTree tree, LoopInfo loops, AssumptionCache assumptions, bool preserveLCSSA)
	{
		mTree = tree;
		mLoops = loops;
		mAssumptions = assumptions;
		mPreserveLCSSA = preserveLCSSA;
	}

	/// Handles the loop and those inside it.
	public bool Run(Loop loop)
	{
		let work = scope List<Loop>();
		work.Add(loop);
		for (int i = 0; i < work.Count; i++)
		{
			for (let inner in work[i].mSubLoops)
				work.Add((Loop)inner);
		}
		bool changed = false;
		while (!work.IsEmpty)
			changed |= RunOnLoop(work.PopBack(), work);
		if (changed)
			mEvolution?.ForgetTopmostLoop(loop);
		return changed;
	}

	bool RunOnLoop(Loop loop, List<Loop> work)
	{
		bool changed = false;
		BasicBlock preheader;
		while (true)
		{
			changed |= CutUnreachableEntries(loop);
			changed |= ResolveUndefExits(loop);
			preheader = loop.Preheader;
			if (preheader == null)
			{
				preheader = InsertPreheader(loop, mTree, mLoops, mPreserveLCSSA);
				changed |= preheader != null;
			}
			changed |= LoopUtils.FormDedicatedExitBlocks(loop, mTree, mLoops, mPreserveLCSSA);
			if (loop.Latch != null)
				break;
			// With very many back edges the loop is more likely a state machine than several loops in one.
			if (loop.NumBackEdges < 8)
			{
				let outer = SeparateNestedLoop(loop, preheader);
				if (outer != null)
				{
					work.Add(outer);
					changed = true;
					continue;
				}
			}
			changed |= InsertUniqueBackedgeBlock(loop, preheader);
			break;
		}

		Instruction next;
		for (var inst = loop.Header.mFirst; inst.mOpcode == .PHI; inst = next)
		{
			next = inst.mNext;
			let value = SimplifyPhi(inst);
			if ((value == null) || (mPreserveLCSSA && !mLoops.ReplacementPreservesLCSSA(inst, value)))
				continue;
			mEvolution?.ForgetValue(inst);
			inst.ReplaceAllUsesWith(value);
			inst.EraseFromParent();
			changed = true;
		}
		MergeExitingBlocks(loop, preheader, ref changed);
		return changed;
	}

	/// If all exits lead to the same block, moves invariant code out of exiting blocks that end in a comparison. With nothing
	/// else left in them, merges them into their predecessors.
	void MergeExitingBlocks(Loop loop, BasicBlock preheader, ref bool changed)
	{
		if ((preheader == null) || (loop.UniqueExitBlock == null))
			return;
		for (let block in loop.GetExitingBlocks(.. scope .()))
		{
			let branch = block.Terminator;
			if ((block.GetPredecessors(.. scope .()).Count != 1) || (branch.mOpcode != .Br) || (branch.NumSuccessors != 2))
				continue;
			let compare = branch.GetOperand(0) as CmpInst;
			if ((compare == null) || (compare.mParent != block))
				continue;
			bool isInvariant = true;
			Instruction next;
			for (var inst = block.mFirst; isInvariant && (inst != branch); inst = next)
			{
				next = inst.mNext;
				isInvariant = (inst == compare) || loop.MakeInvariant(inst, ref changed, preheader.Terminator, null, mEvolution);
			}
			if (!isInvariant || !SimplifyCFG.FoldIntoPredecessor(branch))
				continue;
			changed = true;
			mLoops.RemoveBlock(block);
			let node = mTree.GetNode(block);
			while (!node.mChildren.IsEmpty)
				mTree.ChangeImmediateDominator(node.mChildren.Back.mBlock, node.mIDom.mBlock);
			mTree.EraseNode(block);
			for (int i < 2)
				branch.GetSuccessor(i).RemovePredecessor(block, !mPreserveLCSSA);
			block.EraseFromParent();
		}
	}

	Value SimplifyPhi(Instruction phi) => InstructionSimplify.Simplify(phi, .(phi.Module.mDataLayout, mTree, mAssumptions));

	/// Edges into the middle of the loop can only come from unreachable blocks.
	static bool CutUnreachableEntries(Loop loop)
	{
		bool changed = false;
		for (let block in loop.mBlocks)
		{
			if (block == loop.Header)
				continue;
			for (let pred in block.GetPredecessors(.. scope .()))
			{
				if (loop.Contains(pred) || (pred.Terminator.mOpcode == .Unreachable))
					continue;
				Local.ChangeToUnreachable(pred.Terminator);
				changed = true;
			}
		}
		return changed;
	}

	/// A branch on undef may as well leave the loop.
	static bool ResolveUndefExits(Loop loop)
	{
		bool changed = false;
		for (let block in loop.GetExitingBlocks(.. scope .()))
		{
			let branch = block.Terminator;
			if ((branch.mOpcode != .Br) || (branch.NumSuccessors != 2) || !(branch.GetOperand(0) is UndefValue))
				continue;
			branch.SetOperand(0, block.Context.GetBool(!loop.Contains(branch.GetSuccessor(0))));
			changed = true;
		}
		return changed;
	}

	/// Moves a new block to where it causes the fewest jumps.
	static void PlaceSplitBlock(BasicBlock block, List<BasicBlock> preds, Loop loop)
	{
		if ((block.mPrev != null) && preds.Contains(block.mPrev))
			return;
		var after = preds[0];
		for (let pred in preds)
		{
			if ((pred.mNext != null) && loop.Contains(pred.mNext))
			{
				after = pred;
				break;
			}
		}
		BasicBlockUtils.MoveAfter(block, after);
	}

	/// Returns null if a predecessor outside the loop cannot be redirected.
	public static BasicBlock InsertPreheader(Loop loop, DominatorTree tree, LoopInfo loops, bool preserveLCSSA)
	{
		let outside = scope List<BasicBlock>();
		for (let pred in loop.Header.GetPredecessors(.. scope .()))
		{
			if (loop.Contains(pred))
				continue;
			if (pred.Terminator.mOpcode == .IndirectBr)
				return null;
			outside.Add(pred);
		}
		let preheader = BasicBlockUtils.SplitBlockPredecessors(loop.Header, outside, ".preheader", tree, loops, preserveLCSSA);
		if (preheader != null)
			PlaceSplitBlock(preheader, outside, loop);
		return preheader;
	}

	/// A phi node of the header that keeps its value on some back edges. Those form an inner loop.
	PHINode FindPhiToPartition(Loop loop)
	{
		Instruction next;
		for (var inst = loop.Header.mFirst; inst.mOpcode == .PHI; inst = next)
		{
			next = inst.mNext;
			if (let value = SimplifyPhi(inst))
			{
				inst.ReplaceAllUsesWith(value);
				inst.EraseFromParent();
				continue;
			}
			let phi = (PHINode)inst;
			for (int i < phi.NumIncoming)
			{
				if ((phi.GetIncomingValue(i) == phi) && loop.Contains(phi.GetIncomingBlock(i)))
					return phi;
			}
		}
		return null;
	}

	/// Splits a loop with several back edges into two nested ones if a phi node shows that it is that. Returns the outer
	/// one; the given loop becomes the inner one.
	Loop SeparateNestedLoop(Loop loop, BasicBlock preheader)
	{
		if (preheader == null)
			return null;
		for (let block in loop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if ((call != null) && call.HasFnAttr(.Convergent))
					return null;
			}
		}
		let header = loop.Header;
		let phi = FindPhiToPartition(loop);
		if (phi == null)
			return null;
		let outerPreds = scope List<BasicBlock>();
		for (int i < phi.NumIncoming)
		{
			let pred = phi.GetIncomingBlock(i);
			if ((phi.GetIncomingValue(i) == phi) && loop.Contains(pred))
				continue;
			if (pred.Terminator.mOpcode == .IndirectBr)
				return null;
			outerPreds.Add(pred);
		}

		mEvolution?.ForgetLoop(loop);
		let outerHeader = BasicBlockUtils.SplitBlockPredecessors(header, outerPreds, ".outer", mTree, mLoops, mPreserveLCSSA);
		PlaceSplitBlock(outerHeader, outerPreds, loop);
		let outer = new Loop(loop.Header);
		if (loop.Parent != null)
			loop.Parent.ReplaceChild(loop, outer);
		else
			mLoops.ReplaceTopLevel(loop, outer);
		outer.AddChild(loop);
		for (int i = 1; i < loop.mBlocks.Count; i++)
			outer.AddBlockEntry(loop.mBlocks[i]);
		loop.MoveToHeader(header);

		// What reaches the remaining back edges stays in the inner loop.
		let inner = scope HashSet<BasicBlock>();
		let work = scope List<BasicBlock>();
		for (let pred in header.GetPredecessors(.. scope .()))
		{
			if (mTree.Dominates(header, pred))
				work.Add(pred);
		}
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			if (inner.Add(block) && (block != header))
				block.GetPredecessors(work);
		}
		for (let child in scope List<BeefLLVM.Support.GenericLoop<BasicBlock>>(loop.mSubLoops.GetEnumerator()))
		{
			if (inner.Contains(child.Header))
				continue;
			loop.RemoveChild(child);
			outer.AddChild(child);
		}
		for (let block in scope List<BasicBlock>(loop.mBlocks.GetEnumerator()))
		{
			if (inner.Contains(block))
				continue;
			loop.RemoveBlockEntry(block);
			if (mLoops.GetLoop(block) == loop)
				mLoops.mLoops[block] = outer;
		}

		LoopUtils.FormDedicatedExitBlocks(loop, mTree, mLoops, mPreserveLCSSA);
		if (mPreserveLCSSA)
			scope LCSSA(mTree, mLoops) { mEvolution = mEvolution }.Form(loop);
		return outer;
	}

	/// Lets all back edges pass a new block, which becomes the latch.
	bool InsertUniqueBackedgeBlock(Loop loop, BasicBlock preheader)
	{
		if (preheader == null)
			return false;
		let header = loop.Header;
		let backedges = scope List<BasicBlock>();
		for (let pred in header.GetPredecessors(.. scope .()))
		{
			if (pred.Terminator.mOpcode == .IndirectBr)
				return false;
			if (pred != preheader)
				backedges.Add(pred);
		}

		let context = header.Context, func = header.mFunc;
		let latch = new BasicBlock(context);
		func.Insert(latch, backedges.Back.mNext);
		func.mSymbols.SetName(latch, scope $"{header.Name}.backedge");
		let branch = new Instruction(.Br, context.VoidType, header);
		latch.Insert(branch);
		branch.DebugLoc = header.FirstNonPhi.DebugLoc;
		for (var inst = header.mFirst; inst.mOpcode == .PHI; inst = inst.mNext)
		{
			let phi = (PHINode)inst;
			let merged = new PHINode(phi.mType, backedges.Count);
			merged.InsertBefore(branch);
			func.mSymbols.SetName(merged, scope $"{phi.Name}.be");
			int entry = -1;
			Value common = null;
			bool isCommon = true;
			for (int i < phi.NumIncoming)
			{
				let value = phi.GetIncomingValue(i);
				if (phi.GetIncomingBlock(i) == preheader)
				{
					entry = i;
					continue;
				}
				merged.AddIncoming(value, phi.GetIncomingBlock(i));
				isCommon &= (common == null) || (common == value);
				common = value;
			}
			if (entry != 0)
			{
				phi.SetIncomingValue(0, phi.GetIncomingValue(entry));
				phi.SetIncomingBlock(0, preheader);
			}
			while (phi.NumIncoming > 1)
				phi.RemoveIncoming(phi.NumIncoming - 1);
			phi.AddIncoming(merged, latch);
			if (isCommon)
			{
				merged.ReplaceAllUsesWith(common);
				merged.EraseFromParent();
			}
		}

		let loopKind = context.GetMDKind("llvm.loop");
		MDNode options = null;
		for (let block in backedges)
		{
			let terminator = block.Terminator;
			if (options == null)
				options = terminator.GetMetadata(loopKind);
			terminator.SetMetadata(loopKind, null);
			terminator.ReplaceUsesOfWith(header, latch);
		}
		branch.SetMetadata(loopKind, options);
		mLoops.AddBlock(latch, loop);
		mTree.SplitBlock(latch);
		return true;
	}
}

class LoopSimplifyPass : FunctionPass
{
	bool mIsRequired;
	public override bool IsRequired => mIsRequired;

	/// Code generation needs the form for all functions.
	public this(bool isRequired = false)
	{
		mIsRequired = isRequired;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let loops = analyses.Get<LoopInfo>(func);
		let simplify = scope LoopSimplify(analyses.Get<DominatorTree>(func), loops, analyses.Get<AssumptionCache>(func), false);
		simplify.mEvolution = analyses.GetCached<ScalarEvolution>(func);
		bool changed = false;
		for (let loop in scope List<Loop>(loops.mTopLevel.GetEnumerator()))
			changed |= simplify.Run(loop);
		return changed ? PreservedAnalyses.None().Preserve<DominatorTree>().Preserve<LoopInfo>().Preserve<ScalarEvolution>() : .All();
	}
}
