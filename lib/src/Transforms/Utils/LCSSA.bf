// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/LCSSA.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Utils;

/// Brings loops into loop-closed SSA form: values defined in a loop are used outside only by phi nodes in its exits.
class LCSSA
{
	DominatorTree mTree;
	LoopInfo mLoops;
	/// Learns about new phi nodes, if there is one.
	public ScalarEvolution mEvolution;
	/// If set, gets all new phi nodes.
	public List<PHINode> mInserted;
	/// If set, gets new phi nodes that turned out to be useless, which are erased otherwise.
	public List<PHINode> mUnused;
	Dictionary<Loop, List<BasicBlock>> mExitBlocks = new .() ~ DeleteDictionaryAndValues!(_);

	public this(DominatorTree tree, LoopInfo loops)
	{
		mTree = tree;
		mLoops = loops;
	}

	List<BasicBlock> GetExitBlocks(Loop loop)
	{
		if (mExitBlocks.TryAdd(loop, ?, var blocks))
			*blocks = loop.GetExitBlocks(.. new .());
		return *blocks;
	}

	/// Whether no value from the loop, or from one inside it, is used behind its loop except by phi nodes at the exits. Tokens
	/// may be. (Loop::isRecursivelyLCSSAForm)
	public static bool IsFormedRecursively(Loop loop, DominatorTree tree, LoopInfo loops)
	{
		for (let block in loop.mBlocks)
		{
			let inner = loops.GetLoop(block);
			for (let inst in block.Instructions)
			{
				if (inst.mType.IsToken)
					continue;
				for (let use in inst.Uses)
				{
					let user = DominatorTree.GetUseBlock(use);
					if ((user != block) && !inner.Contains(user) && tree.IsReachable(user))
						return false;
				}
			}
		}
		return true;
	}

	/// Handles the loop and those inside it.
	public bool FormRecursively(Loop loop)
	{
		bool changed = false;
		for (let inner in loop.mSubLoops)
			changed |= FormRecursively((Loop)inner);
		return Form(loop) || changed;
	}

	/// Expects inner loops to be in the form already.
	public bool Form(Loop loop)
	{
		let exits = GetExitBlocks(loop);
		if (exits.IsEmpty)
			return false;

		// Only values from blocks that dominate an exit can be used outside.
		let dominating = scope SetVector<BasicBlock>();
		let blocks = scope List<BasicBlock>(exits.GetEnumerator());
		while (!blocks.IsEmpty)
		{
			let block = blocks.PopBack();
			if (block == loop.Header)
				continue;
			let idom = mTree.GetNode(block).mIDom.mBlock;
			if (loop.Contains(idom) && dominating.Add(idom))
				blocks.Add(idom);
		}
		let work = scope List<Instruction>();
		for (let block in dominating.mItems)
		{
			if (mLoops.GetLoop(block) != loop)
				continue;
			for (let inst in block.Instructions)
			{
				if (!inst.HasUses || (inst.mType.mKind == .Token))
					continue;
				if (inst.HasOneUse)
				{
					let user = (Instruction)inst.mUseList.mUser;
					if ((user.mParent == block) && (user.mOpcode != .PHI))
						continue;
				}
				work.Add(inst);
			}
		}
		return FormFor(work);
	}

	/// Closes the given values, which are defined in loops, and any phi nodes this puts into other loops.
	public bool FormFor(List<Instruction> work)
	{
		let uses = scope List<Use*>();
		let unused = scope SetVector<PHINode>();
		bool changed = false;
		while (!work.IsEmpty)
		{
			let inst = work.PopBack();
			let block = inst.mParent;
			let loop = mLoops.GetLoop(block);
			let exits = GetExitBlocks(loop);
			if (exits.IsEmpty)
				continue;
			uses.Clear();
			for (let use in inst.Uses)
			{
				if (!mTree.IsReachable(((Instruction)use.mUser).mParent))
				{
					use.Set(inst.Context.GetPoison(inst.mType));
					continue;
				}
				let useBlock = GetUseBlock(use);
				if ((useBlock != block) && !loop.Contains(useBlock))
					uses.Add(use);
			}
			if (uses.IsEmpty)
				continue;
			CloseValue(inst, loop, exits, uses, work, unused);
			changed = true;
		}
		for (let phi in unused.mItems)
		{
			if (mUnused != null)
				mUnused.Add(phi);
			else if (!phi.HasUses)
				phi.EraseFromParent();
		}
		return changed;
	}

	/// A phi node uses a value at the end of the block it comes from.
	static BasicBlock GetUseBlock(Use* use)
	{
		let user = (Instruction)use.mUser;
		if (let phi = user as PHINode)
			return phi.GetIncomingBlock(use.OperandIndex / 2);
		return user.mParent;
	}

	void CloseValue(Instruction inst, Loop loop, List<BasicBlock> exits, List<Use*> uses, List<Instruction> work, SetVector<PHINode> unused)
	{
		// The result of an invoke only exists on its normal edge.
		let defBlock = (inst.mOpcode == .Invoke) ? inst.GetSuccessor(0) : inst.mParent;
		let defNode = mTree.GetNode(defBlock);
		let symbols = inst.Func.mSymbols;
		let added = scope List<PHINode>();
		let followUp = scope List<PHINode>();
		let inserted = scope List<PHINode>();
		let updater = scope SSAUpdater(inserted);
		updater.Initialize(inst.mType, inst.Name);
		// Counts based on the phi nodes have to be invalidated with them, so these need to be known as well.
		let hasExpression = (mEvolution != null) && mEvolution.IsSCEVable(inst.mType) && (mEvolution.GetExistingSCEV(inst) != null);
		for (let exit in exits)
		{
			if (!mTree.Dominates(defNode, mTree.GetNode(exit)) || (updater.FindValue(exit) != null))
				continue;
			let preds = exit.GetPredecessors(.. scope .());
			let phi = new PHINode(inst.mType, preds.Count);
			exit.Insert(phi, exit.mFirst, true);
			symbols.SetName(phi, scope $"{inst.Name}.lcssa");
			phi.DebugLoc = inst.DebugLoc;
			for (let pred in preds)
				phi.AddIncoming(inst, pred);
			// Adding entries moves the uses, so collect them afterwards.
			for (int i < phi.NumIncoming)
			{
				if (!loop.Contains(phi.GetIncomingBlock(i)))
					uses.Add(&phi.mOperands[i * 2]);
			}
			added.Add(phi);
			mInserted?.Add(phi);
			updater.AddAvailableValue(exit, phi);
			// The exit may be in a loop that the value now has to leave too.
			let other = mLoops.GetLoop(exit);
			if ((other != null) && !loop.Contains(other))
				followUp.Add(phi);
			if (hasExpression)
				mEvolution.GetSCEV(phi);
		}

		for (let use in uses)
		{
			let block = GetUseBlock(use);
			if ((block.mFirst.mOpcode == .PHI) && exits.Contains(block))
				use.Set(block.mFirst);
			else if (added.Count == 1)
				use.Set(added[0]);
			else
				updater.RewriteUse(use);
		}

		for (let record in DebugInfo.FindUsers(inst, .. scope .()))
		{
			let block = record.mInst.mParent;
			if ((block == inst.mParent) || loop.Contains(block))
				continue;
			let value = (added.Count == 1) ? added[0] : updater.FindValue(block);
			if (value != null)
				record.ReplaceLocationValue(inst, value);
		}

		for (let phi in inserted)
		{
			mInserted?.Add(phi);
			let other = mLoops.GetLoop(phi.mParent);
			if ((other != null) && !loop.Contains(other))
				followUp.Add(phi);
		}
		for (let phi in followUp)
		{
			if (phi.HasUses)
				work.Add(phi);
		}
		for (let phi in added)
		{
			if (!phi.HasUses)
				unused.Add(phi);
		}
	}
}

class LCSSAPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let loops = analyses.Get<LoopInfo>(func);
		let lcssa = scope LCSSA(analyses.Get<DominatorTree>(func), loops);
		lcssa.mEvolution = analyses.GetCached<ScalarEvolution>(func);
		bool changed = false;
		for (let loop in loops.mTopLevel)
			changed |= lcssa.FormRecursively(loop);
		return changed ? PreservedAnalyses.CFG().Preserve<ScalarEvolution>() : .All();
	}
}
