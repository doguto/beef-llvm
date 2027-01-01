// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of GeneratedRTChecks in llvm/lib/Transforms/Vectorize/LoopVectorize.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Vectorize;

/// The checks that a vector loop needs at run time. They are made before it is known whether the loop will be vectorized, in order to know their cost, in blocks
/// that are not connected to the function. Those that were not used go at the end.
class GeneratedRTChecks
{
	BasicBlock mSCEVCheckBlock;
	/// True if a check fails
	Value mSCEVCheckCondition;
	BasicBlock mMemCheckBlock;
	Value mMemCheckCondition;
	DominatorTree mTree;
	LoopInfo mLoopInfo;
	TargetTransformInfo mTarget;
	PredicatedScalarEvolution mEvolution;
	TargetCostKind mKind;
	LoopVectorizeOptions mOptions;
	SCEVExpander mSCEVExpander ~ delete _;
	SCEVExpander mMemExpander ~ delete _;
	bool mCostTooHigh;
	Loop mOuterLoop;

	public this(LoopVectorizationCostModel model, LoopInfo loopInfo, DominatorTree tree)
	{
		mTree = tree;
		mLoopInfo = loopInfo;
		mTarget = model.mTarget;
		mEvolution = model.mEvolution;
		mKind = model.mKind;
		mOptions = model.mOptions;
		mSCEVExpander = new .(mEvolution.mSE, "scev.check", false);
		mMemExpander = new .(mEvolution.mSE, "scev.check", false);
	}

	static void EraseBlock(BasicBlock block)
	{
		while (block.mLast != null)
			block.mLast.EraseFromParent();
		block.EraseFromParent();
	}

	public ~this()
	{
		if ((mMemCheckBlock != null) && !mMemCheckBlock.HasPredecessors)
		{
			// The comparisons use the expanded values.
			for (var inst = mMemCheckBlock.mLast; inst != null;)
			{
				let prev = inst.mPrev;
				if (!mMemExpander.IsInserted(inst))
				{
					mEvolution.mSE.ForgetValue(inst);
					inst.EraseFromParent();
				}
				inst = prev;
			}
			mMemExpander.Undo();
			EraseBlock(mMemCheckBlock);
		}
		if ((mSCEVCheckBlock != null) && !mSCEVCheckBlock.HasPredecessors)
		{
			mSCEVExpander.Undo();
			EraseBlock(mSCEVCheckBlock);
		}
	}

	public void Create(Loop loop, LoopAccessInfo access, ElementCount count, int interleave)
	{
		let header = loop.Header;
		let context = header.Context;
		// Checking very many pointers takes time here, and the checks would not pay off.
		mCostTooHigh = access.mChecks.Count > mOptions.mVectorizeMemoryCheckThreshold;
		if (mCostTooHigh)
		{
			mMemCheckCondition = context.GetInt(context.Int1Type, 1);
			mSCEVCheckCondition = mMemCheckCondition;
			return;
		}
		let preheader = loop.Preheader;
		// The expanders need blocks that are in the loops and in the dominator tree.
		let predicate = mEvolution.Predicate;
		if (!predicate.IsAlwaysTrue)
		{
			mSCEVCheckBlock = BasicBlockUtils.SplitBlock(preheader, preheader.Terminator, mTree, mLoopInfo, "vector.scevcheck");
			mSCEVCheckCondition = mSCEVExpander.ExpandPredicate(predicate, mSCEVCheckBlock.Terminator);
			// Nothing of it must be used again then.
			if (mSCEVCheckCondition is Constant)
				mSCEVExpander.Undo();
		}
		if (access.mNeedsChecks)
		{
			let pred = mSCEVCheckBlock ?? preheader;
			mMemCheckBlock = BasicBlockUtils.SplitBlock(pred, pred.Terminator, mTree, mLoopInfo, "vector.memcheck");
			let before = mMemCheckBlock.Terminator;
			if (access.DiffChecks != null)
				mMemCheckCondition = RuntimeChecks.AddDifferences(before, access.DiffChecks, mMemExpander, mEvolution.mSE, count.mCount * (.)interleave);
			else
				mMemCheckCondition = RuntimeChecks.Add(before, loop, access.mChecks, mMemExpander, mEvolution.mSE, mOptions.mHoistRuntimeChecks);
		}
		mSCEVExpander.EraseDead(mSCEVCheckCondition);
		mOuterLoop = (Loop)loop.Parent;
		let last = mMemCheckBlock ?? mSCEVCheckBlock;
		if (last == null)
			return;

		// Take the blocks out again
		for (let phi in header.Phis)
		{
			for (int i < phi.NumIncoming)
			{
				if (phi.GetIncomingBlock(i) == last)
					phi.SetIncomingBlock(i, preheader);
			}
		}
		let branch = last.Terminator;
		preheader.Terminator.EraseFromParent();
		last.Unlink(branch);
		preheader.Insert(branch);
		if ((mSCEVCheckBlock != null) && (mSCEVCheckBlock != last))
			mSCEVCheckBlock.Terminator.EraseFromParent();
		mTree.ChangeImmediateDominator(header, preheader);
		for (let block in scope BasicBlock[](mMemCheckBlock, mSCEVCheckBlock))
		{
			if (block == null)
				continue;
			block.Insert(new Instruction(.Unreachable, context.VoidType));
			mTree.EraseNode(block);
			mLoopInfo.RemoveBlock(block);
		}
	}

	InstructionCost CostOf(BasicBlock block)
	{
		InstructionCost cost = 0;
		if (block != null)
		{
			for (let inst in block.Instructions)
			{
				if (inst != block.Terminator)
					cost += mTarget.GetInstructionCost(inst, mKind);
			}
		}
		return cost;
	}

	public InstructionCost Cost
	{
		get
		{
			if (mCostTooHigh)
				return .Invalid;
			var memCost = CostOf(mMemCheckBlock);
			// What does not change in an outer loop is likely to be hoisted out of it.
			if ((mMemCheckBlock != null) && (mOuterLoop != null))
			{
				let se = mEvolution.mSE;
				if (se.IsLoopInvariant(se.GetSCEV(mMemCheckCondition), mOuterLoop))
				{
					let tripCount = LoopVectorizationCostModel.GetBestKnownTripCount(mEvolution, mOuterLoop, mOptions, false) ?? 2;
					memCost = InstructionCost(Math.Max(memCost.mValue / tripCount, 1));
				}
			}
			return CostOf(mSCEVCheckBlock) + memCost;
		}
	}

	static bool IsZero(Value value) => (value is ConstantInt) && ((ConstantInt)value).mValue.IsZero;

	/// Nulls if there is no check or it never fails
	public (Value condition, BasicBlock block) SCEVChecks => ((mSCEVCheckCondition == null) || IsZero(mSCEVCheckCondition)) ? default : (mSCEVCheckCondition, mSCEVCheckBlock);
	public (Value condition, BasicBlock block) MemChecks => ((mMemCheckCondition == null) || IsZero(mMemCheckCondition)) ? default : (mMemCheckCondition, mMemCheckBlock);
	public bool HasChecks => (SCEVChecks.condition != null) || (MemChecks.condition != null);
}
