// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/LoopUnrollRuntime.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Utils;

extension LoopUnroller
{
	/// The profile says that the loop will hardly ever skip the unrolled part.
	static MDNode CreateWeights(Context context, uint64 first, uint64 second) => ProfData.CreateBranchWeights(context, scope uint64[](first, second));

	static Instruction CreateBranch(FoldingBuilder builder, Value condition, BasicBlock ifTrue, BasicBlock ifFalse, MDNode weights)
	{
		let result = builder.CondBr(condition, ifTrue, ifFalse);
		if (weights != null)
			result.SetMetadata((.)MDKind.Prof, weights);
		return result;
	}

	public static PHINode InsertPhi(BasicBlock block, IRType type, StringView name)
	{
		let result = new PHINode(type);
		block.Insert(result, block.FirstNonPhi, true);
		result.SetName(name);
		return result;
	}

	public static void SetValueFor(PHINode phi, BasicBlock block, Value value)
	{
		for (int i < phi.NumIncoming)
		{
			if (phi.GetIncomingBlock(i) == block)
				phi.SetIncomingValue(i, value);
		}
	}

	static int GetIndex(PHINode phi, BasicBlock block)
	{
		for (int i < phi.NumIncoming)
		{
			if (phi.GetIncomingBlock(i) == block)
				return i;
		}
		return -1;
	}

	/// Where a value from the original loop is in the copy.
	public static Value MapFromLoop(Loop loop, ValueMap map, Value value)
	{
		let inst = value as Instruction;
		return ((inst != null) && loop.Contains(inst.mParent)) ? map.Find(value) : value;
	}

	/// The probability of another iteration in a remainder loop that has at most max left to go.
	static BranchProbability GetRemainderProbability(BranchProbability loop, int max)
	{
		if (loop.IsOne)
			return .One;
		let tooMany = loop.Pow(max + 1);
		return (loop - tooMany) / tooMany.Complement;
	}

	static bool HasPredictableOtherExit(BasicBlock exit)
	{
		var block = exit;
		let visited = scope HashSet<BasicBlock>()..Add(block);
		while (block.UniqueSuccessor != null)
		{
			block = block.UniqueSuccessor;
			if (!visited.Add(block))
				return false;
		}
		return LoopPeeler.EndsWithDeoptimize(block);
	}

	/// Makes a loop for the iterations that are left over when the trip count is not a multiple of the count, in front of
	/// the loop or behind it. Afterwards the loop can be unrolled as if it was one. (UnrollRuntimeLoopRemainder)
	bool UnrollRemainder(Loop loop, UnrollOptions options, bool useEpilog, uint32? originalTripCount, BranchProbability originalProbability, out Loop result)
	{
		result = null;
		let count = options.mCount;
		if (!loop.IsSimplifyForm)
			return false;
		let latch = loop.Latch, header = loop.Header;
		if (latch.Terminator.NumSuccessors != 2)
			return false;
		let latchExit = latch.Terminator.GetSuccessor((latch.Terminator.GetSuccessor(0) == header) ? 1 : 0);
		if (loop.Contains(latchExit))
			return false;
		let otherExits = LoopPeeler.GetNonLatchExits(loop, .. scope .());
		if ((loop.ExitingBlock == null) || !otherExits.IsEmpty)
		{
			if (let allowed = GetOption("unroll-runtime-multi-exit"))
			{
				if (allowed == 0)
					return false;
			}
			else if (!options.mMultiExitRuntime)
			{
				if (loop.GetExitingBlocks(.. scope .()).Count > 2)
					return false;
				if (!otherExits.IsEmpty && ((otherExits.Count != 1)
					|| (!GetFlag("unroll-runtime-other-exit-predictable") && !HasPredictableOtherExit(otherExits[0]))))
					return false;
			}
		}

		// Only the latch counts: the others leave in any case.
		let backedges = mEvolution.GetExitCount(loop, latch);
		if (backedges is SCEVCouldNotCompute)
			return false;
		let trips = mEvolution.GetAddExpr(backedges, mEvolution.GetOne(backedges.mType));
		let preheader = loop.Preheader;
		let expander = scope SCEVExpander(mEvolution, "loop-unroll");
		if (!options.mAllowExpensiveTripCount
			&& expander.IsHighCostExpansion(scope SCEV[](trips), loop, options.mExpansionBudget, mTarget, preheader.Terminator))
			return false;
		// The trip count may be 2^width, which wraps to 0: its remainder is right as long as the count fits.
		if ((backedges.mType.BitWidth < 32) && ((count >> backedges.mType.BitWidth) > 1))
			return false;

		// Epilog: preheader, newPreheader, loop, newExit, remainderPreheader, latchExit.
		// Prolog: preheader, remainderPreheader, prologExit, newPreheader, loop, latchExit.
		BasicBlock newPreheader, newExit = null, prologExit = null, remainderPreheader;
		if (useEpilog)
		{
			newPreheader = BasicBlockUtils.SplitBlock(preheader, preheader.Terminator, mTree, mLoops);
			newPreheader.SetName(scope $"{preheader.Name}.new");
			var pred = latch;
			newExit = BasicBlockUtils.SplitBlockPredecessors(latchExit, .(&pred, 1), ".unr-lcssa", mTree, mLoops, true);
			newExit.Terminator.DebugLoc = header.Terminator.DebugLoc;
			remainderPreheader = BasicBlockUtils.SplitBlock(newExit, newExit.Terminator, mTree, mLoops);
			remainderPreheader.SetName(scope $"{header.Name}.epil.preheader");
			// The latch exit may be outside of the loop around this one, but the remainder is inside.
			let parent = loop.Parent;
			if ((parent != null) && (mLoops.GetLoop(latchExit) != parent))
			{
				mLoops.RemoveBlock(newExit);
				mLoops.AddBlock(newExit, parent);
				mLoops.RemoveBlock(remainderPreheader);
				mLoops.AddBlock(remainderPreheader, parent);
			}
		}
		else
		{
			remainderPreheader = BasicBlockUtils.SplitEdge(preheader, header, mTree, mLoops);
			remainderPreheader.SetName(scope $"{header.Name}.prol.preheader");
			prologExit = BasicBlockUtils.SplitBlock(remainderPreheader, remainderPreheader.Terminator, mTree, mLoops);
			prologExit.SetName(scope $"{header.Name}.prol.loopexit");
			newPreheader = BasicBlockUtils.SplitBlock(prologExit, prologExit.Terminator, mTree, mLoops);
			newPreheader.SetName(scope $"{preheader.Name}.new");
		}

		let oldBranch = preheader.Terminator;
		let builder = scope FoldingBuilder(oldBranch);
		Value tripCount = expander.ExpandCodeFor(trips, trips.mType, oldBranch), backedgeCount;
		if ((!otherExits.IsEmpty || !mEvolution.LoopHasNoAbnormalExits(loop))
			&& !ValueTracking.IsGuaranteedNotToBeUndefOrPoison(tripCount, mAssumptions, oldBranch, mTree))
		{
			// The loop itself may never have come to where it would branch on the count.
			tripCount = builder.Insert(new Instruction(.Freeze, tripCount.mType, tripCount));
			backedgeCount = builder.Binary(.Add, tripCount, builder.mContext.GetAllOnes(tripCount.mType));
		}
		else
			backedgeCount = expander.ExpandCodeFor(backedges, backedges.mType, oldBranch);
		let remainder = CreateRemainder(builder, backedgeCount, tripCount, count);

		let hasWeights = ProfData.HasBranchWeights(latch.Terminator);
		let useProbability = !originalProbability.IsUnknown && useEpilog;
		let isRemainderOnly = useEpilog ? builder.Compare(.IULT, backedgeCount, builder.GetInt(backedgeCount.mType, (uint64)(count - 1)))
			: builder.Compare(.INE, remainder, builder.mContext.GetNull(remainder.mType), "lcmp.mod");
		let guardBranch = CreateBranch(builder, isRemainderOnly, remainderPreheader, useEpilog ? newPreheader : prologExit,
			(!useProbability && hasWeights) ? CreateWeights(builder.mContext, 1, 127) : null);
		if (useProbability)
			Loop.SetProbability(guardBranch, originalProbability.Pow(count - 1), 1);
		oldBranch.EraseFromParent();
		mTree.ChangeImmediateDominator(useEpilog ? remainderPreheader : prologExit, preheader);

		let order = scope LoopBlocksDFS(loop, mLoops);
		let map = scope ValueMap();
		let newBlocks = scope List<BasicBlock>();
		let bottom = useEpilog ? latchExit : prologExit;
		var remainderLoop = CloneRemainder(loop, remainder, useEpilog, options, remainderPreheader, bottom, newPreheader, order, map, newBlocks,
			originalTripCount, originalProbability);
		for (let block in newBlocks)
			BasicBlockUtils.MoveBefore(block, bottom);

		for (let exit in otherExits)
		{
			for (let phi in exit.Phis)
			{
				let numOld = phi.NumIncoming;
				for (int i < numOld)
				{
					let pred = phi.GetIncomingBlock(i);
					if ((pred != latch) && loop.Contains(pred))
						phi.AddIncoming(MapFromLoop(loop, map, phi.GetIncomingValue(i)), map.Map(pred));
				}
			}
		}
		if (loop.ExitingBlock == null)
		{
			// What was dominated by blocks of the loop can be reached through the remainder now.
			let children = scope List<BasicBlock>();
			for (let block in loop.mBlocks)
			{
				for (let child in mTree.GetNode(block).mChildren)
				{
					if (!loop.Contains(mLoops.GetLoop(child.mBlock)) && (child.mBlock.UniquePredecessor != block))
						children.Add(child.mBlock);
				}
			}
			for (let child in children)
				mTree.ChangeImmediateDominator(child, preheader);
		}
		for (let block in newBlocks)
		{
			for (let inst in block.Instructions)
				map.RemapWithRecords(inst);
		}

		if (useEpilog)
		{
			ConnectEpilog(loop, remainder, newExit, latchExit, preheader, remainderPreheader, newPreheader, map, count, originalProbability);
			CountIterations(loop, builder, tripCount, remainder, newPreheader);
		}
		else
			ConnectProlog(loop, backedgeCount, count, prologExit, latchExit, preheader, newPreheader, map);
		mEvolution.ForgetTopmostLoop(loop);

		if (count == 2)
		{
			SimplifySingleRemainder(remainderLoop);
			remainderLoop = null;
		}
		// The exits are shared by both loops now.
		if (!otherExits.IsEmpty)
		{
			LoopUtils.FormDedicatedExitBlocks(loop, mTree, mLoops, true);
			if (remainderLoop != null)
				LoopUtils.FormDedicatedExitBlocks(remainderLoop, mTree, mLoops, true);
		}
		var unrolled = LoopUnrollResult.Unmodified;
		if ((remainderLoop != null) && options.mUnrollRemainder)
		{
			let aa = mAA;
			mAA = null;
			unrolled = Unroll(remainderLoop, .() { mCount = count - 1, mForgetAllSCEV = options.mForgetAllSCEV }, ?);
			mAA = aa;
		}
		if (unrolled != .FullyUnrolled)
			result = remainderLoop;
		return true;
	}

	/// The trip count modulo count. If the trip count does not fit its type, the backedge count still does.
	static Value CreateRemainder(FoldingBuilder builder, Value backedgeCount, Value tripCount, int count)
	{
		let type = tripCount.mType;
		if (count & (count - 1) == 0)
			return builder.Binary(.And, tripCount, builder.GetInt(type, (uint64)(count - 1)), "xtraiter");
		let divisor = builder.GetInt(type, (uint64)count);
		let remainder = builder.Binary(.URem, backedgeCount, divisor);
		return builder.Binary(.URem, builder.Binary(.Add, remainder, builder.GetInt(type, 1)), divisor, "xtraiter");
	}

	/// Copies the loop between two blocks, to run the given number of times. (CloneLoopBlocks)
	Loop CloneRemainder(Loop loop, Value numIterations, bool useEpilog, UnrollOptions options, BasicBlock top, BasicBlock bottom, BasicBlock preheader,
		LoopBlocksDFS order, ValueMap map, List<BasicBlock> newBlocks, uint32? originalTripCount, BranchProbability originalProbability)
	{
		let suffix = useEpilog ? "epil" : "prol";
		let header = loop.Header, latch = loop.Latch;
		let count = options.mCount;
		let newLoops = scope Dictionary<Loop, Loop>();
		if (loop.Parent != null)
			newLoops[loop.Parent] = loop.Parent;
		for (int i < order.Count)
		{
			let block = order.GetRPO(i);
			let clone = Cloning.CloneBasicBlock(block, map, scope $".{suffix}");
			newBlocks.Add(clone);
			AddCloneToLoop(block, clone, newLoops);
			map.Set(block, clone);
			if (block == header)
				top.Terminator.SetSuccessor(0, clone);
			mTree.AddNewBlock(clone, (block == header) ? top : map.Map(mTree.GetNode(block).mIDom.mBlock));
			if (block != latch)
				continue;

			// The latch counts instead.
			map.Remove(block.Terminator);
			let first = map.Map(header);
			let oldBranch = clone.Terminator;
			let builder = scope FoldingBuilder(oldBranch);
			let index = InsertPhi(first, numIterations.mType, scope $"{suffix}.iter");
			let next = builder.Binary(.Add, index, builder.GetInt(index.mType, 1), scope $"{index.Name}.next");
			let compare = builder.Compare(.INE, next, numIterations, scope $"{index.Name}.cmp");
			let useProbability = !originalProbability.IsUnknown && useEpilog;
			MDNode weights = null;
			if (!useProbability && ProfData.HasBranchWeights(oldBranch))
				weights = CreateWeights(builder.mContext, (count >= 3) ? (uint64)(count - 2) / 2 : 0, 1);
			let branch = CreateBranch(builder, compare, first, bottom, weights);
			if (useProbability)
			{
				double frequency = 1;
				var reaching = BranchProbability.One;
				for (int n = count - 2; n >= 1; n--)
				{
					reaching = reaching * GetRemainderProbability(originalProbability, n);
					frequency += reaching.ToDouble();
				}
				Loop.SetProbability(branch, .FromDouble(1 - 1 / frequency), 0);
			}
			index.AddIncoming(builder.mContext.GetNull(index.mType), top);
			index.AddIncoming(next, clone);
			oldBranch.EraseFromParent();
		}

		for (let phi in header.Phis)
		{
			let copy = (PHINode)map.Find(phi);
			copy.SetIncomingBlock(GetIndex(copy, preheader), top);
			let index = GetIndex(copy, latch);
			copy.SetIncomingBlock(index, map.Map(latch));
			copy.SetIncomingValue(index, map.Map(copy.GetIncomingValue(index)));
		}
		let result = newLoops[loop];
		if ((originalTripCount != null) && useEpilog)
			result.SetEstimatedTripCount(originalTripCount.Value % (uint32)count);
		if (!options.mUnrollRemainder)
			result.SetAlreadyUnrolled();
		return result;
	}

	/// Lets the loop end when it has done all iterations but the remaining ones.
	static void CountIterations(Loop loop, FoldingBuilder builder, Value tripCount, Value remainder, BasicBlock preheader)
	{
		let latch = loop.Latch, header = loop.Header;
		builder.SetInsertPoint(preheader.Terminator);
		builder.mLocation = preheader.Terminator.DebugLoc;
		let end = builder.Binary(.Sub, tripCount, remainder, "unroll_iter");
		let branch = latch.Terminator;
		let index = InsertPhi(header, end.mType, "niter");
		builder.SetInsertPoint(branch);
		builder.mLocation = branch.DebugLoc;
		let next = builder.Binary(.Add, index, builder.GetInt(index.mType, 1), scope $"{index.Name}.next");
		let compare = builder.Compare((branch.GetSuccessor(0) == header) ? .INE : .IEQ, next, end, scope $"{index.Name}.ncmp");
		index.AddIncoming(builder.mContext.GetNull(index.mType), preheader);
		index.AddIncoming(next, latch);
		branch.SetOperand(0, compare);
	}

	void ConnectProlog(Loop loop, Value backedgeCount, int count, BasicBlock prologExit, BasicBlock latchExit, BasicBlock preheader,
		BasicBlock newPreheader, ValueMap map)
	{
		let latch = loop.Latch;
		let prologLatch = map.Map(latch);
		// The loop starts with what the prolog ended with, unless that was skipped.
		for (let successor in latch.GetSuccessors(.. scope .()))
		{
			for (let phi in successor.Phis)
			{
				let isInLoop = loop.Contains(successor);
				let value = InsertPhi(prologExit, phi.mType, scope $"{phi.Name}.unr");
				value.AddIncoming(isInLoop ? phi.GetValueFor(newPreheader) : PoisonValue.Get(phi.mType), preheader);
				value.AddIncoming(MapFromLoop(loop, map, phi.GetValueFor(latch)), prologLatch);
				if (isInLoop)
					SetValueFor(phi, newPreheader, value);
				else
					phi.AddIncoming(value, prologExit);
				mEvolution.ForgetLcssaPhiWithNewPredecessor(loop, phi);
			}
		}
		if (let prologLoop = mLoops.GetLoop(prologLatch))
		{
			let preds = scope List<BasicBlock>();
			for (let pred in prologExit.GetPredecessors(.. scope .()))
			{
				if (prologLoop.Contains(pred))
					preds.Add(pred);
			}
			BasicBlockUtils.SplitBlockPredecessors(prologExit, preds, ".unr-lcssa", mTree, mLoops, true);
		}

		// The prolog may have done everything.
		let oldBranch = prologExit.Terminator;
		let builder = scope FoldingBuilder(oldBranch);
		let isDone = builder.Compare(.IULT, backedgeCount, builder.GetInt(backedgeCount.mType, (uint64)(count - 1)));
		BasicBlockUtils.SplitBlockPredecessors(latchExit, latchExit.GetPredecessors(.. scope .()), ".unr-lcssa", mTree, mLoops, true);
		CreateBranch(builder, isDone, latchExit, newPreheader, ProfData.HasBranchWeights(latch.Terminator) ? CreateWeights(builder.mContext, 1, 127) : null);
		oldBranch.EraseFromParent();
		mTree.ChangeImmediateDominator(latchExit, mTree.FindNearestCommonDominator(latchExit, prologExit));
	}

	void ConnectEpilog(Loop loop, Value remainder, BasicBlock newExit, BasicBlock exit, BasicBlock preheader, BasicBlock epilogPreheader,
		BasicBlock newPreheader, ValueMap map, int count, BranchProbability originalProbability)
	{
		let latch = loop.Latch;
		let epilogLatch = map.Map(latch);
		for (let phi in newExit.Phis)
		{
			let outer = (PHINode)phi.mUseList.mUser;
			Debug.Assert(phi.HasOneUse && (outer.mParent == exit));
			outer.AddIncoming(MapFromLoop(loop, map, phi.GetValueFor(latch)), epilogLatch);
			outer.SetIncomingBlock(GetIndex(outer, epilogPreheader), newExit);
		}
		// The epilog starts with what the loop ended with, unless that was skipped.
		for (let phi in loop.Header.Phis)
		{
			let end = InsertPhi(newExit, phi.mType, scope $"{phi.Name}.unr");
			end.AddIncoming(phi.GetValueFor(latch), latch);
			let start = InsertPhi(epilogPreheader, phi.mType, scope $"{phi.Name}.epil.init");
			start.AddIncoming(phi.GetValueFor(newPreheader), preheader);
			start.AddIncoming(end, newExit);
			SetValueFor((PHINode)map.Find(phi), epilogPreheader, start);
		}

		let oldBranch = newExit.Terminator;
		let builder = scope FoldingBuilder(oldBranch);
		let zero = builder.mContext.GetNull(remainder.mType);
		let isNeeded = builder.Compare(.INE, remainder, zero, "lcmp.mod");
		BasicBlockUtils.SplitBlockPredecessors(exit, exit.GetPredecessors(.. scope .()), ".epilog-lcssa", mTree, mLoops, true);
		let hasWeights = originalProbability.IsUnknown && ProfData.HasBranchWeights(latch.Terminator);
		let guardBranch = CreateBranch(builder, isNeeded, epilogPreheader, exit, hasWeights ? CreateWeights(builder.mContext, 1, (uint64)(count - 1)) : null);
		if (!originalProbability.IsUnknown)
			Loop.SetProbability(guardBranch, GetRemainderProbability(originalProbability, count - 1), 0);
		oldBranch.EraseFromParent();
		mTree.ChangeImmediateDominator(exit, mTree.FindNearestCommonDominator(exit, newExit));

		// From the guard at the top this follows only indirectly.
		let assumption = scope FoldingBuilder(epilogPreheader.Terminator);
		assumption.SetInsertPoint(epilogPreheader, epilogPreheader.FirstNonPhi, true);
		mAssumptions.Register(assumption.CallIntrinsic("llvm.assume", .(), scope Value[](assumption.Compare(.INE, remainder, zero, "lcmp.mod"))));
	}

	/// A remainder of at most one iteration needs no loop.
	void SimplifySingleRemainder(Loop loop)
	{
		let latch = loop.Latch;
		let blocks = scope List<BasicBlock>(loop.mBlocks.GetEnumerator());
		LoopUtils.BreakLoopBackedge(loop, mTree, mEvolution, mLoops, null);
		let query = SimplifyQuery(latch.mFunc.mModule.mDataLayout, null, mTree, mAssumptions);
		let dead = scope WeakValueList();
		for (let block in blocks)
			SimplifyBlock(block, query, dead, false);
		BasicBlockUtils.MergeBlockIntoPredecessor(latch.SingleSuccessor, mTree, mLoops);
	}
}
