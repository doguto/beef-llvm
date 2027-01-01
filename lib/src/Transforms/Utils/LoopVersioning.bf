// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/LoopVersioning.cpp, and of addRuntimeChecks in llvm/lib/Transforms/Utils/LoopUtils.cpp and
// cloneLoopWithPreheader in llvm/lib/Transforms/Utils/CloneFunction.cpp for innermost loops
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Transforms.Utils;

static class RuntimeChecks
{
	/// The bounds of a group at run time. The stride has to be checked, too, if there is one.
	class Bounds
	{
		public WeakValue mStart ~ delete _;
		public WeakValue mEnd ~ delete _;
		public Value mStride;
	}

	/// Expand code for the lower and upper bound of the pointer group in TheLoop.
	static Bounds Expand(PointerGroup group, Loop loop, Instruction before, SCEVExpander expander, ScalarEvolution evolution, bool hoist = false)
	{
		SCEV low = group.mLow, high = group.mHigh, stride = null;
		// If the Low and High values are themselves loop-variant, then we may want to expand the range to include those covered by the outer loop as well.
		// There is a trade-off here with the advantage being that creating checks using the expanded range permits the runtime memory checks to be hoisted out
		// of the outer loop. This reduces the cost of entering the inner loop, which can be significant for low trip counts. The disadvantage is that there is
		// a chance we may now never enter the vectorized inner loop, whereas using a restricted range check could have allowed us to enter at least once.
		let lowRecurrence = low as SCEVAddRecExpr, highRecurrence = high as SCEVAddRecExpr;
		let outer = loop.Parent;
		if (hoist && (outer != null) && (lowRecurrence != null) && (highRecurrence != null))
		{
			let step = lowRecurrence.GetStepRecurrence(evolution);
			if ((step == highRecurrence.GetStepRecurrence(evolution)) && (highRecurrence.mLoop == outer) && (lowRecurrence.mLoop == outer))
			{
				let count = evolution.GetExitCount(outer, outer.Latch);
				if (!(count is SCEVCouldNotCompute) && count.mType.IsInteger)
				{
					let newHigh = highRecurrence.EvaluateAtIteration(count, evolution);
					if (!(newHigh is SCEVCouldNotCompute))
					{
						high = newHigh;
						low = lowRecurrence.mOperands[0];
						// If there is a possibility that the stride is negative then we have to generate extra checks to ensure that the stride is positive.
						if (!evolution.IsKnownNonNegative(evolution.ApplyLoopGuards(step, highRecurrence.mLoop)))
							stride = step;
					}
				}
			}
		}
		let type = before.Context.GetPointer(group.mAddressSpace);
		let result = new Bounds();
		// Expanding the second one may replace the first.
		result.mStart = new .(expander.ExpandCodeFor(low, type, before));
		result.mEnd = new .(expander.ExpandCodeFor(high, type, before));
		if (group.mNeedsFreeze)
		{
			let builder = scope FoldingBuilder(before);
			result.mStart.Set(builder.CreateFreeze(result.mStart.Value, scope $"{result.mStart.Value.Name}.fr"));
			result.mEnd.Set(builder.CreateFreeze(result.mEnd.Value, scope $"{result.mEnd.Value.Name}.fr"));
		}
		if (stride != null)
			result.mStride = expander.ExpandCodeFor(stride, stride.mType, before);
		return result;
	}

	/// Tells at run time whether groups overlap. Null without checks.
	public static Value Add(Instruction before, Loop loop, List<PointerCheck> checks, SCEVExpander expander, ScalarEvolution evolution, bool hoist = false)
	{
		// TODO: Move noalias annotation code from LoopVersioning here and share with LV if possible.
		// TODO: Pass  RtPtrChecking instead of PointerChecks and SE separately, if possible
		let bounds = scope List<Bounds>();
		defer { ClearAndDeleteItems!(bounds); }
		for (let check in checks)
		{
			bounds.Add(Expand(check.mFirst, loop, before, expander, evolution, hoist));
			bounds.Add(Expand(check.mSecond, loop, before, expander, evolution, hoist));
		}
		let builder = scope InstSimplifyBuilder(before.Context, evolution.mLayout);
		builder.SetInsertPoint(before);
		// Our instructions might fold to a constant.
		Value result = null;
		for (int i = 0; i < bounds.Count; i += 2)
		{
			// Check if two pointers (A and B) conflict where conflict is computed as:
			// start(A) <= end(B) && start(B) <= end(A)
			let a = bounds[i], b = bounds[i + 1];
			// [A|B].Start points to the first accessed byte under base [A|B]. [A|B].End points to the last accessed byte, plus one. There is no conflict when the
			// intervals are disjoint: NoConflict = (B.Start >= A.End) || (A.Start >= B.End)
			//
			// bound0 = (B.Start < A.End)
			// bound1 = (A.Start < B.End)
			//  IsConflict = bound0 & bound1
			let bound0 = builder.CreateICmpULT(a.mStart.Value, b.mEnd.Value, "bound0");
			let bound1 = builder.CreateICmpULT(b.mStart.Value, a.mEnd.Value, "bound1");
			var isConflict = builder.CreateAnd(bound0, bound1, "found.conflict");
			for (let stride in scope Value[](a.mStride, b.mStride))
			{
				if (stride != null)
					isConflict = builder.CreateOr(isConflict, builder.CreateICmpSLT(stride, builder.GetInt(stride.mType, 0), "stride.check"));
			}
			if (result != null)
				isConflict = builder.CreateOr(result, isConflict, "conflict.rdx");
			result = isConflict;
		}
		expander.EraseDead(result);
		return result;
	}

	/// Tells at run time whether the sinks start too shortly behind the sources for count elements at a time. (addDiffRuntimeChecks)
	public static Value AddDifferences(Instruction before, List<LoopAccessInfo.DiffCheck> checks, SCEVExpander expander, ScalarEvolution evolution, uint64 count)
	{
		let builder = scope InstSimplifyBuilder(before.Context, evolution.mLayout);
		builder.SetInsertPoint(before);
		// Our instructions might fold to a constant.
		Value result = null;
		// Map to keep track of created compares. The key is the pair of operands for the compare.
		let seen = scope List<(Value difference, Value distance)>();
		for (let check in checks)
		{
			let type = check.mSinkStart.mType;
			let distance = builder.GetInt(type, count * (.)check.mAccessSize);
			let difference = expander.ExpandCodeFor(evolution.GetMinusSCEV(check.mSinkStart, check.mSourceStart), type, before);
			// Check if the same compare has already been created earlier. In that case, there is no need to check it again.
			if (seen.Contains((difference, distance)))
				continue;
			seen.Add((difference, distance));
			var isConflict = builder.CreateICmpULT(difference, distance, "diff.check");
			if (check.mNeedsFreeze)
				isConflict = builder.CreateFreeze(isConflict, scope $"{isConflict.Name}.fr");
			if (result != null)
				isConflict = builder.CreateOr(result, isConflict, "conflict.rdx");
			result = isConflict;
		}
		expander.EraseDead(result);
		return result;
	}
}

/// Copies of whole loops
static class LoopCloning
{
	/// Copies an innermost loop with its preheader in front of a block. The dominator of the new preheader must be given, and the caller remaps the
	/// instructions of the new blocks.
	public static Loop CloneWithPreheader(BasicBlock before, BasicBlock dominator, Loop loop, ValueMap map, StringView suffix, LoopInfo loops,
		DominatorTree tree, List<BasicBlock> blocks)
	{
		Runtime.Assert(loop.IsInnermost);
		let result = new Loop();
		let parent = loop.Parent;
		if (parent != null)
			parent.AddChild(result);
		else
			loops.mTopLevel.Add(result);
		let preheader = loop.Preheader;
		let newPreheader = Cloning.CloneBasicBlock(preheader, map, suffix);
		// To rename the loop PHIs.
		map.Set(preheader, newPreheader);
		blocks.Add(newPreheader);
		if (parent != null)
			loops.AddBlock(newPreheader, parent);
		tree.AddNewBlock(newPreheader, dominator);
		for (let block in loop.mBlocks)
		{
			let copy = Cloning.CloneBasicBlock(block, map, suffix);
			map.Set(block, copy);
			loops.AddBlock(copy, result);
			// Add DominatorTree node. After seeing all blocks, update to correct IDom.
			tree.AddNewBlock(copy, newPreheader);
			blocks.Add(copy);
		}
		result.MoveToHeader(map.Map(loop.Header));
		for (let block in loop.mBlocks)
			tree.ChangeImmediateDominator(map.Map(block), map.Map(tree.GetNode(block).mIDom.mBlock));
		// Move them physically from the end of the block list.
		for (let block in blocks)
			BasicBlockUtils.MoveBefore(block, before);
		return result;
	}

	public static void Remap(List<BasicBlock> blocks, ValueMap map)
	{
		for (let block in blocks)
		{
			for (let inst in block.Instructions)
				map.RemapWithRecords(inst);
		}
	}

	public static void FindDefsUsedOutside(Loop loop, List<Instruction> result)
	{
		for (let block in loop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				for (let user in inst.Users)
				{
					if (!loop.Contains(((Instruction)user).mParent))
					{
						result.Add(inst);
						break;
					}
				}
			}
		}
	}
}

/// Makes a copy of a loop that runs if the checks fail. The loop itself may rely on them then.
class LoopVersioning
{
	LoopAccessInfo mAccesses;
	List<PointerCheck> mChecks;
	public Loop mLoop;
	/// The copy
	public Loop mFallback;
	LoopInfo mLoops;
	DominatorTree mTree;
	ScalarEvolution mEvolution;
	ValueMap mMap = new .() ~ delete _;
	// Metadata that says which accesses do not alias
	Dictionary<Value, PointerGroup> mGroupOf = new .() ~ delete _;
	Dictionary<PointerGroup, MDNode> mScopes = new .() ~ delete _;
	Dictionary<PointerGroup, MDNode> mNoAliasLists = new .() ~ delete _;

	public this(LoopAccessInfo accesses, List<PointerCheck> checks, LoopInfo loops, DominatorTree tree, ScalarEvolution evolution)
	{
		mAccesses = accesses;
		mChecks = checks;
		mLoop = accesses.mLoop;
		mLoops = loops;
		mTree = tree;
		mEvolution = evolution;
	}

	/// The loop must be in simplified form with a single exit block.
	public void Run(List<Instruction> usedOutside)
	{
		let header = mLoop.Header;
		let context = header.Context;
		// Add the memcheck in the original preheader (this is empty initially).
		let checkBlock = mLoop.Preheader;
		let accessExpander = scope SCEVExpander(mEvolution, "induction");
		let memoryCheck = RuntimeChecks.Add(checkBlock.Terminator, mLoop, mChecks, accessExpander, mEvolution);
		let expander = scope SCEVExpander(mEvolution, "scev.check");
		let predicateCheck = expander.ExpandPredicate(mAccesses.mPredicated.Predicate, checkBlock.Terminator);
		let builder = scope InstSimplifyBuilder(context, mEvolution.mLayout);
		Value check = memoryCheck ?? predicateCheck;
		if (memoryCheck != null)
		{
			builder.SetInsertPoint(checkBlock.Terminator);
			check = builder.CreateOr(memoryCheck, predicateCheck, "lver.safe");
		}
		expander.EraseDead(predicateCheck);

		// Rename the block to make the IR more readable.
		header.mFunc.mSymbols.SetName(checkBlock, scope $"{header.Name}.lver.check");
		// Create empty preheader for the loop (and after cloning for the non-versioned loop).
		let preheader = BasicBlockUtils.SplitBlock(checkBlock, checkBlock.Terminator, mTree, mLoops, scope $"{header.Name}.ph");

		// Clone the loop including the preheader.
		//
		// FIXME: This does not currently preserve SimplifyLoop because the exit block is a join between the two loops.
		let blocks = scope List<BasicBlock>();
		mFallback = LoopCloning.CloneWithPreheader(preheader, checkBlock, mLoop, mMap, ".lver.orig", mLoops, mTree, blocks);
		LoopCloning.Remap(blocks, mMap);

		// Insert the conditional branch based on the result of the memchecks.
		let terminator = checkBlock.Terminator;
		builder.SetInsertPoint(terminator);
		let branch = builder.CreateCondBr(check, mFallback.Preheader, mLoop.Preheader);
		// We don't know what the probability of executing the versioned vs the unversioned variants is.
		ProfData.SetUnknownIfProfiled(branch, "loop-versioning");
		terminator.EraseFromParent();

		// The loops merge in the original exit block. This is now dominated by the memchecking block.
		mTree.ChangeImmediateDominator(mLoop.ExitBlock, checkBlock);

		// Adds the necessary PHI nodes for the versioned loops based on the loop-defined values used outside of the loop.
		AddPhis(usedOutside);
		LoopUtils.FormDedicatedExitBlocks(mFallback, mTree, mLoops, true);
		LoopUtils.FormDedicatedExitBlocks(mLoop, mTree, mLoops, true);
	}

	public void Run() => Run(LoopCloning.FindDefsUsedOutside(mLoop, .. scope .()));

	void AddPhis(List<Instruction> usedOutside)
	{
		let exit = mLoop.ExitBlock;
		// First add a single-operand PHI for each DefsUsedOutside if one does not exist yet.
		for (let inst in usedOutside)
		{
			// See if we have a single-operand PHI with the value defined by the original loop.
			PHINode found = null;
			for (let phi in exit.Phis)
			{
				if (phi.GetIncomingValue(0) != inst)
					continue;
				mEvolution.ForgetLcssaPhiWithNewPredecessor(mLoop, phi);
				found = phi;
				break;
			}
			if (found != null)
				continue;
			// If not create it.
			let phi = new PHINode(inst.mType, 2);
			exit.Insert(phi, exit.mFirst);
			exit.mFunc.mSymbols.SetName(phi, scope $"{inst.Name}.lver");
			let users = scope:: List<Instruction>();
			for (let user in inst.Users)
			{
				if (!mLoop.Contains(((Instruction)user).mParent))
					users.Add((Instruction)user);
			}
			for (let user in users)
				user.ReplaceUsesOfWith(inst, phi);
			phi.AddIncoming(inst, mLoop.ExitingBlock);
		}
		// Then for each PHI add the operand for the edge from the cloned loop.
		for (let phi in exit.Phis)
			phi.AddIncoming(mMap.Map(phi.GetIncomingValue(0)), mFallback.ExitingBlock);
	}

	/// A scope or domain of its own. (MDBuilder::createAnonymousAARoot)
	static MDNode CreateScope(Context context, StringView name, MDNode domain)
	{
		let node = context.CreateNode();
		node.mDistinct = true;
		node.mOperands.Add(node);
		if (domain != null)
			node.mOperands.Add(domain);
		if (!name.IsEmpty)
			node.mOperands.Add(context.GetMDString(name));
		return node;
	}

	public void PrepareNoAlias()
	{
		// We need to turn the no-alias relation between pointer checking groups into no-aliasing annotations between instructions.
		//
		// We accomplish this by mapping each pointer checking group (a set of pointers memchecked together) to an alias scope and then also mapping each group
		// to the list of scopes it can't alias.
		let context = mLoop.Header.Context;
		// First allocate an aliasing scope for each pointer checking group. While traversing through the checking groups in the loop, also create a reverse map
		// from pointers to the pointer checking group they were assigned to.
		let domain = CreateScope(context, "LVerDomain", null);
		for (let group in mAccesses.mGroups)
		{
			mScopes[group] = CreateScope(context, "", domain);
			for (let index in group.mMembers)
				mGroupOf[mAccesses.mPointers[index].mPointer] = group;
		}
		// Go through the checks and for each pointer group, collect the scopes for each non-aliasing pointer group. Finally, transform the above to actually map
		// to scope list which is what the metadata uses.
		for (let group in mAccesses.mGroups)
		{
			let others = scope:: List<Metadata>();
			for (let check in mChecks)
			{
				if (check.mFirst == group)
					others.Add(mScopes[check.mSecond]);
			}
			if (!others.IsEmpty)
				mNoAliasLists[group] = context.GetTuple(params others);
		}
	}

	/// Tells that accesses to groups that were checked against each other do not alias.
	public void AnnotateNoAlias()
	{
		PrepareNoAlias();
		// Add the scope and no-alias metadata to the instructions.
		for (let inst in mAccesses.mMemoryInstructions)
		{
			let (scopes, noAlias) = GetNoAliasMetadata((.)inst);
			if (scopes != null)
				inst.SetMetadata((.)MDKind.AliasScope, scopes);
			// Add the no-alias metadata.
			if (noAlias != null)
				inst.SetMetadata((.)MDKind.NoAlias, noAlias);
		}
	}

	/// The metadata for an access or a copy of it. Parts that stay as they are are null. PrepareNoAlias must have been called.
	public (MDNode scopes, MDNode noAlias) GetNoAliasMetadata(MemoryInst inst)
	{
		// Find the group for the pointer and then add the scope metadata.
		if (!mGroupOf.TryGetValue(inst.Pointer, let group))
			return (null, null);
		let context = mLoop.Header.Context;
		let scopes = MetadataMerge.Concatenate(inst.GetMetadata((.)MDKind.AliasScope), context.GetTuple(mScopes[group]));
		if (!mNoAliasLists.TryGetValue(group, let list))
			return (scopes, null);
		return (scopes, MetadataMerge.Concatenate(inst.GetMetadata((.)MDKind.NoAlias), list));
	}
}

/// loop-versioning: versions every loop that needs checks.
class LoopVersioningPass : FunctionPass
{
	/// The innermost loops, each behind those in front of it.
	public static void CollectInnermost(Loop loop, List<Loop> result)
	{
		if (loop.IsInnermost)
			result.Add(loop);
		for (let inner in loop.mSubLoops)
			CollectInnermost((Loop)inner, result);
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let infos = analyses.Get<LoopAccessInfoManager>(func);
		let loops = infos.mLoops;
		// Build up a worklist of inner-loops to version. This is necessary as the act of versioning a loop creates new loops and can invalidate iterators across
		// the loops.
		let work = scope List<Loop>();
		for (let loop in loops.mTopLevel)
			CollectInnermost(loop, work);
		bool changed = false;
		for (let loop in work)
		{
			if (!loop.IsSimplifyForm || !loop.IsExiting(loop.Latch) || (loop.ExitingBlock == null))
				continue;
			let info = infos.GetInfo(loop);
			if (info.mHasConvergentOp || (info.mChecks.IsEmpty && info.mPredicated.Predicate.IsAlwaysTrue))
				continue;
			if (!LCSSA.IsFormedRecursively(loop, infos.mTree, loops))
				scope LCSSA(infos.mTree, loops) { mEvolution = infos.mEvolution }.FormRecursively(loop);
			let versioning = scope:: LoopVersioning(info, info.mChecks, loops, infos.mTree, infos.mEvolution);
			versioning.Run();
			versioning.AnnotateNoAlias();
			changed = true;
			infos.Clear();
		}
		return changed ? .None() : .All();
	}
}
