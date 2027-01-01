// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/LoopUnroll.cpp (without parallel reductions)
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Utils;

enum LoopUnrollResult
{
	Unmodified,
	PartiallyUnrolled,
	/// The loop is gone.
	FullyUnrolled
}

struct UnrollOptions
{
	/// How many copies of the body there are to be in the end.
	public int mCount;
	/// Unroll even if no remainder loop can be made.
	public bool mForce;
	/// A remainder loop takes the iterations left when the trip count is not known to be a multiple.
	public bool mRuntime;
	public bool mAllowExpensiveTripCount;
	public bool mUnrollRemainder;
	public bool mForgetAllSCEV;
	public bool mMultiExitRuntime;
	public int mExpansionBudget;
	/// The convergence token of the loop, or null.
	public Instruction mHeart;
}

/// Copies the body of a loop so that one iteration does the work of several. The loop must be in LCSSA form.
class LoopUnroller
{
	/// Null without a profile
	public ProfileSummaryInfo mSummary;
	public BlockFrequencyInfo mFrequencies;
	/// The copies of an exiting block, and what is known about when they exit.
	class ExitInfo
	{
		public int mTripCount, mTripMultiple, mBreakoutTrip;
		public bool mExitOnTrue;
		public BasicBlock mFirstExiting;
		public List<BasicBlock> mBlocks = new .() ~ delete _;
	}

	public DominatorTree mTree;
	public LoopInfo mLoops;
	public ScalarEvolution mEvolution;
	public AssumptionCache mAssumptions;
	public TargetTransformInfo mTarget;
	public AnalysisManager mAnalyses;
	/// May be null. Otherwise repeated loads are cleaned up.
	public AAResults mAA;

	/// The number in a command line option, or null without the option.
	public int? GetOption(StringView name)
	{
		if (mAnalyses.HasFlag(name))
			return 1;
		let value = mAnalyses.GetOption(name, int.MinValue);
		return (value == int.MinValue) ? null : value;
	}

	public bool GetFlag(StringView name, bool defaultValue = false) => (GetOption(name) ?? (defaultValue ? 1 : 0)) != 0;

	/// A remainder loop that is left goes to remainder.
	public LoopUnrollResult Unroll(Loop loop, UnrollOptions unrollOptions, out Loop remainder)
	{
		remainder = null;
		var options = unrollOptions;
		let preheader = loop.Preheader, header = loop.Header, latch = loop.Latch;
		if ((preheader == null) || (latch == null) || !IsSafeToClone(loop) || header.HasAddressTaken)
			return .Unmodified;

		let originalBlocks = scope List<BasicBlock>(loop.mBlocks.GetEnumerator());
		let maxTripCount = mEvolution.GetSmallConstantMaxTripCount(loop);
		let isMaxOrZero = mEvolution.IsBackedgeTakenCountMaxOrZero(loop);
		let originalTripCount = loop.EstimatedTripCount;
		let originalProbability = loop.BackedgeProbability;
		if (maxTripCount != 0)
			options.mCount = Math.Min(options.mCount, maxTripCount);

		let exitingBlocks = loop.GetExitingBlocks(.. scope .());
		let exits = scope Dictionary<BasicBlock, ExitInfo>();
		defer { for (let info in exits.Values) delete info; }
		for (let block in exitingBlocks)
		{
			if (block.Terminator.mOpcode == .Br)
				exits[block] = CreateExitInfo(loop, block, options.mCount);
		}

		let isComplete = options.mCount == maxTripCount;
		if (isComplete)
			options.mRuntime = false;
		bool mustFixLCSSA = false;
		if (isComplete)
		{
			for (let exit in loop.GetExitBlocks(.. scope .()))
				mustFixLCSSA |= exit.mFirst.mOpcode == .PHI;
		}

		let latchBranch = latch.Terminator;
		let isLatchExiting = loop.IsExiting(latch);
		if ((latchBranch.mOpcode != .Br) || ((latchBranch.NumSuccessors == 2) && !isLatchExiting))
			return .Unmodified;
		let useEpilog = (GetOption("unroll-runtime-epilog") ?? (IsEpilogProfitable(loop) ? 1 : 0)) != 0;
		if (options.mRuntime && !UnrollRemainder(loop, options, useEpilog, originalTripCount, originalProbability, out remainder))
		{
			if (!options.mForce)
				return .Unmodified;
			options.mRuntime = false;
		}

		// Loops around this one depend on its exits.
		if (options.mForgetAllSCEV)
			mEvolution.ForgetAllLoops();
		else
		{
			mEvolution.ForgetTopmostLoop(loop);
			mEvolution.ForgetBlockAndLoopDispositions();
		}

		let blocks = scope List<BasicBlock>(loop.mBlocks.GetEnumerator());
		let latches = scope List<BasicBlock>() { latch };
		// Inner loops may share exits with their copies afterwards.
		let toSimplify = scope SetVector<Loop>();
		for (let inner in loop.mSubLoops)
			toSimplify.Add((Loop)inner);
		Duplicate(loop, options, preheader, isComplete, exits, blocks, latches, toSimplify);
		if (options.mCount > 1)
			UpdateDominatorsOfExits(loop, originalBlocks, latch);
		let updates = scope List<CFGUpdate>();
		FoldExits(loop, options, isComplete, isComplete && isMaxOrZero, exits, latch, updates);
		ConnectBlocks(updates, loop, exitingBlocks, exits, !isLatchExiting && isComplete, blocks, latches);
		SimplifyAfterUnroll(loop, !isComplete && (options.mCount > 1), mAA);

		let outer = loop.Parent;
		if (isComplete)
			mLoops.Erase(loop);
		else
		{
			if (!originalProbability.IsUnknown && options.mRuntime && useEpilog)
				loop.BackedgeProbability = originalProbability.Pow(options.mCount);
			if (originalTripCount != null)
			{
				let count = (uint32)options.mCount;
				loop.SetEstimatedTripCount(originalTripCount.Value / count + ((!options.mRuntime && (originalTripCount.Value % count != 0)) ? 1 : 0));
			}
		}
		if (outer == null)
		{
			for (let inner in toSimplify)
				Canonicalize(inner);
		}
		else
		{
			if (isComplete && (mustFixLCSSA || NeedsPhisForLCSSA(outer, blocks)))
			{
				let latchLoop = mLoops.GetLoop(latches.Back);
				var toFix = outer;
				if ((latchLoop == null) || !toFix.Contains(latchLoop))
				{
					while (toFix.Parent != latchLoop)
						toFix = toFix.Parent;
				}
				scope LCSSA(mTree, mLoops) { mEvolution = mEvolution }.FormRecursively(toFix);
			}
			Canonicalize(outer);
		}
		return isComplete ? .FullyUnrolled : .PartiallyUnrolled;
	}

	public void Canonicalize(Loop loop) => scope LoopSimplify(mTree, mLoops, mAssumptions, true) { mEvolution = mEvolution }.Run(loop);

	public static bool IsSafeToClone(Loop loop)
	{
		for (let block in loop.mBlocks)
		{
			if (block.Terminator.mOpcode == .IndirectBr)
				return false;
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if ((call != null) && call.CannotDuplicate)
					return false;
			}
		}
		return true;
	}

	/// A loop behind the unrolled one leaves phi nodes starting at constants alone, one in front does not.
	static bool IsEpilogProfitable(Loop loop)
	{
		for (let phi in loop.Header.Phis)
		{
			if (phi.GetValueFor(loop.Preheader) is ConstantInt)
				return true;
		}
		return false;
	}

	static int GetGreatestCommonDivisor(int a, int b) => (b == 0) ? a : GetGreatestCommonDivisor(b, a % b);

	ExitInfo CreateExitInfo(Loop loop, BasicBlock block, int count)
	{
		let info = new ExitInfo();
		info.mTripCount = mEvolution.GetSmallConstantTripCount(loop, block);
		// Asked even if it is not needed, as it adds what guards tell about the loops around to the expressions that are known.
		let multiple = mEvolution.GetSmallConstantTripMultiple(loop, block);
		if (info.mTripCount != 0)
			info.mBreakoutTrip = info.mTripCount % count;
		else
			info.mBreakoutTrip = info.mTripMultiple = GetGreatestCommonDivisor(count, multiple);
		info.mExitOnTrue = !loop.Contains(block.Terminator.GetSuccessor(0));
		info.mBlocks.Add(block);
		return info;
	}

	/// Puts a copy of a block into the copy of its loop, which is made if it is missing. Returns it in that case.
	/// (addClonedBlockToLoopInfo)
	Loop AddCloneToLoop(BasicBlock original, BasicBlock clone, Dictionary<Loop, Loop> newLoops)
	{
		let old = mLoops.GetLoop(original);
		if (newLoops.TryGetValue(old, let known))
		{
			mLoops.AddBlock(clone, known);
			return null;
		}
		Debug.Assert(original == old.Header);
		let result = new Loop(clone);
		Loop parent = null;
		if (old.Parent != null)
			newLoops.TryGetValue(old.Parent, out parent);
		AddLoop(result, parent);
		newLoops[old] = result;
		return result;
	}

	/// Adds a loop that has only a header yet.
	public void AddLoop(Loop loop, Loop parent)
	{
		if (parent != null)
			parent.AddChild(loop);
		else
			mLoops.mTopLevel.Add(loop);
		for (var outer = parent; outer != null; outer = outer.Parent)
			outer.AddBlockEntry(loop.Header);
		mLoops.mLoops[loop.Header] = loop;
	}

	/// Makes the copies and connects them one after another. blocks and latches get the new ones.
	void Duplicate(Loop loop, UnrollOptions options, BasicBlock preheader, bool isComplete, Dictionary<BasicBlock, ExitInfo> exits,
		List<BasicBlock> blocks, List<BasicBlock> latches, SetVector<Loop> toSimplify)
	{
		let header = loop.Header, latch = latches[0];
		let func = header.mFunc;
		let phis = scope List<PHINode>();
		for (let phi in header.Phis)
			phis.Add(phi);
		let headers = scope List<BasicBlock>() { header };
		let order = scope LoopBlocksDFS(loop, mLoops);
		if (Discriminators.IsForProfiling(func) && !Discriminators.sIsFlowSensitive)
		{
			for (let block in loop.mBlocks)
			{
				for (let inst in block.Instructions)
				{
					if (!inst.IsDebugOrPseudoInst && (inst.DebugLoc != null))
						inst.DebugLoc = Discriminators.MultiplyDuplicationFactor(inst.DebugLoc, (.)options.mCount);
				}
			}
		}
		let scopeLists = Cloning.FindDeclaredScopes(loop.mBlocks, .. scope .());
		// Where the values of the original are in the last iteration so far.
		let last = scope ValueMap();
		let following = latch.mNext;
		for (int iteration = 1; iteration < options.mCount; iteration++)
		{
			let newBlocks = scope List<BasicBlock>();
			let newLoops = scope Dictionary<Loop, Loop>();
			newLoops[loop] = loop;
			for (int i < order.Count)
			{
				let block = order.GetRPO(i);
				let map = scope ValueMap();
				// Upstream adds the block to the function after its instructions got their names.
				let clone = Cloning.CloneBasicBlock(block, map, scope $".{iteration}", true, true);
				if (following != null)
					BasicBlockUtils.MoveBefore(clone, following);
				if (let newLoop = AddCloneToLoop(block, clone, newLoops))
					toSimplify.Add(newLoop);
				if (block == header)
				{
					// Phi nodes are replaced by what comes from the iteration before.
					for (let phi in phis)
					{
						let copy = (PHINode)map.Find(phi);
						var value = copy.GetValueFor(latch);
						let inst = value as Instruction;
						if ((inst != null) && (iteration > 1) && loop.Contains(inst.mParent))
							value = last.Find(inst);
						map.Set(phi, value);
						copy.EraseFromParent();
					}
					if (options.mHeart != null)
					{
						((Instruction)map.Find(options.mHeart)).EraseFromParent();
						map.Remove(options.mHeart);
					}
				}
				for (let inst in clone.Instructions)
					map.RemapAtom(inst);
				last.Set(block, clone);
				last.AddAll(map);

				for (let successor in block.GetSuccessors(.. scope .()))
				{
					if (loop.Contains(successor))
						continue;
					for (let phi in successor.Phis)
					{
						phi.AddIncoming(last.Map(phi.GetValueFor(block)), clone);
						mEvolution.ForgetLcssaPhiWithNewPredecessor(loop, phi);
					}
				}
				if (block == header)
					headers.Add(clone);
				if (block == latch)
					latches.Add(clone);
				if (exits.TryGetValue(block, let info))
					info.mBlocks.Add(clone);
				newBlocks.Add(clone);
				blocks.Add(clone);
				mTree.AddNewBlock(clone, (block == header) ? latches[iteration - 1] : last.Map(mTree.GetNode(block).mIDom.mBlock));
			}
			for (let block in newBlocks)
			{
				for (let inst in block.Instructions)
					last.RemapWithRecords(inst);
			}
			for (let block in newBlocks)
			{
				for (let inst in block.Instructions)
				{
					if (inst.IntrinsicID == .Assume)
						mAssumptions.Register((CallBase)inst);
				}
			}
			Cloning.CloneAndAdaptScopes(scopeLists, newBlocks, scope $"It{iteration}");
		}

		for (let phi in phis)
		{
			if (isComplete)
			{
				phi.ReplaceAllUsesWith(phi.GetValueFor(preheader));
				phi.EraseFromParent();
			}
			else if (options.mCount > 1)
			{
				int index = 0;
				while (phi.GetIncomingBlock(index) != latch)
					index++;
				var value = phi.GetIncomingValue(index);
				phi.RemoveIncoming(index);
				let inst = value as Instruction;
				if ((inst != null) && loop.Contains(inst.mParent))
					value = last.Find(inst);
				phi.AddIncoming(value, latches.Back);
			}
		}
		for (int i < latches.Count)
			latches[i].Terminator.ReplaceUsesOfWith(headers[i], headers[(i + 1) % latches.Count]);
	}

	/// Blocks behind the loop can be reached from the copies as well.
	void UpdateDominatorsOfExits(Loop loop, List<BasicBlock> originalBlocks, BasicBlock latch)
	{
		for (let block in originalBlocks)
		{
			let outside = scope List<BasicBlock>();
			for (let child in mTree.GetNode(block).mChildren)
			{
				if (!loop.Contains(child.mBlock))
					outside.Add(child.mBlock);
			}
			// The first latch dominates all copies.
			let dominator = mTree.FindNearestCommonDominator(block, latch);
			for (let child in outside)
				mTree.ChangeImmediateDominator(child, dominator);
		}
	}

	/// Whether the copy in front of iteration `next` (counted from 0, which is the one after the last) exits, or null.
	static bool? WillExit(ExitInfo info, UnrollOptions options, bool isComplete, bool onlyFirstMayExit, int current, int next, bool isLatch)
	{
		if (isComplete)
		{
			if (onlyFirstMayExit)
			{
				if (current == 0)
					return null;
				return next == 0;
			}
			if (next == 0)
				return true;
			if ((info.mTripCount != 0) && (next != info.mTripCount))
				return false;
			return null;
		}
		// A prologue may have changed what is known about other exits than the latch.
		if (options.mRuntime)
		{
			if (isLatch && (next != 0))
				return false;
			return null;
		}
		if ((next != info.mBreakoutTrip) && ((info.mTripMultiple == 0) || (next % info.mTripMultiple != 0)))
			return false;
		return null;
	}

	/// Replaces exiting branches where it is known which way they go.
	static void FoldExits(Loop loop, UnrollOptions options, bool isComplete, bool onlyFirstMayExit, Dictionary<BasicBlock, ExitInfo> exits, BasicBlock latch,
		List<CFGUpdate> updates)
	{
		for (let entry in exits)
		{
			let info = entry.value;
			let isLatch = entry.key == latch;
			for (int i < info.mBlocks.Count)
			{
				let willExit = WillExit(info, options, isComplete, onlyFirstMayExit, i, (i + 1) % info.mBlocks.Count, isLatch);
				// All blocks have to stay reachable, so that other exits known to be taken are left to later passes.
				if ((willExit == null) || (willExit.Value && !isLatch))
				{
					if (info.mFirstExiting == null)
						info.mFirstExiting = info.mBlocks[i];
					continue;
				}
				let block = info.mBlocks[i];
				let branch = block.Terminator;
				let index = (info.mExitOnTrue != willExit.Value) ? 1 : 0;
				let target = branch.GetSuccessor(index);
				branch.GetSuccessor(1 - index).RemovePredecessor(block);
				updates.Add(.Delete(block, branch.GetSuccessor(1 - index)));
				let jump = new Instruction(.Br, block.Context.VoidType, target);
				jump.InsertBefore(branch);
				jump.DebugLoc = branch.DebugLoc;
				branch.EraseFromParent();
			}
		}
	}

	/// Brings the dominator tree up to date with the updates and merges blocks that only jump to the next one.
	void ConnectBlocks(List<CFGUpdate> updates, Loop loop, List<BasicBlock> exitingBlocks, Dictionary<BasicBlock, ExitInfo> exits,
		bool endsUnreachable, List<BasicBlock> blocks, List<BasicBlock> latches)
	{
		let hasSingleExit = (exitingBlocks.Count == 1) && (exits.Count == 1);
		let updater = scope DomTreeUpdater(mTree);
		if (hasSingleExit)
		{
			// Only what the exiting block dominated outside is affected.
			let block = exitingBlocks[0];
			let info = exits[block];
			let first = info.mFirstExiting ?? info.mBlocks.Back;
			for (let child in scope List<DomTreeNode<BasicBlock>>(mTree.GetNode(block).mChildren.GetEnumerator()))
			{
				if (!loop.Contains(child.mBlock))
					mTree.ChangeImmediateDominator(child.mBlock, first);
			}
		}
		else
			updater.ApplyUpdates(updates);
		if (endsUnreachable)
			Local.ChangeToUnreachable(latches.Back.Terminator, true);
		for (int i < latches.Count)
		{
			let branch = latches[i].Terminator;
			if ((branch.mOpcode != .Br) || (branch.NumSuccessors != 1))
				continue;
			let next = branch.GetSuccessor(0);
			let into = next.UniquePredecessor;
			if (!BasicBlockUtils.MergeBlockIntoPredecessor(next, hasSingleExit ? mTree : null, mLoops, null, hasSingleExit ? null : updater))
				continue;
			for (var latch in ref latches)
			{
				if (latch == next)
					latch = into;
			}
			blocks.Remove(next);
		}
		updater.Flush();
	}

	/// Whether a block that has left the outer loop uses a value from inside.
	bool NeedsPhisForLCSSA(Loop outer, List<BasicBlock> blocks)
	{
		for (let block in blocks)
		{
			if (mLoops.GetLoop(block) == outer)
				continue;
			for (let inst in block.Instructions)
			{
				for (let use in inst.OperandUses)
				{
					let source = use.mValue as Instruction;
					let loop = (source != null) ? mLoops.GetLoop(source.mParent) : null;
					if ((loop != null) && loop.Contains(outer))
						return true;
				}
			}
		}
		return false;
	}

	// Cleaning up

	/// Simplifies induction variables and instructions of a loop with new copies of its body. (simplifyLoopAfterUnroll)
	public void SimplifyAfterUnroll(Loop loop, bool simplifyIVs, AAResults aa)
	{
		if (simplifyIVs)
		{
			let dead = scope WeakValueList();
			InductionUserSimplifier.SimplifyLoop(loop, mEvolution, mTree, mLoops, mTarget, dead);
			while (!dead.IsEmpty)
				Local.RecursivelyDeleteTriviallyDeadInstructions(dead.PopBack());
			if (aa != null)
				scope LoopLoadReuse(aa) { mTree = mTree, mLoops = mLoops, mEvolution = mEvolution }.Run(loop);
		}

		let func = loop.Header.mFunc;
		let query = SimplifyQuery(func.mModule.mDataLayout, null, mTree, mAssumptions);
		let linkedIDs = scope HashSet<MDNode>();
		if (func.Subprogram != null)
			DebugInfo.GetLinkedIDs(func, linkedIDs);
		let dead = scope WeakValueList();
		for (let block in loop.mBlocks)
		{
			if (func.Subprogram != null)
				BasicBlockUtils.RemoveRedundantDbgRecords(block, linkedIDs);
			SimplifyBlock(block, query, dead, true);
		}
	}

	/// Phi nodes may use later instructions, so that nothing is deleted before the end.
	void SimplifyBlock(BasicBlock block, SimplifyQuery query, WeakValueList dead, bool foldAdds)
	{
		for (var inst = block.mFirst; inst != null; inst = inst.mNext)
		{
			let value = InstructionSimplify.Simplify(inst, query);
			if ((value != null) && mLoops.ReplacementPreservesLCSSA(inst, value))
				inst.ReplaceAllUsesWith(value);
			if (Local.IsTriviallyDead(inst))
				dead.Add(inst);
			if (foldAdds)
				FoldAdds(inst, dead);
		}
		while (!dead.IsEmpty)
			Local.RecursivelyDeleteTriviallyDeadInstructions(dead.PopBack());
	}

	/// (x + c1) + c2 is x + (c1 + c2). Without this, induction variables would be hidden behind long chains.
	static void FoldAdds(Instruction inst, WeakValueList dead)
	{
		Value x = null;
		APInt c1 = default, c2 = default;
		if (!Match(inst, m_Add(m_Add(m_Value(ref x), m_APInt(ref c1)), m_APInt(ref c2))))
			return;
		let inner = (User)inst.GetOperand(0);
		let sum = c1.SAddOv(c2, let overflows);
		let hasNUW = inst.HasNoUnsignedWrap && inner.HasNoUnsignedWrap;
		let hasNSW = inst.HasNoSignedWrap && inner.HasNoSignedWrap && !overflows;
		inst.SetOperand(0, x);
		inst.SetOperand(1, inst.Context.GetInt(inst.mType, sum));
		inst.SetHasNoUnsignedWrap(hasNUW);
		inst.SetHasNoSignedWrap(hasNSW);
		if ((inner is Instruction) && Local.IsTriviallyDead((Instruction)inner))
			dead.Add(inner);
	}
}

/// Uses the values of earlier loads from the same address in a loop again. (loadCSE in LoopUnroll.cpp)
class LoopLoadReuse
{
	struct KnownLoad
	{
		public Instruction mLoad;
		/// The number of places so far that may write.
		public int mGeneration;
	}

	struct Scope
	{
		public DomTreeNode<BasicBlock> mNode;
		public int mGeneration, mNextChild, mNumChanges;
	}

	struct Change
	{
		public SCEV mAddress;
		public KnownLoad mBefore;
	}

	public DominatorTree mTree;
	public LoopInfo mLoops;
	public ScalarEvolution mEvolution;
	AAResults mAA;
	AAQuery mQuery ~ delete _;
	/// Only made when something may have written in between.
	MemorySSA mMemory ~ delete _;
	Dictionary<SCEV, KnownLoad> mKnown = new .() ~ delete _;
	/// What to restore when a subtree of the dominator tree is left.
	List<Change> mChanges = new .() ~ delete _;
	List<Scope> mStack = new .() ~ delete _;

	public this(AAResults aa)
	{
		mAA = aa;
		mQuery = new .(aa);
	}

	public void Run(Loop loop)
	{
		Enter(mTree.GetNode(loop.Header), 0);
		while (!mStack.IsEmpty)
		{
			var top = ref mStack.Back;
			if (top.mNextChild < top.mNode.mChildren.Count)
			{
				let child = top.mNode.mChildren[top.mNextChild++];
				if (loop.Contains(child.mBlock))
					Enter(child, top.mGeneration);
				continue;
			}
			while (mChanges.Count > top.mNumChanges)
			{
				let change = mChanges.PopBack();
				mKnown[change.mAddress] = change.mBefore;
			}
			mStack.PopBack();
		}
	}

	void Enter(DomTreeNode<BasicBlock> node, int generation)
	{
		let numChanges = mChanges.Count;
		mStack.Add(.() { mNode = node, mGeneration = VisitBlock(node.mBlock, generation), mNumChanges = numChanges });
	}

	int VisitBlock(BasicBlock block, int first)
	{
		// Other predecessors may have written.
		int generation = first + ((block.SinglePredecessor == null) ? 1 : 0);
		Instruction next;
		for (var inst = block.mFirst; inst != null; inst = next)
		{
			next = inst.mNext;
			let load = (inst.mOpcode == .Load) ? (MemoryInst)inst : null;
			if ((load == null) || !load.IsSimple)
			{
				if (inst.MayWriteMemory)
					generation++;
				continue;
			}
			let address = mEvolution.GetSCEV(load.Pointer);
			mKnown.TryGetValue(address, let earlier);
			bool matches = (earlier.mLoad != null) && (earlier.mLoad.mType == load.mType);
			if (matches && (earlier.mGeneration != generation))
			{
				if (mMemory == null)
					mMemory = new .(block.mFunc, mAA, mTree);
				matches = mMemory.Dominates(mMemory.Walker.GetClobber(load, mQuery), mMemory.GetAccess(earlier.mLoad));
			}
			if (!matches)
			{
				mChanges.Add(.() { mAddress = address, mBefore = earlier });
				mKnown[address] = .() { mLoad = load, mGeneration = generation };
			}
			else if (mLoops.ReplacementPreservesLCSSA(load, earlier.mLoad))
			{
				load.ReplaceAllUsesWith(earlier.mLoad);
				if (let access = mMemory?.GetAccess(load))
					mMemory.Remove(access);
				load.EraseFromParent();
			}
		}
		return generation;
	}
}
