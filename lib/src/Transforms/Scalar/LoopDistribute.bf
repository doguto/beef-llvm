// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopDistribute.cpp (without remarks)
//
// This file implements the Loop Distribution Pass.  Its main focus is to distribute loops that cannot be vectorized due to dependence cycles.  It tries to isolate the
// offending dependences into a new loop allowing vectorization of the remaining parts.
//
// For dependence analysis, the pass uses the LoopVectorizer's LoopAccessAnalysis.  Because this analysis presumes no change in the order of memory operations, special
// care is taken to preserve the lexical order of these operations.
//
// Similarly to the Vectorizer, the pass also supports loop versioning to run-time disambiguate potentially overlapping arrays.
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// The instructions of the loop that go to one of the loops it is split into. (InstPartition)
class LoopPartition
{
	public SetVector<Instruction> mSet = new .() ~ delete _;
	/// Whether this partition contains a dependence cycle.
	public bool mHasCycle;
	Loop mOriginal;
	Loop mCopy;
	List<BasicBlock> mBlocks = new .() ~ delete _;
	ValueMap mMap = new .() ~ delete _;

	public this(Instruction inst, Loop loop, bool hasCycle)
	{
		mSet.Add(inst);
		mOriginal = loop;
		mHasCycle = hasCycle;
	}

	/// The loop where this partition ends up after distribution.
	public Loop DistributedLoop => mCopy ?? mOriginal;

	/// Moves everything to the other partition. This one becomes empty.
	public void MoveTo(LoopPartition other)
	{
		for (let inst in mSet)
			other.mSet.Add(inst);
		mSet.Clear();
		other.mHasCycle |= mHasCycle;
	}

	/// Adds everything in the loop that the instructions depend on.
	public void Populate()
	{
		// FIXME: We currently don't use control-dependence but simply include all blocks (possibly empty at the end) and let simplifycfg mostly clean this up.
		for (let block in mOriginal.mBlocks)
			mSet.Add(block.Terminator);
		// Follow the use-def chains to form a transitive closure of all the instructions that the originally seeded instructions depend on.
		let work = scope List<Instruction>()..AddRange(mSet.mItems);
		while (!work.IsEmpty)
		{
			let user = work.PopBack();
			for (int i < user.NumOperands)
			{
				let inst = user.GetOperand(i) as Instruction;
				// Insert instructions from the loop that we depend on.
				if ((inst != null) && mOriginal.Contains(inst.mParent) && mSet.Add(inst))
					work.Add(inst);
			}
		}
	}

	/// Clones the original loop in front of a preheader, to which the copy goes on.
	public Loop Clone(BasicBlock next, BasicBlock dominator, int index, BasicBlock exit, LoopInfo loops, DominatorTree tree)
	{
		mCopy = LoopCloning.CloneWithPreheader(next, dominator, mOriginal, mMap, scope $".ldist{index}", loops, tree, mBlocks);
		mMap.Set(exit, next);
		LoopCloning.Remap(mBlocks, mMap);
		return mCopy;
	}

	/// Removes the instructions that belong to other partitions.
	public void RemoveUnused()
	{
		let unused = scope List<Instruction>();
		for (let block in mOriginal.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if (!mSet.Contains(inst))
					unused.Add((mCopy != null) ? (Instruction)mMap.Find(inst) : inst);
			}
		}
		// Delete the instructions backwards, as it has a reduced likelihood of having to update as many def-use and use-def chains.
		for (int i = unused.Count - 1; i >= 0; i--)
		{
			let inst = unused[i];
			Local.SalvageDebugInfo(inst);
			if (inst.HasUses)
				inst.ReplaceAllUsesWith(inst.Context.GetPoison(inst.mType));
			inst.EraseFromParent();
		}
	}
}

/// Distributes one innermost loop.
class LoopDistribution
{
	const int cCheckThreshold = 8;
	const int cForcedCheckThreshold = 128;
	const String cFollowupAll = "llvm.loop.distribute.followup_all";
	const String cFollowupCoincident = "llvm.loop.distribute.followup_coincident";
	const String cFollowupSequential = "llvm.loop.distribute.followup_sequential";
	const String cFollowupFallback = "llvm.loop.distribute.followup_fallback";
	public const String cDistributed = "llvm.loop.isdistributed";

	Loop mLoop;
	LoopInfo mLoops;
	DominatorTree mTree;
	ScalarEvolution mEvolution;
	LoopAccessInfo mAccesses;
	bool mIsForced;
	List<LoopPartition> mPartitions = new .() ~ DeleteContainerAndItems!(_);

	public this(Loop loop, LoopAccessInfoManager infos, bool isForced)
	{
		mLoop = loop;
		mLoops = infos.mLoops;
		mTree = infos.mTree;
		mEvolution = infos.mEvolution;
		mIsForced = isForced;
	}

	// Partitions

	void MergeAdjacentIf(delegate bool(LoopPartition partition) condition)
	{
		LoopPartition previous = null;
		for (int i = 0; i < mPartitions.Count;)
		{
			let partition = mPartitions[i];
			let matches = condition(partition);
			if ((previous != null) && matches)
			{
				partition.MoveTo(previous);
				mPartitions.RemoveAt(i);
				delete partition;
				continue;
			}
			previous = matches ? partition : null;
			i++;
		}
	}

	/// Merges the partitions according to various heuristics.
	void MergeBeforePopulating()
	{
		// The idea is that we currently only want to isolate the non-vectorizable partition.  We could later allow more distribution among these partition too.
		MergeAdjacentIf(scope (partition) => !partition.mHasCycle);
		// If a partition contains only conditional stores, we won't vectorize it.  Try to merge it with a previous cyclic partition.
		MergeAdjacentIf(scope (partition) =>
			{
				if (partition.mHasCycle)
					return true;
				bool hasStore = false;
				for (let inst in partition.mSet)
				{
					if (inst.mOpcode != .Store)
						continue;
					hasStore = true;
					if (!LoopAccessInfo.BlockNeedsPredication(inst.mParent, mLoop, mTree))
						return false;
				}
				return hasStore;
			});
	}

	/// Merges partitions in order to ensure that no loads are duplicated.
	///
	/// We can't duplicate loads because that could potentially reorder them. LoopAccessAnalysis provides dependency information with the context that the order of memory
	/// operation is preserved.
	void MergeToAvoidDuplicatedLoads()
	{
		let partitionOf = scope Dictionary<Instruction, int>();
		let toMerge = scope EquivalenceClasses<int>();
		// Step through the partitions and create equivalence between partitions that contain the same load.  Also put partitions in between them in the same equivalence
		// class to avoid reordering of memory operations.
		for (int i < mPartitions.Count)
		{
			// If a load occurs in two partitions PartI and PartJ, merge all partitions (PartI, PartJ] into PartI.
			for (let inst in mPartitions[i].mSet)
			{
				if ((inst.mOpcode != .Load) || partitionOf.TryAdd(inst, i))
					continue;
				for (int j = i - 1; j >= partitionOf[inst]; j--)
					toMerge.Union(i, j);
			}
		}
		if (toMerge.IsEmpty)
			return;
		// Merge the member of an equivalence class into its class leader.  This makes the members empty.
		for (let set in toMerge.GetSets(.. scope .()))
		{
			for (int i = 1; i < set.Count; i++)
				mPartitions[set[i]].MoveTo(mPartitions[set[0]]);
		}
		mPartitions.RemoveAll(scope (partition) =>
			{
				if (!partition.mSet.IsEmpty)
					return false;
				delete partition;
				return true;
			});
	}

	/// The checks between pointers that are used in different partitions
	void GetCrossPartitionChecks(List<PointerCheck> result)
	{
		// Several partitions are -1.
		let partitionOf = scope Dictionary<Instruction, int>();
		for (let partition in mPartitions)
		{
			for (let inst in partition.mSet)
			{
				if (!partitionOf.TryAdd(inst, @partition.Index))
					partitionOf[inst] = -1;
			}
		}
		let pointerPartitions = scope List<int>();
		for (let pointer in mAccesses.mPointers)
		{
			let users = scope:: List<Instruction>();
			mAccesses.GetInstructionsForAccess(pointer.mPointer, true, users);
			mAccesses.GetInstructionsForAccess(pointer.mPointer, false, users);
			int common = -2;
			for (let user in users)
			{
				let partition = partitionOf[user];
				if (common == -2)
					common = partition;
				else if (common != partition)
					common = -1;
			}
			pointerPartitions.Add(common);
		}
		bool IsNeeded(PointerCheck check)
		{
			for (let i in check.mFirst.mMembers)
			{
				for (let j in check.mSecond.mMembers)
				{
					// Only include this check if there is a pair of pointers that require checking and the pointers fall into separate partitions.
					//
					// (Note that we already know at this point that the two pointer groups need checking but it doesn't follow that each pair of pointers within the two groups
					// need checking as well.
					let isSame = (pointerPartitions[i] != -1) && (pointerPartitions[i] == pointerPartitions[j]);
					if (mAccesses.NeedsChecking(i, j) && !isSame)
						return true;
				}
			}
			return false;
		}
		for (let check in mAccesses.mChecks)
		{
			if (IsNeeded(check))
				result.Add(check);
		}
	}

	// Cloning

	void SetNewLoopID(MDNode original, LoopPartition partition) =>
		partition.DistributedLoop.SetFollowup(original, cFollowupAll, partition.mHasCycle ? cFollowupSequential : cFollowupCoincident);

	/// This performs the main chunk of the work of cloning the loops for the partitions.
	void CloneLoops()
	{
		let preheader = mLoop.Preheader;
		// At this point the predecessor of the preheader is either the memcheck block or the top part of the original preheader.
		let predecessor = preheader.SinglePredecessor;
		let exit = mLoop.ExitBlock;
		// Preserve the original loop ID for use after the transformation.
		let id = mLoop.LoopID;
		// Create a loop for each partition except the last.  Clone the original loop before PH along with adding a preheader for the cloned loop.  Then update PH to point
		// to the newly added preheader.
		var top = preheader;
		for (int i = mPartitions.Count - 2; i >= 0; i--)
		{
			let copy = mPartitions[i].Clone(top, predecessor, i + 1, exit, mLoops, mTree);
			SetNewLoopID(id, mPartitions[i]);
			top = copy.Preheader;
		}
		predecessor.Terminator.ReplaceUsesOfWith(preheader, top);
		// Also set a new loop ID for the last loop.
		SetNewLoopID(id, mPartitions.Back);
		// Now go in forward order and update the immediate dominator for the preheaders with the exiting block of the previous loop.  Dominance within the loop is updated in
		// cloneLoopWithPreheader.
		for (int i = 1; i < mPartitions.Count; i++)
			mTree.ChangeImmediateDominator(mPartitions[i].DistributedLoop.Preheader, mPartitions[i - 1].DistributedLoop.ExitingBlock);
	}

	bool TryDistribute(LoopAccessInfoManager infos)
	{
		// Having a single exit block implies there's also one exiting block.
		if ((mLoop.ExitBlock == null) || !mLoop.IsSimplifyForm || !mLoop.IsExiting(mLoop.Latch))
			return false;
		let preheader = mLoop.Preheader;
		mAccesses = infos.GetInfo(mLoop);
		// Currently, we only distribute to isolate the part of the loop with dependence cycles to enable partial vectorization.
		if (mAccesses.mCanVectorizeMemory)
			return false;
		let dependences = mAccesses.Dependences;
		if ((dependences == null) || dependences.IsEmpty)
			return false;

		// First, go through each memory operation and assign them to consecutive partitions (the order of partitions follows program order).  Put those with unsafe
		// dependences into "cyclic" partition otherwise put each store in its own "non-cyclic" partition (we'll merge these later).
		//
		// Note that a memory operation (e.g. Load2 below) at a program point that has an unsafe dependence (Store3->Load1) spanning over it must be included in the same
		// cyclic partition as the dependent operations.  This is to preserve the original program order after distribution.  E.g.:
		//
		//                NumUnsafeDependencesStartOrEnd  NumUnsafeDependencesActive
		//  Load1   -.                     1                       0->1
		//  Load2    | /Unsafe/            0                       1
		//  Store3  -'                    -1                       1->0
		//  Load4                          0                       0
		//
		// NumUnsafeDependencesActive > 0 indicates this situation and in this case we just keep assigning to the same cyclic partition until NumUnsafeDependencesActive
		// reaches 0.
		let accesses = mAccesses.mMemoryInstructions;
		let startOrEnd = scope List<int>();
		for (int i < accesses.Count)
			startOrEnd.Add(0);
		for (let dependence in dependences)
		{
			if (!dependence.mType.IsPossiblyBackward)
				continue;
			startOrEnd[dependence.mSource]++;
			startOrEnd[dependence.mDestination]--;
		}
		int active = 0;
		for (int i < accesses.Count)
		{
			// We update NumUnsafeDependencesActive post-instruction, catch the start of a dependence directly via NumUnsafeDependencesStartOrEnd.
			let hasCycle = (active != 0) || (startOrEnd[i] > 0);
			if (hasCycle && !mPartitions.IsEmpty && mPartitions.Back.mHasCycle)
				mPartitions.Back.mSet.Add(accesses[i]);
			else
				mPartitions.Add(new .(accesses[i], mLoop, hasCycle));
			active += startOrEnd[i];
		}

		// Add partitions for values used outside.  These partitions can be out of order from the original program order.  This is OK because if the partition uses a load we
		// will merge this partition with the original partition of the load that we set up in the previous loop (see mergeToAvoidDuplicatedLoads).
		let usedOutside = LoopCloning.FindDefsUsedOutside(mLoop, .. scope .());
		for (let inst in usedOutside)
			mPartitions.Add(new .(inst, mLoop, false));
		if (mPartitions.Count < 2)
			return false;
		// Run the merge heuristics: Merge non-cyclic adjacent partitions since we should be able to vectorize these together.
		MergeBeforePopulating();
		if (mPartitions.Count < 2)
			return false;
		// Now, populate the partitions with non-memory operations.
		for (let partition in mPartitions)
			partition.Populate();
		// In order to preserve original lexical order for loads, keep them in the partition that we set up in the MemoryInstructionDependences loop.
		MergeToAvoidDuplicatedLoads();
		if (mPartitions.Count < 2)
			return false;

		// Don't distribute the loop if we need too many SCEV run-time checks, or any if it's illegal.
		let predicate = mAccesses.mPredicated.Predicate;
		if (mAccesses.mHasConvergentOp && !predicate.IsAlwaysTrue)
			return false;
		if (predicate.Complexity > (mIsForced ? cForcedCheckThreshold : cCheckThreshold))
			return false;
		if (!mIsForced && mLoop.DisablesUnforcedTransforms)
			return false;

		// If we need run-time checks, version the loop now.
		let checks = GetCrossPartitionChecks(.. scope .());
		if (mAccesses.mHasConvergentOp && !checks.IsEmpty)
			return false;
		// To keep things simple have an empty preheader before we version or clone the loop.  (Also split if this has no predecessor, i.e. entry, because we rely on PH having a
		// predecessor.)
		if ((preheader.SinglePredecessor == null) || (preheader.mFirst != preheader.Terminator))
			BasicBlockUtils.SplitBlock(preheader, preheader.Terminator, mTree, mLoops);
		if (!predicate.IsAlwaysTrue || !checks.IsEmpty)
		{
			let id = mLoop.LoopID;
			let versioning = scope LoopVersioning(mAccesses, checks, mLoops, mTree, mEvolution);
			versioning.Run(usedOutside);
			versioning.AnnotateNoAlias();
			// The unversioned loop will not be changed, so we inherit all attributes from the original loop, but remove the loop distribution metadata to avoid to distribute it
			// again.
			versioning.mFallback.SetFollowupExcept(id, "llvm.loop.distribute.", cFollowupAll, cFollowupFallback);
			versioning.mFallback.SetIntOption(cDistributed, 1);
		}
		// Create identical copies of the original loop for each partition and hook them up sequentially.
		CloneLoops();
		// Now, we remove the instruction from each loop that don't belong to that partition. The last one is the original, whose instructions the others need.
		for (let partition in mPartitions)
			partition.RemoveUnused();
		return true;
	}

	/// Whether the loop was split.
	public bool Run(LoopAccessInfoManager infos)
	{
		if (TryDistribute(infos))
			return true;
		// Also issue a warning if distribution was requested explicitly but it failed.
		if (mIsForced)
			Console.Error.WriteLine("warning: loop not distributed: failed explicitly specified loop distribution");
		return false;
	}
}

/// loop-distribute
class LoopDistributePass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let loops = analyses.Get<LoopInfo>(func);
		// Build up a worklist of inner-loops to distribute. This is necessary as the act of distributing a loop creates new loops and can invalidate iterators across the
		// loops.
		let work = scope List<Loop>();
		for (let loop in loops.mTopLevel)
			LoopVersioningPass.CollectInnermost(loop, work);
		LoopAccessInfoManager infos = null;
		defer { delete infos; }
		bool changed = false;
		for (let loop in work)
		{
			// Do not reprocess loops we already distributed
			if (loop.GetBoolOption(LoopDistribution.cDistributed) ?? false)
				continue;
			// If distribution was forced for the specific loop to be enabled/disabled, follow that.  Otherwise use the global flag.
			let forced = loop.GetBoolOption("llvm.loop.distribute.enable");
			if (!(forced ?? analyses.HasFlag("enable-loop-distribute")))
				continue;
			if (infos == null)
				infos = new .(func, analyses);
			changed |= scope:: LoopDistribution(loop, infos, forced ?? false).Run(infos);
		}
		return changed ? PreservedAnalyses.None().Preserve<DominatorTree>().Preserve<LoopInfo>() : .All();
	}
}
