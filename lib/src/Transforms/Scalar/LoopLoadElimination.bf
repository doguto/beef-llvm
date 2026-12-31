// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopLoadElimination.cpp
//
// This file implement a loop-aware load elimination pass.
//
// It uses LoopAccessAnalysis to identify loop-carried dependences with a distance of one between stores and loads. These form the candidates for the
// transformation. The source value of each store then propagated to the user of the corresponding load. This makes the load dead.
//
// The pass can also version the loop and add memchecks in order to prove that may-aliasing stores can't change the value in memory before it's read by the load.
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// A store whose value the load gets in the next iteration
class ForwardingCandidate
{
	public MemoryInst mLoad, mStore;

	public this(MemoryInst load, MemoryInst store)
	{
		mLoad = load;
		mStore = store;
	}

	/// Whether the store writes what the load reads in the next iteration, with a stride of one element.
	public bool IsDistanceOne(PredicatedScalarEvolution predicated, Loop loop, DominatorTree tree)
	{
		let type = mLoad.mType;
		// We don't currently pass the actual stride for symbolic strides.
		let loadStride = LoopAccessInfo.GetPtrStride(predicated, type, mLoad.Pointer, loop, tree) ?? 0;
		let storeStride = LoopAccessInfo.GetPtrStride(predicated, type, mStore.Pointer, loop, tree) ?? 0;
		if ((loadStride == 0) || (storeStride == 0) || (loadStride != storeStride))
			return false;
		// TODO: This check for stride values other than 1 and -1 can be eliminated. However, doing so may cause the LoopAccessAnalysis to overcompensate, generating
		// numerous non-wrap runtime checks that may undermine the benefits of load elimination. To safely implement support for non-unit strides, we would need to ensure
		// either that the processed loop does not require these additional checks, or improve the LAA to handle them more efficiently, or potentially both.
		if (Math.Abs(loadStride) != 1)
			return false;
		let evolution = predicated.mSE;
		let size = evolution.mLayout.AllocSize(type);
		// We don't need to check non-wrapping here because forward/backward dependence wouldn't be valid if these weren't monotonic accesses.
		let distance = evolution.GetMinusSCEV(predicated.GetSCEV(mStore.Pointer), predicated.GetSCEV(mLoad.Pointer)) as SCEVConstant;
		if (distance == null)
			return false;
		let value = distance.mValue.mValue;
		return (value.SignificantBits <= 64) && (value.SExtValue == (int64)size * loadStride);
	}
}

/// The per-loop class that does most of the work.
class LoopLoadElimination
{
	Loop mLoop;
	LoopInfo mLoops;
	LoopAccessInfo mAccesses;
	DominatorTree mTree;
	PredicatedScalarEvolution mPredicated;
	Dictionary<Instruction, int> mOrder = new .() ~ delete _;

	public this(Loop loop, LoopInfo loops, LoopAccessInfo accesses, DominatorTree tree)
	{
		mLoop = loop;
		mLoops = loops;
		mAccesses = accesses;
		mTree = tree;
		// Upstream works on a copy; nothing that is asked for here adds predicates.
		mPredicated = accesses.mPredicated;
	}

	/// Look through the loop-carried and loop-independent dependences in this loop and find store->load dependences.
	///
	/// Note that no candidate is returned if LAA has failed to analyze the loop (e.g. if it's not bottom-tested, contains volatile memops, etc.)
	void FindCandidates(List<ForwardingCandidate> result)
	{
		if (mAccesses.Dependences == null)
			return;
		// Find store->load dependences (consequently true dep). Both lexically forward and backward dependences qualify. Disqualify loads that have other unknown
		// dependences.
		let withUnknown = scope HashSet<Instruction>();
		for (let dependence in mAccesses.Dependences)
		{
			var source = mAccesses.mMemoryInstructions[dependence.mSource], destination = mAccesses.mMemoryInstructions[dependence.mDestination];
			if ((dependence.mType == .Unknown) || (dependence.mType == .IndirectUnsafe))
			{
				if (source.mOpcode == .Load)
					withUnknown.Add(source);
				if (destination.mOpcode == .Load)
					withUnknown.Add(destination);
				continue;
			}
			if (dependence.mType.IsBackward)
				// Note that the designations source and destination follow the program order, i.e. source is always first. (The direction is given by the DepType.)
				Swap!(source, destination);
			if ((source.mOpcode != .Store) || (destination.mOpcode != .Load))
				continue;
			let store = (MemoryInst)source, load = (MemoryInst)destination;
			// Only propagate if the stored values are bit/pointer castable.
			if (!Instruction.IsBitOrNoopPointerCastable(store.AccessType, load.mType, mPredicated.mSE.mLayout))
				continue;
			result.Insert(0, new .(load, store));
		}
		RemoveIf(result, scope (candidate) => withUnknown.Contains(candidate.mLoad));
	}

	static void RemoveIf(List<ForwardingCandidate> candidates, delegate bool(ForwardingCandidate candidate) condition)
	{
		candidates.RemoveAll(scope [&] (candidate) =>
			{
				if (!condition(candidate))
					return false;
				delete candidate;
				return true;
			});
	}

	/// If a load has multiple candidates associated (i.e. different stores), it means that it could be forwarding from multiple stores depending on control flow.
	/// Remove these candidates.
	///
	/// Here, we rely on LAA to include the relevant loop-independent dependences. LAA is known to omit these in the very simple case when the read and the write
	/// within an alias set always takes place using the *same* pointer.
	///
	/// However, we know that this is not the case here, i.e. we can rely on LAA to provide us with loop-independent dependences for the cases we're interested.
	/// Consider the case for example where a loop-independent dependece S1->S2 invalidates the forwarding S3->S2.
	void RemoveMultipleStores(List<ForwardingCandidate> candidates)
	{
		// If Store is nullptr it means that we have multiple stores forwarding to this store.
		let single = scope Dictionary<Instruction, ForwardingCandidate>();
		for (let candidate in candidates)
		{
			if (single.TryAdd(candidate.mLoad, candidate))
				continue;
			let other = single[candidate.mLoad];
			// Already multiple forwarding stores.
			if (other == null)
				continue;
			// Handle the very basic case when the two stores are in the same block so deciding which one forwards is easy. The later one forwards as long as they both have
			// a dependence distance of one to the load.
			if ((candidate.mStore.mParent == other.mStore.mParent) && candidate.IsDistanceOne(mPredicated, mLoop, mTree) &&
				other.IsDistanceOne(mPredicated, mLoop, mTree))
			{
				// They are in the same block, the later one will forward to the load.
				if (mOrder[other.mStore] < mOrder[candidate.mStore])
					single[candidate.mLoad] = candidate;
			}
			else
				single[candidate.mLoad] = null;
		}
		RemoveIf(candidates, scope (candidate) => single[candidate.mLoad] != candidate);
	}

	/// Return pointers that are possibly written to on the path from a forwarding store to a load.
	///
	/// These pointers need to be alias-checked against the forwarding candidates.
	void FindWrittenOnPath(List<ForwardingCandidate> candidates, HashSet<Value> result)
	{
		// From FirstStore to LastLoad neither of the elimination candidate loads should overlap with any of the stores.
		//
		// E.g.:
		//
		// st1 C[i]
		// ld1 B[i] <-------,
		// ld0 A[i] <----,  |              * LastLoad
		// ...           |  |
		// st2 E[i]      |  |
		// st3 B[i+1] -- | -'              * FirstStore
		// st0 A[i+1] ---'
		// st4 D[i]
		//
		// st0 forwards to ld0 if the accesses in st4 and st1 don't overlap with ld0.
		var lastLoad = 0, firstStore = int.MaxValue;
		for (let candidate in candidates)
		{
			lastLoad = Math.Max(lastLoad, mOrder[candidate.mLoad]);
			firstStore = Math.Min(firstStore, mOrder[candidate.mStore]);
		}
		// We're looking for stores after the first forwarding store until the end of the loop, then from the beginning of the loop until the last forwarded-to load.
		// Collect the pointer for the stores.
		let accesses = mAccesses.mMemoryInstructions;
		for (int i < accesses.Count)
		{
			if (((i > firstStore) || (i < lastLoad)) && (accesses[i].mOpcode == .Store))
				result.Add(((MemoryInst)accesses[i]).Pointer);
		}
	}

	/// Determine the pointer alias checks to prove that there are no intervening stores.
	void CollectChecks(List<ForwardingCandidate> candidates, List<PointerCheck> result)
	{
		let written = FindWrittenOnPath(candidates, .. scope .());
		// Collect the pointers of the candidate loads.
		let loaded = scope HashSet<Value>();
		for (let candidate in candidates)
			loaded.Add(candidate.mLoad.Pointer);
		bool IsNeeded(PointerCheck check)
		{
			for (let i in check.mFirst.mMembers)
			{
				for (let j in check.mSecond.mMembers)
				{
					let a = mAccesses.mPointers[i].mPointer, b = mAccesses.mPointers[j].mPointer;
					if ((written.Contains(a) && loaded.Contains(b)) || (written.Contains(b) && loaded.Contains(a)))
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

	/// Perform the transformation for a candidate.
	void Propagate(ForwardingCandidate candidate, SCEVExpander expander)
	{
		// loop:
		//      %x = load %gep_i
		//         = ... %x
		//      store %y, %gep_i_plus_1
		//
		// =>
		//
		// ph:
		//      %x.initial = load %gep_0
		// loop:
		//      %x.storeforward = phi [%x.initial, %ph] [%y, %loop]
		//      %x = load %gep_i            <---- now dead
		//         = ... %x.storeforward
		//      store %y, %gep_i_plus_1
		let load = candidate.mLoad;
		let pointer = load.Pointer;
		let recurrence = (SCEVAddRecExpr)mPredicated.GetSCEV(pointer);
		let preheader = mLoop.Preheader, header = mLoop.Header;
		let symbols = header.mFunc.mSymbols;
		let initialPointer = expander.ExpandCodeFor(recurrence.mOperands[0], pointer.mType, preheader.Terminator);
		let initial = scope FoldingBuilder(preheader.Terminator).CreateAlignedLoad(load.mType, initialPointer, load.mAlign);
		symbols.SetName(initial, "load_initial");
		// We don't give any debug location to Initial, because it is inserted into the loop's preheader. A debug location inside the loop will cause a misleading
		// stepping when debugging. The test update-debugloc-store-forwarded.ll checks this.
		initial.DebugLoc = null;
		let phi = new PHINode(load.mType, 2);
		header.Insert(phi, header.mFirst);
		symbols.SetName(phi, "store_forwarded");
		phi.AddIncoming(initial, preheader);
		var value = candidate.mStore.GetOperand(0);
		if (value.mType != load.mType)
		{
			let cast = Instruction.CreateBitOrPointerCast(value, load.mType);
			cast.InsertBefore(candidate.mStore);
			symbols.SetName(cast, "store_forward_cast");
			// Because it casts the old `load` value and is used by the new `phi` which replaces the old `load`, we give the `load`'s debug location to it.
			cast.DebugLoc = load.DebugLoc;
			value = cast;
		}
		phi.AddIncoming(value, mLoop.Latch);
		load.ReplaceAllUsesWith(phi);
		phi.DebugLoc = load.DebugLoc;
	}

	/// Top-level driver for each loop: find store->load forwarding candidates, add run-time checks and perform transformation.
	public bool Run(AnalysisManager analyses)
	{
		let candidates = scope List<ForwardingCandidate>();
		defer { ClearAndDeleteItems!(candidates); }
		FindCandidates(candidates);
		if (candidates.IsEmpty)
			return false;
		// Generate an index for each load and store according to the original program order. This will be used later.
		for (let inst in mAccesses.mMemoryInstructions)
			mOrder[inst] = @inst.Index;
		// To keep things simple for now, remove those where the load is potentially fed by multiple stores.
		RemoveMultipleStores(candidates);
		// Filter the candidates further: the store has to run in every iteration and the load as well. Whether the SCEV difference is the same as the induction step.
		// Then we load the value in the next iteration.
		RemoveIf(candidates, scope (candidate) => !mTree.Dominates(candidate.mStore.mParent, mLoop.Latch) || (candidate.mLoad.mParent != mLoop.Header) ||
			!candidate.IsDistanceOne(mPredicated, mLoop, mTree));
		if (candidates.IsEmpty)
			return false;

		// Check intervening may-alias stores. These need runtime checks for alias disambiguation.
		let checks = CollectChecks(candidates, .. scope .());
		// Too many checks are likely to outweigh the benefits of forwarding.
		if (checks.Count > candidates.Count * analyses.GetOption("runtime-check-per-loop-load-elim", 1))
			return false;
		let predicate = mAccesses.mPredicated.Predicate;
		if ((predicate.Complexity > analyses.GetOption("loop-load-elimination-scev-check-threshold", 8)) || !mLoop.IsSimplifyForm)
			return false;
		if (!checks.IsEmpty || !predicate.IsAlwaysTrue)
		{
			if (mAccesses.mHasConvergentOp)
				return false;
			let header = mLoop.Header;
			let func = header.mFunc;
			let summary = analyses.GetProfileSummary(func.mModule);
			if (func.HasOptSize || ((summary != null) && summary.HasProfileSummary && summary.ShouldOptimizeForSize(header, analyses.Get<BlockFrequencyInfo>(func))))
				return false;
			// Point of no-return, start the transformation. First, version the loop if necessary.
			scope LoopVersioning(mAccesses, checks, mLoops, mTree, mPredicated.mSE).Run();
			// After versioning, some of the candidates' pointers could stop being SCEVAddRecs. We need to filter them out.
			RemoveIf(candidates, scope (candidate) => !(mPredicated.GetSCEV(candidate.mLoad.Pointer) is SCEVAddRecExpr) ||
				!(mPredicated.GetSCEV(candidate.mStore.Pointer) is SCEVAddRecExpr));
		}
		// Next, propagate the value stored by the store to the users of the load. Also for the first iteration, generate the initial value of the load.
		let expander = scope SCEVExpander(mPredicated.mSE, "storeforward");
		for (let candidate in candidates)
			Propagate(candidate, expander);
		return true;
	}
}

/// loop-load-elim
class LoopLoadEliminationPass : FunctionPass
{
	static void AddPreorder(Loop loop, List<Loop> result)
	{
		result.Add(loop);
		for (let inner in loop.mSubLoops)
			AddPreorder((Loop)inner, result);
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let loops = analyses.Get<LoopInfo>(func);
		// There are no loops in the function. Return before computing other expensive analyses.
		if (loops.mTopLevel.IsEmpty)
			return .All();
		let infos = scope LoopAccessInfoManager(func, analyses);
		// Build up a worklist of inner-loops to transform to avoid iterator invalidation.
		bool changed = false;
		let work = scope List<Loop>();
		for (int i < loops.mTopLevel.Count)
		{
			let nest = scope:: List<Loop>();
			AddPreorder(loops.mTopLevel[i], nest);
			for (let loop in nest)
			{
				changed |= scope LoopSimplify(infos.mTree, loops, infos.mAssumptions, false) { mEvolution = infos.mEvolution }.Run(loop);
				// We only handle inner-most loops.
				if (loop.IsInnermost)
					work.Add(loop);
			}
		}
		// Now walk the identified inner loops.
		for (let loop in work)
		{
			// Match historical behavior
			if (!loop.IsExiting(loop.Latch) || (loop.ExitingBlock == null))
				continue;
			// The actual work is performed by LoadEliminationForLoop.
			changed |= scope LoopLoadElimination(loop, loops, infos.GetInfo(loop), infos.mTree).Run(analyses);
			if (changed)
				infos.Clear();
		}
		return changed ? PreservedAnalyses.None().Preserve<DominatorTree>().Preserve<LoopInfo>() : .All();
	}
}
