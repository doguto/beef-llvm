// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of PGOCounterPromoter in llvm/lib/Transforms/Instrumentation/InstrProfiling.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Instrumentation;

/// Keeps counters in registers while a loop runs, and adds them up in memory at its exits.
class CounterPromotion
{
	public struct Update : this(MemoryInst mLoad, MemoryInst mStore);

	class Promoter : LoadAndStorePromoter
	{
		public CounterPromotion mOwner;
		public Instruction mStore;
		public List<BasicBlock> mExits;
		public List<Instruction> mPoints;

		public this(Span<Instruction> accesses, SSAUpdater updater) : base(accesses, updater)
		{
		}

		protected override void DoExtraRewritesBeforeFinalDeletion()
		{
			for (let exit in mExits)
			{
				let value = mUpdater.GetValueInMiddleOfBlock(exit);
				var address = mStore.GetOperand(1);
				let builder = scope FoldingBuilder(mPoints[@exit.Index]);
				if ((address is Instruction) && (((Instruction)address).mOpcode == .IntToPtr))
				{
					// The address that was calculated in the loop may not be known here.
					let sum = ((Instruction)((Instruction)address).GetOperand(0)).Clone();
					builder.Insert(sum);
					address = builder.CreateIntToPtr(sum, address.mType);
				}
				if (mOwner.mIsAtomic)
				{
					builder.CreateAtomic(.Add, address, value, .SequentiallyConsistent);
					continue;
				}
				let old = builder.CreateLoad(value.mType, address, "pgocount.promoted");
				let store = builder.CreateStore(builder.CreateAdd(old, value), address);
				if (!mOwner.mIsIterative)
					continue;
				if (let loop = mOwner.mLoops.GetLoop(exit))
					mOwner.GetUpdates(loop).Add(.(old, store));
			}
		}
	}

	AnalysisManager mAnalyses;
	LoopInfo mLoops;
	BlockFrequencyInfo mFrequencies;
	Dictionary<Loop, List<Update>> mUpdates = new .() ~ DeleteDictionaryAndValues!(_);
	bool mIsAtomic, mIsIterative, mSpeculatesIntoLoops, mSkipsReturns;
	uint64 mMaxPerLoop, mMaxExiting;
	int64 mMaxTotal;

	public this(AnalysisManager analyses, LoopInfo loops, BlockFrequencyInfo frequencies)
	{
		mAnalyses = analyses;
		mLoops = loops;
		mFrequencies = frequencies;
		mIsAtomic = PGOOptions.Is(analyses, "atomic-counter-update-promoted");
		mIsIterative = PGOOptions.Is(analyses, "iterative-counter-promotion", true);
		mSpeculatesIntoLoops = PGOOptions.Is(analyses, "speculative-counter-promotion-to-loop");
		mSkipsReturns = PGOOptions.Is(analyses, "skip-ret-exit-block", true);
		mMaxPerLoop = PGOOptions.Number(analyses, "max-counter-promotions-per-loop", 20);
		mMaxExiting = PGOOptions.Number(analyses, "speculative-counter-promotion-max-exiting", 3);
		mMaxTotal = (int32)PGOOptions.Number(analyses, "max-counter-promotions", uint64.MaxValue);
	}

	List<Update> GetUpdates(Loop loop)
	{
		if (mUpdates.TryAdd(loop, ?, let list))
			*list = new .();
		return *list;
	}

	/// total counts the promotions in the whole module.
	public void Run(Span<Update> updates, ref int64 total)
	{
		for (let update in updates)
		{
			if (let loop = mLoops.GetLoop(update.mLoad.mParent))
				GetUpdates(loop).Add(update);
		}
		let loops = scope List<Loop>();
		mLoops.GetLoopsInPreorder(loops);
		for (int i = loops.Count - 1; i >= 0; i--)
			Promote(loops[i], ref total);
	}

	static bool IsPossible(Loop loop, List<BasicBlock> exits)
	{
		for (let exit in exits)
		{
			if (exit.Terminator.mOpcode == .CatchSwitch)
				return false;
		}
		return loop.HasDedicatedExits && (loop.Preheader != null);
	}

	uint64 GetLimit(Loop loop)
	{
		let exits = loop.GetExitBlocks(.. scope .());
		if (!IsPossible(loop, exits))
			return 0;
		if (mFrequencies != null)
			return uint32.MaxValue;
		let exiting = loop.GetExitingBlocks(.. scope .());
		if (exiting.Count == 1)
			return mMaxPerLoop;
		if ((uint64)exiting.Count > mMaxExiting)
			return 0;
		// A counter that is updated at several exits, all but one of them for nothing, should at least not do so in a loop.
		var limit = mMaxPerLoop;
		if (mSpeculatesIntoLoops)
			return limit;
		for (let exit in exits)
		{
			let target = mLoops.GetLoop(exit);
			if (target == null)
				continue;
			let targetLimit = GetLimit(target), pending = (uint64)GetUpdates(target).Count;
			limit = Math.Min(limit, Math.Max(targetLimit, pending) - pending);
		}
		return limit;
	}

	void Promote(Loop loop, ref int64 total)
	{
		let all = loop.GetExitBlocks(.. scope .());
		if (!IsPossible(loop, all))
			return;
		let exits = scope List<BasicBlock>();
		let points = scope List<Instruction>();
		let seen = scope HashSet<BasicBlock>();
		for (let exit in all)
		{
			if (!seen.Add(exit))
				continue;
			bool isSuspension = false;
			for (let pred in exit.GetPredecessors(.. scope .()))
				isSuspension |= CFGSpanningTree.IsCoroSuspendExit(pred, exit);
			if (isSuspension)
				continue;
			exits.Add(exit);
			points.Add(exit.FirstInsertionPoint);
		}
		if (exits.IsEmpty)
			return;
		if (mSkipsReturns)
		{
			for (let exit in exits)
			{
				if (exit.Terminator.mOpcode == .Ret)
					return;
			}
		}
		let limit = GetLimit(loop);
		if (limit == 0)
			return;
		uint64 promoted = 0;
		let preheader = loop.Preheader;
		for (let update in scope List<Update>(GetUpdates(loop)))
		{
			if (mFrequencies != null)
			{
				let count = mFrequencies.GetProfileCount(update.mLoad.mParent);
				if (!count.HasValue)
					continue;
				let outer = mFrequencies.GetProfileCount(preheader);
				if (outer.HasValue && (outer.Value &* 3 >= count.Value &* 2))
					continue;
			}
			let updater = scope SSAUpdater();
			let accesses = scope Instruction[](update.mLoad, update.mStore);
			let promoter = scope Promoter(accesses, updater) { mOwner = this, mStore = update.mStore, mExits = exits, mPoints = points };
			updater.AddAvailableValue(preheader, Constant.NullValue(update.mLoad.mType));
			promoter.Run(accesses);
			if (++promoted >= limit)
				break;
			total++;
			if ((mMaxTotal != -1) && (total >= mMaxTotal))
				break;
		}
	}
}
