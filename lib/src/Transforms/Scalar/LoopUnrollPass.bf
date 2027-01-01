// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopUnrollPass.cpp (without remarks)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// What the pipeline says. Without a value, the target decides.
struct LoopUnrollOptions
{
	public int mOptLevel = 2;
	public bool? mPartial, mRuntime, mUpperBound, mPeeling, mProfiledPeeling;
	public int? mFullMaxCount;
	/// Only for loops with a known number of iterations.
	public bool mOnlyFull;

	public static bool Parse(StringView text, out Self result)
	{
		result = .();
		for (var option in text.Split(';', .RemoveEmptyEntries))
		{
			switch (option)
			{
			case "O0", "O1", "O2", "O3":
				result.mOptLevel = option[1] - '0';
				continue;
			}
			if (option.StartsWith("full-unroll-max="))
			{
				if (int.Parse(option.Substring("full-unroll-max=".Length)) case .Ok(let count))
					result.mFullMaxCount = count;
				else
					return false;
				continue;
			}
			let enable = !option.StartsWith("no-");
			if (!enable)
				option.RemoveFromStart(3);
			switch (option)
			{
			case "partial": result.mPartial = enable;
			case "peeling": result.mPeeling = enable;
			case "profile-peeling": result.mProfiledPeeling = enable;
			case "runtime": result.mRuntime = enable;
			case "upperbound": result.mUpperBound = enable;
			default: return false;
			}
		}
		return true;
	}
}

/// Decides how often to unroll a loop, or how many iterations to move out of it, and does so.
class LoopUnrollDecision
{
	const int cPragmaMaxIterations = 1000000;

	LoopUnroller mUnroller;
	Loop mLoop;
	ScalarEvolution mEvolution;
	UnrollingPreferences mUnrolling;
	PeelOptions mPeeling;
	HashSet<Value> mEphemerals = new .() ~ delete _;
	int mLoopSize;
	/// The number of iterations, or of a remainder of all such numbers, or an upper limit. 0 is unknown.
	int mTripCount, mTripMultiple = 1, mMaxTripCount;
	bool mIsMaxOrZero;
	/// From the source.
	bool mWantsFull, mWantsAny;
	int mWantedCount;

	public this(LoopUnroller unroller, Loop loop)
	{
		mUnroller = unroller;
		mLoop = loop;
		mEvolution = unroller.mEvolution;
	}

	int? GetOption(StringView name) => mUnroller.GetOption(name);

	/// (gatherUnrollingPreferences, gatherPeelingPreferences)
	void GatherPreferences(LoopUnrollOptions options)
	{
		let sizeThreshold = (uint32)(GetOption("unroll-optsize-threshold") ?? 0);
		mUnrolling = .();
		mUnrolling.mThreshold = (uint32)((options.mOptLevel > 2) ? (GetOption("unroll-threshold-aggressive") ?? 300) : (GetOption("unroll-threshold-default") ?? 150));
		mUnrolling.mOptSizeThreshold = mUnrolling.mPartialOptSizeThreshold = sizeThreshold;
		mUnrolling.ApplyTarget(mLoop, mUnroller.mTarget);
		let summary = mUnroller.mSummary;
		if (mLoop.Header.mFunc.HasOptSize ||
			((summary != null) && (mLoop.UnrollMode != .ForcedByUser) && summary.ShouldOptimizeForSize(mLoop.Header, mUnroller.mFrequencies)))
		{
			mUnrolling.mThreshold = mUnrolling.mOptSizeThreshold;
			mUnrolling.mPartialThreshold = mUnrolling.mPartialOptSizeThreshold;
			mUnrolling.mMaxPercentThresholdBoost = 100;
		}
		if (let value = GetOption("unroll-threshold"))
			mUnrolling.mThreshold = (uint32)value;
		if (let value = GetOption("unroll-partial-threshold"))
			mUnrolling.mPartialThreshold = (uint32)value;
		if (let value = GetOption("unroll-max-percent-threshold-boost"))
			mUnrolling.mMaxPercentThresholdBoost = (uint32)value;
		mUnrolling.mMaxCount = GetOption("unroll-max-count") ?? mUnrolling.mMaxCount;
		mUnrolling.mFullMaxCount = options.mFullMaxCount ?? GetOption("unroll-full-max-count") ?? mUnrolling.mFullMaxCount;
		mUnrolling.mMaxUpperBound = GetOption("unroll-max-upperbound") ?? mUnrolling.mMaxUpperBound;
		mUnrolling.mPartial = options.mPartial ?? mUnroller.GetFlag("unroll-allow-partial", mUnrolling.mPartial);
		mUnrolling.mAllowRemainder = mUnroller.GetFlag("unroll-allow-remainder", mUnrolling.mAllowRemainder);
		mUnrolling.mRuntime = options.mRuntime ?? mUnroller.GetFlag("unroll-runtime", mUnrolling.mRuntime);
		mUnrolling.mUpperBound = options.mUpperBound ?? (mUnrolling.mUpperBound && (GetOption("unroll-max-upperbound") != 0));
		mUnrolling.mUnrollRemainder = mUnroller.GetFlag("unroll-remainder", mUnrolling.mUnrollRemainder);
		mUnrolling.mMaxIterationsToAnalyze = GetOption("unroll-max-iteration-count-to-analyze") ?? mUnrolling.mMaxIterationsToAnalyze;

		mPeeling = .();
		mPeeling.mCount = GetOption("unroll-peel-count") ?? 0;
		mPeeling.mAllow = options.mPeeling ?? mUnroller.GetFlag("unroll-allow-peeling", true);
		// Would make even more of much code that runs often
		if ((summary != null) && summary.HasHugeWorkingSetSize)
			mPeeling.mAllow = false;
		mPeeling.mAllowNests = mUnroller.GetFlag("unroll-allow-loop-nests-peeling");
		mPeeling.mProfiled = options.mProfiledPeeling ?? true;
	}

	/// The size after unrolling.
	uint64 GetSize(int count) => (uint64)(mLoopSize - mUnrolling.mBackedgeInsts) * (uint64)count + (uint64)mUnrolling.mBackedgeInsts;

	/// (tryToUnrollLoop)
	public LoopUnrollResult Run(LoopUnrollOptions options)
	{
		let loop = mLoop;
		let mode = loop.UnrollMode;
		if ((mode == .Disabled) || (mode == .SuppressedByUser))
			return .Unmodified;
		// Unroll and jam comes later and needs the loops as they are.
		if ((mode != .ForcedByUser) && ((loop.UnrollAndJamMode == .ForcedByUser) || (loop.Parent?.UnrollAndJamMode == .ForcedByUser)))
			return .Unmodified;
		if (!loop.IsSimplifyForm)
			return .Unmodified;

		let isSmall = loop.Header.mFunc.HasOptSize;
		GatherPreferences(options);
		if ((mUnrolling.mThreshold == 0) && (!mUnrolling.mPartial || (mUnrolling.mPartialThreshold == 0)) && !isSmall)
			return .Unmodified;

		CodeMetrics.GetEphemeralValues(loop, mUnroller.mAssumptions, mEphemerals);
		var metrics = CodeMetrics();
		for (let block in loop.mBlocks)
			metrics.Add(block, mUnroller.mTarget, mEphemerals, false, loop);
		if ((metrics.mConvergence == .ExtendedLoop) || !metrics.mNumInsts.IsValid || metrics.mCannotDuplicate)
			return .Unmodified;
		mLoopSize = Math.Max(metrics.mNumInsts.mValue, mUnrolling.mBackedgeInsts + 1);
		// Any increase is too much for small code.
		if (isSmall)
			mUnrolling.mThreshold = Math.Max(mUnrolling.mThreshold, (uint32)mLoopSize + 1);
		if (metrics.mNumInlineCandidates != 0)
			return .Unmodified;
		let heart = GetConvergenceHeart();
		let allowsRuntime = (metrics.mConvergence != .Uncontrolled) && (heart == null);

		CountIterations();
		mUnrolling.mAllowRemainder &= allowsRuntime;
		let isExplicit = ComputeCount();
		if (mUnrolling.mCount == 0)
			return .Unmodified;
		mUnrolling.mRuntime &= allowsRuntime;
		if (mPeeling.mCount != 0)
		{
			scope LoopPeeler(mUnroller, loop).Peel(mPeeling.mCount, mPeeling.mLast);
			mUnroller.SimplifyAfterUnroll(loop, true, null);
			// The profile is used up.
			if (mPeeling.mProfiled)
				loop.SetAlreadyUnrolled();
			return .PartiallyUnrolled;
		}
		if (options.mOnlyFull && (((mTripCount == 0) && (mMaxTripCount == 0)) || (mUnrolling.mCount < mTripCount) || (mUnrolling.mCount < mMaxTripCount)))
			return .Unmodified;
		mUnrolling.mRuntime &= (mTripCount == 0) && (mTripMultiple % mUnrolling.mCount != 0);

		let oldID = loop.LoopID;
		let result = mUnroller.Unroll(loop, .()
			{
				mCount = mUnrolling.mCount,
				mForce = mUnrolling.mForce,
				mRuntime = mUnrolling.mRuntime,
				mAllowExpensiveTripCount = mUnrolling.mAllowExpensiveTripCount,
				mUnrollRemainder = mUnrolling.mUnrollRemainder,
				mExpansionBudget = InductionUserSimplifier.cCheapExpansionBudget,
				mHeart = heart
			}, let remainder);
		if (result == .Unmodified)
			return result;
		if (remainder != null)
			remainder.SetFollowup(oldID, "llvm.loop.unroll.followup_all", "llvm.loop.unroll.followup_remainder");
		if ((result != .FullyUnrolled) && !loop.SetFollowup(oldID, "llvm.loop.unroll.followup_all", "llvm.loop.unroll.followup_unrolled") && isExplicit)
			loop.SetAlreadyUnrolled();
		return result;
	}

	/// The call in the header that ties the iterations of a loop with convergent operations to those of an outer one.
	/// (getLoopConvergenceHeart)
	Instruction GetConvergenceHeart()
	{
		for (let inst in mLoop.Header.Instructions)
		{
			let call = inst as CallBase;
			if ((call == null) || !call.IsConvergent)
				continue;
			// This is the heart if it uses a token from outside of the loop.
			if (call.mBundles != null)
			{
				for (let bundle in call.mBundles)
				{
					if ((bundle.mTag == "convergencectrl") && !mLoop.Contains(((Instruction)call.GetOperand(bundle.mBegin)).mParent))
						return call;
				}
			}
			return null;
		}
		return null;
	}

	void CountIterations()
	{
		for (let block in mLoop.GetExitingBlocks(.. scope .()))
		{
			let count = mEvolution.GetSmallConstantTripCount(mLoop, block);
			if ((count != 0) && ((mTripCount == 0) || (count < mTripCount)))
				mTripCount = mTripMultiple = count;
		}
		if (mTripCount != 0)
			return;
		var exiting = mLoop.Latch;
		if ((exiting == null) || !mLoop.IsExiting(exiting))
			exiting = mLoop.ExitingBlock;
		if (exiting != null)
			mTripMultiple = mEvolution.GetSmallConstantTripMultiple(mLoop, exiting);
		mMaxTripCount = mEvolution.GetSmallConstantMaxTripCount(mLoop);
		mIsMaxOrZero = mEvolution.IsBackedgeTakenCountMaxOrZero(mLoop);
	}

	/// What the command line or the source ask for, or null. (shouldPragmaUnroll)
	int? GetRequestedCount(int? userCount)
	{
		if ((userCount != null) && mUnrolling.mAllowRemainder && (GetSize(userCount.Value) < mUnrolling.mThreshold))
			return userCount;
		if ((mWantedCount > 0) && (mUnrolling.mAllowRemainder || (mTripMultiple % mWantedCount == 0)))
			return mWantedCount;
		if (mWantsFull && (mTripCount != 0))
		{
			if (mTripCount > (GetOption("pragma-unroll-full-max-iterations") ?? cPragmaMaxIterations))
				return null;
			return mTripCount;
		}
		if (mWantsAny && (mTripCount == 0) && (mMaxTripCount != 0) && (mMaxTripCount <= mUnrolling.mMaxUpperBound))
			return mMaxTripCount;
		return null;
	}

	/// Whether the loop is small enough to unroll it completely, or will be after simplifying. (shouldFullUnroll)
	bool ShouldUnrollFully(int count)
	{
		if (count > mUnrolling.mFullMaxCount)
			return false;
		if (GetSize(count) < mUnrolling.mThreshold)
			return true;
		if (!mLoop.IsInnermost || (count > mUnrolling.mMaxIterationsToAnalyze))
			return false;
		let maxBoost = mUnrolling.mMaxPercentThresholdBoost;
		let costs = scope UnrolledCostAnalysis(mLoop, mEvolution, mUnroller.mTarget);
		if (!costs.Run(count, mEphemerals, mUnrolling.mThreshold &* maxBoost / 100))
			return false;
		let unrolled = (uint32)costs.mUnrolled.mValue, rolled = (uint32)costs.mRolled.mValue;
		uint32 boost = maxBoost;
		if (rolled >= uint32.MaxValue / 100)
			boost = 100;
		else if (unrolled != 0)
			boost = Math.Min(100 * rolled / unrolled, maxBoost);
		return unrolled < mUnrolling.mThreshold &* boost / 100;
	}

	/// The number of copies for a loop with a known trip count that is too large to unroll it completely.
	/// (shouldPartialUnroll)
	int GetPartialCount()
	{
		if (!mUnrolling.mPartial)
			return 0;
		int count = (mUnrolling.mCount != 0) ? mUnrolling.mCount : mTripCount;
		if (mUnrolling.mPartialThreshold == uint32.MaxValue)
			return Math.Min(mTripCount, mUnrolling.mMaxCount);
		let backedge = mUnrolling.mBackedgeInsts;
		if (GetSize(count) > mUnrolling.mPartialThreshold)
			count = (Math.Max(mUnrolling.mPartialThreshold, backedge + 1) - backedge) / (mLoopSize - backedge);
		count = Math.Min(count, mUnrolling.mMaxCount);
		while ((count != 0) && (mTripCount % count != 0))
			count--;
		if (mUnrolling.mAllowRemainder && (count <= 1))
		{
			// With a remainder loop, any count will do.
			count = mUnrolling.mDefaultRuntimeCount;
			while ((count != 0) && (GetSize(count) > mUnrolling.mPartialThreshold))
				count >>= 1;
		}
		return (count < 2) ? 0 : Math.Min(count, mUnrolling.mMaxCount);
	}

	/// Decides on the count for unrolling or on one for peeling. Returns whether the source or the command line asked for
	/// unrolling. (computeUnrollCount)
	bool ComputeCount()
	{
		let userCount = GetOption("unroll-count");
		mWantsFull = mLoop.FindOption("llvm.loop.unroll.full") != null;
		mWantsAny = mLoop.FindOption("llvm.loop.unroll.enable") != null;
		mWantedCount = mLoop.GetIntOption("llvm.loop.unroll.count") ?? 0;
		let isExplicit = (mWantedCount > 0) || mWantsFull || mWantsAny || (userCount != null);
		if (mPeeling.mCount != 0)
		{
			if (userCount != null)
				mUnroller.mAnalyses.ReportUnsupported("a peel count together with an unroll count");
			mUnrolling.mCount = 1;
			mUnrolling.mRuntime = false;
			return true;
		}
		if (let count = GetRequestedCount(userCount))
		{
			mUnrolling.mCount = count;
			if ((userCount != null) || (mWantedCount > 0))
				mUnrolling.mAllowExpensiveTripCount = mUnrolling.mForce = true;
			mUnrolling.mRuntime |= mWantedCount > 0;
			return isExplicit;
		}
		if (isExplicit && (mTripCount != 0))
		{
			let threshold = (uint32)(GetOption("pragma-unroll-threshold") ?? 16 * 1024);
			mUnrolling.mThreshold = Math.Max(mUnrolling.mThreshold, threshold);
			mUnrolling.mPartialThreshold = Math.Max(mUnrolling.mPartialThreshold, threshold);
		}

		mUnrolling.mCount = mTripCount;
		if ((mTripCount != 0) && ShouldUnrollFully(mTripCount))
			return isExplicit;
		if ((mTripCount == 0) && (mMaxTripCount != 0) && (mUnrolling.mUpperBound || mIsMaxOrZero) && (mMaxTripCount <= mUnrolling.mMaxUpperBound))
		{
			mUnrolling.mCount = mMaxTripCount;
			if (ShouldUnrollFully(mMaxTripCount))
				return isExplicit;
		}
		scope LoopPeeler(mUnroller, mLoop).ComputeCount(ref mPeeling, mLoopSize, mTripCount, mUnrolling.mThreshold);
		if (mPeeling.mCount != 0)
		{
			mUnrolling.mRuntime = false;
			mUnrolling.mCount = 1;
			return isExplicit;
		}
		if (mTripCount != 0)
		{
			mUnrolling.mPartial |= isExplicit;
			mUnrolling.mCount = GetPartialCount();
			return isExplicit;
		}
		return ComputeRuntimeCount(userCount != null) && isExplicit;
	}

	/// For a loop whose trip count is only known when it runs. Returns false if there is nothing to do.
	bool ComputeRuntimeCount(bool hasUserCount)
	{
		int count = mUnrolling.mCount;
		mUnrolling.mCount = 0;
		if (mLoop.FindOption("llvm.loop.unroll.runtime.disable") != null)
			return false;
		if ((mMaxTripCount != 0) && !mUnrolling.mForce && (mMaxTripCount < mUnrolling.mMaxUpperBound))
			return false;
		if (mLoop.Header.mFunc.HasProfileData)
		{
			if (let estimate = mLoop.EstimatedTripCount)
			{
				if (estimate < (GetOption("flat-loop-tripcount-threshold") ?? 5))
				{
					mUnrolling.mCount = count;
					return false;
				}
				mUnrolling.mAllowExpensiveTripCount = true;
			}
		}
		mUnrolling.mRuntime |= mWantsAny || (mWantedCount > 0) || hasUserCount;
		if (!mUnrolling.mRuntime)
			return false;
		if (count == 0)
			count = mUnrolling.mDefaultRuntimeCount;
		while ((count != 0) && (GetSize(count) > mUnrolling.mPartialThreshold))
			count >>= 1;
		if (!mUnrolling.mAllowRemainder)
		{
			while ((count != 0) && (mTripMultiple % count != 0))
				count >>= 1;
		}
		count = Math.Min(count, mUnrolling.mMaxCount);
		if (mMaxTripCount != 0)
			count = Math.Min(count, mMaxTripCount);
		mUnrolling.mCount = (count < 2) ? 0 : count;
		return true;
	}
}

/// loop-unroll: unrolls and peels the loops of a function.
class LoopUnrollPass : FunctionPass
{
	LoopUnrollOptions mOptions;

	public this(LoopUnrollOptions options)
	{
		mOptions = options;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let loops = analyses.Get<LoopInfo>(func);
		if (loops.mTopLevel.IsEmpty)
			return .All();
		let summary = analyses.GetProfileSummary(func.mModule);
		let hasProfile = (summary != null) && summary.HasProfileSummary;
		let unroller = scope LoopUnroller()
			{
				mSummary = hasProfile ? summary : null,
				mFrequencies = hasProfile ? analyses.Get<BlockFrequencyInfo>(func) : null,
				mTree = analyses.Get<DominatorTree>(func),
				mLoops = loops,
				mEvolution = analyses.Get<ScalarEvolution>(func),
				mAssumptions = analyses.Get<AssumptionCache>(func),
				mTarget = analyses.Get<TargetTransformInfo>(func),
				mAnalyses = analyses,
				mAA = analyses.Get<AAResults>(func)
			};
		if (unroller.GetFlag("unroll-add-parallel-reductions"))
			analyses.ReportUnsupported("unroll-add-parallel-reductions");
		bool changed = false;
		for (int i = 0; i < loops.mTopLevel.Count; i++)
		{
			// Afterwards a new outer loop may be in its place.
			changed |= scope LoopSimplify(unroller.mTree, loops, unroller.mAssumptions, false) { mEvolution = unroller.mEvolution }.Run(loops.mTopLevel[i]);
			changed |= scope LCSSA(unroller.mTree, loops) { mEvolution = unroller.mEvolution }.FormRecursively(loops.mTopLevel[i]);
		}
		let work = scope LoopPassContext();
		work.AddReversed(loops.mTopLevel);
		while (work.HasWork)
			changed |= scope LoopUnrollDecision(unroller, work.Next()).Run(mOptions) != .Unmodified;
		return changed ? PreservedAnalyses.None().Preserve<DominatorTree>().Preserve<LoopInfo>().Preserve<ScalarEvolution>() : .All();
	}
}

/// loop-unroll-full: unrolls loops with a known number of iterations completely, and peels.
class LoopFullUnrollPass : LoopPass
{
	int mOptLevel;

	public this(int optLevel = 2)
	{
		mOptLevel = optLevel;
	}

	/// The loops directly inside of a loop, or those of the function.
	static void GetInnerLoops(Loop loop, LoopInfo loops, List<Loop> result)
	{
		if (loop == null)
		{
			result.AddRange(loops.mTopLevel);
			return;
		}
		for (let inner in loop.mSubLoops)
			result.Add((Loop)inner);
	}

	public override bool Run(Loop loop, LoopPassContext context)
	{
		let analyses = context.mAnalyses;
		let parent = loop.Parent;
		let siblings = GetInnerLoops(parent, context.mLoops, .. scope .());
		let known = scope HashSet<Loop>();
		for (let sibling in siblings)
			known.Add(sibling);
		let unroller = scope LoopUnroller()
			{
				mTree = context.mTree,
				mLoops = context.mLoops,
				mEvolution = context.mEvolution,
				mAssumptions = analyses.Get<AssumptionCache>(context.mFunc),
				mTarget = analyses.Get<TargetTransformInfo>(context.mFunc),
				mAnalyses = analyses
			};
		let result = scope LoopUnrollDecision(unroller, loop).Run(.()
			{
				mOptLevel = mOptLevel,
				mPartial = false,
				mRuntime = false,
				mUpperBound = false,
				mPeeling = true,
				mProfiledPeeling = false,
				mOnlyFull = true
			});
		if (result == .Unmodified)
			return false;

		// Loops that were inside of this one.
		bool isLoopLeft = false;
		siblings.Clear();
		GetInnerLoops(parent, context.mLoops, siblings);
		let added = scope List<Loop>();
		for (int i = siblings.Count - 1; i >= 0; i--)
		{
			if (siblings[i] == loop)
				isLoopLeft = true;
			else if (!known.Contains(siblings[i]))
				added.Add(siblings[i]);
		}
		context.AddReversed(added);
		if (!isLoopLeft)
			context.MarkDeleted(loop);
		else if (unroller.GetFlag("unroll-revisit-child-loops"))
		{
			let inner = scope List<Loop>();
			for (int i = loop.mSubLoops.Count - 1; i >= 0; i--)
				inner.Add((Loop)loop.mSubLoops[i]);
			context.RevisitCurrent();
			context.AddReversed(inner);
		}
		return true;
	}
}
