// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the options in llvm/lib/Transforms/IPO/SampleProfile.cpp and SampleProfileMatcher.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.ProfileData;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

/// Everything that a command line can say about the loading of sample profiles
class SampleLoaderOptions
{
	public static readonly String[?] cOptions = .("sample-profile-file", "sample-profile-remapping-file", "salvage-stale-profile", "salvage-unused-profile",
		"report-profile-staleness", "persist-profile-staleness", "profile-sample-accurate", "profile-sample-block-accurate",
		"profile-accurate-for-symsinlist", "sample-profile-merge-inlinee", "sample-profile-top-down-load", "use-profiled-call-graph",
		"sample-profile-inline-size", "disable-sample-loader-inlining", "sort-profiled-scc-member", "sample-profile-inline-growth-limit",
		"sample-profile-inline-limit-min", "sample-profile-inline-limit-max", "sample-profile-hot-inline-threshold",
		"sample-profile-cold-inline-threshold", "sample-profile-icp-relative-hotness", "sample-profile-icp-relative-hotness-skip",
		"hot-func-cutoff-for-staleness-error", "min-functions-for-staleness-error", "precent-mismatch-for-staleness-error",
		"sample-profile-prioritized-inline", "sample-profile-use-preinliner", "sample-profile-recursive-inline", "sample-profile-remove-probe",
		"sample-profile-inline-replay", "sample-profile-inline-replay-scope", "sample-profile-inline-replay-fallback",
		"sample-profile-inline-replay-format", "sample-profile-icp-max-prom", "overwrite-existing-weights", "sample-profile-use-profi",
		"sample-profile-max-propagate-iterations", "sample-profile-check-record-coverage", "sample-profile-check-sample-coverage",
		"no-warn-sample-unused", "func-profile-similarity-threshold", "min-func-count-for-cg-matching", "min-call-count-for-cg-matching",
		"load-func-profile-for-cg-matching", "salvage-stale-profile-max-callsites");

	public String mFile = new .() ~ delete _;
	public String mRemapFile = new .() ~ delete _;
	public bool mSalvagesStale, mSalvagesUnused, mReportsStaleness, mPersistsStaleness, mIsAccurate, mIsBlockAccurate, mIsAccurateForList, mMergesInlined,
		mGoesTopDown, mUsesProfiledGraph, mInlinesForSize, mSkipsInlining, mSortsCycles, mInlinesByPriority, mUsesPreInliner, mInlinesRecursion,
		mRemovesProbes, mOverwrites, mUsesProfi, mIsQuiet, mLoadsForMatching;
	public int mGrowthLimit, mLimitMin, mLimitMax, mHotThreshold, mColdThreshold, mRelativeHotness, mRelativeHotnessSkip, mStaleCutoff, mStaleMinFuncs,
		mStalePercent, mMaxPromotions, mMaxIterations, mRecordCoverage, mSampleCoverage, mSimilarityThreshold, mMinBlocksForMatching, mMinCallsForMatching,
		mMaxCallsites;
	AnalysisManager mAnalyses;

	public this(AnalysisManager analyses)
	{
		mAnalyses = analyses;
		GetText("sample-profile-file", mFile);
		GetText("sample-profile-remapping-file", mRemapFile);
		mSalvagesStale = Is("salvage-stale-profile");
		mSalvagesUnused = Is("salvage-unused-profile");
		mReportsStaleness = Is("report-profile-staleness");
		mPersistsStaleness = Is("persist-profile-staleness");
		mIsAccurate = Is("profile-sample-accurate");
		mIsBlockAccurate = Is("profile-sample-block-accurate");
		mIsAccurateForList = Is("profile-accurate-for-symsinlist", true);
		mMergesInlined = Is("sample-profile-merge-inlinee", true);
		mGoesTopDown = Is("sample-profile-top-down-load", true);
		mUsesProfiledGraph = Is("use-profiled-call-graph", true);
		mInlinesForSize = Is("sample-profile-inline-size");
		mSkipsInlining = Is("disable-sample-loader-inlining");
		mSortsCycles = Is("sort-profiled-scc-member", true);
		mInlinesByPriority = Is("sample-profile-prioritized-inline");
		mUsesPreInliner = Is("sample-profile-use-preinliner");
		mInlinesRecursion = Is("sample-profile-recursive-inline");
		mRemovesProbes = Is("sample-profile-remove-probe");
		mOverwrites = Is("overwrite-existing-weights");
		mUsesProfi = Is("sample-profile-use-profi");
		mIsQuiet = Is("no-warn-sample-unused");
		mLoadsForMatching = Is("load-func-profile-for-cg-matching", true);
		mGrowthLimit = analyses.GetOption("sample-profile-inline-growth-limit", 12);
		mLimitMin = analyses.GetOption("sample-profile-inline-limit-min", 100);
		mLimitMax = analyses.GetOption("sample-profile-inline-limit-max", 10000);
		mHotThreshold = analyses.GetOption("sample-profile-hot-inline-threshold", 3000);
		mColdThreshold = analyses.GetOption("sample-profile-cold-inline-threshold", 45);
		mRelativeHotness = analyses.GetOption("sample-profile-icp-relative-hotness", 25);
		mRelativeHotnessSkip = analyses.GetOption("sample-profile-icp-relative-hotness-skip", 1);
		mStaleCutoff = analyses.GetOption("hot-func-cutoff-for-staleness-error", 800000);
		mStaleMinFuncs = analyses.GetOption("min-functions-for-staleness-error", 50);
		mStalePercent = analyses.GetOption("precent-mismatch-for-staleness-error", 80);
		mMaxPromotions = analyses.GetOption("sample-profile-icp-max-prom", 3);
		mMaxIterations = analyses.GetOption("sample-profile-max-propagate-iterations", 100);
		mRecordCoverage = analyses.GetOption("sample-profile-check-record-coverage", 0);
		mSampleCoverage = analyses.GetOption("sample-profile-check-sample-coverage", 0);
		mSimilarityThreshold = analyses.GetOption("func-profile-similarity-threshold", 80);
		mMinBlocksForMatching = analyses.GetOption("min-func-count-for-cg-matching", 5);
		mMinCallsForMatching = analyses.GetOption("min-call-count-for-cg-matching", 3);
		mMaxCallsites = analyses.GetOption("salvage-stale-profile-max-callsites", uint32.MaxValue);
		if (GetText("sample-profile-inline-replay", .. scope .()).Length > 0)
			analyses.ReportUnsupported("-sample-profile-inline-replay");
	}

	void GetText(StringView name, String text)
	{
		let values = scope List<StringView>();
		mAnalyses.GetOptionValues(name, values);
		if (!values.IsEmpty)
			text.Set(values.Back);
	}

	public bool IsGiven(StringView name) => mAnalyses.HasFlag(name) || (mAnalyses.GetOption(name, int.MinValue) != int.MinValue);
	bool Is(StringView name, bool isDefault = false) => mAnalyses.HasFlag(name) || (mAnalyses.GetOption(name, isDefault ? 1 : 0) != 0);

	/// Better profiles allow for more. What the command line says stays as it is.
	public void AdaptTo(SampleProfileReader reader)
	{
		if (!reader.mIsCS && !reader.mIsPreInlined && !reader.mIsProbeBased)
			return;
		void Enable(StringView name, ref bool option)
		{
			if (!IsGiven(name))
				option = true;
		}
		// These hold for the passes that follow as well.
		if (BeefLLVM.Support.IterativeBlockFrequencyOptions.sIsUsed == null)
			BeefLLVM.Support.IterativeBlockFrequencyOptions.sIsUsed = true;
		if (BeefLLVM.CodeGen.CodeGenTuning.sEnableExtTSP == null)
			BeefLLVM.CodeGen.CodeGenTuning.sEnableExtTSP = true;
		Enable("sample-profile-use-profi", ref mUsesProfi);
		Enable("sample-profile-inline-size", ref mInlinesForSize);
		Enable("sample-profile-prioritized-inline", ref mInlinesByPriority);
		Enable("sample-profile-recursive-inline", ref mInlinesRecursion);
		if (reader.mIsPreInlined)
			Enable("sample-profile-use-preinliner", ref mUsesPreInliner);
		if (reader.mIsProbeBased)
		{
			Enable("salvage-stale-profile", ref mSalvagesStale);
			Enable("salvage-unused-profile", ref mSalvagesUnused);
		}
		if (!reader.mIsCS)
		{
			// Upstream stores the largest unsigned number in a signed option here.
			if (!IsGiven("sample-profile-inline-limit-min"))
				mLimitMin = -1;
			if (!IsGiven("sample-profile-inline-limit-max"))
				mLimitMax = -1;
		}
	}
}
