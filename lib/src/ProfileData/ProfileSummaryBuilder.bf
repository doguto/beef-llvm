// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/ProfileData/ProfileSummaryBuilder.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;

namespace BeefLLVM.ProfileData;

/// Collects the counts of a profile.
class ProfileSummaryBuilder
{
	public static readonly uint32[?] cDefaultCutoffs = .(10000, 100000, 200000, 300000, 400000, 500000, 600000, 700000, 800000, 900000, 950000, 990000,
		999000, 999900, 999990, 999999);
	/// Merges the profiles of different contexts before counting. By default that is done for profiles with contexts.
	public static bool? sIsContextless;

	List<uint32> mCutoffs = new .() ~ delete _;
	Dictionary<uint64, uint32> mFrequencies = new .() ~ delete _;
	uint64 mTotalCount, mMaxCount, mMaxInternalCount, mMaxFunctionCount;
	uint32 mNumCounts, mNumFunctions;

	public this(Span<uint32> cutoffs = cDefaultCutoffs)
	{
		mCutoffs.AddRange(cutoffs);
		mCutoffs.Sort();
	}

	void AddCount(uint64 count)
	{
		mTotalCount = mTotalCount &+ count;
		mMaxCount = Math.Max(mMaxCount, count);
		mNumCounts++;
		mFrequencies.TryAdd(count, ?, let frequency);
		(*frequency)++;
	}

	public void AddEntryCount(uint64 count)
	{
		mNumFunctions++;
		AddCount(count);
		mMaxFunctionCount = Math.Max(mMaxFunctionCount, count);
	}

	public void AddInternalCount(uint64 count)
	{
		AddCount(count);
		mMaxInternalCount = Math.Max(mMaxInternalCount, count);
	}

	/// The first counter of a function is not necessarily that of its entry.
	public void AddRecord(InstrProfRecord record)
	{
		if (record.IsPseudo)
			return;
		for (let count in record.mCounts)
		{
			if (@count.Index == 0)
				AddEntryCount(count);
			else
				AddInternalCount(count);
		}
	}

	public void AddFunction(FunctionSamples samples, bool isInlined = false)
	{
		if (!isInlined)
		{
			mNumFunctions++;
			mMaxFunctionCount = Math.Max(mMaxFunctionCount, samples.mHeadSamples);
		}
		else if (samples.mContext.HasAttribute(.DuplicatedIntoBase))
			return;
		for (let entry in samples.mBody)
			AddCount(entry.value.mSamples);
		for (let site in samples.mCallsites)
		{
			for (let callee in site.value)
				AddFunction(callee.value, true);
		}
	}

	public ProfileSummary GetSummary(ProfileSummary.Kind kind)
	{
		let summary = new ProfileSummary();
		summary.mKind = kind;
		summary.mTotalCount = mTotalCount;
		summary.mMaxCount = mMaxCount;
		summary.mMaxInternalCount = mMaxInternalCount;
		summary.mMaxFunctionCount = mMaxFunctionCount;
		summary.mNumCounts = mNumCounts;
		summary.mNumFunctions = mNumFunctions;
		let counts = scope List<uint64>();
		for (let count in mFrequencies.Keys)
			counts.Add(count);
		counts.Sort(scope (a, b) => b <=> a);
		int next = 0;
		uint64 sum = 0, count = 0;
		uint32 seen = 0;
		for (let cutoff in mCutoffs)
		{
			const uint64 cScale = 1000000;
			// total * cutoff / scale without overflow
			let wanted = mTotalCount / cScale * cutoff + mTotalCount % cScale * cutoff / cScale;
			while ((sum < wanted) && (next < counts.Count))
			{
				count = counts[next++];
				let frequency = mFrequencies[count];
				sum = sum &+ count &* frequency;
				seen += frequency;
			}
			summary.mDetailed.Add(.(cutoff, count, seen));
		}
		return summary;
	}

	public static ProfileSummary ComputeForSamples(SampleProfileMap profiles)
	{
		let builder = scope ProfileSummaryBuilder();
		builder.AddProfiles(profiles);
		return builder.GetSummary(.Sample);
	}

	public void AddProfiles(SampleProfileMap profiles)
	{
		var used = profiles;
		let contextless = scope SampleProfileMap();
		if (sIsContextless ?? FunctionSamples.sIsCS)
		{
			ProfileConverter.Flatten(profiles, contextless, true);
			used = contextless;
		}
		for (let entry in used)
			AddFunction(entry.value);
	}
}
