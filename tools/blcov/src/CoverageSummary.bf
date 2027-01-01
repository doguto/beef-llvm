// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/tools/llvm-cov/CoverageSummaryInfo.cpp
using System;
using System.Collections;
using BeefLLVM.ProfileData.Coverage;
using BeefLLVM.Support;

namespace blcov;

/// How many of some things ran
struct Ratio
{
	public int mCovered, mTotal;

	public int Missed => mTotal - mCovered;
	public double Percent => (mTotal == 0) ? 0 : (double)mCovered / (double)mTotal * 100.0;

	public void Count(bool isCovered) mut
	{
		mTotal++;
		if (isCovered)
			mCovered++;
	}

	public void Add(Ratio other) mut
	{
		mCovered += other.mCovered;
		mTotal += other.mTotal;
	}

	/// For instances of the same code
	public void Merge(Ratio other) mut
	{
		mCovered = Math.Max(mCovered, other.mCovered);
		mTotal = Math.Max(mTotal, other.mTotal);
	}
}

struct CoverageSummary
{
	public Ratio mRegions, mLines, mBranches, mConditions;
	/// Only for files
	public Ratio mFunctions, mInstantiations;

	public void Add(CoverageSummary other) mut
	{
		mRegions.Add(other.mRegions);
		mLines.Add(other.mLines);
		mBranches.Add(other.mBranches);
		mConditions.Add(other.mConditions);
		mFunctions.Add(other.mFunctions);
		mInstantiations.Add(other.mInstantiations);
	}

	static void AddBranches(CoverageData data, ref Ratio branches)
	{
		for (let branch in data.mBranches)
		{
			if (!branch.IsTrueFolded)
				branches.Count(branch.mCount > 0);
			if (!branch.IsFalseFolded)
				branches.Count(branch.mFalseCount > 0);
		}
		for (let expansion in data.mExpansions)
		{
			let inner = CoverageMapping.GetExpansion(expansion);
			AddBranches(inner, ref branches);
			delete inner;
		}
	}

	public static CoverageSummary OfFunction(FunctionRecord fn)
	{
		CoverageSummary result = default;
		for (let region in fn.mRegions)
		{
			if (region.mKind == .Code)
				result.mRegions.Count(region.mCount != 0);
		}
		let data = CoverageMapping.GetFunction(fn);
		defer delete data;
		let lines = scope List<(uint32 line, uint64 count)>();
		data.GetLines(lines);
		for (let line in lines)
			result.mLines.Count(line.count != 0);
		AddBranches(data, ref result.mBranches);
		for (let decision in data.mDecisions)
		{
			for (int i < decision.Conditions)
			{
				if (!decision.IsFolded(i))
					result.mConditions.Count(decision.IsCovered(i));
			}
		}
		return result;
	}

	/// With a stream, this also prints which functions are instances of the same code.
	public static CoverageSummary OfFile(CoverageMapping coverage, StringView file, OutStream dump = null)
	{
		CoverageSummary result = default;
		let groups = scope List<InstantiationGroup>();
		defer { ClearAndDeleteItems!(groups); }
		coverage.GetInstantiationGroups(file, groups);
		for (let group in groups)
		{
			CoverageSummary merged = default;
			for (let fn in group.mFunctions)
			{
				let summary = OfFunction(fn);
				result.mInstantiations.Count(fn.mCount > 0);
				merged.mRegions.Merge(summary.mRegions);
				merged.mLines.Merge(summary.mLines);
				merged.mBranches.Merge(summary.mBranches);
				merged.mConditions.Merge(summary.mConditions);
			}
			merged.mFunctions.Count(group.Count > 0);
			if (dump != null)
			{
				dump.Write("InstantiationGroup: ");
				if (let name = group.Name)
					dump.Write(name);
				else
					dump.Write("Definition at line ").Dec(group.mStart >> 32).Write(", column ").Dec((uint32)group.mStart);
				dump.Write(" with size = ").Dec((.)group.mFunctions.Count).Write('\n');
			}
			result.Add(merged);
		}
		return result;
	}
}
