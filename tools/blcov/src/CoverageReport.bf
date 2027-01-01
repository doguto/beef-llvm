// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/tools/llvm-cov/CoverageReport.cpp
using System;
using System.Collections;
using BeefLLVM.ProfileData.Coverage;
using BeefLLVM.Support;

namespace blcov;

/// Prints tables with what ran of files or functions.
class CoverageReport
{
	public bool mShowsRegions = true, mShowsBranches = true, mShowsInstantiations, mShowsConditions, mDumps;
	OutStream mOut;
	CoverageMapping mCoverage;
	int mNameWidth = 25;

	public this(OutStream stream, CoverageMapping coverage)
	{
		mOut = stream;
		mCoverage = coverage;
	}

	/// Three columns: a number, what is missing of it, and the rest in percent
	struct Group : this(StringView mTitle, StringView mMissed, StringView mPercent, int mWidth, int mMissedWidth, int mPercentWidth, bool mIsShown)
	{
		public int Width => mIsShown ? mWidth + mMissedWidth + mPercentWidth : 0;
	}

	Group[6] FileColumns => .(
		.("Regions", "Missed Regions", "Cover", 12, 18, 10, mShowsRegions),
		.("Functions", "Missed Functions", "Executed", 12, 18, 10, true),
		.("Instantiations", "Missed Insts.", "Executed", 16, 16, 10, mShowsInstantiations),
		.("Lines", "Missed Lines", "Cover", 12, 18, 10, true),
		.("Branches", "Missed Branches", "Cover", 12, 18, 10, mShowsBranches),
		.("MC/DC Conditions", "Missed Conditions", "Cover", 20, 21, 10, mShowsConditions));

	Group[6] FunctionColumns => .(
		.("Regions", "Miss", "Cover", 10, 8, 8, true),
		default,
		default,
		.("Lines", "Miss", "Cover", 10, 8, 8, true),
		.("Branches", "Miss", "Cover", 10, 8, 8, mShowsBranches),
		.("MC/DC Conditions", "Miss", "Cover", 20, 8, 8, mShowsConditions));

	void Header(StringView title, Group[6] columns)
	{
		mOut.Left(title, mNameWidth);
		for (let column in columns)
		{
			if (column.mIsShown)
				mOut.Right(column.mTitle, column.mWidth).Right(column.mMissed, column.mMissedWidth).Right(column.mPercent, column.mPercentWidth);
		}
		mOut.Write('\n');
		Divider(columns);
	}

	void Divider(Group[6] columns)
	{
		int width = mNameWidth;
		for (let column in columns)
			width += column.Width;
		mOut.Repeat('-', width).Write('\n');
	}

	void Row(StringView name, CoverageSummary summary, Group[6] columns, bool dashesNothing)
	{
		mOut.Left(name, mNameWidth);
		Ratio[6] ratios = .(summary.mRegions, summary.mFunctions, summary.mInstantiations, summary.mLines, summary.mBranches, summary.mConditions);
		for (int i < columns.Count)
		{
			let column = columns[i];
			if (!column.mIsShown)
				continue;
			mOut.DecRight((.)ratios[i].mTotal, column.mWidth).DecRight((.)ratios[i].Missed, column.mMissedWidth);
			if (dashesNothing && (ratios[i].mTotal == 0))
				mOut.Right("-", column.mPercentWidth);
			else
				mOut.Fixed(ratios[i].Percent, 2, column.mPercentWidth - 1).Write('%');
		}
		mOut.Write('\n');
	}

	/// A path in pieces, the root first
	static void Split(StringView path, List<(int start, StringView text)> components)
	{
		if (path.StartsWith('/'))
			components.Add((0, path.Substring(0, 1)));
		for (let name in path.Split('/', .RemoveEmptyEntries))
			components.Add((name.Ptr - path.Ptr, name));
	}

	/// The length of the directories that all paths have in common
	static int CommonPrefix(List<StringView> paths)
	{
		if (paths.Count <= 1)
			return 0;
		let first = scope List<(int start, StringView text)>(), other = scope List<(int start, StringView text)>();
		Split(paths[0], first);
		var common = first.Count;
		for (let path in paths)
		{
			other.Clear();
			Split(path, other);
			int same = 0;
			while ((same < common) && (same < other.Count) && (first[same].text == other[same].text))
				same++;
			// A path that ends here does not change what the others have in common, as in upstream.
			if (same < other.Count)
				common = same;
		}
		return (common < first.Count) ? first[common].start : paths[0].Length;
	}

	public void Files(List<StringView> files)
	{
		let prefix = CommonPrefix(files);
		for (let file in files)
			mNameWidth = Math.Max(mNameWidth, file.Length - prefix);
		let summaries = scope List<CoverageSummary>();
		for (let file in files)
			summaries.Add(CoverageSummary.OfFile(mCoverage, file, mDumps ? mOut : null));
		let columns = FileColumns;
		Header("Filename", columns);
		CoverageSummary total = default;
		let empty = scope List<(StringView name, CoverageSummary summary)>();
		let name = scope String();
		mixin Print(StringView path, CoverageSummary summary)
		{
			name.Set(path);
			SysPath.RemoveDots(name);
			Row(name, summary, columns, true);
		}
		for (let file in files)
		{
			let summary = summaries[@file.Index];
			total.Add(summary);
			if (summary.mFunctions.mTotal == 0)
				empty.Add((file.Substring(prefix), summary));
			else
				Print!(file.Substring(prefix), summary);
		}
		if (!empty.IsEmpty)
		{
			mOut.Write("\nFiles which contain no functions:\n");
			for (let entry in empty)
				Print!(entry.name, entry.summary);
		}
		Divider(columns);
		Row("TOTAL", total, columns, true);
	}

	public void Functions(List<StringView> files)
	{
		let columns = FunctionColumns;
		for (let file in files)
		{
			if (@file.Index > 0)
				mOut.Write('\n');
			let functions = scope List<FunctionRecord>();
			mCoverage.GetFunctions(file, functions);
			for (let fn in functions)
				mNameWidth = Math.Max(mNameWidth, fn.mName.Length);
			mOut.Write("File '").Write(file).Write("':\n");
			Header("Name", columns);
			CoverageSummary total = default;
			for (let fn in functions)
			{
				let summary = CoverageSummary.OfFunction(fn);
				total.Add(summary);
				Row(fn.mName, summary, columns, false);
			}
			if (functions.IsEmpty)
				continue;
			Divider(columns);
			Row("TOTAL", total, columns, false);
		}
	}
}
