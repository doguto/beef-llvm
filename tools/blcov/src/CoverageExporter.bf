// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/tools/llvm-cov/CoverageExporterJson.cpp
// Port of llvm/tools/llvm-cov/CoverageExporterLcov.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.ProfileData.Coverage;
using BeefLLVM.Support;

namespace blcov;

/// Writes everything that is known for other programs.
class CoverageExporter
{
	public bool mOnlySummary, mSkipsExpansions, mSkipsFunctions, mSkipsBranches, mUnifies = true;
	OutStream mOut;
	CoverageMapping mCoverage;
	bool mNeedsComma;

	public this(OutStream stream, CoverageMapping coverage)
	{
		mOut = stream;
		mCoverage = coverage;
	}

	[CLink]
	static extern int32 snprintf(char8* buffer, int size, char8* format, ...);

	void Begin(char8 bracket)
	{
		Separate();
		mOut.Write(bracket);
		mNeedsComma = false;
	}

	void End(char8 bracket)
	{
		mOut.Write(bracket);
		mNeedsComma = true;
	}

	void Separate()
	{
		if (mNeedsComma)
			mOut.Write(',');
		mNeedsComma = true;
	}

	/// The names in an object have to come in alphabetical order.
	void Name(StringView name)
	{
		Separate();
		mOut.Write('"').Write(name).Write("\":");
		mNeedsComma = false;
	}

	void Text(StringView text)
	{
		Separate();
		mOut.Write('"');
		for (let c in text.RawChars)
		{
			switch (c)
			{
			case '"', '\\': mOut.Write('\\').Write(c);
			case '\t': mOut.Write("\\t");
			case '\n': mOut.Write("\\n");
			case '\r': mOut.Write("\\r");
			default:
				if (c < ' ')
					mOut.Write("\\u").Hex((.)c, 4);
				else
					mOut.Write(c);
			}
		}
		mOut.Write('"');
	}

	void Number(uint64 value)
	{
		Separate();
		mOut.Dec(Math.Min(value, (uint64)int64.MaxValue));
	}

	void Word(StringView word)
	{
		Separate();
		mOut.Write(word);
	}

	void Bool(bool value) => Word(value ? "true" : "false");

	void Region(CoverageRegion region)
	{
		Begin('[');
		Number(region.StartLine);
		Number(region.StartColumn);
		Number(region.EndLine);
		Number(region.EndColumn);
		Number(region.mCount);
		if (region.IsBranch)
			Number(region.mFalseCount);
		Number(region.mFile);
		Number(region.mExpandedFile);
		Number((.)region.mKind);
		End(']');
	}

	void Regions(List<CoverageRegion> regions, bool skipsFolded = false)
	{
		Begin('[');
		for (let region in regions)
		{
			if (!skipsFolded || !region.IsFolded)
				Region(region);
		}
		End(']');
	}

	void Decisions(List<MCDCRecord> decisions)
	{
		void State(int8 value) => Word((value < 0) ? "null" : (value != 0) ? "true" : "false");

		Begin('[');
		for (let decision in decisions)
		{
			let region = decision.mRegion;
			Begin('[');
			Number(region.StartLine);
			Number(region.StartColumn);
			Number(region.EndLine);
			Number(region.EndColumn);
			Number((.)decision.TrueDecisions);
			Number((.)(decision.mVectors.Count - decision.TrueDecisions));
			Number(region.mFile);
			Number(region.mExpandedFile);
			Number((.)region.mKind);
			Begin('[');
			for (int i < decision.Conditions)
				Bool(decision.IsCovered(i));
			End(']');
			Begin('[');
			for (int i < decision.mVectors.Count)
			{
				Begin('{');
				Name("conditions");
				Begin('[');
				for (int j < decision.Conditions)
					State(decision.Value(i, j));
				End(']');
				Name("executed");
				Bool(true);
				Name("result");
				Bool(decision.mVectors[i].mResult);
				End('}');
			}
			End(']');
			End(']');
		}
		End(']');
	}

	void Files(List<StringView> files)
	{
		Begin('[');
		for (let file in files)
			Text(file);
		End(']');
	}

	void Summary(CoverageSummary summary)
	{
		void Entry(StringView name, Ratio ratio, bool hasMissed)
		{
			Name(name);
			Begin('{');
			Name("count");
			Number((.)ratio.mTotal);
			Name("covered");
			Number((.)ratio.mCovered);
			if (hasMissed)
			{
				Name("notcovered");
				Number((.)ratio.Missed);
			}
			Name("percent");
			char8[64] buffer = default;
			snprintf(&buffer, buffer.Count, "%.17g", ratio.Percent);
			Word(.(&buffer));
			End('}');
		}

		Begin('{');
		Entry("branches", summary.mBranches, true);
		Entry("functions", summary.mFunctions, false);
		Entry("instantiations", summary.mInstantiations, false);
		Entry("lines", summary.mLines, false);
		Entry("mcdc", summary.mConditions, true);
		Entry("regions", summary.mRegions, true);
		End('}');
	}

	/// The branches in an expansion, those of inner expansions first
	static void CollectBranches(CoverageExpansion expansion, List<CoverageRegion> branches)
	{
		let data = CoverageMapping.GetExpansion(expansion);
		for (let inner in data.mExpansions)
			CollectBranches(inner, branches);
		branches.AddRange(data.mBranches);
		delete data;
	}

	void ExportFile(StringView file, CoverageSummary summary)
	{
		Begin('{');
		if (!mOnlySummary)
		{
			let data = mCoverage.GetFile(file);
			defer:: delete data;
			Name("branches");
			Regions(data.mBranches);
			if (!mSkipsExpansions)
			{
				Name("expansions");
				Begin('[');
				for (let expansion in data.mExpansions)
				{
					let branches = scope List<CoverageRegion>();
					CollectBranches(expansion, branches);
					Begin('{');
					Name("branches");
					Regions(branches, true);
					Name("filenames");
					Files(expansion.mFunction.mFiles);
					Name("source_region");
					Region(expansion.mRegion);
					Name("target_regions");
					Regions(expansion.mFunction.mRegions);
					End('}');
				}
				End(']');
			}
			Name("filename");
			Text(file);
			Name("mcdc_records");
			Decisions(data.mDecisions);
			Name("segments");
			Begin('[');
			for (let segment in data.mSegments)
			{
				Begin('[');
				Number(segment.Line);
				Number(segment.Column);
				Number(segment.mCount);
				Bool(segment.mHasCount);
				Bool(segment.mIsEntry);
				Bool(segment.mIsGap);
				End(']');
			}
			End(']');
		}
		else
		{
			Name("filename");
			Text(file);
		}
		Name("summary");
		Summary(summary);
		End('}');
	}

	public void JSON(List<StringView> files)
	{
		let sorted = scope List<StringView>()..AddRange(files);
		sorted.Sort(scope (a, b) => a <=> b);
		CoverageSummary total = default;
		Begin('{');
		Name("data");
		Begin('[');
		Begin('{');
		Name("files");
		Begin('[');
		for (let file in sorted)
		{
			let summary = CoverageSummary.OfFile(mCoverage, file);
			total.Add(summary);
			ExportFile(file, summary);
		}
		End(']');
		if (!mOnlySummary && !mSkipsFunctions)
		{
			Name("functions");
			Begin('[');
			for (let fn in mCoverage.mFunctions)
			{
				Begin('{');
				Name("branches");
				Regions(fn.mBranches, true);
				Name("count");
				Number(fn.mCount);
				Name("filenames");
				Files(fn.mFiles);
				Name("mcdc_records");
				Decisions(fn.mDecisions);
				Name("name");
				Text(fn.mName);
				Name("regions");
				Regions(fn.mRegions);
				End('}');
			}
			End(']');
		}
		Name("totals");
		Summary(total);
		End('}');
		End(']');
		Name("type");
		Text("llvm.coverage.json.export");
		Name("version");
		Text("3.1.0");
		End('}');
	}

	/// A branch with the places of the expansions that lead to it
	class NestedBranch
	{
		public List<uint64> mPath = new .() ~ delete _;
		public int mPosition;
		public uint64 mCount, mFalseCount;

		public int ComparePath(NestedBranch other)
		{
			for (int i < Math.Min(mPath.Count, other.mPath.Count))
			{
				if (mPath[i] != other.mPath[i])
					return mPath[i] <=> other.mPath[i];
			}
			return mPath.Count - other.mPath.Count;
		}
	}

	static void AddBranch(List<NestedBranch> branches, CoverageRegion region, List<uint64> path, int position)
	{
		if (region.IsFolded)
			return;
		let branch = new NestedBranch();
		branch.mPath.AddRange(path);
		branch.mPosition = position;
		branch.mCount = region.mCount;
		branch.mFalseCount = region.mFalseCount;
		branches.Add(branch);
	}

	static void AddNested(CoverageExpansion expansion, List<uint64> path, List<NestedBranch> branches, ref int position)
	{
		let data = CoverageMapping.GetExpansion(expansion);
		path.Add(expansion.mRegion.mStart);
		for (let inner in data.mExpansions)
			AddNested(inner, path, branches, ref position);
		for (let region in data.mBranches)
			AddBranch(branches, region, path, position++);
		path.PopBack();
		delete data;
	}

	void TraceBranches(CoverageData data)
	{
		let branches = scope List<NestedBranch>();
		defer { ClearAndDeleteItems!(branches); }
		let path = scope List<uint64>();
		for (let region in data.mBranches)
		{
			path.Clear();
			path.Add(region.mStart);
			AddBranch(branches, region, path, branches.Count);
		}
		path.Clear();
		int position = 0;
		for (let expansion in data.mExpansions)
			AddNested(expansion, path, branches, ref position);
		StableSort.Sort(branches, scope (a, b) =>
			{
				let order = a.ComparePath(b);
				return (order != 0) ? order : a.mPosition - b.mPosition;
			});
		uint32 line = 0;
		int pair = 0;
		for (int i = 0; i < branches.Count; i++)
		{
			let branch = branches[i];
			while (mUnifies && (i + 1 < branches.Count) && (branch.ComparePath(branches[i + 1]) == 0))
			{
				i++;
				branch.mCount &+= branches[i].mCount;
				branch.mFalseCount &+= branches[i].mFalseCount;
			}
			let branchLine = (uint32)(branch.mPath[0] >> 32);
			if (branchLine != line)
				pair = 0;
			line = branchLine;
			// Like upstream, this has only the lower half of the counts.
			uint32[2] counts = .((.)branch.mCount, (.)branch.mFalseCount);
			for (int side < 2)
			{
				mOut.Write("BRDA:").Dec(line).Write(',').Dec((.)pair).Write(',').Dec((.)(pair * 2 + side)).Write(',');
				if ((counts[0] == 0) && (counts[1] == 0))
					mOut.Write('-');
				else
					mOut.Dec(counts[side]);
				mOut.Write('\n');
			}
			pair++;
		}
	}

	public void Lcov(List<StringView> files)
	{
		for (let file in files)
		{
			let summary = CoverageSummary.OfFile(mCoverage, file);
			mOut.Write("SF:").Write(file).Write('\n');
			if (!mOnlySummary && !mSkipsFunctions)
			{
				let functions = scope List<FunctionRecord>();
				mCoverage.GetFunctions(file, functions);
				for (let fn in functions)
					mOut.Write("FN:").Dec(fn.mRegions.IsEmpty ? 0 : fn.mRegions[0].StartLine).Write(',').Write(fn.mName).Write('\n');
				for (let fn in functions)
					mOut.Write("FNDA:").Dec(fn.mCount).Write(',').Write(fn.mName).Write('\n');
			}
			mOut.Write("FNF:").Dec((.)summary.mFunctions.mTotal).Write("\nFNH:").Dec((.)summary.mFunctions.mCovered).Write('\n');
			if (!mOnlySummary)
			{
				let data = mCoverage.GetFile(file);
				let lines = scope List<(uint32 line, uint64 count)>();
				data.GetLines(lines);
				for (let line in lines)
					mOut.Write("DA:").Dec(line.line).Write(',').Dec(line.count).Write('\n');
				if (!mSkipsBranches)
					TraceBranches(data);
				delete data;
			}
			if (!mSkipsBranches)
				mOut.Write("BRF:").Dec((.)summary.mBranches.mTotal).Write("\nBRH:").Dec((.)summary.mBranches.mCovered).Write('\n');
			mOut.Write("LF:").Dec((.)summary.mLines.mTotal).Write("\nLH:").Dec((.)summary.mLines.mCovered).Write("\nend_of_record\n");
		}
	}
}
