// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/ProfileData/Coverage/CoverageMapping.cpp
using System;
using System.Collections;
using System.IO;
using BeefLLVM.ADT;
using BeefLLVM.ProfileData;
using BeefLLVM.Support;

namespace BeefLLVM.ProfileData.Coverage;

/// How often something ran: never, as often as a counter says, or a sum or difference of others.
struct Counter
{
	public enum Kind { case Zero, Value, Expression; }

	public Kind mKind;
	public uint32 mId;

	public bool IsZero => mKind == .Zero;
}

struct CounterExpression
{
	public bool mIsSum;
	public Counter mLeft, mRight;
}

/// A piece of source code with its counter. Positions have the line in the upper half and the column in the lower one.
class CoverageRegion
{
	/// The values are those of the file format and of the export.
	public enum Kind { case Code, Expansion, Skipped, Gap, Branch, MCDCDecision, MCDCBranch; }

	public Kind mKind;
	public Counter mCounter, mFalseCounter;
	public uint32 mFile, mExpandedFile;
	public uint64 mStart, mEnd;
	/// For decisions
	public uint32 mBitmapIndex;
	public int mConditions;
	/// For the conditions of decisions. The next one is negative at the end.
	public int mCondition;
	public int[2] mNext;

	public uint64 mCount, mFalseCount;

	public uint32 StartLine => (.)(mStart >> 32);
	public uint32 StartColumn => (.)mStart;
	public uint32 EndLine => (.)(mEnd >> 32);
	public uint32 EndColumn => (.)mEnd;
	public bool IsBranch => (mKind == .Branch) || (mKind == .MCDCBranch);
	public bool IsTrueFolded => mCounter.IsZero;
	public bool IsFalseFolded => mFalseCounter.IsZero;
	public bool IsFolded => IsTrueFolded && IsFalseFolded;
}

/// What is known of a decision with several conditions: the combinations of their values that occurred
class MCDCRecord
{
	public class TestVector
	{
		/// Negative for conditions that were not evaluated
		public List<int8> mValues = new .() ~ delete _;
		public bool mResult;
	}

	public CoverageRegion mRegion;
	/// Those with the result false come first.
	public List<TestVector> mVectors = new .() ~ DeleteContainerAndItems!(_);
	List<bool> mFolded = new .() ~ delete _;
	/// From the place of a condition in the source to its number
	List<int> mNumbers = new .() ~ delete _;
	HashSet<int> mIndependent = new .() ~ delete _;

	public int Conditions => mRegion.mConditions;
	public bool IsFolded(int condition) => mFolded[condition];
	public int8 Value(int vector, int condition) => mVectors[vector].mValues[mNumbers[condition]];

	/// Whether two vectors show that the condition alone can change the result.
	public bool IsCovered(int condition) => mIndependent.Contains(mNumbers[condition]);

	public int TrueDecisions
	{
		get
		{
			int count = 0;
			for (let vector in mVectors)
				count += vector.mResult ? 1 : 0;
			return count;
		}
	}

	void FindIndependencePairs()
	{
		let firstTrue = mVectors.Count - TrueDecisions;
		for (int i = firstTrue; i < mVectors.Count; i++)
		{
			for (int j < firstTrue)
			{
				int difference = -1;
				bool isSingle = false;
				for (int k < Conditions)
				{
					let a = mVectors[i].mValues[k], b = mVectors[j].mValues[k];
					if ((a < 0) || (b < 0) || (a == b))
						continue;
					isSingle = difference < 0;
					difference = k;
					if (!isSingle)
						break;
				}
				if (isSingle)
					mIndependent.Add(difference);
			}
		}
	}

	/// Finds the combinations in the bitmap of a function.
	class Builder
	{
		struct Found : this(bool mResult, int mIndex, TestVector mVector);

		MCDCRecord mRecord;
		Span<uint8> mBitmap;
		bool mIsVersion11;
		List<int[2]> mNext = new .() ~ delete _, mIndices = new .() ~ delete _;
		List<int8> mValues = new .() ~ delete _;
		List<Found> mFound = new .() ~ delete _;
		int mVectors;

		public this(MCDCRecord record, Span<uint8> bitmap, bool isVersion11)
		{
			mRecord = record;
			mBitmap = bitmap;
			mIsVersion11 = isVersion11;
		}

		/// Numbers the paths through the conditions, so that the numbers of a path's edges add up to its own.
		bool NumberPaths()
		{
			let count = mNext.Count;
			let widths = scope int[count];
			let incoming = scope int[count];
			for (let next in mNext)
			{
				for (int i < 2)
				{
					if (next[i] >= count)
						return false;
					if (next[i] >= 0)
						incoming[next[i]]++;
				}
			}
			let decisions = scope List<(int width, int id, int value)>();
			let queue = scope List<int>() { 0 };
			widths[0] = 1;
			for (int i = 0; i < queue.Count; i++)
			{
				let id = queue[i];
				for (int value < 2)
				{
					let next = mNext[id][value];
					if (next < 0)
					{
						decisions.Add((widths[id], id, value));
						continue;
					}
					mIndices[id][value] = widths[next];
					widths[next] += widths[id];
					if (widths[next] > int32.MaxValue)
						return false;
					if (--incoming[next] == 0)
						queue.Add(next);
				}
			}
			StableSort.Sort(decisions, scope (a, b) => b.width <=> a.width);
			for (let decision in decisions)
			{
				mIndices[decision.id][decision.value] = mVectors;
				mVectors += decision.width;
				if (mVectors > int32.MaxValue)
					return false;
			}
			return true;
		}

		bool IsSet(int index) => (index >= 0) && (index / 8 < mBitmap.Length) && ((mBitmap[index / 8] >> (index % 8)) & 1 != 0);

		void Visit(int id, int index)
		{
			for (int value < 2)
			{
				mValues[id] = (.)value;
				let next = mNext[id][value];
				let nextIndex = index + mIndices[id][value];
				if (next >= 0)
				{
					Visit(next, nextIndex);
					continue;
				}
				int bit = (int)mRecord.mRegion.mBitmapIndex;
				if (mIsVersion11)
				{
					bit *= 8;
					for (int i < Math.Min(mValues.Count, 64))
						bit += (mValues[i] == 1) ? 1 << i : 0;
				}
				else
					bit += nextIndex - mVectors;
				if (!IsSet(bit))
					continue;
				let vector = new TestVector();
				vector.mValues.AddRange(mValues);
				vector.mResult = value != 0;
				mFound.Add(.(vector.mResult, nextIndex, vector));
			}
			mValues[id] = -1;
		}

		public bool Run(List<CoverageRegion> branches)
		{
			mNext.Resize(branches.Count);
			mIndices.Resize(branches.Count);
			for (let branch in branches)
			{
				mNext[branch.mCondition] = branch.mNext;
				mValues.Add(-1);
				mRecord.mNumbers.Add(branch.mCondition);
				mRecord.mFolded.Add(branch.IsTrueFolded || branch.IsFalseFolded);
			}
			if (!NumberPaths())
				return false;
			Visit(0, 0);
			StableSort.Sort(mFound, scope (a, b) => (a.mResult != b.mResult) ? (a.mResult ? 1 : -1) : a.mIndex <=> b.mIndex);
			for (let found in mFound)
				mRecord.mVectors.Add(found.mVector);
			mRecord.FindIndependencePairs();
			return true;
		}
	}

	/// Null for conditions that do not fit together
	public static MCDCRecord Create(CoverageRegion region, List<CoverageRegion> branches, Span<uint8> bitmap, bool isVersion11)
	{
		let record = new MCDCRecord();
		record.mRegion = region;
		if (scope Builder(record, bitmap, isVersion11).Run(branches))
			return record;
		delete record;
		return null;
	}
}

/// What the mapping in an object file says about a function, before it is joined with the counters. The regions belong to whoever takes them.
class CoverageMappingRecord
{
	public StringView mName;
	public uint64 mHash;
	public List<StringView> mFiles = new .() ~ delete _;
	public List<CounterExpression> mExpressions = new .() ~ delete _;
	public List<CoverageRegion> mRegions = new .() ~ DeleteContainerAndItems!(_);

	/// The largest counter that the regions use
	public uint32 MaxCounter
	{
		get
		{
			let seen = scope bool[mExpressions.Count];
			uint32 result = 0;
			for (let region in mRegions)
			{
				Visit(region.mCounter, seen, ref result);
				if (region.IsBranch)
					Visit(region.mFalseCounter, seen, ref result);
			}
			return result;
		}
	}

	void Visit(Counter counter, bool[] seen, ref uint32 largest)
	{
		if (counter.mKind == .Value)
			largest = Math.Max(largest, counter.mId);
		if ((counter.mKind != .Expression) || (counter.mId >= (uint32)seen.Count) || seen[counter.mId])
			return;
		seen[counter.mId] = true;
		Visit(mExpressions[counter.mId].mLeft, seen, ref largest);
		Visit(mExpressions[counter.mId].mRight, seen, ref largest);
	}

	/// The size in bits of a bitmap for all decisions
	public int BitmapSize(bool isVersion11)
	{
		int largest = 0, conditions = 0;
		for (let region in mRegions.Reversed)
		{
			if ((region.mKind == .MCDCDecision) && (largest <= region.mBitmapIndex))
			{
				largest = region.mBitmapIndex;
				conditions = region.mConditions;
			}
		}
		return isVersion11 ? largest * 8 + Math.Align(1 << Math.Min(conditions, 30), 8) : largest;
	}
}

/// The values of the expressions of one function
class CounterEvaluator
{
	enum State : uint8 { case New, Busy, Done, Failed; }

	List<CounterExpression> mExpressions;
	List<uint64> mCounts;
	State[] mStates ~ delete _;
	int64[] mValues ~ delete _;

	public this(List<CounterExpression> expressions, List<uint64> counts)
	{
		mExpressions = expressions;
		mCounts = counts;
		mStates = new .[expressions.Count];
		mValues = new .[expressions.Count];
	}

	/// False for counters that do not exist
	public bool Evaluate(Counter counter, out int64 value)
	{
		value = 0;
		if (counter.IsZero)
			return true;
		let id = (int)counter.mId;
		if (counter.mKind == .Value)
		{
			if (id >= mCounts.Count)
				return false;
			value = (.)mCounts[id];
			return true;
		}
		if (id >= mStates.Count)
			return false;
		if (mStates[id] == .New)
		{
			mStates[id] = .Busy;
			let expression = mExpressions[id];
			bool isValid = Evaluate(expression.mLeft, let left);
			int64 right = 0;
			isValid = isValid && Evaluate(expression.mRight, out right);
			mStates[id] = isValid ? .Done : .Failed;
			mValues[id] = expression.mIsSum ? left &+ right : left &- right;
		}
		value = mValues[id];
		return mStates[id] == .Done;
	}
}

/// A function of a program, with the counts of its regions
class FunctionRecord
{
	public StringView mName;
	public List<StringView> mFiles = new .() ~ delete _;
	public List<CoverageRegion> mRegions = new .() ~ DeleteContainerAndItems!(_);
	public List<CoverageRegion> mBranches = new .() ~ DeleteContainerAndItems!(_);
	public List<MCDCRecord> mDecisions = new .() ~ DeleteContainerAndItems!(_);
	/// The regions of the decisions
	public List<CoverageRegion> mOthers = new .() ~ DeleteContainerAndItems!(_);
	public uint64 mCount;

	/// The file that is not expanded into another one, or negative
	public int MainFile
	{
		get
		{
			let isExpanded = scope bool[mFiles.Count];
			for (let region in mRegions)
			{
				if (region.mKind == .Expansion)
					isExpanded[region.mExpandedFile] = true;
			}
			return isExpanded.IndexOf(false);
		}
	}

	public int MainFileFor(StringView file)
	{
		let result = MainFile;
		return ((result >= 0) && (mFiles[result] == file)) ? result : -1;
	}
}

/// From here to the next segment, a file has one count.
struct CoverageSegment
{
	public uint64 mStart;
	public uint64 mCount;
	public bool mHasCount, mIsEntry, mIsGap;

	public uint32 Line => (.)(mStart >> 32);
	public uint32 Column => (.)mStart;
	public bool StartsRegion => !mIsGap && mHasCount && mIsEntry;
}

/// A place where a file or a macro is expanded
struct CoverageExpansion : this(CoverageRegion mRegion, FunctionRecord mFunction)
{
	public uint32 File => mRegion.mExpandedFile;
}

/// The coverage of a file, a function or an expansion. What it refers to belongs to the CoverageMapping.
class CoverageData
{
	public List<CoverageSegment> mSegments = new .() ~ delete _;
	public List<CoverageExpansion> mExpansions = new .() ~ delete _;
	public List<CoverageRegion> mBranches = new .() ~ delete _;
	public List<MCDCRecord> mDecisions = new .() ~ delete _;

	/// The lines that have code, with the largest count of each
	public void GetLines(List<(uint32 line, uint64 count)> lines)
	{
		CoverageSegment wrapped = default;
		uint32 line = mSegments.IsEmpty ? 0 : mSegments[0].Line;
		for (int next = 0; next < mSegments.Count; line++)
		{
			let first = next;
			int entries = 0;
			bool isMapped = false;
			for (; (next < mSegments.Count) && (mSegments[next].Line <= line); next++)
			{
				entries += mSegments[next].StartsRegion ? 1 : 0;
				isMapped |= mSegments[next].mIsEntry && mSegments[next].mHasCount;
			}
			let isSkipped = (next > first) && !mSegments[first].mHasCount && mSegments[first].mIsEntry;
			if (!isSkipped && (wrapped.mHasCount || (entries > 0)))
				isMapped = true;
			if (isMapped)
			{
				var count = wrapped.mCount;
				for (int i = first; i < next; i++)
				{
					if (mSegments[i].StartsRegion)
						count = Math.Max(count, mSegments[i].mCount);
				}
				lines.Add((line, count));
			}
			if (next > first)
				wrapped = mSegments[next - 1];
			else if (!wrapped.mHasCount)
				line = mSegments[next].Line - 1;
		}
	}
}

/// Cuts a file along the borders of its regions, which can be nested.
class SegmentBuilder
{
	class Region : this(CoverageRegion mRegion, uint64 mCount)
	{
		public uint64 Start => mRegion.mStart;
		public uint64 End => mRegion.mEnd;
	}

	const uint64 cNowhere = uint64.MaxValue;

	List<CoverageSegment> mSegments;
	List<Region> mActive = new .() ~ delete _;

	void Start(Region region, uint64 start, bool isEntry, bool isSkipped = false)
	{
		let hasCount = !isSkipped && (region.mRegion.mKind != .Skipped);
		if (!mSegments.IsEmpty && !isEntry && !isSkipped)
		{
			let last = mSegments.Back;
			if ((last.mHasCount == hasCount) && (last.mCount == region.mCount) && !last.mIsEntry)
				return;
		}
		CoverageSegment segment = default;
		segment.mStart = start;
		segment.mIsEntry = isEntry;
		if (hasCount)
		{
			segment.mCount = region.mCount;
			segment.mHasCount = true;
			segment.mIsGap = region.mRegion.mKind == .Gap;
		}
		mSegments.Add(segment);
	}

	/// Ends the active regions from first on, of which none goes on after the position. cNowhere ends all of them.
	void Complete(uint64 position, int first)
	{
		let completed = scope List<Region>();
		completed.AddRange(Span<Region>(mActive.Ptr + first, mActive.Count - first));
		StableSort.Sort(completed, scope (a, b) => a.End <=> b.End);
		for (int i = 1; i < completed.Count; i++)
		{
			let end = completed[i - 1].End;
			if (end == position)
				break;
			if (end == completed[i].End)
				continue;
			// Of those that end at the same place, the last one is the innermost.
			int last = i;
			while ((last + 1 < completed.Count) && (completed[last + 1].End == completed[i].End))
				last++;
			Start(completed[last], end, false);
		}
		let end = completed.Back.End;
		if (end != position)
		{
			if (first > 0)
				Start(mActive[first - 1], end, false);
			else
				Start(completed.Back, end, false, true);
		}
		mActive.RemoveRange(first, mActive.Count - first);
	}

	void Build(List<Region> regions)
	{
		let completed = scope List<Region>();
		for (int i < regions.Count)
		{
			let region = regions[i];
			let start = region.Start;
			completed.Clear();
			int kept = 0;
			for (let active in mActive)
			{
				if (active.End <= start)
					completed.Add(active);
				else
					mActive[kept++] = active;
			}
			if (!completed.IsEmpty)
			{
				mActive.RemoveRange(kept, mActive.Count - kept);
				mActive.AddRange(completed);
				Complete(start, kept);
			}
			let isGap = region.mRegion.mKind == .Gap;
			let isLast = i + 1 == regions.Count;
			if (start == region.End)
			{
				// An empty region: nothing follows from it, apart from the segment.
				let isSkipped = isLast || (region.mRegion.mKind == .Skipped);
				Start(mActive.IsEmpty ? region : mActive.Back, start, !isGap, isSkipped);
				if (isSkipped && !mActive.IsEmpty)
					Start(mActive.Back, start, false);
				continue;
			}
			if (isLast || (start != regions[i + 1].Start))
				Start(region, start, !isGap);
			mActive.Add(region);
		}
		if (!mActive.IsEmpty)
			Complete(cNowhere, 0);
	}

	public static void Build(List<CoverageRegion> regions, List<CoverageSegment> segments)
	{
		let sorted = scope List<CoverageRegion>()..AddRange(regions);
		StableSort.Sort(sorted, scope (a, b) => (a.mStart != b.mStart) ? a.mStart <=> b.mStart : (a.mEnd != b.mEnd) ? b.mEnd <=> a.mEnd : (int)a.mKind <=> (int)b.mKind);
		// Regions of several instances of a function become one.
		let combined = scope List<Region>();
		defer { ClearAndDeleteItems!(combined); }
		for (let region in sorted)
		{
			let last = combined.IsEmpty ? null : combined.Back;
			if ((last == null) || (last.Start != region.mStart) || (last.End != region.mEnd))
				combined.Add(new .(region, region.mCount));
			else if (last.mRegion.mKind == region.mKind)
				last.mCount &+= region.mCount;
		}
		let builder = scope SegmentBuilder();
		builder.mSegments = segments;
		builder.Build(combined);
	}
}

/// The functions that start at the same place
class InstantiationGroup
{
	public uint64 mStart;
	public List<FunctionRecord> mFunctions = new .() ~ delete _;

	/// Null unless all have the same one
	public StringView? Name
	{
		get
		{
			for (let fn in mFunctions)
			{
				if (fn.mName != mFunctions[0].mName)
					return null;
			}
			return mFunctions[0].mName;
		}
	}

	public uint64 Count
	{
		get
		{
			uint64 result = 0;
			for (let fn in mFunctions)
				result &+= fn.mCount;
			return result;
		}
	}
}

/// Joins what object files say about regions of source code with the counters of a profile.
class CoverageMapping
{
	/// Collects the conditions of each decision.
	class DecisionRecorder
	{
		class Decision
		{
			public CoverageRegion mRegion;
			public List<CoverageRegion> mBranches = new .() ~ delete _;
			public HashSet<int> mSeen = new .() ~ delete _;
			public HashSet<uint32> mExpandedFiles = new .() ~ delete _;

			public bool Contains(CoverageRegion region) =>
				((region.mFile == mRegion.mFile) && (region.mStart >= mRegion.mStart) && (region.mEnd <= mRegion.mEnd)) || mExpandedFiles.Contains(region.mFile);
		}

		List<Decision> mDecisions = new .() ~ DeleteContainerAndItems!(_);

		public void Add(CoverageRegion region)
		{
			let decision = new Decision();
			decision.mRegion = region;
			mDecisions.Add(decision);
		}

		public void AddExpansion(CoverageRegion region)
		{
			for (let decision in mDecisions)
			{
				if (!decision.Contains(region))
					continue;
				decision.mExpandedFiles.Add(region.mExpandedFile);
				return;
			}
		}

		/// False if the condition belongs to no decision. When it is the last one of a decision, that is the result, with its conditions.
		public bool AddBranch(CoverageRegion branch, List<CoverageRegion> branches, out CoverageRegion decisionRegion)
		{
			decisionRegion = null;
			for (let decision in mDecisions)
			{
				if (decision.mSeen.Contains(branch.mCondition) || (branch.mCondition >= decision.mRegion.mConditions) || !decision.Contains(branch))
					continue;
				decision.mSeen.Add(branch.mCondition);
				if (branch.mCondition == 0)
					decision.mBranches.Insert(0, branch);
				else
					decision.mBranches.Add(branch);
				if (decision.mBranches.Count < decision.mRegion.mConditions)
					return true;
				decisionRegion = decision.mRegion;
				branches.AddRange(decision.mBranches);
				@decision.Remove();
				delete decision;
				return true;
			}
			return false;
		}
	}

	TextArena mText = new .() ~ delete _;
	public List<FunctionRecord> mFunctions = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<StringView, List<FunctionRecord>> mByFile = new .() ~ DeleteDictionaryAndValues!(_);
	/// The names and files of the functions so far
	HashSet<StringView> mSeen = new .() ~ delete _;
	public List<(StringView name, uint64 hash)> mMismatches = new .() ~ delete _;
	IndexedInstrProfReader mProfile ~ delete _;
	List<Span<uint8>> mBuildIds = new .() ~ delete _;
	bool mHasData;

	/// Takes the regions of the record.
	bool AddFunction(CoverageMappingRecord record, String error)
	{
		if (record.mName.IsEmpty)
		{
			error.Append("malformed coverage data: record function name is empty");
			return false;
		}
		var name = record.mName;
		let prefix = record.mFiles.IsEmpty ? (StringView)"<unknown>" : record.mFiles[0];
		if (!prefix.IsEmpty && name.StartsWith(prefix) && (name.Length > prefix.Length))
			name.RemoveFromStart(prefix.Length + 1);

		let isVersion11 = (mProfile != null) && (mProfile.mVersion < 12);
		let zeros = scope NamedInstrProfRecord();
		NamedInstrProfRecord counters = null;
		if (mProfile != null)
		{
			let result = mProfile.GetRecord(record.mName, record.mHash, record.mName, out counters, ?);
			if (result == .HashMismatch)
			{
				mMismatches.Add((mText.Own(record.mName), record.mHash));
				return true;
			}
			if ((result != .Success) && (result != .UnknownFunction))
			{
				result.GetText("", error);
				return false;
			}
		}
		if (counters == null)
		{
			counters = zeros;
			counters.mCounts.Resize((int)record.MaxCounter + 1);
			counters.mBitmap.Resize((record.BitmapSize(isVersion11) + 7) / 8);
		}

		// A mapping of this form stands for an unused function; if it ran, another one has the real regions.
		if ((record.mRegions.Count == 1) && record.mRegions[0].mCounter.IsZero && !counters.mCounts.IsEmpty && (counters.mCounts[0] > 0))
			return true;

		let fn = new FunctionRecord();
		bool isKept = false;
		defer { if (!isKept) delete fn; }
		let regions = scope List<CoverageRegion>();
		regions.AddRange(record.mRegions);
		record.mRegions.Clear();
		int next = 0;
		defer
		{
			for (; next < regions.Count; next++)
				delete regions[next];
		}
		let evaluator = scope CounterEvaluator(record.mExpressions, counters.mCounts);
		let recorder = scope DecisionRecorder();
		while (next < regions.Count)
		{
			let region = regions[next++];
			if (region.mKind == .MCDCDecision)
			{
				fn.mOthers.Add(region);
				recorder.Add(region);
				continue;
			}
			(region.IsBranch ? fn.mBranches : fn.mRegions).Add(region);
			// Without all counters, the function counts as unknown.
			if (!evaluator.Evaluate(region.mCounter, let count))
				return true;
			if (!evaluator.Evaluate(region.mFalseCounter, let falseCount))
				return true;
			region.mCount = (.)count;
			region.mFalseCount = (.)falseCount;
			if (!region.IsBranch && (fn.mRegions.Count == 1))
				fn.mCount = region.mCount;
			if (region.mKind == .Expansion)
				recorder.AddExpansion(region);
			if (region.mKind != .MCDCBranch)
				continue;
			let branches = scope List<CoverageRegion>();
			if (!recorder.AddBranch(region, branches, let decision))
			{
				error.Append("malformed coverage data: a condition belongs to no decision");
				return false;
			}
			if (decision == null)
				continue;
			let decisionRecord = MCDCRecord.Create(decision, branches, counters.mBitmap, isVersion11);
			if (decisionRecord == null)
			{
				error.Append("malformed coverage data: the conditions of a decision do not fit together");
				return false;
			}
			fn.mDecisions.Add(decisionRecord);
		}

		let key = scope String();
		for (let file in record.mFiles)
			key.Append(file, "\0");
		key.Append(name);
		if (mSeen.Contains(key))
			return true;
		mSeen.Add(mText.Own(key));
		isKept = true;
		fn.mName = mText.Own(name);
		mFunctions.Add(fn);
		for (let file in record.mFiles)
		{
			if (mByFile.TryGet(file, let known, let functions))
			{
				fn.mFiles.Add(known);
				if (functions.Back != fn)
					functions.Add(fn);
				continue;
			}
			let owned = mText.Own(file);
			fn.mFiles.Add(owned);
			mByFile.Add(owned, new .() { fn });
		}
		return true;
	}

	bool LoadFile(StringView path, StringView arch, StringView compilationDir, String error)
	{
		error.Set(scope $"'{path}': ");
		switch (CommandLine.ReadFile(path, mText))
		{
		case .Err(let message):
			error.Append(message);
			return false;
		case .Ok(let data):
			let reader = scope CoverageMappingReader(mText, arch, compilationDir, error);
			if (!reader.Read(data, path))
			{
				if (!reader.mHasNoData)
					return false;
				error.Clear();
				return true;
			}
			mBuildIds.AddRange(reader.mBuildIds);
			mHasData |= !reader.mParts.IsEmpty;
			for (let part in reader.mParts)
			{
				for (let fn in part.mFunctions)
				{
					let record = scope CoverageMappingRecord();
					let length = error.Length;
					if (!reader.ReadFunction(part, fn, record))
					{
						// Upstream leaves out what exactly is wrong here.
						let detail = error.IndexOf(": ", length);
						if (detail >= 0)
							error.RemoveToEnd(detail);
						return false;
					}
					if (!AddFunction(record, error))
						return false;
				}
			}
		}
		error.Clear();
		return true;
	}

	/// Null for a failure, which the error describes. The profile can be empty; then nothing ran. Object files that the profile names by their
	/// build ID are looked for in the directories.
	public static CoverageMapping Load(List<StringView> objects, StringView? profile, List<StringView> arches, StringView compilationDir, List<StringView> debugDirs,
		bool checksIds, String error)
	{
		let coverage = new CoverageMapping();
		if (coverage.LoadAll(objects, profile, arches, compilationDir, debugDirs, checksIds, error))
			return coverage;
		delete coverage;
		return null;
	}

	bool LoadAll(List<StringView> objects, StringView? profile, List<StringView> arches, StringView compilationDir, List<StringView> debugDirs, bool checksIds,
		String error)
	{
		if (profile.HasValue)
		{
			let detail = scope String();
			switch (InstrProfReader.Create(profile.Value, detail))
			{
			case .Ok(let reader):
				mProfile = reader as IndexedInstrProfReader;
				if (mProfile == null)
				{
					delete reader;
					error.AppendF($"'{profile.Value}': ");
					InstrProfError.BadMagic.GetText("", error);
					return false;
				}
			case .Err(let failure):
				error.AppendF($"'{profile.Value}': ");
				failure.GetText(detail, error);
				return false;
			}
		}
		for (let object in objects)
		{
			let arch = arches.IsEmpty ? (StringView)"" : (arches.Count == 1) ? arches[0] : arches[@object.Index];
			if (!LoadFile(object, arch, compilationDir, error))
				return false;
		}
		if (mProfile != null)
		{
			let found = scope List<Span<uint8>>()..AddRange(mBuildIds);
			let missing = scope List<Span<uint8>>();
			IdLoop: for (let id in mProfile.mBinaryIds)
			{
				for (let other in found)
				{
					if ((id.Length == other.Length) && (Internal.MemCmp(id.Ptr, other.Ptr, id.Length) == 0))
						continue IdLoop;
				}
				missing.Add(id);
			}
			StableSort.Sort(missing, scope (a, b) =>
				{
					let order = Internal.MemCmp(a.Ptr, b.Ptr, Math.Min(a.Length, b.Length));
					return (order != 0) ? order : a.Length - b.Length;
				});
			for (let id in missing)
			{
				let text = scope String();
				for (let byte in id)
					text.AppendF($"{byte:x2}");
				let path = scope String();
				for (let directory in debugDirs)
				{
					path.Set(directory);
					SysPath.Append(path, ".build-id");
					SysPath.Append(path, text.Substring(0, 2));
					SysPath.Append(path, text.Substring(2));
					path.Append(".debug");
					if (File.Exists(path))
						break;
					path.Clear();
				}
				if (!path.IsEmpty)
				{
					if (!LoadFile(path, (arches.Count == 1) ? arches[0] : "", compilationDir, error))
						return false;
				}
				else if (checksIds)
				{
					error.AppendF($"'{profile.Value}': Missing binary ID: {text}");
					return false;
				}
			}
		}
		if (mHasData)
			return true;
		error.Append("'");
		error.Join(", ", objects.GetEnumerator());
		error.Append("': no coverage data found");
		return false;
	}

	/// Sorted
	public void GetFiles(List<StringView> files)
	{
		for (let file in mByFile.Keys)
			files.Add(file);
		files.Sort(scope (a, b) => a <=> b);
	}

	List<FunctionRecord> FunctionsIn(StringView file) => mByFile.TryGetValue(file, let functions) ? functions : null;

	/// The functions whose first file this is
	public void GetFunctions(StringView file, List<FunctionRecord> functions)
	{
		if (let candidates = FunctionsIn(file))
		{
			for (let fn in candidates)
			{
				if (fn.mFiles[0] == file)
					functions.Add(fn);
			}
		}
	}

	static void Add(CoverageData data, List<CoverageRegion> regions, FunctionRecord fn, int mainFile, delegate bool(uint32 file) isWanted)
	{
		for (let region in fn.mRegions)
		{
			if (!isWanted(region.mFile))
				continue;
			regions.Add(region);
			if ((region.mKind == .Expansion) && ((int)region.mFile == mainFile))
				data.mExpansions.Add(.(region, fn));
		}
		for (let region in fn.mBranches)
		{
			if (isWanted(region.mFile))
				data.mBranches.Add(region);
		}
	}

	static void AddDecisions(CoverageData data, FunctionRecord fn, delegate bool(uint32 file) isWanted)
	{
		for (let decision in fn.mDecisions)
		{
			if (isWanted(decision.mRegion.mFile))
				data.mDecisions.Add(decision);
		}
	}

	public CoverageData GetFile(StringView file)
	{
		let data = new CoverageData();
		let regions = scope List<CoverageRegion>();
		if (let functions = FunctionsIn(file))
		{
			for (let fn in functions)
			{
				Add(data, regions, fn, fn.MainFileFor(file), scope (id) => fn.mFiles[id] == file);
				AddDecisions(data, fn, scope (id) => fn.mFiles[id] == file);
			}
		}
		SegmentBuilder.Build(regions, data.mSegments);
		return data;
	}

	public static CoverageData GetFunction(FunctionRecord fn)
	{
		let data = new CoverageData();
		let mainFile = fn.MainFile;
		if (mainFile < 0)
			return data;
		let regions = scope List<CoverageRegion>();
		Add(data, regions, fn, mainFile, scope (id) => (int)id == mainFile);
		AddDecisions(data, fn, scope (id) => (int)id == mainFile);
		SegmentBuilder.Build(regions, data.mSegments);
		return data;
	}

	public static CoverageData GetExpansion(CoverageExpansion expansion)
	{
		let data = new CoverageData();
		let regions = scope List<CoverageRegion>();
		let file = expansion.File;
		Add(data, regions, expansion.mFunction, (int)file, scope (id) => id == file);
		SegmentBuilder.Build(regions, data.mSegments);
		return data;
	}

	/// The functions of a file by the places where they start
	public void GetInstantiationGroups(StringView file, List<InstantiationGroup> groups)
	{
		let functions = FunctionsIn(file);
		if (functions == null)
			return;
		let byStart = scope Dictionary<uint64, InstantiationGroup>();
		for (let fn in functions)
		{
			let mainFile = fn.MainFileFor(file);
			if (mainFile < 0)
				continue;
			for (let region in fn.mRegions)
			{
				if ((int)region.mFile != mainFile)
					continue;
				if (!byStart.TryGetValue(region.mStart, var group))
				{
					group = new InstantiationGroup();
					group.mStart = region.mStart;
					byStart.Add(region.mStart, group);
					groups.Add(group);
				}
				group.mFunctions.Add(fn);
				break;
			}
		}
		groups.Sort(scope (a, b) => a.mStart <=> b.mStart);
	}
}
