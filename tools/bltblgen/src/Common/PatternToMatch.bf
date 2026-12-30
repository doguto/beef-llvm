// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of PatternToMatch of llvm/utils/TableGen/Common/CodeGenDAGPatterns.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// A tree to find in the DAG and what to replace it by.
class PatternToMatch
{
	/// The pattern or the instruction that this comes from.
	public Record mRecord;
	/// What has to be true for the pattern to apply.
	public ListInit mPredicates;
	public TreePatternNode mSource;
	public TreePatternNode mResult;
	/// The physical registers that are set, too.
	public List<Record> mResultRegisters = new .() ~ delete _;
	/// The check for the hardware mode, or empty.
	public String mModeCheck = new .() ~ delete _;
	public int mAddedComplexity;
	public bool mIsIgnoredByGISel;
	/// Patterns with lower numbers come first if they are equally complex.
	public int mId;

	public this(Record rec, ListInit predicates, TreePatternNode source, TreePatternNode result, Span<Record> resultRegisters, int addedComplexity, int id, bool isIgnoredByGISel)
	{
		mRecord = rec;
		mPredicates = predicates;
		mSource = source;
		mResult = result;
		mResultRegisters.AddRange(resultRegisters);
		mAddedComplexity = addedComplexity;
		mId = id;
		mIsIgnoredByGISel = isIgnoredByGISel;
	}

	/// The same pattern with other trees.
	public this(PatternToMatch other, TreePatternNode source, TreePatternNode result, int id, StringView modeCheck)
		: this(other.mRecord, other.mPredicates, source, result, other.mResultRegisters, other.mAddedComplexity, id, other.mIsIgnoredByGISel)
	{
		mModeCheck.Append(modeCheck);
	}

	/// Roughly how many nodes a tree covers.
	static int GetSize(TreePatternNode node, CodeGenDAGPatterns patterns)
	{
		int size = 3;
		if (node.mValue is IntInit)
			size += 2;
		if (let complex = node.GetComplexPattern(patterns))
			return size + complex.mComplexity;
		if (!node.mPredicates.IsEmpty)
			size++;
		for (let child in node.mChildren)
		{
			if (!child.IsLeaf)
			{
				if (!child.mTypes.IsEmpty && (child.mTypes[0].SingleType != patterns.mTypes.mOther))
					size += GetSize(child, patterns);
			}
			else if (child.mValue is IntInit)
				size += 5;
			else if (child.GetComplexPattern(patterns) != null)
				size += GetSize(child, patterns);
			else if (child.IsAllOnesOrZeros)
				size += 4;
			else if (!child.mPredicates.IsEmpty)
				size++;
		}
		return size;
	}

	/// More complex patterns are tried first.
	public int GetComplexity(CodeGenDAGPatterns patterns) => GetSize(mSource, patterns) + mAddedComplexity;

	/// Adds the predicate records in a fixed order.
	public void GetPredicates(List<Record> predicates)
	{
		for (let element in mPredicates.Elements)
		{
			let def = (element as DefInit)?.mDef;
			if (def == null)
				continue;
			if (!def.IsSubClassOf("Predicate"))
				mRecord.mRecords.mDiag.Fatal(mRecord.mLocs, scope $"Unknown predicate type '{def.Name}'!");
			if (!predicates.Contains(def))
				predicates.Add(def);
		}
		predicates.Sort(scope (a, b) => Record.CompareNumeric(a.Name, b.Name));
	}

	/// Appends a condition for all predicates.
	public void AppendPredicateCheck(String strBuffer)
	{
		let start = strBuffer.Length;
		SubtargetFeatureInfo.EmitPredicateCheck(strBuffer, GetPredicates(.. scope .()));
		if (!mModeCheck.IsEmpty)
			strBuffer.AppendF($"{(strBuffer.Length > start) ? " && " : ""}{mModeCheck}");
	}
}
