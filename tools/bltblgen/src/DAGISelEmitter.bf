// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/DAGISelEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the instruction selector of a target, which finds the patterns of instructions in the DAG.
class DAGISelEmitter
{
	/// What decides the order in which patterns are tried.
	struct SortKey : this(PatternToMatch mPattern, bool mIsVector, bool mIsFloat, int mComplexity, int mCost, int mSize);

	CodeGenTarget mTarget ~ delete _;
	CodeGenDAGPatterns mPatterns ~ delete _;

	public this(RecordKeeper records)
	{
		mTarget = new .(records);
		mPatterns = new .(mTarget);
	}

	/// Adds up the number and the sizes of the instructions in a result.
	void AddCost(TreePatternNode node, ref int cost, ref int size)
	{
		if (node.IsLeaf)
			return;
		let op = node.mOperator;
		if (op.IsSubClassOf("Instruction"))
		{
			cost += op.GetBit("usesCustomInserter") ? 11 : 1;
			size += op.GetInt("CodeSize");
		}
		for (let child in node.mChildren)
			AddCost(child, ref cost, ref size);
	}

	SortKey GetSortKey(PatternToMatch pattern)
	{
		let types = mPatterns.mTypes;
		let resultTypes = pattern.mSource.mTypes;
		let type = resultTypes.IsEmpty ? types.mOther : resultTypes[0].SingleType;
		int cost = 0, size = 0;
		AddCost(pattern.mResult, ref cost, ref size);
		return .(pattern, types.mVectors[type], types.mFloats[type], pattern.GetComplexity(mPatterns), cost, size);
	}

	static int Compare(SortKey a, SortKey b)
	{
		if (a.mIsVector != b.mIsVector)
			return b.mIsVector ? -1 : 1;
		if (a.mIsFloat != b.mIsFloat)
			return b.mIsFloat ? -1 : 1;
		if (a.mComplexity != b.mComplexity)
			return b.mComplexity <=> a.mComplexity;
		if (a.mCost != b.mCost)
			return a.mCost <=> b.mCost;
		if (a.mSize != b.mSize)
			return a.mSize <=> b.mSize;
		return a.mPattern.mId <=> b.mPattern.mId;
	}

	public void Run(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, scope $"DAG Instruction Selector for the {mTarget.Name} target");
		os.Append("""
			// *** NOTE: This file is #included into the middle of the target
			// *** instruction selector class.  These functions are really methods.

			// If GET_DAGISEL_DECL is #defined with any value, only function
			// declarations will be included when this file is included.
			// If GET_DAGISEL_BODY is #defined, its value should be the name of
			// the instruction selector class. Function bodies will be emitted
			// and each function's name will be qualified with the name of the
			// class.
			//
			// When neither of the GET_DAGISEL* macros is defined, the functions
			// are emitted inline.


			""");

		let keys = scope List<SortKey>();
		for (let pattern in mPatterns.mPatterns)
			keys.Add(GetSortKey(pattern));
		StableSort.Sort(keys, scope => Compare);

		let matchers = scope List<Matcher>();
		for (let key in keys)
		{
			for (int variant = 0; true; variant++)
			{
				let matcher = MatcherGen.Convert(key.mPattern, variant, mPatterns);
				if (matcher == null)
					break;
				matchers.Add(matcher);
			}
		}
		var root = new:(mPatterns.mAlloc) Matcher(.Scope);
		root.mChildren = mPatterns.Copy<Matcher>(matchers);
		scope MatcherOptimizer(mPatterns).Run(ref root);
		MatcherTableEmitter.Run(root, mPatterns, os);
	}
}
