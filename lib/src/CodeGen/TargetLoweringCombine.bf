// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/TargetLowering.h (the types around combining nodes)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Enum that specifies when a float negation is beneficial.
enum NegatibleCost
{
	/// Negated expression is cheaper.
	case Cheaper;
	/// Negated expression has the same cost.
	case Neutral;
	/// Negated expression is more expensive.
	case Expensive;
}

/// Enum of different potentially desirable ways to fold (and/or (setcc ...), (setcc ...)).
enum AndOrSETCCFoldKind : uint8
{
	/// No fold is preferable.
	case None = 0;
	/// Fold with `Add` op and `And` op is preferable.
	case AddAnd = 1;
	/// Fold with `Not` op and `And` op is preferable.
	case NotAnd = 2;
	/// Fold with `llvm.abs` op is preferable.
	case ABS = 4;

	public bool Has(Self kind) => (this & kind) != .None;
}

enum MulExpansionKind
{
	/// Always expand the instruction.
	case Always;
	/// Only expand when the resulting instructions are legal or custom.
	case OnlyLegalOrCustom;
}

/// What becomes of a shift that is too wide for the registers.
enum ShiftLegalizationStrategy
{
	case ExpandToParts;
	case ExpandThroughStack;
	case LowerToLibcall;
}

/// A convenience struct that encapsulates a DAG, and two SDValues for returning information from TargetLowering to its clients that want to
/// combine.
struct TargetLoweringOpt
{
	public readonly SelectionDAG mDAG;
	public readonly bool mLegalTypes;
	public readonly bool mLegalOperations;
	public SDValue mOld;
	public SDValue mNew;

	public this(SelectionDAG dag, bool legalTypes, bool legalOperations)
	{
		mDAG = dag;
		mLegalTypes = legalTypes;
		mLegalOperations = legalOperations;
		mOld = default;
		mNew = default;
	}

	public bool CombineTo(SDValue old, SDValue replacement) mut
	{
		mOld = old;
		mNew = replacement;
		return true;
	}
}

/// What a target sees of the DAGCombiner, or of the legalizer if that asks it.
class DAGCombinerInfo
{
	/// Null if the legalizer asks.
	public readonly DAGCombiner mCombiner;
	public readonly CombineLevel mLevel;
	public readonly bool mIsCalledByLegalizer;
	public readonly SelectionDAG mDAG;

	public this(SelectionDAG dag, CombineLevel level, bool isCalledByLegalizer, DAGCombiner combiner)
	{
		mCombiner = combiner;
		mLevel = level;
		mIsCalledByLegalizer = isCalledByLegalizer;
		mDAG = dag;
	}

	public bool IsBeforeLegalize => mLevel == .BeforeLegalizeTypes;
	public bool IsBeforeLegalizeOps => mLevel < .AfterLegalizeVectorOps;
	public bool IsAfterLegalizeDAG => mLevel >= .AfterLegalizeDAG;

	public void AddToWorklist(SDNode node) => mCombiner.AddToWorklist(node);
	public SDValue CombineTo(SDNode node, Span<SDValue> to, bool addTo = true) => mCombiner.CombineTo(node, to, addTo);
	public SDValue CombineTo(SDNode node, SDValue result, bool addTo = true)
	{
		SDValue[1] results = .(result);
		return mCombiner.CombineTo(node, results, addTo);
	}
	public SDValue CombineTo(SDNode node, SDValue result0, SDValue result1, bool addTo = true)
	{
		SDValue[2] results = .(result0, result1);
		return mCombiner.CombineTo(node, results, addTo);
	}
	public bool RecursivelyDeleteUnusedNodes(SDNode node) => mCombiner.RecursivelyDeleteUnusedNodes(node);
	public void CommitTargetLoweringOpt(TargetLoweringOpt tlo) => mCombiner.CommitTargetLoweringOpt(tlo);
}

/// What others ask of the DAGCombiner.
abstract class DAGCombiner
{
	public abstract void AddToWorklist(SDNode node, bool isCandidateForPruning = true, bool skipIfCombinedBefore = false);
	/// Replaces all results of the node. Returns the node itself, to say that it is done.
	public abstract SDValue CombineTo(SDNode node, Span<SDValue> to, bool addTo = true);
	public abstract bool RecursivelyDeleteUnusedNodes(SDNode node);
	public abstract void CommitTargetLoweringOpt(TargetLoweringOpt tlo);
}
