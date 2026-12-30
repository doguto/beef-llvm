// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/SimplifyQuery.h
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// Reads flags and metadata of instructions, or gives none of them when a transformation cannot rely on them.
struct InstrInfoQuery
{
	public bool mUseInstrInfo = true;

	public this() { }
	public this(bool useInstrInfo) { mUseInstrInfo = useInstrInfo; }

	public MDNode GetMetadata(Instruction inst, int kind) => mUseInstrInfo ? inst.GetMetadata(kind) : null;
	public bool HasNoUnsignedWrap(User op) => mUseInstrInfo && op.HasNoUnsignedWrap;
	public bool HasNoSignedWrap(User op) => mUseInstrInfo && op.HasNoSignedWrap;
	public bool IsExact(User op) => mUseInstrInfo && op.IsExact;
	public bool HasNoSignedZeros(User op) => mUseInstrInfo && op.HasNoSignedZeros;
}

/// Makes queries assume that a condition holds, or that it does not.
class CondContext
{
	public Value mCond;
	public bool mInvert;
	public HashSet<Value> mAffectedValues = new .() ~ delete _;

	public this(Value cond) { mCond = cond; }
}

/// What simplifications may consult. Everything but the layout may be null.
struct SimplifyQuery
{
	public DataLayout mLayout;
	public TargetLibraryInfo mLibrary;
	public DominatorTree mTree;
	public AssumptionCache mAssumptions;
	/// Facts have to hold when this instruction runs.
	public Instruction mContext;
	public DomConditionCache mDomConditions;
	public CondContext mConditions;
	public InstrInfoQuery mFlagQuery = .();
	/// Otherwise nothing may be concluded from a choice of value for undef, which could be another one for another use.
	public bool mCanUseUndef = true;

	public this(DataLayout layout, Instruction context = null)
	{
		mLayout = layout;
		mLibrary = null;
		mTree = null;
		mAssumptions = null;
		mContext = context;
		mDomConditions = null;
		mConditions = null;
	}

	public this(DataLayout layout, DominatorTree tree, AssumptionCache assumptions = null, Instruction context = null, bool useInstrInfo = true,
		bool canUseUndef = true) : this(layout, null, tree, assumptions, context, useInstrInfo, canUseUndef)
	{
	}

	public this(DataLayout layout, TargetLibraryInfo library, DominatorTree tree = null, AssumptionCache assumptions = null, Instruction context = null,
		bool useInstrInfo = true, bool canUseUndef = true, DomConditionCache domConditions = null)
	{
		mLayout = layout;
		mLibrary = library;
		mTree = tree;
		mAssumptions = assumptions;
		mContext = context;
		mDomConditions = domConditions;
		mConditions = null;
		mFlagQuery = .(useInstrInfo);
		mCanUseUndef = canUseUndef;
	}

	public Self GetWithInstruction(Instruction inst)
	{
		var copy = this;
		copy.mContext = inst;
		return copy;
	}

	public Self WithoutUndef
	{
		get
		{
			var copy = this;
			copy.mCanUseUndef = false;
			return copy;
		}
	}

	public Self WithoutDomCondCache
	{
		get
		{
			var copy = this;
			copy.mDomConditions = null;
			return copy;
		}
	}

	public Self GetWithCondContext(CondContext conditions)
	{
		var copy = this;
		copy.mConditions = conditions;
		return copy;
	}

	public Self WithoutCondContext => GetWithCondContext(null);

	/// If mCanUseUndef is set, whether the value is undef or a constant with undef in it.
	public bool IsUndefValue(Value value) => mCanUseUndef && PatternMatch.m_Undef().Match(value);

	/// Whether loads and stores through a null pointer are defined, as far as the context tells.
	public bool AllowsNullPointer(int addressSpace) => IRFunction.IsNullPointerDefined(mContext?.Func, addressSpace);
}
