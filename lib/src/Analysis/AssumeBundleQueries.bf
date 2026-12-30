// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/AssumeBundleQueries.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

/// What an operand bundle of llvm.assume states: that an attribute holds for a value.
struct RetainedKnowledge
{
	/// Null for no knowledge.
	public AttrKind? mAttrKind;
	public uint64 mArgValue;
	public Value mIRArgValue;
	public Value mWasOn;

	public bool IsValid => mAttrKind.HasValue;
}

static class AssumeBundles
{
	/// The tag of bundles that were removed.
	public const String cIgnoreBundleTag = "ignore";

	public static RetainedKnowledge GetKnowledgeFromBundle(CallBase assume, OperandBundle bundle)
	{
		RetainedKnowledge result = default;
		if (AttrKind.FromName(bundle.mTag, let kind))
			result.mAttrKind = kind;
		if (bundle.mCount > 0)
			result.mWasOn = assume.GetOperand(bundle.mBegin);
		uint64 GetArgument(int index)
		{
			if (let value = assume.GetOperand(bundle.mBegin + 1 + index) as ConstantInt)
				return value.ZExtValue;
			return 1;
		}
		if (bundle.mCount > 1)
		{
			result.mArgValue = GetArgument(0);
			result.mIRArgValue = assume.GetOperand(bundle.mBegin + 1);
		}
		if ((result.mAttrKind == .Alignment) && (bundle.mCount > 2))
			result.mArgValue = MathExtras.MinAlign(result.mArgValue, GetArgument(1));
		return result;
	}

	/// The call says nothing that remains to be used.
	public static bool IsAssumeWithEmptyBundle(CallBase assume)
	{
		if (assume.mBundles != null)
		{
			for (let bundle in assume.mBundles)
			{
				if (bundle.mTag != cIgnoreBundleTag)
					return false;
			}
		}
		return true;
	}

	/// The first piece of knowledge of one of these kinds about a value from an assumption that the filter accepts.
	public static RetainedKnowledge GetKnowledgeForValue(Value value, Span<AttrKind> kinds, AssumptionCache assumptions,
		delegate bool(RetainedKnowledge knowledge, CallBase assume, int bundle) filter)
	{
		for (let element in assumptions.AssumptionsFor(value))
		{
			let assume = element.mAssume;
			if ((assume == null) || (element.mIndex == AssumptionCache.cExprResultIndex))
				continue;
			let knowledge = GetKnowledgeFromBundle(assume, assume.mBundles[element.mIndex]);
			if (!knowledge.IsValid || (knowledge.mWasOn != value))
				continue;
			for (let kind in kinds)
			{
				if ((kind == knowledge.mAttrKind.Value) && filter(knowledge, assume, element.mIndex))
					return knowledge;
			}
		}
		return default;
	}

	public static RetainedKnowledge GetKnowledgeValidInContext(Value value, Span<AttrKind> kinds, AssumptionCache assumptions, Instruction context,
		DominatorTree tree = null) =>
		GetKnowledgeForValue(value, kinds, assumptions, scope [&](knowledge, assume, bundle) => ValueTracking.IsValidAssumeForContext(assume, context, tree));
}
