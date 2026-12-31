// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/ScalarEvolutionExpander.cpp (expandCodeForPredicate)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

extension SCEVExpander
{
	/// Checks in front of the instruction whether the assumption is wrong.
	public Value ExpandPredicate(SCEVPredicate predicate, Instruction before)
	{
		let context = before.Context;
		if (let comparison = predicate as SCEVComparePredicate)
		{
			let left = Expand(comparison.mLHS, before), right = Expand(comparison.mRHS, before);
			mBuilder.SetInsertPoint(before);
			return mBuilder.Compare(comparison.mPredicate.Inverse, left, right, "ident.check");
		}
		if (let wrap = predicate as SCEVWrapPredicate)
		{
			Value unsignedCheck = null, signedCheck = null;
			if (wrap.mFlags.HasFlag(.NUSW))
				unsignedCheck = ExpandOverflowCheck(wrap.mAddRec, before, false);
			if (wrap.mFlags.HasFlag(.NSSW))
				signedCheck = ExpandOverflowCheck(wrap.mAddRec, before, true);
			if ((unsignedCheck != null) && (signedCheck != null))
				return mBuilder.Binary(.Or, unsignedCheck, signedCheck);
			return (unsignedCheck ?? signedCheck) ?? context.GetBool(false);
		}
		let checks = scope List<Value>();
		for (let part in ((SCEVUnionPredicate)predicate).mPredicates)
		{
			checks.Add(ExpandPredicate(part, before));
			mBuilder.SetInsertPoint(before);
		}
		if (checks.IsEmpty)
			return context.GetBool(false);
		var result = checks[0];
		for (int i = 1; i < checks.Count; i++)
			result = mBuilder.Binary(.Or, result, checks[i]);
		return result;
	}

	Value ExtractSimplified(Value aggregate, uint32 index, StringView name) =>
		InstructionSimplify.SimplifyExtractValueInst(aggregate, scope uint32[](index), .(mSE.mLayout)) ?? mBuilder.CreateExtractValue(aggregate, index, name);

	/// Whether the recurrence wraps before the loop ends.
	Value ExpandOverflowCheck(SCEVAddRecExpr recurrence, Instruction before, bool isSigned)
	{
		let context = before.Context;
		let exitCount = mSE.GetPredicatedSymbolicMaxBackedgeTakenCount(recurrence.mLoop, scope List<SCEVPredicate>());
		let step = recurrence.GetStepRecurrence(mSE), start = recurrence.mOperands[0];
		let type = recurrence.mType;
		let sourceBits = (int)mSE.GetTypeSizeInBits(exitCount.mType), bits = (int)mSE.GetTypeSizeInBits(type);

		// The expression {Start,+,Step} has nusw/nssw if
		//   Step < 0, Start - |Step| * Backedge <= Start
		//   Step >= 0, Start + |Step| * Backedge > Start
		// and |Step| * Backedge doesn't unsigned overflow.
		mBuilder.SetInsertPoint(before);
		let count = Expand(exitCount, before);
		let intType = context.GetInt(bits);
		let stepValue = Expand(step, before), negativeStep = Expand(mSE.GetNegativeSCEV(step), before), startValue = Expand(start, before);
		let zero = context.GetInt(intType, 0);
		mBuilder.SetInsertPoint(before);
		// Compute |Step|
		let isNegative = mBuilder.Compare(.ISLT, stepValue, zero);
		let absStep = mBuilder.Select(isNegative, negativeStep, stepValue);

		// Compute |Step| * Backedge
		// Compute:
		//   1. Start + |Step| * Backedge < Start
		//   2. Start - |Step| * Backedge > Start
		//
		// And select either 1. or 2. depending on whether step is positive or negative. If Step is known to be positive or negative, only create either 1.
		// or 2.
		let narrowCount = mBuilder.Cast((sourceBits > bits) ? .Trunc : .ZExt, count, intType);
		let product = mBuilder.CallIntrinsic("llvm.umul.with.overflow", scope IRType[](intType), scope Value[](absStep, narrowCount), "mul");
		let productValue = ExtractSimplified(product, 0, "mul.result"), overflow = ExtractSimplified(product, 1, "mul.overflow");
		let needsPositive = !mSE.IsKnownNegative(step), needsNegative = !mSE.IsKnownPositive(step);
		// Compute the end for each sign.
		Value sum = null, difference = null;
		if (type.IsPointer)
		{
			let negated = mBuilder.Binary(.Sub, zero, productValue);
			if (needsPositive)
				sum = mBuilder.PtrAdd(startValue, productValue);
			if (needsNegative)
				difference = mBuilder.PtrAdd(startValue, negated);
		}
		else
		{
			if (needsPositive)
				sum = mBuilder.Binary(.Add, startValue, productValue);
			if (needsNegative)
				difference = mBuilder.Binary(.Sub, startValue, productValue);
		}
		Value isLess = null, isGreater = null;
		if (needsPositive)
			isLess = mBuilder.Compare(isSigned ? .ISLT : .IULT, sum, startValue);
		if (needsNegative)
			isGreater = mBuilder.Compare(isSigned ? .ISGT : .IUGT, difference, startValue);
		// Select the answer based on the sign of Step.
		let endCheck = (needsPositive && needsNegative) ? mBuilder.Select(isNegative, isGreater, isLess) : (isGreater ?? isLess);
		var result = mBuilder.Binary(.Or, endCheck, overflow);

		// If the backedge taken count type is larger than the AR type, check that we don't drop any bits by truncating it. If we are dropping bits, then
		// we have overflow (unless the step is zero).
		if (sourceBits > bits)
		{
			let max = ConstantInt.Get(count.mType, APInt.LowBitsSet(sourceBits, bits));
			let isLarge = mBuilder.Compare(.IUGT, count, max);
			let losesBits = mBuilder.Binary(.And, isLarge, mBuilder.Compare(.INE, stepValue, zero));
			result = mBuilder.Binary(.Or, result, losesBits);
		}
		return result;
	}
}
