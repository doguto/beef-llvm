// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of LoopVectorizeHints::setAlreadyVectorized in llvm/lib/Transforms/Vectorize/LoopVectorizationLegality.cpp and of
// isDereferenceableAndAlignedInLoop in llvm/lib/Analysis/Loads.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

extension Loop
{
	/// Replaces the hints about vectorization by the statement that it was done.
	public void SetAlreadyVectorized()
	{
		let context = Header.Context;
		let options = scope List<Metadata>();
		GetOptions(options, scope (option) => !GetOptionName(option).StartsWith("llvm.loop.vectorize.") && !GetOptionName(option).StartsWith("llvm.loop.interleave."));
		options.Add(context.GetTuple(context.GetMDString("llvm.loop.isvectorized"), context.GetValueMetadata(context.GetInt32(1))));
		SetLoopID(CreateLoopID(context, options));
	}
}

extension LoopAccessInfo
{
	/// Whether the load may be executed in each iteration without a fault. (isDereferenceableAndAlignedInLoop)
	public bool IsDereferenceableInLoop(MemoryInst load)
	{
		let evolution = mEvolution;
		let pointer = load.Pointer;
		let align = load.mAlign;
		let size = APInt(mLayout.IndexBits(pointer.mType.AddressSpace), mLayout.StoreSize(load.mType));
		let header = mLoop.Header;
		// A uniform address
		if (mLoop.IsInvariant(pointer))
			return Loads.IsDereferenceableAndAligned(pointer, align, size, mLayout, header.FirstNonPhi, mAssumptions, mTree);
		let recurrence = evolution.GetSCEV(pointer) as SCEVAddRecExpr;
		if ((recurrence == null) || (recurrence.mLoop != mLoop) || !recurrence.IsAffine)
			return false;
		let step = recurrence.GetStepRecurrence(evolution) as SCEVConstant;
		if (step == null)
			return false;
		if ((size.ZExtValue % align != 0) || size.UGt(step.mValue.mValue.Abs()))
			return false;
		if (mPredicated.GetSymbolicMaxBackedgeTakenCount() is SCEVCouldNotCompute)
			return false;
		let (start, end) = GetStartAndEnd(recurrence, load.mType);
		if ((start is SCEVCouldNotCompute) || (end is SCEVCouldNotCompute))
			return false;
		let difference = evolution.GetMinusSCEV(end, start);
		if (difference is SCEVCouldNotCompute)
			return false;
		let guards = scope LoopGuards(evolution);
		LoopGuards.Collect(mLoop, evolution, guards);
		let maxDifference = evolution.GetUnsignedRangeMax(evolution.ApplyLoopGuards(difference, guards));
		Value baseValue;
		APInt accessSize;
		SCEV accessSizeExpr;
		if (let unknown = start as SCEVUnknown)
		{
			baseValue = unknown.mValue;
			accessSize = maxDifference;
			accessSizeExpr = difference;
		}
		else if (let sum = start as SCEVAddExpr)
		{
			if (sum.mOperands.Count != 2)
				return false;
			let offset = sum.mOperands[0] as SCEVConstant;
			let unknown = sum.mOperands[1] as SCEVUnknown;
			if ((offset == null) || (unknown == null) || offset.mValue.mValue.IsNegative)
				return false;
			let offsetValue = offset.mValue.mValue;
			if (!offsetValue.URem(APInt(offsetValue.Width, align)).IsZero)
				return false;
			accessSize = maxDifference + offsetValue;
			if (accessSize.ULt(maxDifference))
				return false;
			accessSizeExpr = evolution.GetAddExpr(difference, offset);
			baseValue = unknown.mValue;
		}
		else
			return false;
		Instruction context = header.FirstNonPhi;
		if (let predecessor = mLoop.Predecessor)
		{
			if (predecessor.Terminator.mOpcode == .Br)
				context = predecessor.Terminator;
		}
		// By operand bundles of llvm.assume
		bool isAligned = baseValue.GetPointerAlignment(mLayout) >= align;
		bool isKnown = false;
		if ((mAssumptions != null) && AssumeBundles.GetKnowledgeForValue(baseValue, AttrKind[?](.Dereferenceable, .Alignment), mAssumptions, scope [&](knowledge, assume, bundle) =>
			{
				if (!ValueTracking.IsValidAssumeForContext(assume, context, mTree))
					return false;
				if (knowledge.mAttrKind.Value == .Alignment)
					isAligned |= knowledge.mArgValue >= align;
				else if ((knowledge.mIRArgValue != null) && (!baseValue.CanBeFreed || ValueTracking.WillNotFreeBetween(assume, context)))
					isKnown |= evolution.IsKnownPredicate(.IULE, evolution.ApplyLoopGuards(accessSizeExpr, guards),
						evolution.ApplyLoopGuards(evolution.GetSCEV(knowledge.mIRArgValue), guards));
				return isAligned && isKnown;
			}).IsValid)
			return true;
		return Loads.IsDereferenceableAndAligned(baseValue, align, accessSize, mLayout, context, mAssumptions, mTree);
	}
}
