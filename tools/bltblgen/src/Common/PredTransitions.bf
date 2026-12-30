// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the PredTransitions class in llvm/utils/TableGen/Common/CodeGenSchedule.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The reads and writes of a class on a processor if some predicates hold.
class PredTransition
{
	/// A predicate and the variant that it is from.
	public struct Check : this(bool mIsRead, int mRW, Record mPredicate);

	public List<Check> mTerm = new .() ~ delete _;
	/// A sequence for each operand.
	public List<List<int>> mWrites = new .() ~ DeleteContainerAndItems!(_);
	public List<List<int>> mReads = new .() ~ DeleteContainerAndItems!(_);
	public int mProcessor;

	public List<List<int>> GetSequences(bool isRead) => isRead ? mReads : mWrites;

	public PredTransition Clone(bool withSequences = true)
	{
		let result = new PredTransition();
		result.mProcessor = mProcessor;
		result.mTerm.AddRange(mTerm);
		if (withSequences)
		{
			for (let sequence in mWrites)
				result.mWrites.Add(new .(sequence.GetEnumerator()));
			for (let sequence in mReads)
				result.mReads.Add(new .(sequence.GetEnumerator()));
		}
		return result;
	}
}

/// Replaces reads and writes that have variants by these until there are none left.
class PredTransitions
{
	/// A SchedVar or an aliased sequence, and the transition to add it to.
	struct Variant : this(Record mDef, int mRW, int mTransition);

	CodeGenSchedModels mModels;
	PredTransition mSeed = new .() ~ delete _;
	List<PredTransition> mTransitions = new .() ~ DeleteContainerAndItems!(_);

	public this(CodeGenSchedModels models)
	{
		mModels = models;
	}

	/// Sets the reads and writes to start with. Returns whether any of them has variants.
	public bool AddSeed(Span<int> writes, Span<int> reads)
	{
		bool hasVariants = false;
		void Add(Span<int> indices, bool isRead)
		{
			for (let index in indices)
			{
				let sequence = mModels.ExpandSequence(index, isRead, .. new .());
				mSeed.GetSequences(isRead).Add(sequence);
				for (let part in sequence)
				{
					let rw = mModels.GetRW(part, isRead);
					hasVariants |= rw.mHasVariants || !rw.mAliases.IsEmpty;
				}
			}
		}
		Add(writes, false);
		Add(reads, true);
		return hasVariants;
	}

	/// Adds the transitions for some processors. The caller deletes them.
	public void Expand(List<int> processors, List<PredTransition> result)
	{
		for (let processor in processors)
		{
			let transition = mSeed.Clone();
			transition.mProcessor = processor;
			result.Add(transition);
		}
		while (true)
		{
			bool isChanged = false;
			for (let transition in result)
				isChanged |= Substitute(transition);
			ClearAndDeleteItems!(result);
			result.AddRange(mTransitions);
			mTransitions.Clear();
			if (!isChanged)
				return;
		}
	}

	/// Adds the transitions that come from a step of the expansion of another one.
	bool Substitute(PredTransition transition)
	{
		let start = mTransitions.Count;
		mTransitions.Add(transition.Clone(false));
		bool isChanged = false;
		for (let isRead in bool[?](false, true))
		{
			for (let sequence in transition.GetSequences(isRead))
			{
				for (int i = start; i < mTransitions.Count; i++)
					mTransitions[i].GetSequences(isRead).Add(new .());
				for (let index in sequence)
					isChanged |= SubstituteRW(index, isRead, start);
			}
		}
		return isChanged;
	}

	/// Adds a read or write to the last operand of all transitions from a start on.
	bool SubstituteRW(int index, bool isRead, int start)
	{
		let rw = mModels.GetRW(index, isRead);
		bool isChanged = false;
		let variants = scope List<Variant>();
		// New transitions already contain it.
		let end = mTransitions.Count;
		for (int i = start; i < end; i++)
		{
			variants.Clear();
			if (rw.mHasVariants || !rw.mAliases.IsEmpty)
				FindVariants(rw, i, variants);
			for (let variant in variants)
				Add(variant, isRead);
			if (variants.IsEmpty)
				mTransitions[i].GetSequences(isRead).Back.Add(index);
			else
				isChanged = true;
		}
		return isChanged;
	}

	/// Whether a predicate cannot hold together with those of a transition. As the variants of a read or write are checked in their order,
	/// a predicate excludes those before it.
	bool IsExcluded(Record predicate, List<Record> all, List<PredTransition.Check> term)
	{
		for (let check in term)
		{
			if (check.mPredicate == predicate)
				return false;
			bool isKnown = false;
			for (let variant in mModels.GetRW(check.mRW, check.mIsRead).mDef.GetListOfDefs("Variants", .. scope .()))
				isKnown |= variant.GetDef("Predicate") == predicate;
			// The other one has to be able to choose between both as well.
			if (isKnown && all.Contains(check.mPredicate))
				return true;
		}
		return false;
	}

	/// Finds the variants that are possible in a transition. It is copied for all but the first.
	void FindVariants(CodeGenSchedRW rw, int transitionIndex, List<Variant> result)
	{
		let transition = mTransitions[transitionIndex];
		bool isGeneric = false;
		let variants = scope List<Variant>();
		void AddAll(CodeGenSchedRW from)
		{
			for (let variant in from.mDef.GetListOfDefs("Variants", .. scope .()))
				variants.Add(.(variant, from.mIndex, 0));
		}
		if (rw.mHasVariants)
		{
			let processor = mModels.GetModelOf(rw.mDef)?.mIndex ?? 0;
			if ((processor == 0) || (processor == transition.mProcessor))
			{
				AddAll(rw);
				isGeneric |= processor == 0;
			}
		}
		for (let alias in rw.mAliases)
		{
			let processor = mModels.GetModelOf(alias)?.mIndex ?? 0;
			if ((processor != 0) && (processor != transition.mProcessor))
				continue;
			if (!variants.IsEmpty)
				alias.mRecords.mDiag.Fatal(alias.mLocs, scope $"Multiple variants defined for processor {mModels.mModels[processor].mName} Ensure only one SchedAlias exists per RW.");
			let replacement = mModels.GetRW(alias.GetDef("AliasRW"));
			if (replacement.mHasVariants)
				AddAll(replacement);
			if (replacement.mIsSequence)
				variants.Add(.(replacement.mDef, rw.mIndex, 0));
			isGeneric |= processor == 0;
		}

		let predicates = scope List<Record>();
		for (let variant in variants)
		{
			if (variant.mDef.IsSubClassOf("SchedVar"))
				predicates.Add(variant.mDef.GetDef("Predicate"));
		}
		for (var variant in variants)
		{
			if (variant.mDef.IsSubClassOf("SchedVar") && IsExcluded(variant.mDef.GetDef("Predicate"), predicates, transition.mTerm))
				continue;
			variant.mTransition = result.IsEmpty ? transitionIndex : mTransitions.Count;
			if (!result.IsEmpty)
				mTransitions.Add(transition.Clone());
			result.Add(variant);
		}
		if (isGeneric && result.IsEmpty)
			rw.mDef.mRecords.mDiag.Fatal(rw.mDef.mLocs, "No variant of this type has a matching predicate on any processor");
	}

	/// Adds the reads or writes of a variant to its transition.
	void Add(Variant variant, bool isRead)
	{
		let transition = mTransitions[variant.mTransition];
		let selected = scope List<int>();
		if (variant.mDef.IsSubClassOf("SchedVar"))
		{
			transition.mTerm.Add(.(isRead, variant.mRW, variant.mDef.GetDef("Predicate")));
			mModels.FindRWs(variant.mDef, "Selected", isRead, selected);
		}
		else
			selected.Add(mModels.GetRWIndex(variant.mDef));

		let sequences = transition.GetSequences(isRead);
		void AddTo(List<int> sequence, int index)
		{
			if (isRead)
				sequence.Add(index);
			else
				mModels.ExpandSequence(index, false, sequence);
		}
		if (!mModels.GetRW(variant.mRW, isRead).mIsVariadic)
		{
			for (let index in selected)
				AddTo(sequences.Back, index);
			return;
		}
		// Each one is an operand of its own, and all go on from the last one.
		let first = sequences.Count - 1;
		for (int i = 1; i < selected.Count; i++)
			sequences.Add(new .(sequences[first].GetEnumerator()));
		for (let index in selected)
			AddTo(sequences[first + @index.Index], index);
	}
}
