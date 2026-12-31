// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/lib/Analysis/AliasSetTracker.cpp for loads and stores
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// Locations of which each may alias another one of the set.
class AliasSet
{
	public List<MemoryLocation> mLocations = new .() ~ delete _;
	/// Accesses without a known location, such as volatile or ordered ones.
	public List<Instruction> mUnknown = new .() ~ delete _;
	public ModRefInfo mAccess;
	public bool mIsMustAlias = true;
	/// Stands for all memory, because there were too many locations.
	public bool mIsAny;
	/// The set that this one was merged into.
	public AliasSet mForward;

	public void Merge(AliasSet other, AAQuery query)
	{
		mAccess |= other.mAccess;
		mIsMustAlias &= other.mIsMustAlias;
		if (mIsMustAlias)
		{
			bool found = false;
			for (let a in mLocations)
			{
				for (let b in other.mLocations)
				{
					if (query.IsMustAlias(a, b))
					{
						found = true;
						break;
					}
				}
				if (found)
					break;
			}
			mIsMustAlias = found;
		}
		mLocations.AddRange(other.mLocations);
		other.mLocations.Clear();
		mUnknown.AddRange(other.mUnknown);
		other.mUnknown.Clear();
		other.mForward = this;
	}

	public void Add(MemoryLocation location, bool knownMustAlias, AAQuery query)
	{
		if (mIsMustAlias && !knownMustAlias)
		{
			mIsMustAlias = false;
			for (let other in mLocations)
			{
				if (query.IsMustAlias(location, other))
				{
					mIsMustAlias = true;
					break;
				}
			}
		}
		mLocations.Add(location);
	}

	public void AddUnknown(Instruction inst)
	{
		mUnknown.Add(inst);
		mIsMustAlias = false;
		mAccess |= inst.MayWriteMemory ? .ModRef : .Ref;
	}

	public AliasResult Alias(MemoryLocation location, AAQuery query)
	{
		if (mIsAny)
			return .MayAlias;
		for (let other in mLocations)
		{
			let result = query.Alias(location, other);
			if (result != .NoAlias)
				return result;
		}
		for (let inst in mUnknown)
		{
			if (!query.GetModRefInfo(inst, location).IsNone)
				return .MayAlias;
		}
		return .NoAlias;
	}

	/// What an instruction does to the memory of the set.
	public ModRefInfo GetModRefInfo(Instruction inst, AAQuery query)
	{
		if (mIsAny)
			return .ModRef;
		if (!inst.MayReadOrWriteMemory)
			return .NoModRef;
		for (let other in mUnknown)
		{
			if (!(other is CallBase) || !(inst is CallBase) || !query.GetModRefInfo(other, inst).IsNone || !query.GetModRefInfo(inst, other).IsNone)
				return .ModRef;
		}
		ModRefInfo result = .NoModRef;
		for (let location in mLocations)
		{
			result |= query.GetModRefInfo(inst, location);
			if (result == .ModRef)
				break;
		}
		return result;
	}
}

class AliasSetTracker
{
	const int cSaturationThreshold = 250;

	AAQuery mQuery;
	/// Merged sets stay, but are empty and have mForward set.
	public List<AliasSet> mSets = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<Value, AliasSet> mByPointer = new .() ~ delete _;
	AliasSet mAny;
	int mNumLocations;

	public this(AAQuery query)
	{
		mQuery = query;
	}

	static AliasSet Resolve(AliasSet set)
	{
		var result = set;
		while (result.mForward != null)
			result = result.mForward;
		return result;
	}

	AliasSet Create()
	{
		let set = new AliasSet();
		mSets.Add(set);
		return set;
	}

	/// Loads and stores only.
	public void Add(Instruction inst)
	{
		if (((MemoryInst)inst).mOrdering > .Monotonic)
		{
			AliasSet found = null;
			for (let set in mSets)
			{
				if ((set.mForward != null) || set.GetModRefInfo(inst, mQuery).IsNone)
					continue;
				if (found == null)
					found = set;
				else
					found.Merge(set, mQuery);
			}
			(found ?? Create()).AddUnknown(inst);
			return;
		}
		Add(MemoryLocation.Get(inst), (inst.mOpcode == .Load) ? .Ref : .Mod);
	}

	public void Add(MemoryLocation location, ModRefInfo access)
	{
		GetSet(location).mAccess |= access;
		if ((mAny != null) || (mNumLocations <= cSaturationThreshold))
			return;
		let any = new AliasSet();
		any.mIsMustAlias = false;
		any.mIsAny = true;
		any.mAccess = .ModRef;
		for (let set in mSets)
		{
			if (set.mForward == null)
				any.Merge(set, mQuery);
		}
		mSets.Add(any);
		mAny = any;
	}

	AliasSet GetSet(MemoryLocation location)
	{
		AliasSet known = null;
		if (mByPointer.TryGetValue(location.mPtr, let entry))
		{
			known = Resolve(entry);
			if (known.mLocations.Contains(location))
				return known;
		}
		AliasSet result = mAny;
		bool isMustAlias = false;
		if (result == null)
		{
			isMustAlias = true;
			for (let set in mSets)
			{
				if (set.mForward != null)
					continue;
				// The same pointer always goes into the same set.
				if (set != known)
				{
					let alias = set.Alias(location, mQuery);
					if (alias == .NoAlias)
						continue;
					isMustAlias &= alias == .MustAlias;
				}
				if (result == null)
					result = set;
				else
					result.Merge(set, mQuery);
			}
			if (result == null)
			{
				result = Create();
				isMustAlias = true;
			}
		}
		result.Add(location, isMustAlias, mQuery);
		mNumLocations++;
		mByPointer[location.mPtr] = result;
		return result;
	}
}
