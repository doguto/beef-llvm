// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of CodeGenRegBank::computeDerivedInfo in llvm/utils/TableGen/Common/CodeGenRegisters.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The registers of a target are made of units such that two of them overlap exactly if they share one. Each register without
/// sub-registers has a unit of its own.
class RegUnit
{
	/// How much of the register pressure the unit accounts for.
	public int mWeight;
	/// The one or two registers that contain the unit while none of their sub-registers does.
	public CodeGenRegister mRoot;
	public CodeGenRegister mOtherRoot;
	/// Which list in CodeGenRegBank.mPressureSetLists has the pressure sets with this unit.
	public int mPressureSetList;
	public bool mIsArtificial;
}

/// Units whose pressure is tracked together.
class RegUnitSet
{
	public String mName = new .() ~ delete _;
	public List<int32> mUnits = new .() ~ delete _;
	/// The sum of the weights.
	public int mWeight;
	/// The position by size.
	public int mOrder;

	public this(StringView name)
	{
		mName.Set(name);
	}

	public bool Contains(List<int32> units)
	{
		int position = 0;
		for (let unit in units)
		{
			while ((position < mUnits.Count) && (mUnits[position] < unit))
				position++;
			if ((position == mUnits.Count) || (mUnits[position] != unit))
				return false;
		}
		return true;
	}
}

extension CodeGenRegBank
{
	public List<RegUnitSet> mPressureSets = new .() ~ DeleteContainerAndItems!(_);
	/// The numbers of the pressure sets that contain each class, then other combinations of sets that single units are in.
	public List<List<int32>> mPressureSetLists = new .() ~ DeleteContainerAndItems!(_);
	/// The numbers of the pressure sets, small sets first.
	public List<int> mPressureSetOrder = new .() ~ delete _;

	/// Computes what only the tables of a target need.
	public void ComputeDerivedInfo()
	{
		ComputeComposites();
		ComputeSubRegLaneMasks();
		ComputeRegUnitWeights();
		ComputePressureSets();
		ComputeRegUnitLaneMasks();
		for (let cls in mRegClasses)
		{
			cls.mHasDisjunctSubRegs = false;
			cls.mCoveredBySubRegs = true;
			for (let reg in cls.mMembers)
			{
				cls.mHasDisjunctSubRegs |= reg.mHasDisjunctSubRegs;
				cls.mCoveredBySubRegs &= reg.mCoveredBySubRegs;
			}
		}
		for (let set in mPressureSets)
		{
			set.mWeight = GetWeight(set.mUnits);
			mPressureSetOrder.Add(@set.Index);
		}
		StableSort.Sort(mPressureSetOrder, scope (a, b) => mPressureSets[a].mUnits.Count <=> mPressureSets[b].mUnits.Count);
		for (let index in mPressureSetOrder)
			mPressureSets[index].mOrder = @index.Index;
	}

	/// The sum of the weights of units.
	public int GetWeight(List<int32> units)
	{
		int weight = 0;
		for (let unit in units)
			weight += mRegUnits[unit].mWeight;
		return weight;
	}

	/// Finds out from the registers which index each pair of indices makes.
	void ComputeComposites()
	{
		// What each index does: a register and its sub-register there.
		let actions = scope Dictionary<CodeGenSubRegIndex, Dictionary<CodeGenRegister, CodeGenRegister>>();
		defer
		{
			for (let action in actions.Values)
				delete action;
		}

		/// Whether two indices lead to the same registers as a third wherever they apply, and do so at all.
		bool Agrees(CodeGenSubRegIndex first, CodeGenSubRegIndex second, CodeGenSubRegIndex composed)
		{
			if (actions.IsEmpty)
			{
				for (let reg in mRegisters)
				{
					for (let (index, subReg) in reg.mSubRegs)
					{
						if (actions.TryAdd(index, ?, let action))
							*action = new .();
						(*action).Add(reg, subReg);
					}
				}
			}
			bool applies = false;
			for (let (reg, middle) in actions[first])
			{
				if (!actions[second].TryGetValue(middle, let result))
					continue;
				applies = true;
				if (!actions[composed].TryGetValue(reg, let expected) || (expected != result))
					return false;
			}
			return applies;
		}

		let userDefined = scope HashSet<int>();
		int Key(CodeGenSubRegIndex a, CodeGenSubRegIndex b) => (a.mEnumValue << 32) | b.mEnumValue;
		for (let index in mSubRegIndices)
		{
			for (let item in index.mComposed)
				userDefined.Add(Key(index, item.key));
		}

		// Registers with the same structure give the same results.
		let topoSigs = scope BitVector();
		for (let reg in mRegisters)
		{
			if (topoSigs[reg.mTopoSig])
				continue;
			topoSigs.Add(reg.mTopoSig);
			for (let (index, subReg) in reg.mSubRegs)
			{
				if (subReg == reg)
					continue;
				for (let (inner, innerReg) in subReg.mSubRegs)
				{
					if (innerReg == subReg)
						continue;
					let composed = reg.GetSubRegIndex(innerReg);
					let known = index.AddComposite(inner, composed, mModes);
					if (known == null)
						continue;
					if (userDefined.Contains(Key(index, inner)) && !Agrees(index, inner, composed))
						continue;
					let text = scope String("SubRegIndex ");
					index.AppendQualifiedName(text);
					text.Append(" and ");
					inner.AppendQualifiedName(text);
					text.Append(" compose ambiguously as ");
					known.AppendQualifiedName(text);
					text.Append(" or ");
					composed.AppendQualifiedName(text);
					mRecords.mDiag.Warning(text);
				}
			}
		}
	}

	/// Gives each index that leads to no other one a lane, and the others the lanes of those they lead to.
	void ComputeSubRegLaneMasks()
	{
		int lane = 0;
		mCoveringLanes = ~(uint64)0;
		for (let index in mSubRegIndices)
		{
			index.mLaneMask = 0;
			if (!index.mComposed.IsEmpty)
				continue;
			// Upstream only stops at 65 lanes.
			if (lane >= 64)
				mRecords.mDiag.Fatal(scope $"Ran out of lanemask bits to represent subregister {index.mName}");
			index.mLaneMask = (uint64)1 << lane++;
		}

		// Following an index moves the lanes of a sub-register to those in the register. This is written as masks that rotate; often
		// many lanes rotate by the same number of bits.
		for (let index in mSubRegIndices)
		{
			let transform = index.mLaneMaskTransform;
			if (index.mComposed.IsEmpty)
				transform.Add(.(1, (.)MathExtras.Log2(index.mLaneMask)));
			else
			{
				int source = 0;
				for (let leaf in mSubRegIndices)
				{
					if (!leaf.mComposed.IsEmpty)
						continue;
					let from = source++;
					let composed = index.Compose(leaf);
					if (composed == null)
						continue;
					let shift = MathExtras.Log2(composed.mLaneMask) - from;
					let rotate = (uint8)((shift >= 0) ? shift : 64 + shift);
					bool isMerged = false;
					for (var step in ref transform)
					{
						if (step.mRotateLeft == rotate)
						{
							step.mMask |= (uint64)1 << from;
							isMerged = true;
							break;
						}
					}
					if (!isMerged)
						transform.Add(.((uint64)1 << from, rotate));
				}
			}
			// A full mask merges with more entries of the table. It makes no difference for valid lanes.
			if (transform.Count == 1)
				transform[0].mMask = ~(uint64)0;
			else if (transform.IsEmpty)
				transform.Add(.(~(uint64)0, 0));
		}

		for (let index in mSubRegIndices)
		{
			let mask = index.ComputeLaneMask();
			if (!index.mAllSuperRegsCovered)
				mCoveringLanes &= ~mask;
		}
		for (let cls in mRegClasses)
		{
			uint64 mask = 0;
			for (let index in cls.mSubClassWithSubReg.Keys)
				mask |= index.mLaneMask;
			// Classes without sub-registers have one lane.
			cls.mLaneMask = (mask == 0) ? 1 : mask;
		}
	}

	/// Registers that are connected through overlapping register classes. They are usually those of the same width.
	class UberRegSet
	{
		public List<CodeGenRegister> mRegs = new .() ~ delete _;
		/// The largest weight of a register.
		public int mWeight;
		/// Units that alone make up a register of that weight. They must not become heavier.
		public BitVector mSingularDeterminants = new .() ~ delete _;
	}

	/// Splits the registers into sets. The first set has those in no allocatable class.
	void ComputeUberSets(List<UberRegSet> sets, List<UberRegSet> setOfReg)
	{
		let classes = scope IntEqClasses(mRegisters.Count + 1);
		let allocatable = scope BitVector();
		for (let cls in mRegClasses)
		{
			if (!cls.mIsAllocatable || cls.mMembers.IsEmpty)
				continue;
			let leader = classes.FindLeader(cls.mMembers[0].mEnumValue);
			for (let reg in cls.mMembers)
			{
				allocatable.Add(reg.mEnumValue);
				classes.Join(leader, reg.mEnumValue);
			}
		}
		for (let reg in mRegisters)
		{
			if (!allocatable[reg.mEnumValue])
				classes.Join(0, reg.mEnumValue);
		}
		// Zero is the smallest member, so its class is the first one.
		classes.Compress();
		for (int i < classes.mCount)
			sets.Add(new .());
		for (let reg in mRegisters)
		{
			let set = sets[classes[reg.mEnumValue]];
			set.mRegs.Add(reg);
			setOfReg.Add(set);
		}
	}

	void ComputeUberWeights(List<UberRegSet> sets)
	{
		for (int i = 1; i < sets.Count; i++)
		{
			let set = sets[i];
			int maxWeight = 0;
			for (let reg in set.mRegs)
			{
				int weight = 0;
				for (let index in reg.mRegUnits)
				{
					let unit = mRegUnits[index];
					if (unit.mIsArtificial)
						continue;
					if (unit.mWeight == 0)
						unit.mWeight = 1;
					weight += unit.mWeight;
				}
				maxWeight = Math.Max(maxWeight, weight);
			}
			set.mWeight = maxWeight;
			for (let reg in set.mRegs)
			{
				let first = reg.mRegUnits.First;
				if ((first >= 0) && (reg.mRegUnits.Next(first + 1) < 0) && (mRegUnits[first].mWeight == maxWeight))
					set.mSingularDeterminants.Add(first);
			}
		}
	}

	/// Makes a register and its sub-registers as heavy as the others in their sets. True if anything changed.
	bool NormalizeWeight(CodeGenRegister reg, List<UberRegSet> sets, List<UberRegSet> setOfReg, BitVector normalRegs, BitVector normalUnits)
	{
		if (normalRegs[reg.mEnumValue])
			return false;
		normalRegs.Add(reg.mEnumValue);
		bool changed = false;
		for (let item in reg.mSubRegs)
		{
			if (item.value != reg)
				changed |= NormalizeWeight(item.value, sets, setOfReg, normalRegs, normalUnits);
		}
		if (reg.InheritRegUnits())
			ComputeUberWeights(sets);

		let set = setOfReg[reg.mEnumValue - 1];
		let weight = reg.GetWeight(this);
		if (set.mWeight > weight)
		{
			// Only a register with a single unit can make that heavier, and not if the unit has been used for a sub-register or already
			// gives another register in the set its full weight.
			let first = reg.mRegUnits.First;
			if ((reg.mRegUnits.Next(first + 1) >= 0) || normalUnits[first] || set.mSingularDeterminants[first])
			{
				let unit = new:mAlloc RegUnit();
				unit.mWeight = set.mWeight - weight;
				reg.mRegUnits.Add(mRegUnits.Count);
				mRegUnits.Add(unit);
			}
			else
			{
				if (!mRegUnits[first].mIsArtificial)
					mRegUnits[first].mWeight += set.mWeight - weight;
				ComputeUberWeights(sets);
			}
			changed = true;
		}
		normalUnits.Add(reg.mRegUnits);
		return changed;
	}

	/// Finds weights for the units such that all registers of a class are equally heavy.
	void ComputeRegUnitWeights()
	{
		let sets = scope List<UberRegSet>(), setOfReg = scope List<UberRegSet>();
		defer { ClearAndDeleteItems!(sets); }
		ComputeUberSets(sets, setOfReg);
		ComputeUberWeights(sets);
		let normalUnits = scope BitVector(), normalRegs = scope BitVector();
		for (bool changed = true; changed;)
		{
			changed = false;
			for (let reg in mRegisters)
			{
				normalUnits.Clear();
				normalRegs.Clear();
				changed |= NormalizeWeight(reg, sets, setOfReg, normalRegs, normalUnits);
			}
		}
	}

	static bool HasSameItems(List<int32> a, List<int32> b) =>
		(a.Count == b.Count) && (Internal.MemCmp(a.Ptr, b.Ptr, a.Count * sizeof(int32)) == 0);

	RegUnitSet FindPressureSet(List<int32> units)
	{
		for (let set in mPressureSets)
		{
			if (HasSameItems(set.mUnits, units))
				return set;
		}
		return null;
	}

	/// Drops sets that another one contains with at most two more units, of the same weight. Sources often have classes that leave out a
	/// special register or two.
	void PrunePressureSets()
	{
		let kept = scope List<RegUnitSet>();
		let dropped = scope List<RegUnitSet>();
		for (let subSet in mPressureSets)
		{
			RegUnitSet superSet = null;
			let weight = mRegUnits[subSet.mUnits[0]].mWeight;
			for (let set in mPressureSets)
			{
				if ((set != subSet) && (subSet.mUnits.Count + 3 > set.mUnits.Count) && (weight == mRegUnits[set.mUnits[0]].mWeight) &&
					(weight == mRegUnits[set.mUnits.Back].mWeight) && set.Contains(subSet.mUnits))
				{
					superSet = set;
					break;
				}
			}
			if (superSet == null)
			{
				kept.Add(subSet);
				continue;
			}
			// The shortest name is probably not that of an inferred class.
			if (subSet.mName.Length < superSet.mName.Length)
				superSet.mName.Set(subSet.mName);
			dropped.Add(subSet);
		}
		ClearAndDeleteItems!(dropped);
		mPressureSets.Set(kept);
	}

	/// Makes a set for each class and each union of two sets that overlap.
	void ComputePressureSets()
	{
		for (let cls in mRegClasses)
		{
			if (!cls.mIsAllocatable || cls.mIsArtificial || !cls.mGeneratePressureSet)
				continue;
			let set = new RegUnitSet(cls.mName);
			cls.BuildRegUnitSet(this, set.mUnits);
			if (FindPressureSet(set.mUnits) == null)
				mPressureSets.Add(set);
			else
				delete set;
		}
		if (mPressureSets.IsEmpty)
			mRecords.mDiag.Fatal("RegUnitSets cannot be empty!");
		PrunePressureSets();

		let count = mPressureSets.Count;
		for (int i < count)
		{
			for (int j = i + 1; j < count; j++)
			{
				let a = mPressureSets[i], b = mPressureSets[j];
				let set = new RegUnitSet(scope $"{a.mName}_with_{b.mName}");
				bool overlaps = false;
				int positionB = 0;
				for (let unit in a.mUnits)
				{
					while ((positionB < b.mUnits.Count) && (b.mUnits[positionB] < unit))
						set.mUnits.Add(b.mUnits[positionB++]);
					if ((positionB < b.mUnits.Count) && (b.mUnits[positionB] == unit))
					{
						overlaps = true;
						positionB++;
					}
					set.mUnits.Add(unit);
				}
				while (positionB < b.mUnits.Count)
					set.mUnits.Add(b.mUnits[positionB++]);
				if (overlaps && (FindPressureSet(set.mUnits) == null))
					mPressureSets.Add(set);
				else
					delete set;
			}
		}
		PrunePressureSets();

		for (let cls in mRegClasses)
		{
			let list = new List<int32>();
			mPressureSetLists.Add(list);
			if (!cls.mIsAllocatable)
				continue;
			let units = cls.BuildRegUnitSet(this, .. scope .());
			if (units.IsEmpty)
				continue;
			for (let set in mPressureSets)
			{
				if (set.Contains(units))
					list.Add((.)@set.Index);
			}
		}

		let setsOfUnit = scope List<List<int32>>();
		defer { ClearAndDeleteItems!(setsOfUnit); }
		for (int unit < mRegUnits.Count)
			setsOfUnit.Add(new .());
		for (let set in mPressureSets)
		{
			for (let unit in set.mUnits)
				setsOfUnit[unit].Add((.)@set.Index);
		}
		for (int unit < mNativeRegUnitCount)
		{
			let units = setsOfUnit[unit];
			int position = 0;
			for (; position < mPressureSetLists.Count; position++)
			{
				let list = mPressureSetLists[position];
				if (HasSameItems(list, units))
					break;
			}
			mRegUnits[unit].mPressureSetList = position;
			if (position == mPressureSetLists.Count)
			{
				let list = new List<int32>();
				list.AddRange(units);
				mPressureSetLists.Add(list);
			}
		}
	}

	void ComputeRegUnitLaneMasks()
	{
		for (let reg in mRegisters)
		{
			let masks = reg.mRegUnitLaneMasks;
			for (let unit in reg.mRegUnits)
				masks.Add(~(uint64)0);
			for (let (index, subReg) in reg.mSubRegs)
			{
				// The other sub-registers consist of these.
				if (!subReg.mSubRegs.IsEmpty)
					continue;
				int position = 0;
				for (let unit in reg.mRegUnits)
				{
					if (subReg.mRegUnits[unit])
						masks[position] &= index.mLaneMask;
					position++;
				}
			}
		}
	}
}
