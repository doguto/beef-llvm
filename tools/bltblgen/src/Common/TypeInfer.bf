// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of TypeInfer of llvm/utils/TableGen/Common/CodeGenDAGPatterns.cpp
using System;
using System.Collections;

namespace bltblgen;

/// Narrows down the types of values. The functions return whether anything has changed, and do nothing after an error in the pattern.
class TypeInfer
{
	public ValueTypes mTypes;
	public TypeSetPool mPool = new .() ~ delete _;
	/// The types that registers of the target can have in any mode.
	TypeSet mLegal;
	Dictionary<TypeSetByHwMode, TypeSetByHwMode> mExpanded = new .() ~ delete _;

	public this(ValueTypes types)
	{
		mTypes = types;
	}

	public void SetLegalTypes(TypeSetByHwMode types)
	{
		for (let item in types.mItems)
			mLegal = mLegal | item.value;
	}

	/// Replaces a set in a tree by the changed one.
	void Finish(TreePattern pattern, ref TypeSetByHwMode place, TypeSetByHwMode value)
	{
		Validate(pattern, value);
		place = mPool.Get(value);
	}

	/// Stops if there is no type left for a value.
	static void Validate(TreePattern pattern, TypeSetByHwMode types)
	{
		if (!pattern.mIsValidating || types.IsEmpty || types.IsPossible)
			return;
		let rec = pattern.mRecord;
		rec.mRecords.mDiag.Fatal(rec.mLocs, scope $"Type set is empty for each HW mode in '{rec.Name}'");
	}

	/// Keeps the types of a value that another set allows.
	public bool Merge(TreePattern pattern, ref TypeSetByHwMode place, TypeSetByHwMode types)
	{
		if (types.IsEmpty || place.IsEquivalentTo(types) || pattern.mHasError)
			return false;
		if (place.IsEmpty)
		{
			Finish(pattern, ref place, types);
			return true;
		}
		let result = scope TypeSetByHwMode();
		result.CopyFrom(place);
		let changed = result.Constrain(types, mTypes);
		Finish(pattern, ref place, result);
		return changed;
	}

	/// Leaves at most one type for each mode.
	public bool ForceArbitrary(TreePattern pattern, ref TypeSetByHwMode place)
	{
		if (pattern.mHasError)
			return false;
		let result = scope TypeSetByHwMode();
		result.CopyFrom(place);
		bool changed = false;
		for (var item in ref result.mItems)
		{
			if (item.value.Count <= 1)
				continue;
			item.value = .(item.value.First);
			changed = true;
		}
		Finish(pattern, ref place, result);
		return changed;
	}

	/// Allows only certain types.
	bool Enforce(TypeSetByHwMode types, TypeSet allowed)
	{
		if (!types.IsEmpty)
			return types.Constrain(allowed);
		*types.GetOrCreate(0) = mLegal & allowed;
		return true;
	}

	bool Enforce(TreePattern pattern, ref TypeSetByHwMode place, TypeSet allowed)
	{
		if (pattern.mHasError)
			return false;
		let result = scope TypeSetByHwMode();
		result.CopyFrom(place);
		let changed = Enforce(result, allowed);
		Finish(pattern, ref place, result);
		return changed;
	}

	TypeSet IntegersAndPointer => mTypes.mIntegers | TypeSet(mTypes.mPointer);

	public bool EnforceInteger(TreePattern pattern, ref TypeSetByHwMode place) => Enforce(pattern, ref place, IntegersAndPointer);
	public bool EnforceFloat(TreePattern pattern, ref TypeSetByHwMode place) => Enforce(pattern, ref place, mTypes.mFloats);
	public bool EnforceVector(TreePattern pattern, ref TypeSetByHwMode place) => Enforce(pattern, ref place, mTypes.mVectors);

	/// Allows all legal types if nothing is known yet.
	bool EnforceAny(TypeSetByHwMode types)
	{
		if (!types.IsEmpty)
			return false;
		*types.GetOrCreate(0) = mLegal;
		return true;
	}

	/// Changes the types of two values together, mode by mode.
	bool EnforceBoth(TreePattern pattern, ref TypeSetByHwMode first, ref TypeSetByHwMode second, delegate void(TypeSetByHwMode a, TypeSetByHwMode b, ref bool changed) prepare, delegate bool(ref TypeSet a, ref TypeSet b, ref bool changed) enforce)
	{
		if (pattern.mHasError)
			return false;
		bool changed = false;
		let a = scope TypeSetByHwMode(), b = scope TypeSetByHwMode();
		a.CopyFrom(first);
		b.CopyFrom(second);
		prepare(a, b, ref changed);
		for (let mode in TypeSetByHwMode.GetModes(a, b, .. scope .()))
		{
			if (!enforce(ref *a.GetPlace(mode), ref *b.GetPlace(mode), ref changed))
				break;
		}
		Finish(pattern, ref first, a);
		Finish(pattern, ref second, b);
		return changed;
	}

	/// Orders types by the size of their elements and then by their whole size.
	int CompareSizes(int32 a, int32 b)
	{
		let first = mTypes.GetScalarSize(a), second = mTypes.GetScalarSize(b);
		return (first != second) ? (first <=> second) : (mTypes.GetSize(a) <=> mTypes.GetSize(b));
	}

	/// The smallest or the largest type of a set. Scalable vectors count as larger than others. 0 if the set is empty.
	int32 FindExtreme(TypeSet types, bool isLargest)
	{
		int32 best = 0;
		for (let type in types)
		{
			if (best != 0)
			{
				var order = mTypes.mScalableVectors[type] <=> mTypes.mScalableVectors[best];
				if (order == 0)
					order = CompareSizes(type, best);
				if (isLargest ? (order <= 0) : (order >= 0))
					continue;
			}
			best = type;
		}
		return best;
	}

	/// The types of a set that are of the same kind as a type and not larger, or not smaller.
	TypeSet GetComparable(TypeSet types, int32 type, bool isLarger)
	{
		TypeSet result = .();
		if (type == 0)
			return result;
		for (let other in types)
		{
			if ((mTypes.mVectors[other] != mTypes.mVectors[type]) || (mTypes.mScalableVectors[other] != mTypes.mScalableVectors[type]))
				continue;
			let order = CompareSizes(other, type);
			if (isLarger ? (order >= 0) : (order <= 0))
				result.Set(other);
		}
		return result;
	}

	/// Makes sure that there is a larger type for each type of the small value.
	/// isSmallFixed says that the small one is made anew for each call, so that a change to it does not count when no large type is left.
	public bool EnforceSmallerThan(TreePattern pattern, ref TypeSetByHwMode small, ref TypeSetByHwMode big, bool isSmallFixed = false)
	{
		bool isIncompatible = false;
		var result = EnforceBoth(pattern, ref small, ref big, scope (a, b, changed) =>
			{
				changed |= EnforceAny(a);
				changed |= EnforceAny(b);
			},
			scope [&] (s, b, changed) =>
			{
				let integers = IntegersAndPointer, floats = mTypes.mFloats, vectors = mTypes.mVectors;
				if (!(s & integers).IsEmpty && !(b & integers).IsEmpty)
				{
					changed |= s.Keep(integers);
					changed |= b.Keep(integers);
				}
				else if (!(s & floats).IsEmpty && !(b & floats).IsEmpty)
				{
					changed |= s.Keep(floats);
					changed |= b.Keep(floats);
				}
				else if (isSmallFixed && b.IsEmpty)
					s = .();
				else if (s.IsEmpty || b.IsEmpty)
				{
					changed = !s.IsEmpty || !b.IsEmpty;
					s = .();
					b = .();
				}
				else
				{
					isIncompatible = true;
					return false;
				}
				if ((s & vectors).IsEmpty || (b & vectors).IsEmpty)
				{
					changed |= s.Remove(vectors);
					changed |= b.Remove(vectors);
				}
				return true;
			});
		if (isIncompatible)
		{
			pattern.Error("Incompatible types");
			return result;
		}
		result |= EnforceBoth(pattern, ref small, ref big, scope (a, b, changed) => {}, scope (s, b, changed) =>
			{
				for (let isVector in bool[2](false, true))
				{
					let kind = isVector ? mTypes.mVectors : ~mTypes.mVectors;
					changed |= b.Remove(GetComparable(b, FindExtreme(s & kind, false), false));
					changed |= s.Remove(GetComparable(s, FindExtreme(b & kind, true), true));
				}
				return true;
			});
		return result;
	}

	/// Makes sure that one value is a vector and the other one an element of it.
	public bool EnforceElementType(TreePattern pattern, ref TypeSetByHwMode vector, ref TypeSetByHwMode element)
	{
		return EnforceBoth(pattern, ref vector, ref element, scope (v, e, changed) =>
			{
				if (v.IsEmpty)
					changed |= Enforce(v, mTypes.mVectors);
				if (e.IsEmpty)
					changed |= Enforce(e, ~mTypes.mVectors);
			},
			scope (v, e, changed) =>
			{
				changed |= v.Keep(mTypes.mVectors);
				changed |= e.Remove(mTypes.mVectors);
				TypeSet elements = .(), unmatched = .();
				for (let type in v)
				{
					let elementType = mTypes.GetElementType(type);
					elements.Set(elementType);
					if (!e[elementType])
						unmatched.Set(type);
				}
				changed |= v.Remove(unmatched);
				changed |= e.Keep(elements);
				return true;
			});
	}

	public bool EnforceElementType(TreePattern pattern, ref TypeSetByHwMode vector, ValueTypeByHwMode element)
	{
		let types = scope TypeSetByHwMode();
		types.SetTo(element);
		var shared = types;
		return EnforceElementType(pattern, ref vector, ref shared);
	}

	/// Makes sure that both values are vectors with the same elements, and that one has fewer of them.
	public bool EnforceSubVector(TreePattern pattern, ref TypeSetByHwMode vector, ref TypeSetByHwMode part)
	{
		bool IsPart(int32 a, int32 b)
		{
			return mTypes.mVectors[a] && mTypes.mVectors[b] && (mTypes.mScalableVectors[a] == mTypes.mScalableVectors[b]) &&
				(mTypes.GetElementType(a) == mTypes.GetElementType(b)) && (mTypes.GetElementCount(a) < mTypes.GetElementCount(b));
		}
		return EnforceBoth(pattern, ref vector, ref part, scope (v, s, changed) =>
			{
				if (v.IsEmpty)
					changed |= Enforce(v, mTypes.mVectors);
				if (s.IsEmpty)
					changed |= Enforce(s, mTypes.mVectors);
			},
			scope (v, s, changed) =>
			{
				changed |= s.Keep(mTypes.mVectors);
				TypeSet parts = .(), wholes = .();
				for (let small in s)
				{
					for (let big in v)
					{
						if (IsPart(small, big))
						{
							parts.Set(small);
							wholes.Set(big);
						}
					}
				}
				changed |= s.Keep(parts);
				changed |= v.Keep(wholes);
				return true;
			});
	}

	/// Makes sure that for each type of a value there is one of the other value with the same key.
	bool EnforceSameKey(TreePattern pattern, ref TypeSetByHwMode first, ref TypeSetByHwMode second, function int(ValueTypes types, int32 type) getKey)
	{
		return EnforceBoth(pattern, ref first, ref second, scope (a, b, changed) =>
			{
				changed |= EnforceAny(a);
				changed |= EnforceAny(b);
			},
			scope (a, b, changed) =>
			{
				TypeSet matchedA = .(), matchedB = .();
				for (let type in a)
				{
					let key = getKey(mTypes, type);
					for (let other in b)
					{
						if (getKey(mTypes, other) == key)
						{
							matchedA.Set(type);
							matchedB.Set(other);
						}
					}
				}
				changed |= a.Keep(matchedA);
				changed |= b.Keep(matchedB);
				return true;
			});
	}

	/// Makes sure that both values have equally many elements, or that both are scalars.
	public bool EnforceSameElementCount(TreePattern pattern, ref TypeSetByHwMode first, ref TypeSetByHwMode second)
	{
		return EnforceSameKey(pattern, ref first, ref second, (types, type) => types.GetElementCountKey(type));
	}

	public bool EnforceSameSize(TreePattern pattern, ref TypeSetByHwMode first, ref TypeSetByHwMode second)
	{
		return EnforceSameKey(pattern, ref first, ref second, (types, type) => types.GetSizeKey(type));
	}

	/// Replaces types like iAny by the legal types that they stand for. The sets are those of the pool.
	public TypeSetByHwMode Expand(TreePattern pattern, TypeSetByHwMode types)
	{
		if (!mExpanded.TryGetValue(types, var expanded))
		{
			let copy = scope TypeSetByHwMode();
			copy.CopyFrom(types);
			for (var item in ref copy.mItems)
				item.value = Expand(item.value);
			expanded = mPool.Get(copy);
			mExpanded.Add(types, expanded);
		}
		Validate(pattern, expanded);
		return expanded;
	}

	TypeSet Expand(TypeSet types)
	{
		var types;
		// Only one of them is replaced.
		if (types[mTypes.mAnyPointer])
		{
			types.Set(mTypes.mAnyPointer, false);
			types.Set(mTypes.mPointer);
			if (!(mLegal & mTypes.mCapabilities).IsEmpty)
				types.Set(mTypes.mCapabilityPointer);
			return types;
		}
		bool Replace(int32 overload, TypeSet replacement)
		{
			if (!types[overload])
				return false;
			types.Set(overload, false);
			types |= mLegal & replacement;
			return true;
		}
		if (!Replace(mTypes.mAnyInteger, mTypes.mIntegers) && !Replace(mTypes.mAnyFloat, mTypes.mFloats) && !Replace(mTypes.mAnyVector, mTypes.mVectors))
			Replace(mTypes.mAny, mTypes.mNormal);
		return types;
	}
}
