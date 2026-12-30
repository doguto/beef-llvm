// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of MachineValueTypeSet and TypeSetByHwMode of llvm/utils/TableGen/Common/CodeGenDAGPatterns.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace bltblgen;

/// A set of value types, given by their numbers.
struct TypeSet : IEnumerable<int32>
{
	const int cWordCount = 8;
	uint64[cWordCount] mWords;

	public this()
	{
		mWords = default;
	}

	public this(int type)
	{
		mWords = default;
		mWords[type / 64] = (uint64)1 << (type % 64);
	}

	public bool this[int type] => ((mWords[type / 64] >> (type % 64)) & 1) != 0;

	public void Set(int type, bool value = true) mut
	{
		let bit = (uint64)1 << (type % 64);
		if (value)
			mWords[type / 64] |= bit;
		else
			mWords[type / 64] &= ~bit;
	}

	/// Adds a type. Whether it was there already, as for upstream.
	public bool Insert(int type) mut
	{
		let wasThere = this[type];
		Set(type);
		return wasThere;
	}

	public int Count
	{
		get
		{
			int count = 0;
			for (int i < cWordCount)
				count += MathExtras.PopCount(mWords[i]);
			return count;
		}
	}

	public bool IsEmpty
	{
		get
		{
			uint64 all = 0;
			for (int i < cWordCount)
				all |= mWords[i];
			return all == 0;
		}
	}

	/// The type with the lowest number, or 0.
	public int32 First => FindFrom(0);

	int32 FindFrom(int start)
	{
		for (int i = start / 64; i < cWordCount; i++)
		{
			var word = mWords[i];
			if (i == start / 64)
				word &= uint64.MaxValue << (start % 64);
			if (word != 0)
				return (.)(i * 64 + MathExtras.CountTrailingZeros(word));
		}
		return 0;
	}

	/// Removes the types that are not in the other set. Whether there were any.
	public bool Keep(TypeSet types) mut => Remove(~types);

	/// Removes the types that are in the other set. Whether there were any.
	public bool Remove(TypeSet types) mut
	{
		uint64 removed = 0;
		for (int i < cWordCount)
		{
			removed |= mWords[i] & types.mWords[i];
			mWords[i] &= ~types.mWords[i];
		}
		return removed != 0;
	}

	public int GetHashCode()
	{
		uint64 hash = 0;
		for (int i < cWordCount)
			hash = (hash ^ mWords[i]) &* 0x9E3779B97F4A7C15 ^ (hash >> 29);
		return (.)(hash ^ (hash >> 32));
	}

	public static bool operator==(Self a, Self b)
	{
		uint64 difference = 0;
		for (int i < cWordCount)
			difference |= a.mWords[i] ^ b.mWords[i];
		return difference == 0;
	}

	public static Self operator&(Self a, Self b)
	{
		Self result = .();
		for (int i < cWordCount)
			result.mWords[i] = a.mWords[i] & b.mWords[i];
		return result;
	}

	public static Self operator|(Self a, Self b)
	{
		Self result = .();
		for (int i < cWordCount)
			result.mWords[i] = a.mWords[i] | b.mWords[i];
		return result;
	}

	public static Self operator~(Self a)
	{
		Self result = .();
		for (int i < cWordCount)
			result.mWords[i] = ~a.mWords[i];
		return result;
	}

	public Enumerator GetEnumerator() => .(this);

	public struct Enumerator : IEnumerator<int32>
	{
		TypeSet mSet;
		int mNext;

		public this(TypeSet set)
		{
			mSet = set;
			mNext = 1;
		}

		public Result<int32> GetNext() mut
		{
			if (mNext >= cWordCount * 64)
				return .Err;
			let type = mSet.FindFrom(mNext);
			if (type == 0)
				return .Err;
			mNext = type + 1;
			return type;
		}
	}

	public void AppendTo(String strBuffer, ValueTypes types)
	{
		strBuffer.Append('[');
		bool isFirst = true;
		for (let type in this)
		{
			if (!isFirst)
				strBuffer.Append(' ');
			isFirst = false;
			strBuffer.Append(types.GetName(type));
		}
		strBuffer.Append(']');
	}
}

/// The types that a value can still have in each hardware mode. It has no mode as long as nothing is known.
/// Those in trees come from a pool and must not change.
class TypeSetByHwMode : InfoByHwMode<TypeSet>
{
	public int mAddressSpace = -1;

	public bool IsEmpty => mItems.IsEmpty;

	public void Clear()
	{
		mItems.Clear();
		mAddressSpace = -1;
	}

	public void CopyFrom(TypeSetByHwMode other)
	{
		mItems.Clear();
		mItems.AddRange(other.mItems);
		mAddressSpace = other.mAddressSpace;
	}

	public void SetTo(int32 type)
	{
		Clear();
		mItems.Add((0, .(type)));
	}

	/// The types of a list, in the address space of the first one.
	public void SetTo(Span<ValueTypeByHwMode> types)
	{
		Clear();
		if (!types.IsEmpty)
			mAddressSpace = types[0].mAddressSpace;
		for (let type in types)
			Insert(type);
	}

	public void SetTo(ValueTypeByHwMode type)
	{
		var type;
		SetTo(Span<ValueTypeByHwMode>(&type, 1));
	}

	/// The set of a mode, which is added if there is none.
	public TypeSet* GetOrCreate(int mode)
	{
		TryAdd(mode, .());
		return GetPlace(mode);
	}

	void Insert(ValueTypeByHwMode type)
	{
		for (let item in type.mItems)
			GetOrCreate(item.mode).Set(item.value);
		// The default stands for all modes that the type does not mention.
		if (type.HasDefault)
		{
			for (var item in ref mItems)
			{
				if (!type.HasMode(item.mode))
					item.value.Set(type.mItems[0].value);
			}
		}
	}

	/// Whether at most one type is left in each mode.
	public bool IsConcrete(bool allowEmpty)
	{
		for (let item in mItems)
		{
			let count = item.value.Count;
			if ((count > 1) || (!allowEmpty && (count == 0)))
				return false;
		}
		return true;
	}

	/// The only types, for a concrete set. The caller owns the result.
	public ValueTypeByHwMode ToValueType(ValueTypes types)
	{
		let result = new ValueTypeByHwMode();
		result.mAddressSpace = mAddressSpace;
		for (let item in mItems)
			result.TryAdd(item.mode, item.value.IsEmpty ? types.mOther : item.value.First);
		return result;
	}

	/// Whether there is one type for all modes.
	public bool IsSingleType => IsSimple && (mItems[0].value.Count == 1);
	/// The only type for all modes.
	public int32 SingleType
	{
		get
		{
			Runtime.Assert(IsSingleType);
			return mItems[0].value.First;
		}
	}

	/// Whether some mode has a type.
	public bool IsPossible
	{
		get
		{
			for (let item in mItems)
			{
				if (!item.value.IsEmpty)
					return true;
			}
			return false;
		}
	}

	/// Makes the types of a mode those of all modes.
	public void MakeSimple(int mode)
	{
		let set = this[mode];
		mItems.Clear();
		mItems.Add((0, set));
	}

	/// Keeps only the types that the other set allows as well. Whether that changed the set.
	public bool Constrain(TypeSetByHwMode other, ValueTypes types)
	{
		bool changed = false;
		if (HasDefault)
		{
			for (let item in other.mItems)
				changed |= TryAdd(item.mode, mItems[0].value);
		}
		for (var item in ref mItems)
		{
			if (other.HasMode(item.mode) || other.HasDefault)
				changed |= Intersect(ref item.value, other[item.mode], types);
			else if (!item.value.IsEmpty)
			{
				item.value = .();
				changed = true;
			}
		}
		return changed;
	}

	/// Keeps only certain types.
	public bool Constrain(TypeSet allowed)
	{
		bool changed = false;
		for (var item in ref mItems)
			changed |= item.value.Keep(allowed);
		return changed;
	}

	/// Intersects two sets in which iPTR and cPTR stand for any scalar integer or capability.
	static bool Intersect(ref TypeSet result, TypeSet other, ValueTypes types)
	{
		let integers = (types.mIntegers & ~types.mVectors) | TypeSet(types.mPointer);
		let capabilities = types.mCapabilities | TypeSet(types.mCapabilityPointer);
		bool changed = IntersectPart(ref result, other, integers, types.mPointer);
		changed |= IntersectPart(ref result, other, capabilities, types.mCapabilityPointer);
		changed |= result.Keep(other | integers | capabilities);
		return changed;
	}

	/// Intersects the parts of two sets that have a wildcard.
	static bool IntersectPart(ref TypeSet result, TypeSet other, TypeSet part, int32 wildcard)
	{
		if (result[wildcard] == other[wildcard])
			return result.Keep(other | ~part);

		// The intersection of a wildcard with one type is that type. With several, it is the wildcard.
		if (other[wildcard])
		{
			if ((result & part & ~other).Count < 2)
				return false;
			result.Keep(other | ~part);
			result.Set(wildcard);
			return true;
		}
		let leftovers = other & part & ~result;
		let oldCount = result.Count;
		result.Keep(other | ~part);
		if (leftovers.Count < 2)
		{
			result = result | leftovers;
			return true;
		}
		result.Set(wildcard);
		return oldCount != result.Count;
	}

	/// Whether two sets mean the same. Modes that one of them does not mention have its default types.
	public bool IsEquivalentTo(TypeSetByHwMode other)
	{
		if (this === other)
			return true;
		if (HasDefault != other.HasDefault)
			return false;
		bool Covers(TypeSetByHwMode a, TypeSetByHwMode b)
		{
			for (let item in a.mItems)
			{
				let types = (b.HasDefault || b.HasMode(item.mode)) ? b[item.mode] : TypeSet();
				if (item.value != types)
					return false;
			}
			return true;
		}
		return Covers(this, other) && Covers(other, this);
	}

	/// The modes of either set, with the default last.
	public static void GetModes(TypeSetByHwMode a, TypeSetByHwMode b, List<int> modes)
	{
		for (let item in a.mItems)
			modes.Add(item.mode);
		for (let item in b.mItems)
		{
			if (!modes.Contains(item.mode))
				modes.Add(item.mode);
		}
		modes.Sort();
		if (!modes.IsEmpty && (modes[0] == 0))
		{
			modes.RemoveAt(0);
			modes.Add(0);
		}
	}

	public void AppendTo(String strBuffer, ValueTypes types)
	{
		strBuffer.Append('{');
		for (let item in mItems)
		{
			if (item.mode == 0)
				strBuffer.Append(" *:");
			else
				strBuffer.AppendF($" m{item.mode}:");
			item.value.AppendTo(strBuffer, types);
		}
		strBuffer.Append(mItems.IsEmpty ? "}" : " }");
	}
}

/// Owns one copy of each set, so that trees only have to refer to them.
class TypeSetPool
{
	struct Key : this(TypeSetByHwMode mSets), IHashable
	{
		public int GetHashCode()
		{
			int hash = mSets.mAddressSpace;
			for (let item in mSets.mItems)
				hash = (hash &* 31) ^ item.mode ^ item.value.GetHashCode();
			return hash;
		}

		public static bool operator==(Key a, Key b)
		{
			let first = a.mSets, second = b.mSets;
			if ((first.mAddressSpace != second.mAddressSpace) || (first.mItems.Count != second.mItems.Count))
				return false;
			for (int i < first.mItems.Count)
			{
				if ((first.mItems[i].mode != second.mItems[i].mode) || (first.mItems[i].value != second.mItems[i].value))
					return false;
			}
			return true;
		}
	}

	HashSet<Key> mSets = new .() ~ { for (let key in _) delete key.mSets; delete _; };
	/// The set for values about which nothing is known.
	public readonly TypeSetByHwMode mUnknown;

	public this()
	{
		mUnknown = Get(scope .());
	}

	public TypeSetByHwMode Get(TypeSetByHwMode sets)
	{
		if (mSets.TryAdd(.(sets), let entry))
		{
			let copy = new TypeSetByHwMode();
			copy.CopyFrom(sets);
			entry.mSets = copy;
		}
		return entry.mSets;
	}
}
