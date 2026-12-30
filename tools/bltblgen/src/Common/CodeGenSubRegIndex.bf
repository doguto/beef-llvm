// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of CodeGenSubRegIndex in llvm/utils/TableGen/Common/CodeGenRegisters.cpp
using System;
using System.Collections;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// A map from sub-register indices, in the order of their numbers.
class SubRegIndexMap<T>
{
	public List<(CodeGenSubRegIndex key, T value)> mItems = new .() ~ delete _;

	int Find(CodeGenSubRegIndex key)
	{
		int low = 0, high = mItems.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (mItems[middle].key.mEnumValue < key.mEnumValue)
				low = middle + 1;
			else
				high = middle;
		}
		return low;
	}

	public bool TryGet(CodeGenSubRegIndex key, out T value)
	{
		let position = Find(key);
		if ((position < mItems.Count) && (mItems[position].key == key))
		{
			value = mItems[position].value;
			return true;
		}
		value = default;
		return false;
	}

	public bool Contains(CodeGenSubRegIndex key) => TryGet(key, ?);

	/// Adds an entry unless the key has one.
	public bool TryAdd(CodeGenSubRegIndex key, T value)
	{
		let position = Find(key);
		if ((position < mItems.Count) && (mItems[position].key == key))
			return false;
		mItems.Insert(position, (key, value));
		return true;
	}

	public bool IsEmpty => mItems.IsEmpty;
	public List<(CodeGenSubRegIndex key, T value)>.Enumerator GetEnumerator() => mItems.GetEnumerator();
}

/// One step in the translation of a lane mask: the lanes it applies to and by how many bits they rotate to the left.
struct MaskRolPair : this(uint64 mMask, uint8 mRotateLeft), IHashable
{
	public int GetHashCode() => (int)mMask;
}

/// A name for a part of registers, such as sub_8bit.
class CodeGenSubRegIndex
{
	/// Null for indices that are inferred.
	public Record mDef;
	public String mName = new .() ~ delete _;
	public String mNamespace = new .() ~ delete _;
	public SubRegRangeByHwMode mRange ~ delete _;
	/// Counts from 1.
	public int mEnumValue;
	/// The lanes that the index covers, one bit for each leaf index.
	public uint64 mLaneMask;
	public List<MaskRolPair> mLaneMaskTransform = new .() ~ delete _;
	/// The adjacent indices that this one consists of, if known.
	public List<CodeGenSubRegIndex> mConcatenationOf = new .() ~ delete _;
	/// Whether the sub-registers cover all registers that have this index.
	public bool mAllSuperRegsCovered = true;
	/// Whether the index only leads to artificial registers. No register classes are made for it then.
	public bool mIsArtificial = true;
	/// What this index followed by another one gives.
	public SubRegIndexMap<CodeGenSubRegIndex> mComposed = new .() ~ delete _;

	public this(Record def, int enumValue, CodeGenHwModes modes)
	{
		mDef = def;
		mName.Set(def.Name);
		mEnumValue = enumValue;
		if (def.GetValue("Namespace") != null)
			mNamespace.Set(def.GetString("Namespace"));
		if (let ranges = def.GetOptionalDef("SubRegRanges"))
			mRange = new .(ranges, modes);
		else
			mRange = new .();
		if (!mRange.HasDefault)
			mRange.TryAdd(0, .(def));
	}

	public this(StringView name, StringView nameSpace, int enumValue)
	{
		mName.Set(name);
		mNamespace.Set(nameSpace);
		mEnumValue = enumValue;
		mRange = new .(SubRegRange(SubRegRange.cUnknown, SubRegRange.cUnknown));
	}

	public void AppendQualifiedName(String strBuffer)
	{
		if (!mNamespace.IsEmpty)
			strBuffer.AppendF($"{mNamespace}::");
		strBuffer.Append(mName);
	}

	/// The index that this one followed by another makes, or null.
	public CodeGenSubRegIndex Compose(CodeGenSubRegIndex index)
	{
		mComposed.TryGet(index, let result);
		return result;
	}

	/// Notes that this index followed by a makes b. Returns a different earlier result, or null.
	public CodeGenSubRegIndex AddComposite(CodeGenSubRegIndex a, CodeGenSubRegIndex b, CodeGenHwModes modes)
	{
		let isNew = mComposed.TryAdd(a, b);
		// Indices that cover no contiguous bits have no range. For others it follows from the parts. The default mode is last.
		for (int i = 1; i <= modes.Count; i++)
		{
			let mode = i % modes.Count;
			let range = *mRange.GetPlace(mode), rangeA = *a.mRange.GetPlace(mode);
			let rangeB = b.mRange.GetPlace(mode);
			if ((range.mOffset != SubRegRange.cUnknown) && (rangeA.mOffset != SubRegRange.cUnknown) && (rangeB.mOffset == SubRegRange.cUnknown))
				*rangeB = .(rangeA.mSize, (.)(range.mOffset + rangeA.mOffset));
		}
		if (isNew)
			return null;
		let known = Compose(a);
		return (known == b) ? null : known;
	}

	/// Reads the fields ComposedOf and CoveringSubRegIndices.
	public void UpdateComponents(CodeGenRegBank bank)
	{
		if (mDef == null)
			return;
		let diag = mDef.mRecords.mDiag;
		let composedOf = mDef.GetListOfDefs("ComposedOf", .. scope .());
		if (!composedOf.IsEmpty)
		{
			if (composedOf.Count != 2)
				diag.Fatal(mDef, "ComposedOf must have exactly two entries");
			let a = bank.GetSubRegIndex(composedOf[0]), b = bank.GetSubRegIndex(composedOf[1]);
			if (a.AddComposite(b, this, bank.mModes) != null)
				diag.Fatal(mDef, "Ambiguous ComposedOf entries");
		}
		let parts = mDef.GetListOfDefs("CoveringSubRegIndices", .. scope .());
		if (!parts.IsEmpty)
		{
			if (parts.Count < 2)
				diag.Fatal(mDef, "CoveringSubRegIndices must have two or more entries");
			let indices = scope List<CodeGenSubRegIndex>();
			for (let part in parts)
				indices.Add(bank.GetSubRegIndex(part));
			SetConcatenationOf(indices);
		}
	}

	/// The lanes that this index covers: those of all indices it leads to.
	public uint64 ComputeLaneMask()
	{
		if (mLaneMask != 0)
			return mLaneMask;
		// Ends the recursion if there should be a cycle.
		mLaneMask = ~(uint64)0;
		uint64 mask = 0;
		for (let item in mComposed)
			mask |= item.value.ComputeLaneMask();
		mLaneMask = mask;
		return mask;
	}

	public void SetConcatenationOf(List<CodeGenSubRegIndex> parts)
	{
		if (mConcatenationOf.IsEmpty)
			mConcatenationOf.AddRange(parts);
	}

	/// Replaces the parts that have parts themselves.
	public void ComputeConcatTransitiveClosure()
	{
		for (int i = 0; i < mConcatenationOf.Count;)
		{
			let index = mConcatenationOf[i];
			index.ComputeConcatTransitiveClosure();
			if (index.mConcatenationOf.IsEmpty)
			{
				i++;
				continue;
			}
			mConcatenationOf.RemoveAt(i);
			for (let part in index.mConcatenationOf)
				mConcatenationOf.Insert(i++, part);
		}
	}
}
