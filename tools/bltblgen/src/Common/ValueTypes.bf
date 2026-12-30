// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of getValueType and getEnumName of llvm/utils/TableGen/Common/CodeGenTarget.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The machine value types, which upstream has as an enumeration generated from the same ValueTypes.td that every target includes.
class ValueTypes
{
	/// A type's number is the one it has in MVT::SimpleValueType; 0 is no type.
	List<Record> mTypes = new .() ~ delete _;
	Dictionary<StringView, int32> mNumbers = new .() ~ delete _;

	// Each kind has its scalars and its vectors.
	public TypeSet mIntegers;
	public TypeSet mFloats;
	public TypeSet mVectors;
	public TypeSet mScalableVectors;
	public TypeSet mCapabilities;
	/// The types that aren't just for TableGen.
	public TypeSet mNormal;
	struct Layout : this(int32 mElement, int32 mElementCount, int32 mSize, bool mHasScalableSize);
	List<Layout> mLayouts = new .() ~ delete _;

	// The types with a meaning of their own.
	public int32 mAny;
	public int32 mAnyInteger;
	public int32 mAnyFloat;
	public int32 mAnyVector;
	public int32 mAnyPointer;
	public int32 mPointer;
	public int32 mCapabilityPointer;
	public int32 mOther;
	public int32 mVoid;
	public int32 mGlue;
	public int32 mUntyped;
	public int32 mMetadata;

	public this(RecordKeeper records)
	{
		let defs = scope List<Record>();
		defs.AddRange(records.GetAllDerivedDefinitionsIfDefined("ValueType"));
		defs.Sort(scope (a, b) => a.mId <=> b.mId);
		mTypes.Add(null);
		mNumbers.Add("INVALID_SIMPLE_VALUE_TYPE", 0);
		for (let def in defs)
		{
			// Targets define further names for these types.
			if (mNumbers.TryAdd(def.GetString("LLVMName"), (.)mTypes.Count))
				mTypes.Add(def);
		}
		mLayouts.Add(default);
		for (int32 i = 1; i < mTypes.Count; i++)
		{
			let def = mTypes[i];
			mIntegers.Set(i, def.GetBit("isInteger"));
			mFloats.Set(i, def.GetBit("isFP"));
			mCapabilities.Set(i, def.GetBit("isCheriCapability"));
			mNormal.Set(i, def.GetBit("isNormalValueType"));
			let isVector = def.GetBit("isVector"), isScalable = def.GetBit("isScalable");
			mVectors.Set(i, isVector);
			mScalableVectors.Set(i, isVector && isScalable);
			let hasScalableSize = isScalable || def.GetBit("isRISCVVecTuple") || (GetName(i) == "aarch64svcount");
			mLayouts.Add(.(isVector ? GetNumber(def.GetDef("ElementType")) : 0, isVector ? (.)def.GetInt("nElem") : 0, (.)def.GetInt("Size"), hasScalableSize));
		}
		mAny = GetNumber("Any");
		mAnyInteger = GetNumber("iAny");
		mAnyFloat = GetNumber("fAny");
		mAnyVector = GetNumber("vAny");
		mAnyPointer = GetNumber("pAny");
		mPointer = GetNumber("iPTR");
		mCapabilityPointer = GetNumber("cPTR");
		mOther = GetNumber("Other");
		mVoid = GetNumber("isVoid");
		mGlue = GetNumber("Glue");
		mUntyped = GetNumber("Untyped");
		mMetadata = GetNumber("Metadata");
	}

	/// The type of the elements of a vector.
	public int32 GetElementType(int number) => mLayouts[number].mElement;
	/// The number of elements of a vector, or the least number for a scalable one.
	public int GetElementCount(int number) => mLayouts[number].mElementCount;
	/// A number that is the same for types with equally many elements. 0 for scalars.
	public int GetElementCountKey(int number) => mLayouts[number].mElementCount | (mScalableVectors[number] ? 0x100000000 : 0);
	/// A number that is the same for types of equal size.
	public int GetSizeKey(int number) => mLayouts[number].mSize | (mLayouts[number].mHasScalableSize ? 0x100000000 : 0);
	/// The size of the type or of its elements.
	public int GetScalarSize(int number) => mLayouts[mVectors[number] ? mLayouts[number].mElement : number].mSize;

	public int32 GetNumber(StringView name) => mNumbers.TryGetValue(name, let number) ? number : 0;

	/// The number of the type that a ValueType record stands for.
	public int32 GetNumber(Record type) => GetNumber(type.GetString("LLVMName"));

	/// The ValueType record with a number.
	public Record this[int number] => mTypes[number];

	public StringView GetName(int number) => (number == 0) ? "INVALID_SIMPLE_VALUE_TYPE" : mTypes[number].GetString("LLVMName");
	public int GetSize(int number) => mTypes[number].GetInt("Size");
}
