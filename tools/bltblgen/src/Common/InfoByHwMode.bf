// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/InfoByHwMode.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// A property that can differ between hardware modes. Modes without a value of their own have the value of the default mode.
class InfoByHwMode<T>
{
	/// The values, in the order of the modes.
	public List<(int mode, T value)> mItems = new .(1) ~ delete _;

	public this()
	{
	}

	public this(T value)
	{
		mItems.Add((0, value));
	}

	/// Reads the objects of a HwModeSelect record.
	protected void Select(Record rec, CodeGenHwModes modes, StringView what, delegate T(Record object) convert)
	{
		for (let item in modes.GetSelect(rec))
		{
			if (!TryAdd(item.mode, convert(item.object)))
				rec.mRecords.mDiag.Fatal(rec, scope $"duplicate {what} entry for HwMode {modes.GetName(item.mode)}: {item.object.Name}");
		}
	}

	/// Sets the value of a mode that has none yet.
	public bool TryAdd(int mode, T value)
	{
		int position = 0;
		while ((position < mItems.Count) && (mItems[position].mode < mode))
			position++;
		if ((position < mItems.Count) && (mItems[position].mode == mode))
			return false;
		mItems.Insert(position, (mode, value));
		return true;
	}

	public bool HasMode(int mode)
	{
		for (let item in mItems)
		{
			if (item.mode == mode)
				return true;
		}
		return false;
	}

	public bool HasDefault => !mItems.IsEmpty && (mItems[0].mode == 0);
	/// Whether the value is the same in all modes.
	public bool IsSimple => (mItems.Count == 1) && HasDefault;

	public T this[int mode]
	{
		get
		{
			for (let item in mItems)
			{
				if (item.mode == mode)
					return item.value;
			}
			return mItems[0].value;
		}
	}

	/// Gives a mode its own copy of the default value if it has none, and returns the place of its value.
	public T* GetPlace(int mode)
	{
		for (int i < mItems.Count)
		{
			let item = &mItems[i];
			if (item.mode == mode)
				return &item.value;
		}
		TryAdd(mode, mItems[0].value);
		return GetPlace(mode);
	}
}

class ValueTypeByHwMode : InfoByHwMode<int32>
{
	/// The address space of a PtrValueType, or -1.
	public int mAddressSpace = -1;

	public this()
	{
	}

	public this(int32 type) : base(type)
	{
	}

	/// The type of a ValueType record.
	public this(Record rec, CodeGenHwModes modes, ValueTypes types)
	{
		if (rec.IsSubClassOf("HwModeSelect"))
			Select(rec, modes, "ValueType", scope (object) => types.GetNumber(object));
		else
			TryAdd(0, types.GetNumber(rec));
		if (rec.IsSubClassOf("PtrValueType"))
			mAddressSpace = rec.GetInt("AddrSpace");
	}

	public int CompareTo(ValueTypeByHwMode other)
	{
		for (int i < Math.Min(mItems.Count, other.mItems.Count))
		{
			let a = mItems[i], b = other.mItems[i];
			if (a.mode != b.mode)
				return a.mode <=> b.mode;
			if (a.value != b.value)
				return a.value <=> b.value;
		}
		return mItems.Count <=> other.mItems.Count;
	}

	public void AppendTo(String strBuffer, ValueTypes types)
	{
		if (IsSimple)
		{
			strBuffer.Append(types.GetName(mItems[0].value));
			return;
		}
		strBuffer.Append('{');
		for (let item in mItems)
		{
			strBuffer.Append((@item.Index > 0) ? ",(" : "(");
			if (item.mode == 0)
				strBuffer.Append('*');
			else
				strBuffer.AppendF($"m{item.mode}");
			strBuffer.AppendF($":{types.GetName(item.value)})");
		}
		strBuffer.Append('}');
	}
}

/// How large the registers of a class are, in bits.
struct RegSizeInfo
{
	public int32 mRegSize;
	public int32 mSpillSize;
	public int32 mSpillAlignment;

	public this(int64 regSize, int64 spillSize, int64 spillAlignment)
	{
		mRegSize = (.)regSize;
		mSpillSize = (.)spillSize;
		mSpillAlignment = (.)spillAlignment;
	}

	public this(Record rec) : this(rec.GetInt("RegSize"), rec.GetInt("SpillSize"), rec.GetInt("SpillAlignment"))
	{
	}

	public int CompareTo(RegSizeInfo other)
	{
		if (mRegSize != other.mRegSize)
			return mRegSize <=> other.mRegSize;
		if (mSpillSize != other.mSpillSize)
			return mSpillSize <=> other.mSpillSize;
		return mSpillAlignment <=> other.mSpillAlignment;
	}

	public bool IsSubClassOf(RegSizeInfo other)
	{
		return (mRegSize <= other.mRegSize) && (mSpillAlignment != 0) && (other.mSpillAlignment % mSpillAlignment == 0) &&
			(mSpillSize <= other.mSpillSize);
	}
}

class RegSizeInfoByHwMode : InfoByHwMode<RegSizeInfo>
{
	public this()
	{
	}

	public this(Record rec, CodeGenHwModes modes)
	{
		Select(rec, modes, "RegInfo", scope (object) => RegSizeInfo(object));
	}

	// Upstream compares the values in the first mode of the left side only.

	public int CompareTo(RegSizeInfoByHwMode other) => mItems[0].value.CompareTo(other[mItems[0].mode]);
	public bool IsSubClassOf(RegSizeInfoByHwMode other) => mItems[0].value.IsSubClassOf(other[mItems[0].mode]);

	public bool HasStricterSpillThan(RegSizeInfoByHwMode other)
	{
		let a = mItems[0].value, b = other[mItems[0].mode];
		return (a.mSpillSize != b.mSpillSize) ? (a.mSpillSize > b.mSpillSize) : (a.mSpillAlignment > b.mSpillAlignment);
	}
}

/// Which bits of a register a sub-register covers.
struct SubRegRange : this(uint16 mSize, uint16 mOffset)
{
	public const uint16 cUnknown = 0xFFFF;

	public this(Record rec) : this((.)rec.GetInt("Size"), (.)rec.GetInt("Offset"))
	{
	}
}

class SubRegRangeByHwMode : InfoByHwMode<SubRegRange>
{
	public this()
	{
	}

	public this(SubRegRange range) : base(range)
	{
	}

	public this(Record rec, CodeGenHwModes modes)
	{
		Select(rec, modes, "SubRegRange", scope (object) => SubRegRange(object));
	}
}
