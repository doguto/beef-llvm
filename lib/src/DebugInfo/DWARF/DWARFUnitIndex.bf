// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFUnitIndex.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// The kinds of sections in packages of split DWARF. The numbers are those of version 5; the others are extensions.
enum DWARFSectionKind
{
	case Unknown = 0;
	case Info = 1;
	case ExtTypes = 2;
	case Abbrev = 3;
	case Line = 4;
	case LocLists = 5;
	case StrOffsets = 6;
	case Macro = 7;
	case RngLists = 8;
	case ExtLoc = 9;
	case ExtMacinfo = 10;

	/// The kind for a number in an index.
	public static Self FromFile(uint32 value, uint32 version)
	{
		if (version == 5)
			return ((value >= 1) && (value <= 8) && (value != 2)) ? (Self)value : .Unknown;
		switch (value)
		{
		case 1, 2, 3, 4, 6: return (Self)value;
		case 5: return .ExtLoc;
		case 7: return .ExtMacinfo;
		case 8: return .Macro;
		default: return .Unknown;
		}
	}

	public StringView Header
	{
		get
		{
			switch (this)
			{
			case .Info: return "INFO";
			case .ExtTypes: return "TYPES";
			case .Abbrev: return "ABBREV";
			case .Line: return "LINE";
			case .LocLists: return "LOCLISTS";
			case .StrOffsets: return "STR_OFFSETS";
			case .Macro: return "MACRO";
			case .RngLists: return "RNGLISTS";
			case .ExtLoc: return "LOC";
			case .ExtMacinfo: return "MACINFO";
			case .Unknown: return "";
			}
		}
	}

	public bool IsUnits => (this == .Info) || (this == .ExtTypes);
}

/// The sections .debug_cu_index and .debug_tu_index: where the units of a package are.
class DWARFUnitIndex
{
	public struct Contribution : this(uint64 mOffset, uint64 mLength)
	{
	}

	public class Entry
	{
		public DWARFUnitIndex mIndex;
		public uint64 mSignature;
		/// By column. Entries for the same row share them.
		public Span<Contribution> mContributions;

		public bool Find(DWARFSectionKind kind, out Contribution found)
		{
			for (int i < mIndex.mColumns.Count)
			{
				if (mIndex.mColumns[i] == kind)
				{
					found = mContributions[i];
					return true;
				}
			}
			found = default;
			return false;
		}

		public ref Contribution Unit => ref mContributions[mIndex.mInfoColumn];
	}

	DWARFSectionKind mInfoKind;
	int mInfoColumn = -1;
	public uint32 mVersion, mNumColumns, mNumUnits, mNumBuckets;
	public List<DWARFSectionKind> mColumns = new .() ~ delete _;
	List<uint32> mRawColumns = new .() ~ delete _;
	/// Null for the free places of the hash table.
	public List<Entry> mRows = new .() ~ DeleteContainerAndItems!(_);
	List<Contribution> mStorage = new .() ~ delete _;
	List<Entry> mByOffset ~ delete _;

	public this(DWARFSectionKind infoKind)
	{
		mInfoKind = infoKind;
	}

	public bool IsValid => mNumBuckets != 0;

	public bool Parse(DataExtractor data)
	{
		if (DoParse(data))
			return true;
		mNumBuckets = 0;
		mColumns.Clear();
		ClearAndDeleteItems!(mRows);
		return false;
	}

	bool DoParse(DataExtractor data)
	{
		uint64 offset = 0;
		if (!data.IsValidRange(offset, 16))
			return false;
		mVersion = data.U32(ref offset);
		if (mVersion != 2)
		{
			offset = 0;
			mVersion = data.U16(ref offset);
			if (mVersion != 5)
				return false;
			offset += 2;
			mInfoKind = .Info;
		}
		mNumColumns = data.U32(ref offset);
		mNumUnits = data.U32(ref offset);
		mNumBuckets = data.U32(ref offset);
		// With 32 bits, as in the upstream code. What does not fit is read as zeros there; it is a failure here.
		let size = mNumBuckets &* 12 &+ (mNumUnits &* 2 &+ 1) &* 4 &* mNumColumns;
		if (!data.IsValidRange(offset, size) || ((uint64)mNumBuckets * 12 + (uint64)mNumColumns * 4 > data.Size)
			|| ((mNumColumns != 0) && ((uint64)mNumUnits > data.Size / 8 / mNumColumns)))
			return false;

		for (int i < mNumBuckets)
			mRows.Add(new .() { mSignature = data.U64(ref offset) });
		mStorage.Resize((int)mNumUnits * (int)mNumColumns);
		let isUsed = scope bool[(int)mNumUnits];
		for (let row in mRows)
		{
			let index = data.U32(ref offset);
			if (index == 0)
				continue;
			if (index > mNumUnits)
				return false;
			isUsed[index - 1] = true;
			row.mIndex = this;
			Span<Contribution> all = mStorage;
			row.mContributions = all.Slice((int)(index - 1) * mNumColumns, mNumColumns);
		}
		for (int i < mNumColumns)
		{
			let raw = data.U32(ref offset);
			mRawColumns.Add(raw);
			mColumns.Add(DWARFSectionKind.FromFile(raw, mVersion));
			if (mColumns.Back == mInfoKind)
			{
				if (mInfoColumn != -1)
					return false;
				mInfoColumn = i;
			}
		}
		if (mInfoColumn == -1)
			return false;
		for (var cell in ref mStorage)
			cell.mOffset = data.U32(ref offset);
		for (var cell in ref mStorage)
			cell.mLength = data.U32(ref offset);
		// Units without a row make the upstream code write to nowhere.
		for (let used in isUsed)
		{
			if (!used)
				return false;
		}
		return true;
	}

	public void Dump(OutStream stream)
	{
		if (!IsValid)
			return;
		stream.F("version = {}, units = {}, slots = {}\n\n", mVersion, mNumUnits, mNumBuckets);
		stream.Write("Index Signature         ");
		for (int i < mColumns.Count)
		{
			let name = mColumns[i].Header;
			if (!name.IsEmpty)
				stream.Write(' ').Left(name, (mColumns[i] == .Info) ? 40 : 24);
			else
				stream.Write(" Unknown: ").Left(scope String()..AppendF("{}", mRawColumns[i]), 15);
		}
		stream.Write("\n----- ------------------");
		for (let kind in mColumns)
			stream.Write(kind.IsUnits ? " ----------------------------------------" : " ------------------------");
		stream.Write('\n');
		for (int i < mRows.Count)
		{
			let row = mRows[i];
			if (row.mIndex == null)
				continue;
			stream.DecRight((.)i + 1, 5).Write(' ').Hex(row.mSignature, 18).Write(' ');
			for (int column < mColumns.Count)
			{
				let cell = row.mContributions[column];
				if (mColumns[column].IsUnits)
					stream.Write('[').Hex(cell.mOffset, 18).Write(", ").Hex(cell.mOffset + cell.mLength, 18).Write(") ");
				else
					stream.Write('[').Hex((uint32)cell.mOffset, 10).Write(", ").Hex((uint32)(cell.mOffset + cell.mLength), 10).Write(") ");
			}
			stream.Write('\n');
		}
	}

	/// The entry of the unit that has an offset in it.
	public Entry FindOffset(uint64 offset)
	{
		if (mByOffset == null)
		{
			mByOffset = new .();
			for (let row in mRows)
			{
				if (row.mIndex != null)
					mByOffset.Add(row);
			}
			StableSort.Sort(mByOffset, scope (a, b) => a.Unit.mOffset <=> b.Unit.mOffset);
		}
		int low = 0;
		int high = mByOffset.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (mByOffset[middle].Unit.mOffset <= offset)
				low = middle + 1;
			else
				high = middle;
		}
		if (low == 0)
			return null;
		let entry = mByOffset[low - 1];
		return (entry.Unit.mOffset + entry.Unit.mLength <= offset) ? null : entry;
	}

	public Entry FindHash(uint64 signature)
	{
		if (!IsValid)
			return null;
		let mask = (uint64)mNumBuckets - 1;
		var place = signature & mask;
		let step = ((signature >> 32) & mask) | 1;
		// A full table would never end the search of the upstream code.
		for (int count < mRows.Count)
		{
			let row = mRows[(int)place];
			if (row.mIndex == null)
				return null;
			if (row.mSignature == signature)
				return row;
			place = (place + step) & mask;
		}
		return null;
	}
}
