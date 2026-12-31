// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFListTable.cpp, llvm/include/llvm/DebugInfo/DWARF/DWARFListTable.h,
// llvm/lib/DebugInfo/DWARF/DWARFDebugRnglists.cpp, llvm/lib/DebugInfo/DWARF/DWARFDebugRangeList.cpp
// and llvm/lib/DebugInfo/DWARF/DWARFAddressRange.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// The addresses from low to high, without the latter.
struct DWARFAddressRange
{
	public uint64 mLow, mHigh, mSection;

	public this(uint64 low, uint64 high, uint64 section = SectionedAddress.cNoSection)
	{
		mLow = low;
		mHigh = high;
		mSection = section;
	}

	public bool IsValid => mLow <= mHigh;

	public bool Intersects(DWARFAddressRange other)
	{
		if ((mSection != other.mSection) || (mLow == mHigh) || (other.mLow == other.mHigh))
			return false;
		return (mLow < other.mHigh) && (other.mLow < mHigh);
	}

	/// The object is for the name of the section, which is left out without it.
	public void Dump(OutStream stream, int addressSize, DIDumpOptions options, DWARFObject object = null)
	{
		stream.Write(options.mRawContents ? ' ' : '[');
		DWARFFormValue.DumpAddress(stream, addressSize, mLow);
		stream.Write(", ");
		DWARFFormValue.DumpAddress(stream, addressSize, mHigh);
		if (!options.mRawContents)
			stream.Write(')');
		if (object != null)
			object.DumpAddressSection(stream, options, mSection);
	}
}

/// The header of a table in .debug_rnglists or .debug_loclists.
struct DWARFListTableHeader
{
	readonly StringView mSectionName, mListType;
	public uint64 mOffset, mLength;
	public bool mIs64;
	public uint16 mVersion;
	public uint8 mAddrSize, mSegSize;
	public uint32 mOffsetCount;

	public this(StringView sectionName, StringView listType)
	{
		this = default;
		mSectionName = sectionName;
		mListType = listType;
	}

	/// With the length, but not the offsets.
	public static uint64 HeaderSize(bool is64) => is64 ? 20 : 12;

	/// The size of the table with the field for the length, or zero.
	public uint64 FullLength => (mLength == 0) ? 0 : (mLength + (mIs64 ? 12 : 4));

	public static uint64 OffsetEntry(DataExtractor data, uint64 tableOffset, bool is64, uint32 index)
	{
		let size = is64 ? 8 : 4;
		var offset = tableOffset + (uint32)(index &* (uint32)size);
		return data.Unsigned(ref offset, size);
	}

	public Result<void, StringView> Extract(DWARFContext context, DWARFDataExtractor data, ref uint64 offset) mut
	{
		mOffset = offset;
		var c = DataExtractor.Cursor(offset);
		mLength = data.InitialLength(ref c, out mIs64);
		offset = c.mOffset;
		if (c.HasFailed)
			return .Err(context.Text("parsing {} table at offset 0x{1:x}: {2}", mSectionName, mOffset, c.mError));
		let fullLength = mLength &+ (mIs64 ? 12 : 4);
		if (fullLength < HeaderSize(mIs64))
			return .Err(context.Text("{} table at offset 0x{1:x} has too small length (0x{2:x}) to contain a complete header", mSectionName, mOffset, fullLength));
		if (!data.IsValidRange(mOffset, fullLength))
			return .Err(context.Text("section is not large enough to contain a {} table of length 0x{1:x} at offset 0x{2:x}", mSectionName, fullLength, mOffset));
		mVersion = data.U16(ref offset);
		mAddrSize = data.U8(ref offset);
		mSegSize = data.U8(ref offset);
		mOffsetCount = data.U32(ref offset);
		if (mVersion != 5)
			return .Err(context.Text("unrecognised {} table version {} in table at offset 0x{2:x}", mSectionName, mVersion, mOffset));
		if (!DWARFContext.IsAddressSizeSupported(mAddrSize))
			return .Err(context.AddressSizeError(mAddrSize, "{} table at offset 0x{1:x}", mSectionName, mOffset));
		if (mSegSize != 0)
			return .Err(context.Text("{} table at offset 0x{1:x} has unsupported segment selector size {2}", mSectionName, mOffset, mSegSize));
		// The size of the offsets has 32 bits in the upstream code.
		let offsetsSize = mOffsetCount &* (mIs64 ? 8U : 4U);
		if (mOffset + fullLength < mOffset + HeaderSize(mIs64) + offsetsSize)
			return .Err(context.Text("{} table at offset 0x{1:x} has more offset entries ({2}) than there is space for", mSectionName, mOffset, mOffsetCount));
		offset += offsetsSize;
		return .Ok;
	}

	public void Dump(DataExtractor data, OutStream stream, DIDumpOptions options)
	{
		if (options.mVerbose)
			stream.Hex(mOffset, 10).Write(": ");
		let width = mIs64 ? 18 : 10;
		stream.Write(mListType).Write(" list header: length = ").Hex(mLength, width).Write(", format = ").Write(Dwarf.FormatName(mIs64));
		stream.F(", version = 0x{0:x4}, addr_size = 0x{1:x2}, seg_size = 0x{2:x2}, offset_entry_count = 0x{3:x8}\n", mVersion, mAddrSize, mSegSize, mOffsetCount);
		if (mOffsetCount == 0)
			return;
		stream.Write("offsets: [");
		for (uint32 i < mOffsetCount)
		{
			let entry = OffsetEntry(data, mOffset + HeaderSize(mIs64), mIs64, i);
			stream.Write('\n').Hex(entry, width);
			if (options.mVerbose)
				stream.Write(" => ").Hex(entry &+ mOffset &+ HeaderSize(mIs64), 10);
		}
		stream.Write("\n]\n");
	}
}

/// A list of ranges of version 5.
class DWARFRangeList
{
	public struct Entry
	{
		public uint64 mOffset;
		public uint8 mKind;
		public uint64 mValue0, mValue1, mSection;

		public Result<void, StringView> Extract(DWARFContext context, DWARFDataExtractor data, ref uint64 offset) mut
		{
			mOffset = offset;
			mSection = SectionedAddress.cNoSection;
			mKind = data.U8(ref offset);
			var c = DataExtractor.Cursor(offset);
			switch (mKind)
			{
			case Dwarf.DW_RLE_end_of_list:
			case Dwarf.DW_RLE_base_addressx: mValue0 = data.ULEB128(ref c);
			case Dwarf.DW_RLE_startx_endx, Dwarf.DW_RLE_startx_length, Dwarf.DW_RLE_offset_pair:
				mValue0 = data.ULEB128(ref c);
				mValue1 = data.ULEB128(ref c);
			case Dwarf.DW_RLE_base_address: mValue0 = data.RelocatedAddress(ref c, out mSection);
			case Dwarf.DW_RLE_start_end:
				mValue0 = data.RelocatedAddress(ref c, out mSection);
				mValue1 = data.RelocatedAddress(ref c);
			case Dwarf.DW_RLE_start_length:
				mValue0 = data.RelocatedAddress(ref c, out mSection);
				mValue1 = data.ULEB128(ref c);
			default: return .Err(context.Text("unknown rnglists encoding 0x{0:x} at offset 0x{1:x}", mKind, mOffset));
			}
			if (c.HasFailed)
				return .Err(context.Text("read past end of table when reading {} encoding at offset 0x{1:x}", Dwarf.Name(DwarfNames.cRangeList, mKind), mOffset));
			offset = c.mOffset;
			return .Ok;
		}

		public void Dump(OutStream stream, int addrSize, int nameWidth, ref uint64 currentBase, DIDumpOptions dumpOptions, delegate SectionedAddress?(uint32) lookup)
		{
			let options = dumpOptions;
			void DumpRange(uint64 low, uint64 high)
			{
				if (options.mVerbose && (mKind != Dwarf.DW_RLE_start_end))
				{
					var rawOptions = options;
					rawOptions.mRawContents = true;
					DWARFAddressRange(mValue0, mValue1).Dump(stream, addrSize, rawOptions);
					stream.Write(" => ");
				}
				DWARFAddressRange(low, high).Dump(stream, addrSize, options);
			}
			uint64 Lookup(uint64 index)
			{
				let address = lookup((.)index);
				return (address == null) ? 0 : address.Value.mAddress;
			}
			if (options.mVerbose)
			{
				let name = Dwarf.Name(DwarfNames.cRangeList, mKind);
				stream.Hex(mOffset, 10).Write(": [").Write(name).Indent(nameWidth - name.Length).Write(']');
				if (mKind != Dwarf.DW_RLE_end_of_list)
					stream.Write(": ");
			}
			switch (mKind)
			{
			case Dwarf.DW_RLE_end_of_list:
				if (!options.mVerbose)
					stream.Write("<End of list>");
			case Dwarf.DW_RLE_base_addressx, Dwarf.DW_RLE_base_address:
				currentBase = mValue0;
				if (mKind == Dwarf.DW_RLE_base_addressx)
				{
					let address = lookup((.)mValue0);
					if (address != null)
						currentBase = address.Value.mAddress;
				}
				if (!options.mVerbose)
					return;
				stream.Write(' ');
				DWARFFormValue.DumpAddress(stream, addrSize, mValue0);
			case Dwarf.DW_RLE_start_length: DumpRange(mValue0, mValue0 &+ mValue1);
			case Dwarf.DW_RLE_offset_pair:
				if (currentBase != Dwarf.Tombstone(addrSize))
					DumpRange(mValue0 &+ currentBase, mValue1 &+ currentBase);
				else
				{
					if (options.mVerbose)
					{
						var rawOptions = options;
						rawOptions.mRawContents = true;
						DWARFAddressRange(mValue0, mValue1).Dump(stream, addrSize, rawOptions);
						stream.Write(" => ");
					}
					stream.Write("dead code");
				}
			case Dwarf.DW_RLE_start_end: DumpRange(mValue0, mValue1);
			case Dwarf.DW_RLE_startx_length:
				let start = Lookup(mValue0);
				DumpRange(start, start &+ mValue1);
			case Dwarf.DW_RLE_startx_endx: DumpRange(Lookup(mValue0), Lookup(mValue1));
			}
			stream.Write('\n');
		}
	}

	public List<Entry> mEntries = new .() ~ delete _;

	public Result<void, StringView> Extract(DWARFContext context, DWARFDataExtractor data, uint64 headerOffset, ref uint64 offset)
	{
		if ((offset < headerOffset) || (offset >= data.Size))
			return .Err(context.Text("invalid range list offset 0x{0:x}", offset));
		while (data.IsValidOffset(offset))
		{
			Entry entry = default;
			Try!(entry.Extract(context, data, ref offset));
			mEntries.Add(entry);
			if (entry.mKind == Dwarf.DW_RLE_end_of_list)
				return .Ok;
		}
		return .Err(context.Text("no end of list marker detected at end of .debug_rnglists table starting at offset 0x{0:x}", headerOffset));
	}

	public void AbsoluteRanges(SectionedAddress? baseAddress, DWARFUnit unit, List<DWARFAddressRange> ranges)
	{
		var baseAddress;
		let tombstone = Dwarf.Tombstone(unit.AddressSize);
		SectionedAddress Lookup(uint64 index) => unit.AddressItem((.)index) ?? SectionedAddress(0, SectionedAddress.cNoSection);
		for (let entry in mEntries)
		{
			switch (entry.mKind)
			{
			case Dwarf.DW_RLE_end_of_list: return;
			case Dwarf.DW_RLE_base_addressx:
				baseAddress = unit.AddressItem((.)entry.mValue0) ?? SectionedAddress(entry.mValue0, SectionedAddress.cNoSection);
				continue;
			case Dwarf.DW_RLE_base_address:
				baseAddress = SectionedAddress(entry.mValue0, entry.mSection);
				continue;
			}
			var range = DWARFAddressRange(entry.mValue0, entry.mValue1, entry.mSection);
			if ((baseAddress != null) && (range.mSection == SectionedAddress.cNoSection))
				range.mSection = baseAddress.Value.mSection;
			switch (entry.mKind)
			{
			case Dwarf.DW_RLE_offset_pair:
				if (range.mLow == tombstone)
					continue;
				if (baseAddress != null)
				{
					if (baseAddress.Value.mAddress == tombstone)
						continue;
					range.mLow &+= baseAddress.Value.mAddress;
					range.mHigh &+= baseAddress.Value.mAddress;
				}
			case Dwarf.DW_RLE_start_length: range.mHigh = range.mLow &+ entry.mValue1;
			case Dwarf.DW_RLE_startx_length:
				let start = Lookup(entry.mValue0);
				range = .(start.mAddress, start.mAddress &+ entry.mValue1, start.mSection);
			case Dwarf.DW_RLE_startx_endx:
				let start = Lookup(entry.mValue0);
				range = .(start.mAddress, Lookup(entry.mValue1).mAddress, start.mSection);
			}
			if (range.mLow != tombstone)
				ranges.Add(range);
		}
	}
}

/// A table of .debug_rnglists.
class DWARFRangeListTable
{
	public DWARFListTableHeader mHeader = .(".debug_rnglists", "range");
	List<DWARFRangeList> mLists = new .() ~ DeleteContainerAndItems!(_);

	public Result<void, StringView> Extract(DWARFContext context, DWARFDataExtractor data, ref uint64 offset)
	{
		Try!(mHeader.Extract(context, data, ref offset));
		var table = DWARFDataExtractor(data, mHeader.mOffset + mHeader.FullLength);
		table.mAddressSize = mHeader.mAddrSize;
		while (table.IsValidOffset(offset))
			Try!(mLists.Add(.. new .()).Extract(context, table, mHeader.mOffset, ref offset));
		return .Ok;
	}

	public void Dump(DWARFDataExtractor data, OutStream stream, DIDumpOptions options, delegate SectionedAddress?(uint32) lookup)
	{
		mHeader.Dump(data, stream, options);
		stream.Write("ranges:\n");
		int nameWidth = 0;
		if (options.mVerbose)
		{
			for (let list in mLists)
			{
				for (let entry in list.mEntries)
					nameWidth = Math.Max(nameWidth, Dwarf.Name(DwarfNames.cRangeList, entry.mKind).Length);
			}
		}
		uint64 currentBase = 0;
		for (let list in mLists)
		{
			for (let entry in list.mEntries)
				entry.Dump(stream, mHeader.mAddrSize, nameWidth, ref currentBase, options, lookup);
		}
	}
}

/// A list of ranges of .debug_ranges.
class DWARFDebugRangeList
{
	public struct Entry
	{
		public uint64 mStart, mEnd, mSection;
	}

	uint64 mOffset;
	uint8 mAddressSize;
	public List<Entry> mEntries = new .() ~ delete _;

	public Result<void, StringView> Extract(DWARFContext context, DWARFDataExtractor data, ref uint64 offset)
	{
		mEntries.Clear();
		if (!data.IsValidOffset(offset))
			return .Err(context.Text("invalid range list offset 0x{0:x}", offset));
		mAddressSize = data.mAddressSize;
		if (!DWARFContext.IsAddressSizeSupported(mAddressSize))
			return .Err(context.AddressSizeError(mAddressSize, "range list at offset 0x{0:x}", offset));
		mOffset = offset;
		while (true)
		{
			Entry entry;
			var c = DataExtractor.Cursor(offset);
			entry.mStart = data.RelocatedAddress(ref c);
			entry.mEnd = data.RelocatedAddress(ref c, out entry.mSection);
			if (c.HasFailed)
			{
				mEntries.Clear();
				return .Err(context.Text("invalid range list entry at offset 0x{0:x}", offset));
			}
			offset = c.mOffset;
			if ((entry.mStart == 0) && (entry.mEnd == 0))
				return .Ok;
			mEntries.Add(entry);
		}
	}

	public void Dump(OutStream stream)
	{
		let width = mAddressSize * 2;
		for (let entry in mEntries)
			stream.HexDigits(mOffset, 8).Write(' ').HexDigits(entry.mStart, width).Write(' ').HexDigits(entry.mEnd, width).Write('\n');
		stream.HexDigits(mOffset, 8).Write(" <End of list>\n");
	}

	public void AbsoluteRanges(SectionedAddress? baseAddress, List<DWARFAddressRange> ranges)
	{
		var baseAddress;
		// The highest address chooses a base, so that what is discarded has the one before it.
		let highest = Dwarf.Tombstone(mAddressSize);
		let tombstone = highest - 1;
		for (let entry in mEntries)
		{
			if (entry.mStart == highest)
			{
				baseAddress = SectionedAddress(entry.mEnd, entry.mSection);
				continue;
			}
			var range = DWARFAddressRange(entry.mStart, entry.mEnd, entry.mSection);
			if (range.mLow == tombstone)
				continue;
			if (baseAddress != null)
			{
				if (baseAddress.Value.mAddress == tombstone)
					continue;
				range.mLow &+= baseAddress.Value.mAddress;
				range.mHigh &+= baseAddress.Value.mAddress;
				if (range.mSection == SectionedAddress.cNoSection)
					range.mSection = baseAddress.Value.mSection;
			}
			ranges.Add(range);
		}
	}
}
