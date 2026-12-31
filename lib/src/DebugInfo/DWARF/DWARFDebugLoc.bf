// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFDebugLoc.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// One entry of a list of locations. Older lists use the kinds of version 5 too.
struct DWARFLocationEntry
{
	public uint8 mKind;
	public uint64 mValue0, mValue1;
	public uint64 mSection;
	public Span<uint8> mExpression;

	public bool HasExpression => (mKind != Dwarf.DW_LLE_base_address) && (mKind != Dwarf.DW_LLE_base_addressx) && (mKind != Dwarf.DW_LLE_end_of_list);
}

/// Where something is while the program is in a range, or anywhere without one.
struct DWARFLocationExpression
{
	public DWARFAddressRange? mRange;
	public Span<uint8> mExpression;
}

/// The sections .debug_loc, for which the version is zero, and .debug_loclists.
struct DWARFLocationTable
{
	/// How errors for addresses that can not be found begin.
	public const StringView cUnresolved = "unable to resolve ";

	public delegate Result<void, StringView> Visitor(DWARFLocationEntry entry);

	readonly DWARFContext mContext;
	public DWARFDataExtractor mData;
	readonly uint16 mVersion;

	public this(DWARFContext context, DWARFDataExtractor data, uint16 version)
	{
		mContext = context;
		mData = data;
		mVersion = version;
	}

	/// Goes through one list. Errors of visit end it.
	Result<void, StringView> Visit(ref uint64 offset, Visitor visit)
	{
		var c = DataExtractor.Cursor(offset);
		while (true)
		{
			DWARFLocationEntry entry = default;
			entry.mSection = SectionedAddress.cNoSection;
			if (mVersion == 0)
				ReadOld(ref c, ref entry);
			else
				Try!(Read(ref c, ref entry));
			if (c.HasFailed)
				return .Err(mContext.Text("{}", c.mError));
			Try!(visit(entry));
			if (entry.mKind == Dwarf.DW_LLE_end_of_list)
				break;
		}
		offset = c.mOffset;
		return .Ok;
	}

	void ReadOld(ref DataExtractor.Cursor c, ref DWARFLocationEntry entry)
	{
		let value0 = mData.RelocatedAddress(ref c);
		let value1 = mData.RelocatedAddress(ref c, let section);
		if ((value0 == 0) && (value1 == 0))
			return;
		entry.mSection = section;
		if (value0 == ((mData.mAddressSize == 4) ? uint32.MaxValue : uint64.MaxValue))
		{
			entry.mKind = (.)Dwarf.DW_LLE_base_address;
			entry.mValue0 = value1;
			return;
		}
		entry.mKind = (.)Dwarf.DW_LLE_offset_pair;
		entry.mValue0 = value0;
		entry.mValue1 = value1;
		entry.mExpression = mData.Bytes(ref c, mData.U16(ref c));
	}

	Result<void, StringView> Read(ref DataExtractor.Cursor c, ref DWARFLocationEntry entry)
	{
		entry.mKind = mData.U8(ref c);
		switch (entry.mKind)
		{
		case Dwarf.DW_LLE_end_of_list, Dwarf.DW_LLE_default_location:
		case Dwarf.DW_LLE_base_addressx: entry.mValue0 = mData.ULEB128(ref c);
		case Dwarf.DW_LLE_startx_endx, Dwarf.DW_LLE_offset_pair:
			entry.mValue0 = mData.ULEB128(ref c);
			entry.mValue1 = mData.ULEB128(ref c);
		case Dwarf.DW_LLE_startx_length:
			entry.mValue0 = mData.ULEB128(ref c);
			// The extension before version 5 had a fixed size here.
			entry.mValue1 = (mVersion < 5) ? mData.U32(ref c) : mData.ULEB128(ref c);
		case Dwarf.DW_LLE_base_address: entry.mValue0 = mData.RelocatedAddress(ref c, out entry.mSection);
		case Dwarf.DW_LLE_start_end:
			entry.mValue0 = mData.RelocatedAddress(ref c, out entry.mSection);
			entry.mValue1 = mData.RelocatedAddress(ref c);
		case Dwarf.DW_LLE_start_length:
			entry.mValue0 = mData.RelocatedAddress(ref c, out entry.mSection);
			entry.mValue1 = mData.ULEB128(ref c);
		default: return .Err(mContext.Text("LLE of kind {0:x} not supported", entry.mKind));
		}
		if (entry.HasExpression)
			entry.mExpression = mData.Bytes(ref c, (mVersion >= 5) ? (uint32)mData.ULEB128(ref c) : mData.U16(ref c));
		return .Ok;
	}

	/// What an entry means. False for entries that are no location; they can change the base.
	Result<bool, StringView> Interpret(DWARFLocationEntry entry, DWARFUnit unit, ref SectionedAddress? baseAddress, out DWARFLocationExpression location)
	{
		location = default;
		location.mExpression = entry.mExpression;
		Result<SectionedAddress, StringView> Lookup(uint64 index)
		{
			let address = (unit == null) ? null : unit.AddressItem((.)index);
			if (address == null)
				return .Err(mContext.Text("{}indirect address {} for: {}", cUnresolved, (uint32)index, Dwarf.Name(DwarfNames.cLocList, entry.mKind)));
			return address.Value;
		}
		switch (entry.mKind)
		{
		case Dwarf.DW_LLE_base_addressx:
			baseAddress = null;
			baseAddress = Try!(Lookup(entry.mValue0));
			return false;
		case Dwarf.DW_LLE_base_address:
			baseAddress = SectionedAddress(entry.mValue0, entry.mSection);
			return false;
		case Dwarf.DW_LLE_startx_endx:
			let low = Try!(Lookup(entry.mValue0));
			let high = Try!(Lookup(entry.mValue1));
			location.mRange = DWARFAddressRange(low.mAddress, high.mAddress, low.mSection);
		case Dwarf.DW_LLE_startx_length:
			let low = Try!(Lookup(entry.mValue0));
			location.mRange = DWARFAddressRange(low.mAddress, low.mAddress &+ entry.mValue1, low.mSection);
		case Dwarf.DW_LLE_offset_pair:
			if (baseAddress == null)
				return .Err("Unable to resolve location list offset pair: Base address not defined");
			let start = baseAddress.Value;
			location.mRange = DWARFAddressRange(start.mAddress &+ entry.mValue0, start.mAddress &+ entry.mValue1,
				(start.mSection == SectionedAddress.cNoSection) ? entry.mSection : start.mSection);
		case Dwarf.DW_LLE_default_location:
		case Dwarf.DW_LLE_start_end: location.mRange = DWARFAddressRange(entry.mValue0, entry.mValue1, entry.mSection);
		case Dwarf.DW_LLE_start_length: location.mRange = DWARFAddressRange(entry.mValue0, entry.mValue0 &+ entry.mValue1, entry.mSection);
		default: return false;
		}
		return true;
	}

	/// The locations of one list.
	public Result<void, StringView> Collect(uint64 start, SectionedAddress? baseAddress, DWARFUnit unit, List<DWARFLocationExpression> locations)
	{
		var baseAddress;
		var offset = start;
		return Visit(ref offset, scope [&] (entry) =>
			{
				if (Try!(Interpret(entry, unit, ref baseAddress, let location)))
					locations.Add(location);
				return .Ok;
			});
	}

	/// Writes one list. False after an error, which has been reported.
	public bool DumpList(ref uint64 offset, OutStream stream, SectionedAddress? baseAddress, DWARFUnit unit, DIDumpOptions options, int indent)
	{
		var baseAddress;
		let start = offset;
		stream.Hex(start, 10).Write(": ");
		let result = Visit(ref offset, scope [&] (entry) =>
			{
				let isLocation = Interpret(entry, unit, ref baseAddress, let location);
				if ((isLocation case .Err) || options.mRawContents)
					DumpRaw(entry, stream, indent, options);
				if (isLocation case .Ok(true))
				{
					stream.Write('\n').Indent(indent);
					if (options.mRawContents)
						stream.Write("          => ");
					var rangeOptions = options;
					rangeOptions.mRawContents = false;
					if (location.mRange != null)
						location.mRange.Value.Dump(stream, mData.mAddressSize, rangeOptions, mContext.mObject);
					else
						stream.Write("<default>");
				}
				if (entry.HasExpression)
				{
					stream.Write(": ");
					var expression = DWARFExpression(.(entry.mExpression, mData.mIsLE, mData.mAddressSize), mData.mAddressSize, (unit == null) ? 0 : unit.mParams.OffsetSize);
					expression.Dump(stream, options, unit);
				}
				return .Ok;
			});
		if (result case .Err(let error))
		{
			mContext.Error(error);
			return false;
		}
		return true;
	}

	void DumpRaw(DWARFLocationEntry entry, OutStream stream, int indent, DIDumpOptions options)
	{
		let width = 2 + mData.mAddressSize * 2;
		if (mVersion == 0)
		{
			if (entry.mKind == Dwarf.DW_LLE_end_of_list)
				return;
			let isBase = entry.mKind == Dwarf.DW_LLE_base_address;
			let value0 = isBase ? ((mData.mAddressSize == 4) ? uint32.MaxValue : uint64.MaxValue) : entry.mValue0;
			stream.Write('\n').Indent(indent).Write('(').Hex(value0, width).Write(", ").Hex(isBase ? entry.mValue0 : entry.mValue1, width).Write(')');
			mContext.mObject.DumpAddressSection(stream, options, entry.mSection);
			return;
		}
		int nameWidth = 0;
		for (let row in DwarfNames.cLocList)
			nameWidth = Math.Max(nameWidth, row.0.Length);
		stream.Write('\n').Indent(indent).Left(Dwarf.Name(DwarfNames.cLocList, entry.mKind), nameWidth).Write('(');
		switch (entry.mKind)
		{
		case Dwarf.DW_LLE_end_of_list, Dwarf.DW_LLE_default_location:
		case Dwarf.DW_LLE_base_addressx, Dwarf.DW_LLE_base_address: stream.Hex(entry.mValue0, width);
		default: stream.Hex(entry.mValue0, width).Write(", ").Hex(entry.mValue1, width);
		}
		stream.Write(')');
		switch (entry.mKind)
		{
		case Dwarf.DW_LLE_base_address, Dwarf.DW_LLE_start_end, Dwarf.DW_LLE_start_length: mContext.mObject.DumpAddressSection(stream, options, entry.mSection);
		}
	}

	/// Writes the lists of a section of the old kind.
	public void DumpAll(OutStream stream, DIDumpOptions options)
	{
		for (uint64 offset = 0; mData.IsValidOffset(offset);)
		{
			if (offset != 0)
				stream.Write('\n');
			let canContinue = DumpList(ref offset, stream, null, null, options, 12);
			stream.Write('\n');
			if (!canContinue)
				break;
		}
	}

	public void DumpRange(uint64 start, uint64 size, OutStream stream, DIDumpOptions options)
	{
		if (!mData.IsValidRange(start, size))
		{
			stream.Write("Invalid dump range\n");
			return;
		}
		for (var offset = start; offset < start + size;)
		{
			if (offset != start)
				stream.Write('\n');
			let canContinue = DumpList(ref offset, stream, null, null, options, 12);
			stream.Write('\n');
			if (!canContinue)
				break;
		}
	}
}
