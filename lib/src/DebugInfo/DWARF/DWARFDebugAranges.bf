// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFDebugArangeSet.cpp and llvm/lib/DebugInfo/DWARF/DWARFDebugAranges.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// A table of .debug_aranges, with the addresses of one unit.
class DWARFDebugArangeSet
{
	public uint64 mOffset, mLength, mUnitOffset;
	public bool mIs64;
	public uint16 mVersion;
	public uint8 mAddrSize, mSegSize;
	public List<(uint64 address, uint64 length)> mRanges = new .() ~ delete _;

	public Result<void, StringView> Extract(DWARFContext context, DWARFDataExtractor data, ref uint64 offset)
	{
		mRanges.Clear();
		mOffset = offset;
		var c = DataExtractor.Cursor(offset);
		mLength = data.InitialLength(ref c, out mIs64);
		mVersion = data.U16(ref c);
		mUnitOffset = data.Unsigned(ref c, mIs64 ? 8 : 4);
		mAddrSize = data.U8(ref c);
		mSegSize = data.U8(ref c);
		if (c.HasFailed)
			return .Err(context.Text("parsing address ranges table at offset 0x{0:x}: {1}", mOffset, c.mError));
		let fullLength = mLength &+ (mIs64 ? 12 : 4);
		if (!data.IsValidRange(mOffset, fullLength))
			return .Err(context.Text("the length of address range table at offset 0x{0:x} exceeds section size", mOffset));
		if (!DWARFContext.IsAddressSizeSupported(mAddrSize))
			return .Err(context.AddressSizeError(mAddrSize, "address range table at offset 0x{0:x}", mOffset));
		if (mSegSize != 0)
			return .Err(context.Text("non-zero segment selector size in address range table at offset 0x{0:x} is not supported", mOffset));

		// Pairs are aligned to their size from the start of the table.
		let pairSize = (uint64)mAddrSize * 2;
		if (fullLength % pairSize != 0)
			return .Err(context.Text("address range table at offset 0x{0:x} has length that is not a multiple of the tuple size", mOffset));
		let headerSize = c.mOffset - mOffset;
		let firstPair = (headerSize + pairSize - 1) / pairSize * pairSize;
		if (fullLength <= firstPair)
			return .Err(context.Text("address range table at offset 0x{0:x} has an insufficient length to contain any entries", mOffset));

		offset = mOffset + firstPair;
		let end = mOffset + fullLength;
		while (offset < end)
		{
			let start = offset;
			let address = data.Unsigned(ref offset, mAddrSize);
			let length = data.Unsigned(ref offset, mAddrSize);
			if ((length == 0) && (address == 0))
			{
				if (offset == end)
					return .Ok;
				context.Warn(context.Text("address range table at offset 0x{0:x} has a premature terminator entry at offset 0x{1:x}", mOffset, start));
			}
			mRanges.Add((address, length));
		}
		return .Err(context.Text("address range table at offset 0x{0:x} is not terminated by null entry", mOffset));
	}

	public void Dump(OutStream stream)
	{
		let width = mIs64 ? 18 : 10;
		stream.Write("Address Range Header: length = ").Hex(mLength, width).Write(", format = ").Write(Dwarf.FormatName(mIs64));
		stream.F(", version = 0x{0:x4}, cu_offset = ", mVersion).Hex(mUnitOffset, width).F(", addr_size = 0x{0:x2}, seg_size = 0x{1:x2}\n", mAddrSize, mSegSize);
		for (let range in mRanges)
		{
			stream.Write('[');
			DWARFFormValue.DumpAddress(stream, mAddrSize, range.address);
			stream.Write(", ");
			DWARFFormValue.DumpAddress(stream, mAddrSize, range.address &+ range.length);
			stream.Write(")\n");
		}
	}
}

/// Which unit each address belongs to, by the tables or else by the units themselves.
class DWARFDebugAranges
{
	struct Endpoint : this(uint64 address, uint64 unitOffset, bool isStart);
	struct Range : this(uint64 low, uint64 high, uint64 unitOffset);

	List<Range> mRanges = new .() ~ delete _;

	public this(DWARFContext context)
	{
		let endpoints = scope List<Endpoint>();
		void Append(uint64 unitOffset, uint64 low, uint64 high)
		{
			if (low >= high)
				return;
			endpoints.Add(.(low, unitOffset, true));
			endpoints.Add(.(high, unitOffset, false));
		}

		let known = scope HashSet<uint64>();
		let data = DWARFDataExtractor(context.mObject.mAranges.mData, context.mObject.mIsLE, 0);
		uint64 offset = 0;
		let set = scope DWARFDebugArangeSet();
		while (data.IsValidOffset(offset))
		{
			if (set.Extract(context, data, ref offset) case .Err(let error))
			{
				context.Error(error);
				break;
			}
			for (let range in set.mRanges)
				Append(set.mUnitOffset, range.address, range.address &+ range.length);
			known.Add(set.mUnitOffset);
		}
		let ranges = scope List<DWARFAddressRange>();
		for (let unit in context.InfoUnits)
		{
			if (unit.IsTypeUnit || !known.Add(unit.mOffset))
				continue;
			ranges.Clear();
			if (unit.CollectRanges(ranges) case .Err(let error))
			{
				context.Error(error);
				continue;
			}
			for (let range in ranges)
				Append(unit.mOffset, range.mLow, range.mHigh);
		}
		Construct(endpoints);
	}

	static int Place(List<uint64> list, uint64 value)
	{
		int low = 0;
		int high = list.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (list[middle] < value)
				low = middle + 1;
			else
				high = middle;
		}
		return low;
	}

	void Construct(List<Endpoint> endpoints)
	{
		// The units that the current address belongs to, by offset.
		let units = scope List<uint64>();
		endpoints.Sort(scope (a, b) => a.address <=> b.address);
		// Ends may come before starts of the same address, but never before their own start.
		var previous = uint64.MaxValue;
		for (let point in endpoints)
		{
			if ((previous < point.address) && !units.IsEmpty)
			{
				if (!mRanges.IsEmpty && (mRanges.Back.high == previous))
				{
					let last = mRanges.Back.unitOffset;
					let place = Place(units, last);
					if ((place < units.Count) && (units[place] == last))
						mRanges.Back.high = point.address;
					else
						mRanges.Add(.(previous, point.address, units[0]));
				}
				else
					mRanges.Add(.(previous, point.address, units[0]));
			}
			let place = Place(units, point.unitOffset);
			if (point.isStart)
				units.Insert(place, point.unitOffset);
			else
				units.RemoveAt(place);
			previous = point.address;
		}
	}

	/// The offset of the unit, or the highest value.
	public uint64 Find(uint64 address)
	{
		int low = 0;
		int high = mRanges.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (mRanges[middle].high <= address)
				low = middle + 1;
			else
				high = middle;
		}
		return ((low < mRanges.Count) && (mRanges[low].low <= address)) ? mRanges[low].unitOffset : uint64.MaxValue;
	}
}
