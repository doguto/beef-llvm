// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFDebugAddr.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// A table of .debug_addr. Before version 5 it is the whole section and has no header.
class DWARFDebugAddrTable
{
	public uint64 mOffset, mLength;
	public bool mIs64;
	public uint16 mVersion;
	public uint8 mAddrSize, mSegSize;
	public List<uint64> mAddresses = new .() ~ delete _;

	/// With the field for the length. Zero if it is not known.
	public uint64 FullLength => (mLength == 0) ? 0 : (mLength &+ (mIs64 ? 12 : 4));

	Result<void, StringView> ReadAddresses(DWARFContext context, DWARFDataExtractor data, ref uint64 offset, uint64 end)
	{
		if (!DWARFContext.IsAddressSizeSupported(mAddrSize))
			return .Err(context.AddressSizeError(mAddrSize, "address table at offset 0x{0:x}", mOffset));
		let size = end - offset;
		if (size % mAddrSize != 0)
		{
			mLength = 0;
			return .Err(context.Text("address table at offset 0x{0:x} contains data of size 0x{1:x} which is not a multiple of addr size {2}", mOffset, size, mAddrSize));
		}
		for (uint64 i < size / mAddrSize)
			mAddresses.Add(data.Relocated(ref offset, mAddrSize));
		return .Ok;
	}

	/// The version and the size of addresses are those of the units.
	public Result<void, StringView> Extract(DWARFContext context, DWARFDataExtractor data, ref uint64 offset, uint16 version, uint8 addressSize)
	{
		mOffset = offset;
		if ((version > 0) && (version < 5))
		{
			mVersion = version;
			mAddrSize = addressSize;
			return ReadAddresses(context, data, ref offset, data.Size);
		}
		if (version == 0)
			context.Warn("DWARF version is not defined in CU, assuming version 5");

		var c = DataExtractor.Cursor(offset);
		let length = data.InitialLength(ref c, out mIs64);
		if (c.HasFailed)
			return .Err(context.Text("parsing address table at offset 0x{0:x}: {1}", mOffset, c.mError));
		offset = c.mOffset;
		if (!data.IsValidRange(offset, length))
			return .Err(context.Text("section is not large enough to contain an address table at offset 0x{0:x} with a unit_length value of 0x{1:x}", mOffset, length));
		if (length < 4)
			return .Err(context.Text("address table at offset 0x{0:x} has a unit_length value of 0x{1:x}, which is too small to contain a complete header", mOffset, length));
		mLength = length;
		let end = offset + length;
		mVersion = data.U16(ref offset);
		mAddrSize = data.U8(ref offset);
		mSegSize = data.U8(ref offset);
		if (mVersion != 5)
			return .Err(context.Text("address table at offset 0x{0:x} has unsupported version {1}", mOffset, mVersion));
		if (mSegSize != 0)
			return .Err(context.Text("address table at offset 0x{0:x} has unsupported segment selector size {1}", mOffset, mSegSize));
		Try!(ReadAddresses(context, data, ref offset, end));
		if ((addressSize != 0) && (mAddrSize != addressSize))
			context.Warn(context.Text("address table at offset 0x{0:x} has address size {1} which is different from CU address size {2}", mOffset, mAddrSize, addressSize));
		return .Ok;
	}

	public void Dump(OutStream stream, DIDumpOptions options)
	{
		if (options.mVerbose)
			stream.F("0x{0:x8}: ", mOffset);
		if (mLength != 0)
		{
			stream.Write("Address table header: length = ").Hex(mLength, mIs64 ? 18 : 10).Write(", format = ").Write(Dwarf.FormatName(mIs64));
			stream.F(", version = 0x{0:x4}, addr_size = 0x{1:x2}, seg_size = 0x{2:x2}\n", mVersion, mAddrSize, mSegSize);
		}
		if (mAddresses.IsEmpty)
			return;
		stream.Write("Addrs: [\n");
		for (let address in mAddresses)
			stream.Hex(address, mAddrSize * 2 + 2).Write('\n');
		stream.Write("]\n");
	}
}
