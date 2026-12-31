// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFDebugPubTable.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// The tables of .debug_pubnames and .debug_pubtypes, or of the sections of the same purpose that GDB made use of.
class DWARFDebugPubTable
{
	public struct Entry : this(uint64 offset, uint8 descriptor, StringView name);

	public class Set
	{
		public uint64 mLength, mOffset, mSize;
		public bool mIs64;
		public uint16 mVersion;
		public List<Entry> mEntries = new .() ~ delete _;
	}

	static readonly StringView[8] sKinds = .("NONE", "TYPE", "VARIABLE", "FUNCTION", "OTHER", "UNUSED5", "UNUSED6", "UNUSED7");

	readonly bool mIsGnu;
	public List<Set> mSets = new .() ~ DeleteContainerAndItems!(_);

	public this(DWARFContext context, DWARFDataExtractor data, bool isGnu)
	{
		mIsGnu = isGnu;
		uint64 offset = 0;
		while (data.IsValidOffset(offset))
		{
			let start = offset;
			var c = DataExtractor.Cursor(offset);
			let length = data.InitialLength(ref c, let is64);
			if (c.HasFailed)
			{
				context.Error(context.Text("name lookup table at offset 0x{0:x} parsing failed: {1}", start, c.mError));
				return;
			}
			let set = mSets.Add(.. new .());
			set.mLength = length;
			set.mIs64 = is64;
			offset = c.mOffset &+ length;
			if (offset <= start)
			{
				context.Error(context.Text("name lookup table at offset 0x{0:x} has an invalid length", start));
				return;
			}
			let setData = DWARFDataExtractor(data, offset);
			let offsetSize = is64 ? 8 : 4;
			set.mVersion = setData.U16(ref c);
			set.mOffset = setData.Relocated(ref c, offsetSize);
			set.mSize = setData.Unsigned(ref c, offsetSize);
			if (c.HasFailed)
			{
				context.Error(context.Text("name lookup table at offset 0x{0:x} does not have a complete header: {1}", start, c.mError));
				continue;
			}
			while (!c.HasFailed)
			{
				let entry = setData.Unsigned(ref c, offsetSize);
				if (entry == 0)
					break;
				let descriptor = isGnu ? setData.U8(ref c) : 0;
				let name = setData.CStr(ref c);
				if (!c.HasFailed)
					set.mEntries.Add(.(entry, descriptor, name));
			}
			if (c.HasFailed)
				context.Error(context.Text("name lookup table at offset 0x{0:x} parsing failed: {1}", start, c.mError));
			else if (c.mOffset != offset)
				context.Error(context.Text("name lookup table at offset 0x{0:x} has a terminator at offset 0x{1:x} before the expected end at 0x{2:x}",
					start, c.mOffset - (.)offsetSize, offset - (.)offsetSize));
		}
	}

	public void Dump(OutStream stream)
	{
		for (let set in mSets)
		{
			let width = set.mIs64 ? 18 : 10;
			stream.Write("length = ").Hex(set.mLength, width).Write(", format = ").Write(Dwarf.FormatName(set.mIs64));
			stream.F(", version = 0x{0:x4}, unit_offset = ", set.mVersion).Hex(set.mOffset, width).Write(", unit_size = ").Hex(set.mSize, width).Write('\n');
			stream.Write(mIsGnu ? "Offset     Linkage  Kind     Name\n" : "Offset     Name\n");
			for (let entry in set.mEntries)
			{
				stream.Hex(entry.offset, width).Write(' ');
				if (mIsGnu)
				{
					stream.Left(((entry.descriptor & 0x80) != 0) ? "STATIC" : "EXTERNAL", 8).Write(' ');
					stream.Left(sKinds[(entry.descriptor >> 4) & 7], 8).Write(' ');
				}
				stream.Write('"').Write(entry.name).Write("\"\n");
			}
		}
	}
}
