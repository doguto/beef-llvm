// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFGdbIndex.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// The section .gdb_index, an index that linkers make. It is always little endian.
class DWARFGdbIndex
{
	readonly DataExtractor mData;
	bool mHasError;
	uint32 mVersion;
	/// Where the parts start: units, type units, addresses, symbols and constants.
	uint32[5] mStarts;
	/// The vectors with units, by their offset in the constants, which is the key.
	List<uint32> mVectorOffsets = new .() ~ delete _;
	uint32 mStringsStart;

	public this(Span<uint8> data)
	{
		mData = .(data, true);
		mHasError = !data.IsEmpty && !Parse();
	}

	uint32 Count(int part, uint32 size) => (mStarts[part + 1] - mStarts[part]) / size;

	bool Parse()
	{
		var c = DataExtractor.Cursor();
		mVersion = mData.U32(ref c);
		if ((mVersion != 7) && (mVersion != 8))
			return false;
		for (var start in ref mStarts)
			start = mData.U32(ref c);
		if (c.HasFailed || (c.mOffset != mStarts[0]))
			return false;
		// Upstream would read zeros where the parts are not in this order or not in the section.
		for (int i = 1; i < 5; i++)
		{
			if (mStarts[i] < mStarts[i - 1])
				return false;
		}
		if (mStarts[4] > mData.Size)
			return false;

		c.mOffset = mStarts[3];
		let offsets = scope HashSet<uint32>();
		for (uint32 i < Count(3, 8))
		{
			let name = mData.U32(ref c);
			let vector = mData.U32(ref c);
			if (((name != 0) || (vector != 0)) && offsets.Add(vector))
				mVectorOffsets.Add(vector);
		}
		mVectorOffsets.Sort();
		var end = c.mOffset;
		for (let vector in mVectorOffsets)
		{
			var place = (uint64)mStarts[4] + vector;
			if (!mData.IsValidRange(place, 4))
				return false;
			let count = mData.U32(ref place);
			if (!mData.IsValidRange(place, (uint64)count * 4))
				return false;
			end = place + (uint64)count * 4;
		}
		mStringsStart = (.)end;
		return true;
	}

	/// The number of a vector.
	int VectorIndex(uint32 offset)
	{
		int low = 0;
		int high = mVectorOffsets.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (mVectorOffsets[middle] < offset)
				low = middle + 1;
			else
				high = middle;
		}
		return low;
	}

	public void Dump(OutStream stream)
	{
		if (mHasError)
		{
			stream.Write("\n<error parsing>\n");
			return;
		}
		if (mData.mData.IsEmpty)
			return;
		stream.Write("  Version = ").Dec(mVersion).Write('\n');

		uint64 offset = mStarts[0];
		stream.Write("\n  CU list offset = ").Hex(mStarts[0]).Write(", has ").Dec(Count(0, 16)).Write(" entries:\n");
		for (uint32 i < Count(0, 16))
			stream.Write("    ").Dec(i).Write(": Offset = ").Hex(mData.U64(ref offset)).Write(", Length = ").Hex(mData.U64(ref offset)).Write('\n');

		offset = mStarts[1];
		stream.Write("\n  Types CU list offset = ").Hex(mStarts[1]).Write(", has ").Dec(Count(1, 24)).Write(" entries:\n");
		for (uint32 i < Count(1, 24))
		{
			stream.Write("    ").Dec(i).Write(": offset = ").Hex(mData.U64(ref offset), 10).Write(", type_offset = ").Hex(mData.U64(ref offset), 10);
			stream.Write(", type_signature = ").Hex(mData.U64(ref offset), 18).Write('\n');
		}

		offset = mStarts[2];
		stream.Write("\n  Address area offset = ").Hex(mStarts[2]).Write(", has ").Dec(Count(2, 20)).Write(" entries:\n");
		for (uint32 i < Count(2, 20))
		{
			let low = mData.U64(ref offset);
			let high = mData.U64(ref offset);
			stream.Write("    Low/High address = [").Hex(low).Write(", ").Hex(high).Write(") (Size: ").Hex(high &- low);
			stream.Write("), CU id = ").SDec((int32)mData.U32(ref offset)).Write('\n');
		}

		offset = mStarts[3];
		stream.Write("\n  Symbol table offset = ").Hex(mStarts[3]).Write(", size = ").Dec(Count(3, 8)).Write(", filled slots:\n");
		for (uint32 i < Count(3, 8))
		{
			let name = mData.U32(ref offset);
			let vector = mData.U32(ref offset);
			if ((name == 0) && (vector == 0))
				continue;
			stream.Write("    ").Dec(i).Write(": Name offset = ").Hex(name).Write(", CU vector offset = ").Hex(vector).Write('\n');
			uint64 place = (uint64)mStringsStart + (uint32)(mStarts[4] &- mStringsStart &+ name);
			stream.Write("      String name: ").Write(mData.CStr(ref place)).Write(", CU vector index: ").Dec((.)VectorIndex(vector)).Write('\n');
		}

		stream.Write("\n  Constant pool offset = ").Hex(mStarts[4]).Write(", has ").Dec((.)mVectorOffsets.Count).Write(" CU vectors:");
		for (let vector in mVectorOffsets)
		{
			stream.Write("\n    ").Dec((.)@vector.Index).Write('(').Hex(vector).Write("): ");
			offset = (uint64)mStarts[4] + vector;
			let count = mData.U32(ref offset);
			for (uint32 i = 0; (i < count) && (offset < mData.Size); i++)
				stream.Hex(mData.U32(ref offset)).Write(' ');
		}
		stream.Write('\n');
	}
}
