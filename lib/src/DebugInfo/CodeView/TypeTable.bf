// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/CodeView/GlobalTypeTableBuilder.cpp, SimpleTypeSerializer.cpp and ContinuationRecordBuilder.cpp, and of the parts of
// TypeRecordMapping.cpp and CodeViewRecordIO.cpp that write
using System;
using System.Collections;
using System.Security.Cryptography;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// The kinds of type records and of the members in field lists.
static class LF
{
	public const uint16 VTSHAPE = 0xa, MODIFIER = 0x1001, POINTER = 0x1002, PROCEDURE = 0x1008, MFUNCTION = 0x1009, ARGLIST = 0x1201, FIELDLIST = 0x1203,
		BITFIELD = 0x1205, METHODLIST = 0x1206, ARRAY = 0x1503, CLASS = 0x1504, STRUCTURE = 0x1505, UNION = 0x1506, ENUM = 0x1507, FUNC_ID = 0x1601,
		MFUNC_ID = 0x1602, BUILDINFO = 0x1603, STRING_ID = 0x1605, UDT_SRC_LINE = 0x1606;
	public const uint16 BCLASS = 0x1400, VBCLASS = 0x1401, IVBCLASS = 0x1402, INDEX = 0x1404, VFUNCTAB = 0x1409, ENUMERATE = 0x1502, MEMBER = 0x150d,
		STMEMBER = 0x150e, METHOD = 0x150f, NESTTYPE = 0x1510, ONEMETHOD = 0x1511;
	/// The prefixes of numbers that do not fit in 15 bits
	public const uint16 NUMERIC = 0x8000, CHAR = 0x8000, SHORT = 0x8001, USHORT = 0x8002, LONG = 0x8003, ULONG = 0x8004, QUADWORD = 0x8009, UQUADWORD = 0x800a;
	public const uint8 PAD0 = 0xf0;
}

/// Serializes a record: two bytes of length, two bytes of kind, and the fields.
class TypeRecordWriter
{
	public const int cMaxRecordLength = 0xff00;
	/// For the kind, the length and the reference of LF_INDEX.
	protected const int cContinuationLength = 8;

	public List<uint8> mBytes = new .() ~ delete _;
	/// Where the strings of the current record or member have to end.
	protected int mLimit = cMaxRecordLength;

	public this(uint16 kind)
	{
		U16(0);
		U16(kind);
	}

	public void U8(uint8 value) => mBytes.Add(value);

	public void U16(uint16 value)
	{
		mBytes.Add((uint8)value);
		mBytes.Add((uint8)(value >> 8));
	}

	public void U32(uint32 value)
	{
		U16((uint16)value);
		U16((uint16)(value >> 16));
	}

	public void Index(TypeIndex index) => U32(index.mIndex);

	public void Unsigned(uint64 value) => WriteUnsigned(mBytes, value);

	static void Write(List<uint8> bytes, uint64 value, int size)
	{
		for (int i < size)
			bytes.Add((uint8)(value >> (i * 8)));
	}

	public static void WriteUnsigned(List<uint8> bytes, uint64 value)
	{
		if (value < LF.NUMERIC)
		{
			Write(bytes, value, 2);
			return;
		}
		let isShort = value <= uint16.MaxValue, isLong = value <= uint32.MaxValue;
		Write(bytes, isShort ? LF.USHORT : isLong ? LF.ULONG : LF.UQUADWORD, 2);
		Write(bytes, value, isShort ? 2 : isLong ? 4 : 8);
	}

	public static void WriteSigned(List<uint8> bytes, int64 value)
	{
		if ((value >= 0) && (value < LF.NUMERIC))
		{
			Write(bytes, (uint64)value, 2);
			return;
		}
		int size = 8;
		uint16 kind = LF.QUADWORD;
		if ((value >= int8.MinValue) && (value <= int8.MaxValue))
			(size, kind) = (1, LF.CHAR);
		else if ((value >= int16.MinValue) && (value <= int16.MaxValue))
			(size, kind) = (2, LF.SHORT);
		else if ((value >= int32.MinValue) && (value <= int32.MaxValue))
			(size, kind) = (4, LF.LONG);
		Write(bytes, kind, 2);
		Write(bytes, (uint64)value, size);
	}

	/// Cut if it does not fit.
	public void Text(StringView text)
	{
		let length = Math.Min(text.Length, mLimit - mBytes.Count - 1);
		for (let c in text.Substring(0, length).RawChars)
			mBytes.Add((uint8)c);
		mBytes.Add(0);
	}

	/// A string representation of a hash of the name, suitable for use when emitting CodeView type names.
	static void AppendHash(StringView name, String result)
	{
		var hash = MD5.Hash(.((uint8*)name.Ptr, name.Length));
		for (let part in hash.mHash)
			result.AppendF("{:x2}", part);
	}

	/// The name of a type, and if hasUniqueName also its mangled one.
	public void Names(StringView name, StringView uniqueName, bool hasUniqueName)
	{
		// Try to be smart about what we write here. We can't write anything too large, so if we're going to go over the limit, replace lengthy names with a
		// stringified hash value.
		let left = mLimit - mBytes.Count;
		if (!hasUniqueName || (name.Length + uniqueName.Length + 2 <= left))
		{
			Text(name);
			if (hasUniqueName)
				Text(uniqueName);
			return;
		}
		let uniqueHash = scope String("??@");
		AppendHash(uniqueName, uniqueHash);
		uniqueHash.Append('@');
		// Truncate the name if necessary and append a hash of the name. The name length, hash included, is limited to 4096 bytes.
		let kept = Math.Min(4096, left - uniqueHash.Length - 2) - 32;
		let shortName = scope String(name.Substring(0, Math.Min(kept, name.Length)));
		AppendHash(name, shortName);
		Text(shortName);
		Text(uniqueHash);
	}

	/// To a multiple of four bytes. Each byte has the number of those that are left.
	public void Pad()
	{
		for (int left = (4 - mBytes.Count % 4) % 4; left > 0; left--)
			mBytes.Add(LF.PAD0 + (uint8)left);
	}
}

/// Serializes a field list, and splits it into several records if it is too long for one.
class FieldListWriter : TypeRecordWriter
{
	const int cMaxSegmentLength = cMaxRecordLength - cContinuationLength;
	/// Where the records start.
	List<int> mSegments = new .() { 0 } ~ delete _;
	int mMember;

	public this() : base(LF.FIELDLIST)
	{
	}

	public void BeginMember(uint16 kind)
	{
		mMember = mBytes.Count;
		U16(kind);
		mLimit = mBytes.Count + cMaxRecordLength - 4 - cContinuationLength;
	}

	public void EndMember()
	{
		Pad();
		if (mBytes.Count - mSegments.Back <= cMaxSegmentLength)
			return;
		// End the record in front of this member with a reference to the next one, and begin another with the member.
		let member = scope List<uint8>()..AddRange(mBytes.GetRange(mMember));
		mBytes.RemoveRange(mMember, mBytes.Count - mMember);
		U16(LF.INDEX);
		U16(0);
		U32(0);
		mSegments.Add(mBytes.Count);
		U16(0);
		U16(LF.FIELDLIST);
		mBytes.AddRange(member);
	}

	/// The records have to be in the reverse order, as they can refer only to those before them.
	public TypeIndex AddTo(TypeTable table)
	{
		TypeIndex result = default;
		int end = mBytes.Count;
		for (int i = mSegments.Count - 1; i >= 0; i--)
		{
			let segment = Span<uint8>(mBytes.Ptr + mSegments[i], end - mSegments[i]);
			if (i != mSegments.Count - 1)
			{
				for (int j < 4)
					segment[segment.Length - 4 + j] = (uint8)(result.mIndex >> (j * 8));
			}
			result = table.Insert(segment);
			end = mSegments[i];
		}
		return result;
	}
}

/// The records of .debug$T, each of them once.
class TypeTable
{
	BumpAllocator mAlloc = new .() ~ delete _;
	List<Span<uint8>> mRecords = new .() ~ delete _;
	Dictionary<StringView, uint32> mIndices = new .() ~ delete _;
	/// Computed on demand.
	Dictionary<uint32, String> mNames = new .() ~ DeleteDictionaryAndValues!(_);

	public int Count => mRecords.Count;
	public bool IsEmpty => mRecords.IsEmpty;
	public Span<uint8> this[int index] => mRecords[index];

	public TypeIndex Insert(Span<uint8> record)
	{
		let length = record.Length - 2;
		record[0] = (uint8)length;
		record[1] = (uint8)(length >> 8);
		if (mIndices.TryGetValue(.((char8*)record.Ptr, record.Length), let known))
			return .(known);
		let copy = (uint8*)mAlloc.Alloc(record.Length, 4);
		Internal.MemCpy(copy, record.Ptr, record.Length);
		let index = TypeIndex.cFirstNonSimple + (uint32)mRecords.Count;
		mRecords.Add(.(copy, record.Length));
		mIndices.Add(.((char8*)copy, record.Length), index);
		return .(index);
	}

	public TypeIndex Insert(TypeRecordWriter writer)
	{
		writer.Pad();
		return Insert(Span<uint8>(writer.mBytes.Ptr, writer.mBytes.Count));
	}

	/// Hashes of the records that do not depend on the numbers of the types, as they have the hashes of the types that they refer to in place of these.
	// Port of llvm/lib/DebugInfo/CodeView/TypeHashing.cpp
	public void ComputeHashes(List<uint8[8]> hashes)
	{
		let references = scope List<int>();
		let data = scope List<uint8>();
		for (let record in mRecords)
		{
			references.Clear();
			FindReferences(record, references);
			data.Clear();
			int offset = 0;
			for (let reference in references)
			{
				data.AddRange(record.Slice(offset, reference - offset));
				let index = (uint32)record[reference] | ((uint32)record[reference + 1] << 8) | ((uint32)record[reference + 2] << 16) |
					((uint32)record[reference + 3] << 24);
				if (index < TypeIndex.cFirstNonSimple)
					data.AddRange(record.Slice(reference, 4));
				else
				{
					var hash = hashes[(int)(index - TypeIndex.cFirstNonSimple)];
					data.AddRange(Span<uint8>(&hash, 8));
				}
				offset = reference + 4;
			}
			data.AddRange(record.Slice(offset));
			let full = BLAKE3.Hash(.(data.Ptr, data.Count));
			uint8[8] hash = ?;
			for (int i < 8)
				hash[i] = full[i];
			hashes.Add(hash);
		}
	}

	/// Where a record has type indices.
	static void FindReferences(Span<uint8> record, List<int> references)
	{
		var reader = TypeRecordReader(record);
		void Indices(int count)
		{
			for (int i < count)
			{
				references.Add(record.Length - reader.Remaining);
				reader.Skip(4);
			}
		}
		switch (reader.mKind)
		{
		case LF.MODIFIER, LF.ENUM, LF.BITFIELD, LF.STRING_ID:
			if (reader.mKind == LF.ENUM)
			{
				reader.Skip(4);
				Indices(2);
			}
			else
				Indices(1);
		case LF.POINTER:
			Indices(1);
			let mode = CVPointer.GetMode(reader.U32());
			if ((mode == CVPointer.cToDataMember) || (mode == CVPointer.cToMemberFunction))
				Indices(1);
		case LF.PROCEDURE:
			Indices(1);
			reader.Skip(4);
			Indices(1);
		case LF.MFUNCTION:
			Indices(3);
			reader.Skip(4);
			Indices(1);
		case LF.ARGLIST: Indices((int)reader.U32());
		case LF.BUILDINFO: Indices(reader.U16());
		case LF.ARRAY, LF.FUNC_ID, LF.MFUNC_ID, LF.UDT_SRC_LINE: Indices(2);
		case LF.CLASS, LF.STRUCTURE:
			reader.Skip(4);
			Indices(3);
		case LF.UNION:
			reader.Skip(4);
			Indices(1);
		case LF.VTSHAPE:
		case LF.METHODLIST:
			while (!reader.IsAtEnd)
			{
				let kind = (reader.U16() >> 2) & 7;
				reader.Skip(2);
				Indices(1);
				if ((kind == 4) || (kind == 6))
					reader.Skip(4);
			}
		case LF.FIELDLIST:
			while (!reader.IsAtEnd)
			{
				switch (reader.U16())
				{
				case LF.BCLASS:
					reader.Skip(2);
					Indices(1);
					reader.Unsigned();
				case LF.VBCLASS, LF.IVBCLASS:
					reader.Skip(2);
					Indices(2);
					reader.Unsigned();
					reader.Unsigned();
				case LF.ENUMERATE:
					reader.Skip(2);
					reader.Unsigned();
					reader.Text();
				case LF.MEMBER:
					reader.Skip(2);
					Indices(1);
					reader.Unsigned();
					reader.Text();
				case LF.STMEMBER, LF.METHOD, LF.NESTTYPE:
					reader.Skip(2);
					Indices(1);
					reader.Text();
				case LF.ONEMETHOD:
					let kind = (reader.U16() >> 2) & 7;
					Indices(1);
					if ((kind == 4) || (kind == 6))
						reader.Skip(4);
					reader.Text();
				case LF.VFUNCTAB, LF.INDEX:
					reader.Skip(2);
					Indices(1);
				default: Runtime.FatalError("unexpected kind of a member for CodeView");
				}
				reader.SkipPadding();
			}
		default: Runtime.FatalError("unexpected kind of a type record for CodeView");
		}
	}

	/// What a type is called in comments.
	public StringView GetName(TypeIndex index)
	{
		if (index.IsSimple)
			return index.SimpleName;
		if (mNames.TryGetValue(index.mIndex, let known))
			return known;
		let name = new String();
		ComputeName(index, name);
		mNames[index.mIndex] = name;
		return name;
	}

	// Port of llvm/lib/DebugInfo/CodeView/RecordName.cpp
	void ComputeName(TypeIndex index, String name)
	{
		var reader = TypeRecordReader(mRecords[(int)(index.mIndex - TypeIndex.cFirstNonSimple)]);
		switch (reader.mKind)
		{
		case LF.FIELDLIST: name.Append("<field list>");
		case LF.STRING_ID:
			reader.Skip(4);
			name.Append(reader.Text());
		case LF.FUNC_ID, LF.MFUNC_ID, LF.ARRAY:
			reader.Skip(8);
			if (reader.mKind == LF.ARRAY)
				reader.Unsigned();
			name.Append(reader.Text());
		case LF.ARGLIST:
			name.Append('(');
			let count = reader.U32();
			for (uint32 i < count)
			{
				let argument = reader.Index();
				if (argument.mIndex < index.mIndex)
					name.Append(GetName(argument));
				else
					name.AppendF($"<unknown 0x{argument.mIndex:X}>");
				if (i + 1 != count)
					name.Append(", ");
			}
			name.Append(')');
		case LF.CLASS, LF.STRUCTURE:
			reader.Skip(16);
			reader.Unsigned();
			name.Append(reader.Text());
		case LF.UNION:
			reader.Skip(8);
			reader.Unsigned();
			name.Append(reader.Text());
		case LF.ENUM:
			reader.Skip(12);
			name.Append(reader.Text());
		case LF.PROCEDURE:
			let result = reader.Index();
			reader.Skip(4);
			name.AppendF($"{GetName(result)} ");
			name.Append(GetName(reader.Index()));
		case LF.MFUNCTION:
			let result = reader.Index(), parent = reader.Index();
			reader.Skip(8);
			name.AppendF($"{GetName(result)} {GetName(parent)}::");
			name.Append(GetName(reader.Index()));
		case LF.POINTER:
			let pointee = reader.Index();
			let attributes = reader.U32();
			name.Append(GetName(pointee));
			let mode = CVPointer.GetMode(attributes);
			if ((mode == CVPointer.cToDataMember) || (mode == CVPointer.cToMemberFunction))
			{
				name.AppendF($" {GetName(reader.Index())}::*");
				break;
			}
			name.Append((mode == CVPointer.cLValueReference) ? "&" : (mode == CVPointer.cRValueReference) ? "&&" : "*");
			// Qualifiers in pointer records apply to the pointer, not the pointee, so they go on the right.
			if ((attributes & CVPointer.cConst) != 0)
				name.Append(" const");
			if ((attributes & CVPointer.cVolatile) != 0)
				name.Append(" volatile");
			if ((attributes & CVPointer.cUnaligned) != 0)
				name.Append(" __unaligned");
			if ((attributes & CVPointer.cRestrict) != 0)
				name.Append(" __restrict");
		case LF.MODIFIER:
			let modified = reader.Index();
			let modifiers = reader.U16();
			if ((modifiers & 1) != 0)
				name.Append("const ");
			if ((modifiers & 2) != 0)
				name.Append("volatile ");
			if ((modifiers & 4) != 0)
				name.Append("__unaligned ");
			name.Append(GetName(modified));
		case LF.VTSHAPE: name.AppendF($"<vftable {reader.U16()} methods>");
		default: // The others have no name.
		}
	}
}

/// The attributes of LF_POINTER
static class CVPointer
{
	public const uint32 cNear32 = 0xa, cNear64 = 0xc;
	public const uint32 cPointer = 0, cLValueReference = 1, cToDataMember = 2, cToMemberFunction = 3, cRValueReference = 4;
	public const uint32 cFlat32 = 0x100, cVolatile = 0x200, cConst = 0x400, cUnaligned = 0x800, cRestrict = 0x1000, cLValueRefThis = 0x100000,
		cRValueRefThis = 0x200000;

	public static uint32 GetKind(uint32 attributes) => attributes & 0x1f;
	public static uint32 GetMode(uint32 attributes) => (attributes >> 5) & 7;
	public static uint32 GetSize(uint32 attributes) => (attributes >> 13) & 0xff;
	public static uint32 GetAttributes(uint32 kind, uint32 mode, uint32 options, uint8 size) => kind | options | (mode << 5) | ((uint32)size << 13);
}

/// Reads the fields of a record in the table.
struct TypeRecordReader
{
	Span<uint8> mRest;
	public readonly uint16 mKind;

	public this(Span<uint8> record)
	{
		mKind = (uint16)record[2] | ((uint16)record[3] << 8);
		mRest = record.Slice(4);
	}

	public bool IsAtEnd => mRest.IsEmpty;
	public int Remaining => mRest.Length;

	uint64 Read(int size) mut
	{
		uint64 result = 0;
		for (int i < size)
			result |= (uint64)mRest[i] << (i * 8);
		mRest.RemoveFromStart(size);
		return result;
	}

	public void Skip(int size) mut => mRest.RemoveFromStart(size);
	public uint8 U8() mut => (uint8)Read(1);
	public uint16 U16() mut => (uint16)Read(2);
	public uint32 U32() mut => (uint32)Read(4);
	public TypeIndex Index() mut => .(U32());

	/// The writers of types store only numbers without a sign.
	public uint64 Unsigned() mut
	{
		let value = U16();
		switch (value)
		{
		case LF.USHORT: return Read(2);
		case LF.ULONG: return Read(4);
		case LF.UQUADWORD: return Read(8);
		default: return value;
		}
	}

	/// Without the null byte at the end, which follows it in memory.
	public StringView Text() mut
	{
		int length = 0;
		while (mRest[length] != 0)
			length++;
		let result = StringView((char8*)mRest.Ptr, length);
		mRest.RemoveFromStart(length + 1);
		return result;
	}

	/// After a member of a field list.
	public void SkipPadding() mut
	{
		if (!mRest.IsEmpty && (mRest[0] >= LF.PAD0))
			mRest.RemoveFromStart(mRest[0] & 0xf);
	}
}
