// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/DataExtractor.cpp
using System;

namespace BeefLLVM.Support;

/// Reads numbers and strings out of a buffer. Nothing outside of it is ever read.
struct DataExtractor
{
	/// Why a read failed; the text is made on demand.
	public struct Error
	{
		public enum Kind { case None, UnexpectedEnd, BeyondEnd, NoTerminator, LEB128, ReservedLength; }

		public Kind mKind;
		public uint64 mOffset, mSize, mEnd;
		public StringView mDetail;

		public override void ToString(String strBuffer)
		{
			switch (mKind)
			{
			case .None:
			case .UnexpectedEnd:
				strBuffer.AppendF("unexpected end of data at offset 0x{0:x} while reading [0x{1:x}, 0x{2:x})", mSize, mOffset, mEnd);
			case .BeyondEnd:
				strBuffer.AppendF("offset 0x{0:x} is beyond the end of data at 0x{1:x}", mOffset, mSize);
			case .NoTerminator:
				strBuffer.AppendF("no null terminated string at offset 0x{0:x}", mOffset);
			case .LEB128:
				strBuffer.Append("unable to decode LEB128 at offset 0x");
				OutStream.AppendHex(strBuffer, mOffset, 8);
				strBuffer.Append(": ", mDetail);
			case .ReservedLength:
				strBuffer.Append("unsupported reserved unit length of value 0x");
				OutStream.AppendHex(strBuffer, mOffset, 8);
			}
		}
	}

	/// A position. After the first failure, reads return zeros and do not move it.
	public struct Cursor
	{
		public uint64 mOffset;
		public Error mError;

		public this(uint64 offset = 0)
		{
			mOffset = offset;
			mError = default;
		}

		public bool HasFailed => mError.mKind != .None;
	}

	public Span<uint8> mData;
	public bool mIsLE;
	public uint8 mAddressSize;

	public this(Span<uint8> data, bool isLE, uint8 addressSize = 0)
	{
		mData = data;
		mIsLE = isLE;
		mAddressSize = addressSize;
	}

	public uint64 Size => (.)mData.Length;
	public bool IsValidOffset(uint64 offset) => offset < Size;
	public bool IsValidRange(uint64 offset, uint64 length) => (offset &+ length >= offset) && ((length == 0) ? (offset <= Size) : (offset &+ length - 1 < Size));
	public bool IsEnd(Cursor cursor) => cursor.mOffset == Size;

	[Inline]
	bool PrepareRead(ref Cursor cursor, uint64 length)
	{
		if (cursor.HasFailed)
			return false;
		let offset = cursor.mOffset;
		if ((offset <= Size) && (length <= Size - offset))
			return true;
		cursor.mError.mKind = (offset <= Size) ? .UnexpectedEnd : .BeyondEnd;
		cursor.mError.mOffset = offset;
		cursor.mError.mSize = Size;
		cursor.mError.mEnd = offset &+ length;
		return false;
	}

	/// An integer of one to eight bytes.
	public uint64 Unsigned(ref Cursor cursor, int size)
	{
		if (!PrepareRead(ref cursor, (.)size))
			return 0;
		let start = mData.Ptr + (int)cursor.mOffset;
		uint64 value = 0;
		for (int i < size)
			value = (value << 8) | start[mIsLE ? (size - 1 - i) : i];
		cursor.mOffset += (.)size;
		return value;
	}

	public int64 Signed(ref Cursor cursor, int size)
	{
		let shift = 64 - size * 8;
		return (int64)(Unsigned(ref cursor, size) << shift) >> shift;
	}

	public uint8 U8(ref Cursor cursor) => (.)Unsigned(ref cursor, 1);
	public uint16 U16(ref Cursor cursor) => (.)Unsigned(ref cursor, 2);
	public uint32 U32(ref Cursor cursor) => (.)Unsigned(ref cursor, 4);
	public uint64 U64(ref Cursor cursor) => Unsigned(ref cursor, 8);
	public uint64 Address(ref Cursor cursor) => Unsigned(ref cursor, mAddressSize);

	/// Zero, without a move, where there is not enough data.
	public uint64 Unsigned(ref uint64 offset, int size)
	{
		var cursor = Cursor(offset);
		let value = Unsigned(ref cursor, size);
		offset = cursor.mOffset;
		return value;
	}

	public int64 Signed(ref uint64 offset, int size)
	{
		let shift = 64 - size * 8;
		return (int64)(Unsigned(ref offset, size) << shift) >> shift;
	}

	public uint8 U8(ref uint64 offset) => (.)Unsigned(ref offset, 1);
	public uint16 U16(ref uint64 offset) => (.)Unsigned(ref offset, 2);
	public uint32 U32(ref uint64 offset) => (.)Unsigned(ref offset, 4);
	public uint64 U64(ref uint64 offset) => Unsigned(ref offset, 8);

	void FailLEB(ref Cursor cursor, StringView detail)
	{
		cursor.mError.mKind = .LEB128;
		cursor.mError.mOffset = cursor.mOffset;
		cursor.mError.mDetail = detail;
	}

	public uint64 ULEB128(ref Cursor cursor)
	{
		if (cursor.HasFailed)
			return 0;
		uint64 value = 0;
		int shift = 0;
		for (uint64 i = cursor.mOffset;; i++)
		{
			if (i >= Size)
			{
				FailLEB(ref cursor, "malformed uleb128, extends past end");
				return 0;
			}
			let byte = mData[(int)i];
			let slice = (uint64)byte & 0x7F;
			if ((shift >= 63) && (((shift == 63) && (slice > 1)) || ((shift > 63) && (slice != 0))))
			{
				FailLEB(ref cursor, "uleb128 too big for uint64");
				return 0;
			}
			if (shift < 64)
				value |= slice << shift;
			shift += 7;
			if (byte < 0x80)
			{
				cursor.mOffset = i + 1;
				return value;
			}
		}
	}

	public int64 SLEB128(ref Cursor cursor)
	{
		if (cursor.HasFailed)
			return 0;
		int64 value = 0;
		int shift = 0;
		for (uint64 i = cursor.mOffset;; i++)
		{
			if (i >= Size)
			{
				FailLEB(ref cursor, "malformed sleb128, extends past end");
				return 0;
			}
			let byte = mData[(int)i];
			let slice = (uint64)byte & 0x7F;
			if (((shift == 63) && (slice != 0) && (slice != 0x7F)) || ((shift > 63) && (slice != ((value < 0) ? 0x7F : 0))))
			{
				FailLEB(ref cursor, "sleb128 too big for int64");
				return 0;
			}
			if (shift < 64)
				value |= (int64)(slice << shift);
			shift += 7;
			if (byte < 0x80)
			{
				if ((shift < 64) && ((byte & 0x40) != 0))
					value |= (int64)(uint64.MaxValue << shift);
				cursor.mOffset = i + 1;
				return value;
			}
		}
	}

	public uint64 ULEB128(ref uint64 offset)
	{
		var cursor = Cursor(offset);
		let value = ULEB128(ref cursor);
		offset = cursor.mOffset;
		return value;
	}

	public int64 SLEB128(ref uint64 offset)
	{
		var cursor = Cursor(offset);
		let value = SLEB128(ref cursor);
		offset = cursor.mOffset;
		return value;
	}

	/// The text up to the next zero byte.
	public StringView CStr(ref Cursor cursor)
	{
		if (cursor.HasFailed)
			return default;
		for (uint64 i = cursor.mOffset; i < Size; i++)
		{
			if (mData[(int)i] == 0)
			{
				let text = StringView((char8*)mData.Ptr + (int)cursor.mOffset, (int)(i - cursor.mOffset));
				cursor.mOffset = i + 1;
				return text;
			}
		}
		cursor.mError.mKind = .NoTerminator;
		cursor.mError.mOffset = cursor.mOffset;
		return default;
	}

	public StringView CStr(ref uint64 offset)
	{
		var cursor = Cursor(offset);
		let text = CStr(ref cursor);
		offset = cursor.mOffset;
		return text;
	}

	public Span<uint8> Bytes(ref Cursor cursor, uint64 length)
	{
		if (!PrepareRead(ref cursor, length))
			return default;
		let bytes = mData.Slice((int)cursor.mOffset, (int)length);
		cursor.mOffset += length;
		return bytes;
	}

	public Span<uint8> Bytes(ref uint64 offset, uint64 length)
	{
		var cursor = Cursor(offset);
		let bytes = Bytes(ref cursor, length);
		offset = cursor.mOffset;
		return bytes;
	}

	public void Skip(ref Cursor cursor, uint64 length)
	{
		if (PrepareRead(ref cursor, length))
			cursor.mOffset += length;
	}
}
