// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/ProfileData/InstrProfReader.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.Support;

namespace BeefLLVM.ProfileData;

/// Reads the counters that an instrumented program wrote, in one of several formats.
abstract class InstrProfReader
{
	TextArena mText = new .() ~ delete _;
	protected Span<uint8> mData;
	public InstrProfKind mKind;
	/// 0 for text
	public int mVersion;
	protected InstrProfSymtab mSymbols = new .() ~ delete _;
	public List<TemporalTrace> mTraces = new .() ~ DeleteContainerAndItems!(_);
	public uint64 mTraceStreamSize;
	/// What is known about the last error besides its kind
	public String mDetail = new .() ~ delete _;
	/// Of the programs that wrote the profile
	public List<Span<uint8>> mBinaryIds = new .() ~ delete _;
	protected NamedInstrProfRecord mRecord = new .() ~ delete _;

	public virtual InstrProfSymtab Symbols => mSymbols;

	protected abstract InstrProfError ReadHeader();
	/// The next function, or EndOfFile. The record is valid until the next call.
	public abstract InstrProfError Next(out NamedInstrProfRecord record);
	/// Completes mTraces after the last function.
	public virtual void FinishTraces(uint64 weight) {}

	protected InstrProfError Fail(InstrProfError error, StringView detail = "")
	{
		mDetail.Set(detail);
		return error;
	}

	/// An error comes with the text about it in detail.
	public static Result<InstrProfReader, InstrProfError> Create(StringView path, String detail)
	{
		let text = new TextArena();
		switch (CommandLine.ReadFile(path, text))
		{
		case .Ok(let data):
			return Create(data, detail, text);
		case .Err(let message):
			detail.Set(message);
			delete text;
			return .Err(.CannotOpen);
		}
	}

	/// The reader takes ownership of text, to which data can belong.
	public static Result<InstrProfReader, InstrProfError> Create(Span<uint8> data, String detail, TextArena text = null)
	{
		InstrProfReader reader = null;
		if (data.IsEmpty)
		{
			delete text;
			return .Err(.EmptyRawProfile);
		}
		if (IndexedInstrProfReader.HasFormat(data))
			reader = new IndexedInstrProfReader();
		else if (RawInstrProfReader.HasFormat(data))
			reader = new RawInstrProfReader();
		else if (TextInstrProfReader.HasFormat(data))
			reader = new TextInstrProfReader();
		else
		{
			delete text;
			return .Err(.UnrecognizedFormat);
		}
		if (text != null)
		{
			delete reader.mText;
			reader.mText = text;
		}
		reader.mData = data;
		let error = reader.ReadHeader();
		if (error == .Success)
			return reader;
		detail.Set(reader.mDetail);
		delete reader;
		return .Err(error);
	}

	protected static uint64 Load(uint8* data, int size, bool isBigEndian = false)
	{
		uint64 value = 0;
		for (int i < size)
			value |= (uint64)data[i] << (isBigEndian ? (size - 1 - i) * 8 : i * 8);
		return value;
	}

	protected InstrProfError ReadBinaryIds(Span<uint8> data, bool isBigEndian)
	{
		int offset = 0;
		while (offset < data.Length)
		{
			if (data.Length - offset < 8)
				return Fail(.Malformed, "not enough data to read binary id length");
			let length = Load(data.Ptr + offset, 8, isBigEndian);
			offset += 8;
			if (length == 0)
				return Fail(.Malformed, "binary id length is 0");
			if ((length > (uint64)data.Length) || (data.Length - offset < Math.Align((int)length, 8)))
				return Fail(.Malformed, "not enough data to read binary id data");
			mBinaryIds.Add(data.Slice(offset, (int)length));
			offset += Math.Align((int)length, 8);
		}
		return .Success;
	}

	public void PrintBinaryIds(String result)
	{
		result.Append("Binary IDs: \n");
		for (let id in mBinaryIds)
		{
			for (let byte in id)
				result.AppendF($"{byte:x2}");
			result.Append('\n');
		}
	}

	/// Sums up what is left to read of a profile, for one of the two kinds of functions.
	public void AddTo(ref CountSum sum, bool isCS)
	{
		uint64 count = 0;
		while (Next(let record) == .Success)
		{
			if (mKind.HasFlag(.IRInstrumentation) && (InstrProfFormat.IsCS(record.mHash) != isCS))
				continue;
			record.AddTo(ref sum);
			count++;
		}
		sum.mEntries = count;
	}
}

class TextInstrProfReader : InstrProfReader
{
	/// What is left of the text, and its next line without blank ones and comments
	StringView mRest;
	StringView mLine;
	bool mIsAtEnd;

	public static bool HasFormat(Span<uint8> data)
	{
		for (int i < Math.Min(data.Length, 8))
		{
			if (!(((data[i] >= 0x20) && (data[i] < 0x7F)) || ((data[i] >= 9) && (data[i] <= 13))))
				return false;
		}
		return true;
	}

	void Advance()
	{
		while (!mRest.IsEmpty)
		{
			let end = mRest.IndexOf('\n');
			var line = (end < 0) ? mRest : mRest.Substring(0, end);
			mRest = (end < 0) ? "" : mRest.Substring(end + 1);
			if (line.EndsWith('\r'))
				line.RemoveFromEnd(1);
			if (!line.IsEmpty && (line[0] != '#'))
			{
				mLine = line;
				return;
			}
		}
		mLine = "";
		mIsAtEnd = true;
	}

	static bool DecimalNumber(StringView text, out uint64 value)
	{
		value = 0;
		if (text.IsEmpty)
			return false;
		for (let c in text.RawChars)
		{
			if ((c < '0') || (c > '9'))
				return false;
			let digit = (uint64)(c - '0');
			if (value > (uint64.MaxValue - digit) / 10)
				return false;
			value = value * 10 + digit;
		}
		return true;
	}

	protected override InstrProfError ReadHeader()
	{
		mRest = .((char8*)mData.Ptr, mData.Length);
		Advance();
		while (mLine.StartsWith(':'))
		{
			let flag = scope String(mLine.Substring(1))..ToLower();
			switch (flag)
			{
			case "ir": mKind |= .IRInstrumentation;
			case "fe": mKind |= .FrontendInstrumentation;
			case "csir": mKind |= .IRInstrumentation | .ContextSensitive;
			case "entry_first": mKind |= .FunctionEntryInstrumentation;
			case "not_entry_first": mKind &= ~.FunctionEntryInstrumentation;
			case "instrument_loop_entries": mKind |= .LoopEntriesInstrumentation;
			case "single_byte_coverage": mKind |= .SingleByteCoverage;
			case "temporal_prof_traces":
				mKind |= .TemporalProfile;
				let error = ReadTraces();
				if (error != .Success)
					return error;
			default: return Fail(.BadHeader);
			}
			Advance();
		}
		return .Success;
	}

	/// The next line has to be a number.
	InstrProfError NextNumber(out uint64 value)
	{
		value = 0;
		Advance();
		if (mIsAtEnd)
			return Fail(.EndOfFile);
		return CommandLine.ParseNumber(mLine, out value) ? .Success : Fail(.Malformed);
	}

	InstrProfError ReadTraces()
	{
		var error = NextNumber(let count);
		if (error == .Success)
			error = NextNumber(out mTraceStreamSize);
		for (uint64 i = 0; (i < count) && (error == .Success); i++)
		{
			error = NextNumber(let weight);
			if (error != .Success)
				break;
			Advance();
			if (mIsAtEnd)
				return Fail(.EndOfFile);
			let trace = new TemporalTrace();
			trace.mWeight = weight;
			for (var name in mLine.Split(',', .RemoveEmptyEntries))
				trace.mFunctions.Add(InstrProfFormat.Hash(name..Trim()));
			mTraces.Add(trace);
		}
		return error;
	}

	InstrProfError ReadCount(out uint64 value)
	{
		value = 0;
		if (mIsAtEnd)
			return Fail(.Truncated);
		if (!DecimalNumber(mLine, out value) || (value > uint32.MaxValue))
			return Fail(.Malformed);
		Advance();
		return .Success;
	}

	InstrProfError ReadValues(InstrProfRecord record)
	{
		// Anything else is the name of the next function.
		if (!DecimalNumber(mIsAtEnd ? "" : mLine, let kindCount) || (kindCount > uint32.MaxValue))
			return .Success;
		if ((kindCount == 0) || (kindCount > InstrProfFormat.cValueKinds))
			return Fail(.Malformed, "number of value kinds is invalid");
		Advance();
		for (uint64 i < kindCount)
		{
			var error = ReadCount(let kind);
			if (error != .Success)
				return error;
			if (kind >= InstrProfFormat.cValueKinds)
				return Fail(.Malformed, "value kind is invalid");
			error = ReadCount(let siteCount);
			if (error != .Success)
				return error;
			for (uint64 j < siteCount)
			{
				error = ReadCount(let valueCount);
				if (error != .Success)
					return error;
				let site = record.AddSite((.)kind);
				for (uint64 k < valueCount)
				{
					if (mIsAtEnd)
						return Fail(.Truncated);
					let colon = mLine.LastIndexOf(':');
					let name = (colon < 0) ? mLine : mLine.Substring(0, colon);
					let countText = (colon < 0) ? "" : mLine.Substring(colon + 1);
					uint64 value = 0;
					if (kind == InstrProfFormat.cMemOpSize)
					{
						if (!DecimalNumber(name, out value))
							return Fail(.Malformed);
					}
					else if (name != InstrProfFormat.cExternalSymbol)
					{
						error = (kind == InstrProfFormat.cVTableTarget) ? mSymbols.AddVTableName(name, mDetail) : mSymbols.AddName(name, mDetail);
						if (error != .Success)
							return error;
						value = InstrProfFormat.Hash(name);
					}
					if (!DecimalNumber(countText, let count))
						return Fail(.Malformed);
					site.Add(.(value, count));
					Advance();
				}
			}
		}
		return .Success;
	}

	public override InstrProfError Next(out NamedInstrProfRecord record)
	{
		record = mRecord;
		if (mIsAtEnd)
			return Fail(.EndOfFile);
		record.Clear();
		record.mName = mLine;
		Advance();
		let error = mSymbols.AddName(record.mName, mDetail);
		if (error != .Success)
			return error;
		if (mIsAtEnd)
			return Fail(.Truncated);
		if (!CommandLine.ParseNumber(mLine, out record.mHash))
			return Fail(.Malformed, "function hash is not a valid integer");
		Advance();
		if (mIsAtEnd)
			return Fail(.Truncated);
		if (!DecimalNumber(mLine, let count))
			return Fail(.Malformed, "number of counters is not a valid integer");
		Advance();
		if (count == 0)
			return Fail(.Malformed, "number of counters is zero");
		for (uint64 i < count)
		{
			if (mIsAtEnd)
				return Fail(.Truncated);
			if (!DecimalNumber(mLine, let value))
				return Fail(.Malformed, "count is invalid");
			record.mCounts.Add(value);
			Advance();
		}
		if (mLine.StartsWith('$'))
		{
			if (!CommandLine.ParseNumber(mLine.Substring(1)..Trim(), let size))
				return Fail(.Malformed, "number of bitmap bytes is not a valid integer");
			Advance();
			// Upstream counts with a byte, so that larger bitmaps never end.
			if (size > uint8.MaxValue)
				return Fail(.Truncated);
			for (uint64 i < size)
			{
				if (mIsAtEnd)
					return Fail(.Truncated);
				if (!CommandLine.ParseNumber(mLine, let byte) || (byte > uint8.MaxValue))
					return Fail(.Malformed, "bitmap byte is not a valid integer");
				record.mBitmap.Add((.)byte);
				Advance();
			}
		}
		return ReadValues(record);
	}
}

/// What the runtime library writes: a copy of the sections of the program
class RawInstrProfReader : InstrProfReader
{
	const uint64 cMagic = 0xFF6C70726F667281, cMagic32 = 0xFF6C70726F665281;
	const int cHeaderSize = 16 * 8;
	/// Larger counters are suspicious.
	const uint64 cMaxCounter = 1UL << 56;

	int mPointerSize;
	bool mIsBigEndian;
	uint64 mFlags;
	uint64 mCountersDelta, mBitmapDelta;
	/// Positions in the data
	int mEntry, mEntryEnd, mValues;
	int mCounters, mCountersEnd, mBitmap, mBitmapEnd;
	List<(uint64 time, uint64 name)> mTimes = new .() ~ delete _;
	InstrProfSymtab mOldSymbols;
	/// Called for values that are too large, if set
	public delegate void(InstrProfError error, StringView detail) mWarn;

	public ~this() { delete mOldSymbols; }

	public static bool HasFormat(Span<uint8> data)
	{
		if (data.Length < 8)
			return false;
		let magic = Load(data.Ptr, 8), swapped = Load(data.Ptr, 8, true);
		return (magic == cMagic) || (magic == cMagic32) || (swapped == cMagic) || (swapped == cMagic32);
	}

	uint64 At(int position, int size) => Load(mData.Ptr + position, size, mIsBigEndian);
	uint64 Pointer(int position) => At(position, mPointerSize);

	int EntrySize => (mPointerSize == 8) ? 64 : 48;
	int CounterSize => mKind.HasFlag(.SingleByteCoverage) ? 1 : 8;

	protected override InstrProfError ReadHeader()
	{
		if (mData.Length < cHeaderSize)
			return Fail(.BadHeader);
		let magic = Load(mData.Ptr, 8);
		mIsBigEndian = (magic != cMagic) && (magic != cMagic32);
		mPointerSize = (At(0, 8) == cMagic) ? 8 : 4;
		return ReadHeader(0);
	}

	InstrProfError ReadHeader(int start)
	{
		uint64 Field(int index) => At(start + index * 8, 8);
		mFlags = Field(1);
		mVersion = (.)(uint32)mFlags;
		mKind = .FromVersion(mFlags);
		if (mVersion != InstrProfFormat.cRawVersion)
			return Fail(.RawProfileVersionMismatch, scope $"Profile uses raw profile format version = {mVersion}; expected version = {InstrProfFormat.cRawVersion}\nPLEASE update this tool to version in the raw profile, or regenerate raw profile with expected version.");
		let size = (uint64)mData.Length;
		let binaryIdsSize = Field(2);
		if ((binaryIdsSize % 8 != 0) || (binaryIdsSize > size - (uint64)(start + cHeaderSize)))
			return Fail(.BadHeader);
		let error = ReadBinaryIds(mData.Slice(start + cHeaderSize, (.)binaryIdsSize), mIsBigEndian);
		if (error != .Success)
			return error;
		mCountersDelta = Field(10);
		mBitmapDelta = Field(11);
		let vtableEntrySize = (mPointerSize == 8) ? 24 : 16;
		// No part can be larger than the file. That keeps the sum from overflowing.
		for (let index in int[?](3, 4, 5, 6, 7, 8, 9, 13, 14))
		{
			if (Field(index) > size)
				return Fail(.BadHeader);
		}
		mEntry = start + cHeaderSize + (.)binaryIdsSize;
		mEntryEnd = mEntry + (int)Field(3) * EntrySize;
		mCounters = mEntryEnd + (.)Field(4);
		mCountersEnd = mCounters + (int)Field(5) * CounterSize;
		mBitmap = mCountersEnd + (.)Field(6);
		mBitmapEnd = mBitmap + (.)Field(7);
		let names = mBitmapEnd + (int)Field(8);
		let namesSize = (int)Field(9);
		let vtables = names + Math.Align(namesSize, 8);
		let vtablesSize = (int)Field(13) * vtableEntrySize;
		let vtableNames = vtables + Math.Align(vtablesSize, 8);
		let vtableNamesSize = (int)Field(14);
		mValues = vtableNames + Math.Align(vtableNamesSize, 8);
		if (mValues > mData.Length)
			return Fail(.BadHeader);
		// Names of records that were read before can belong to the symbols of another part.
		delete mOldSymbols;
		mOldSymbols = mSymbols;
		mSymbols = new .();
		var nameError = mSymbols.AddEncodedNames(mData.Slice(names, namesSize), false, mDetail);
		if (nameError == .Success)
			nameError = mSymbols.AddEncodedNames(mData.Slice(vtableNames, vtableNamesSize), true, mDetail);
		if (nameError != .Success)
			return nameError;
		for (int entry = mEntry; entry < mEntryEnd; entry += EntrySize)
		{
			let address = Pointer(entry + 16 + 2 * mPointerSize);
			if (address != 0)
				mSymbols.MapAddress(address, At(entry, 8));
		}
		for (int entry = vtables; entry < vtables + vtablesSize; entry += vtableEntrySize)
		{
			let address = Pointer(entry + 8);
			if (address != 0)
				mSymbols.MapVTable(address, address + At(entry + 8 + mPointerSize, 4), At(entry, 8));
		}
		return .Success;
	}

	InstrProfError ReadNextHeader()
	{
		int position = mValues;
		// There can be zeros as padding between the parts.
		while ((position < mData.Length) && (mData[position] == 0))
			position++;
		if (position >= mData.Length)
			return Fail(.EndOfFile);
		if (position + cHeaderSize > mData.Length)
			return Fail(.Malformed, "not enough space for another header");
		if (position % 8 != 0)
			return Fail(.Malformed, "insufficient padding");
		if (At(position, 8) != ((mPointerSize == 8) ? cMagic : cMagic32))
			return Fail(.BadMagic);
		return ReadHeader(position);
	}

	InstrProfError ReadCounters(InstrProfRecord record, int entry)
	{
		let count = (int)At(entry + 16 + 4 * mPointerSize, 4);
		if (count == 0)
			return Fail(.Malformed, "number of counters is zero");
		let offset = (int64)(Pointer(entry + 16) &- mCountersDelta);
		let size = mCountersEnd - mCounters;
		if (offset < 0)
			return Fail(.Malformed, scope $"counter offset {offset} is negative");
		if (offset >= size)
			return Fail(.Malformed, scope $"counter offset {offset} is greater than the maximum counter offset {size - 1}");
		let max = (size - offset) / CounterSize;
		if (count > max)
			return Fail(.Malformed, scope $"number of counters {count} is greater than the maximum number of counters {max}");
		for (int i = 0; i < count; i++)
		{
			let position = mCounters + offset + i * CounterSize;
			if ((i == 0) && mKind.HasFlag(.TemporalProfile))
			{
				if (position + 8 > mData.Length)
					return Fail(.Truncated);
				let time = At(position, 8);
				if ((time != 0) && (time != uint64.MaxValue))
				{
					mTimes.Add((time, At(entry, 8)));
					mTraceStreamSize = 1;
				}
				if (CounterSize == 1)
					i += 7;
				continue;
			}
			if (CounterSize == 1)
			{
				record.mCounts.Add((mData[position] == 0) ? 1 : 0);
				continue;
			}
			let value = At(position, 8);
			if ((value > cMaxCounter) && (mWarn != null))
				mWarn(.CounterValueTooLarge, scope $"{value}");
			record.mCounts.Add(value);
		}
		return .Success;
	}

	InstrProfError ReadBitmap(InstrProfRecord record, int entry)
	{
		// Behind the number of counters and three numbers of values, with two bytes of padding
		let count = (int)At(entry + 16 + 4 * mPointerSize + 12, 4);
		if (count == 0)
			return .Success;
		let offset = (int64)(Pointer(entry + 16 + mPointerSize) &- mBitmapDelta);
		let size = mBitmapEnd - mBitmap;
		if (offset < 0)
			return Fail(.Malformed, scope $"bitmap offset {offset} is negative");
		if (offset >= size)
			return Fail(.Malformed, scope $"bitmap offset {offset} is greater than the maximum bitmap offset {size - 1}");
		if (count > size - offset)
			return Fail(.Malformed, scope $"number of bitmap bytes {count} is greater than the maximum number of bitmap bytes {size - offset}");
		record.mBitmap.AddRange(mData.Slice(mBitmap + offset, count));
		return .Success;
	}

	public override InstrProfError Next(out NamedInstrProfRecord record)
	{
		record = mRecord;
		while (mEntry == mEntryEnd)
		{
			let error = ReadNextHeader();
			if (error != .Success)
				return error;
		}
		record.Clear();
		record.mName = mSymbols.GetName(At(mEntry, 8));
		record.mHash = At(mEntry + 8, 8);
		var error = ReadCounters(record, mEntry);
		if (error == .Success)
			error = ReadBitmap(record, mEntry);
		if (error != .Success)
			return error;
		let sites = mEntry + 16 + 4 * mPointerSize + 4;
		if ((At(sites, 2) | At(sites + 2, 2) | At(sites + 4, 2)) != 0)
		{
			mDetail.Clear();
			error = record.Deserialize(mData.Slice(mValues), mIsBigEndian, mSymbols, mDetail, let size);
			if (error != .Success)
				return error;
			mValues += size;
		}
		// The offsets are relative to the entries.
		mCountersDelta = mCountersDelta &- (uint64)EntrySize;
		mBitmapDelta = mBitmapDelta &- (uint64)EntrySize;
		mEntry += EntrySize;
		return .Success;
	}

	public override void FinishTraces(uint64 weight)
	{
		if (mTimes.IsEmpty)
			return;
		mTimes.Sort(scope (a, b) => (a.time != b.time) ? a.time <=> b.time : a.name <=> b.name);
		let trace = new TemporalTrace();
		trace.mWeight = weight;
		for (let entry in mTimes)
			trace.mFunctions.Add(entry.name);
		ClearAndDeleteItems!(mTraces);
		mTraces.Add(trace);
	}
}

/// A file with an index by names, for compilers
class IndexedInstrProfReader : InstrProfReader
{
	public const uint64 cMagic = 0x8169666f72706cff;

	public ProfileSummary mSummary ~ delete _;
	public ProfileSummary mCSSummary ~ delete _;
	/// Null if there is none.
	public IndexedMemProfReader mMemory ~ delete _;
	Span<uint8> mVTableNames;
	bool mHasSymbols;
	/// Position of the offsets of the buckets and their number
	int mBuckets, mBucketCount;
	uint64 mEntryCount;
	/// Position of the next key for Next, and how many are left in all and in its bucket
	int mStart, mPosition, mLeftInBucket;
	uint64 mLeft;
	List<NamedInstrProfRecord> mRecords = new .() ~ DeleteContainerAndItems!(_);
	int mNextRecord;

	public static bool HasFormat(Span<uint8> data) => (data.Length >= 8) && (Load(data.Ptr, 8) == cMagic);

	uint64 At(int position) => Load(mData.Ptr + position, 8);
	bool IsInside(uint64 position, uint64 size = 8) => (position <= (uint64)mData.Length) && (size <= (uint64)mData.Length - position);

	InstrProfError ReadSummary(ref int position, bool isCS)
	{
		ProfileSummary summary;
		if (mVersion < 4)
			summary = scope ProfileSummaryBuilder().GetSummary(.Instr);
		else
		{
			if (!IsInside((.)position, 16))
				return Fail(.Truncated);
			let fields = At(position), cutoffs = At(position + 8);
			let size = (uint64)mData.Length;
			if ((fields < 6) || (fields > size) || (cutoffs > size) || !IsInside((.)position, 16 + fields * 8 + cutoffs * 24))
				return Fail(.Truncated);
			summary = new .();
			summary.mKind = isCS ? .CSInstr : .Instr;
			uint64 Field(int index) => At(position + 16 + index * 8);
			summary.mNumFunctions = (.)Field(0);
			summary.mNumCounts = (.)Field(1);
			summary.mMaxFunctionCount = Field(2);
			summary.mMaxCount = Field(3);
			summary.mMaxInternalCount = Field(4);
			summary.mTotalCount = Field(5);
			position += 16 + (int)fields * 8;
			for (uint64 i < cutoffs)
			{
				summary.mDetailed.Add(.((uint32)At(position), At(position + 8), At(position + 16)));
				position += 24;
			}
		}
		if (isCS)
			mCSSummary = summary;
		else
			mSummary = summary;
		return .Success;
	}

	protected override InstrProfError ReadHeader()
	{
		if (mData.Length < 40)
			return Fail(.Truncated);
		let flags = At(8);
		mVersion = (.)(uint32)flags;
		if (mVersion > InstrProfFormat.cIndexedVersion)
			return Fail(.UnsupportedVersion);
		mKind = .FromVersion(flags);
		let headerSize = (mVersion >= 12) ? 72 : (mVersion >= 10) ? 64 : (mVersion == 9) ? 56 : (mVersion == 8) ? 48 : 40;
		if (mData.Length < headerSize)
			return Fail(.Truncated);
		int position = headerSize;
		var error = ReadSummary(ref position, false);
		if ((error == .Success) && mKind.HasFlag(.ContextSensitive))
			error = ReadSummary(ref position, true);
		if (error != .Success)
			return error;
		if (At(24) != 0)
			return Fail(.UnsupportedHashType);
		let table = At(32);
		if (!IsInside(table, 16))
			return Fail(.Truncated);
		mBucketCount = (.)At((.)table);
		mEntryCount = At((.)table + 8);
		mBuckets = (int)table + 16;
		if ((mBucketCount <= 0) || (mBucketCount > mData.Length) || !IsInside((.)mBuckets, (.)mBucketCount * 8))
			return Fail(.Truncated);
		mStart = mPosition = position;
		mLeft = mEntryCount;
		if (mKind.HasFlag(.MemProf) && (mVersion >= 8))
		{
			mMemory = new .();
			let detail = scope String();
			error = mMemory.Open(mData, At(40), detail);
			if (error != .Success)
				return Fail(error, detail);
		}
		if (mVersion >= 9)
		{
			let ids = At(48);
			if (!IsInside(ids) || !IsInside(ids + 8, At((.)ids)))
				return Fail(.Malformed, "corrupted binary ids");
			if (At((.)ids) % 8 != 0)
				return Fail(.BadHeader);
			error = ReadBinaryIds(mData.Slice((int)ids + 8, (.)At((.)ids)), false);
			if (error != .Success)
				return error;
		}
		if (mVersion >= 12)
		{
			let names = At(64);
			if (!IsInside(names) || !IsInside(names + 8, At((.)names)))
				return Fail(.Truncated);
			mVTableNames = mData.Slice((int)names + 8, (.)At((.)names));
		}
		if ((mVersion >= 10) && mKind.HasFlag(.TemporalProfile))
		{
			var traces = At(56);
			if (!IsInside(traces, 16))
				return Fail(.Truncated);
			let count = At((.)traces);
			mTraceStreamSize = At((.)traces + 8);
			traces += 16;
			for (uint64 i < count)
			{
				if (!IsInside(traces, 16))
					return Fail(.Truncated);
				let functions = At((.)traces + 8);
				if ((functions > (uint64)mData.Length) || !IsInside(traces + 16, functions * 8))
					return Fail(.Truncated);
				let trace = new TemporalTrace();
				trace.mWeight = At((.)traces);
				for (uint64 j < functions)
					trace.mFunctions.Add(At((.)(traces + 16 + j * 8)));
				mTraces.Add(trace);
				traces += 16 + functions * 8;
			}
		}
		return .Success;
	}

	/// The records of a key at its position in the table. None are left after an error.
	InstrProfError ReadRecords(StringView name, Span<uint8> data)
	{
		for (let record in mRecords)
			delete record;
		mRecords.Clear();
		mNextRecord = 0;
		int offset = 0;
		bool isValid = data.Length % 8 == 0;
		bool Read(ref uint64 value)
		{
			if (offset + 8 > data.Length)
				return false;
			value = Load(data.Ptr + offset, 8);
			offset += 8;
			return true;
		}
		while (isValid && (offset < data.Length))
		{
			let record = new NamedInstrProfRecord();
			mRecords.Add(record);
			record.mName = name;
			uint64 count = (uint64)data.Length / 8 - 1, value = 0;
			isValid = Read(ref record.mHash) && ((mVersion == 1) || Read(ref count));
			for (uint64 i = 0; isValid && (i < count); i++)
			{
				isValid = Read(ref value);
				record.mCounts.Add(value);
			}
			if (isValid && (mVersion > 10))
			{
				isValid = Read(ref count);
				for (uint64 i = 0; isValid && (i < count); i++)
				{
					isValid = Read(ref value);
					record.mBitmap.Add((.)value);
				}
			}
			if (isValid && (mVersion > 2))
			{
				isValid = record.Deserialize(data.Slice(offset), false, null, mDetail, let size) == .Success;
				offset += size;
			}
		}
		if (isValid && !mRecords.IsEmpty)
			return .Success;
		for (let record in mRecords)
			delete record;
		mRecords.Clear();
		return Fail(.Malformed, "profile data is empty");
	}

	/// The name and the records behind the hash of an entry, and where the next one starts
	bool GetEntry(int position, out StringView name, out Span<uint8> data, out int end)
	{
		name = default;
		data = default;
		end = 0;
		if (!IsInside((.)position, 16))
			return false;
		let nameSize = At(position), size = At(position + 8);
		let start = (uint64)position + 16;
		if (!IsInside(start, nameSize) || !IsInside(start + nameSize, size))
			return false;
		name = .((char8*)mData.Ptr + start, (.)nameSize);
		data = mData.Slice((.)(start + nameSize), (.)size);
		end = (.)(start + nameSize + size);
		return true;
	}

	/// Goes to the next key in the order of the file. Each bucket starts with the number of its entries.
	static bool Step(IndexedInstrProfReader reader, ref int position, ref int inBucket, ref uint64 left, out StringView name, out Span<uint8> data)
	{
		name = default;
		data = default;
		if (left == 0)
			return false;
		if (inBucket == 0)
		{
			if (!reader.IsInside((.)position, 2))
				return false;
			inBucket = (.)Load(reader.mData.Ptr + position, 2);
			position += 2;
		}
		if (!reader.GetEntry(position + 8, out name, out data, let end))
			return false;
		position = end;
		inBucket--;
		left--;
		return true;
	}

	public override InstrProfError Next(out NamedInstrProfRecord record)
	{
		record = null;
		if (mNextRecord >= mRecords.Count)
		{
			if (mLeft == 0)
				return Fail(.EndOfFile);
			if (!Step(this, ref mPosition, ref mLeftInBucket, ref mLeft, let name, let data))
				return Fail(.Truncated);
			let error = ReadRecords(name, data);
			if (error != .Success)
				return error;
		}
		record = mRecords[mNextRecord++];
		return .Success;
	}

	public override InstrProfSymtab Symbols
	{
		get
		{
			if (!mHasSymbols)
			{
				mHasSymbols = true;
				let detail = scope String();
				mSymbols.AddEncodedNames(mVTableNames, true, detail);
				int position = mStart, inBucket = 0;
				var left = mEntryCount;
				while (Step(this, ref position, ref inBucket, ref left, let name, ?))
					mSymbols.AddName(name, detail);
			}
			return mSymbols;
		}
	}

	InstrProfError FindRecords(StringView name)
	{
		let hash = InstrProfFormat.Hash(name);
		let offset = At(mBuckets + (int)(hash & (uint64)(mBucketCount - 1)) * 8);
		if ((offset == 0) || !IsInside(offset, 2))
			return Fail(.UnknownFunction);
		var position = (int)offset + 2;
		for (int i < (int)Load(mData.Ptr + (int)offset, 2))
		{
			if (!IsInside((.)position))
				break;
			if (!GetEntry(position + 8, let key, let data, let end))
				break;
			if ((At(position) == hash) && (key == name))
				return ReadRecords(key, data);
			position = end;
		}
		return Fail(.UnknownFunction);
	}

	/// The counters of a function, which stay valid until the next call. mismatchSum becomes the largest sum of those with other hashes. Not to be mixed
	/// with calls of Next.
	public InstrProfError GetRecord(StringView name, uint64 hash, StringView oldName, out NamedInstrProfRecord record, out uint64 mismatchSum)
	{
		record = null;
		mismatchSum = 0;
		var error = FindRecords(name);
		if (error == .UnknownFunction)
			error = FindRecords(oldName);
		if (error != .Success)
			return error;
		bool hasSameKind = false;
		for (let entry in mRecords)
		{
			if (entry.mHash == hash)
			{
				record = entry;
				return .Success;
			}
			if (InstrProfFormat.IsCS(entry.mHash) != InstrProfFormat.IsCS(hash))
				continue;
			hasSameKind = true;
			uint64 sum = 0;
			for (let count in entry.mCounts)
			{
				if (count != uint64.MaxValue)
					sum = (uint64.MaxValue - count <= sum) ? uint64.MaxValue : sum + count;
			}
			mismatchSum = Math.Max(mismatchSum, sum);
		}
		return Fail(hasSameKind ? .HashMismatch : .UnknownFunction);
	}
}
