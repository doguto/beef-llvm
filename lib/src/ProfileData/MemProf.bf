// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/ProfileData/MemProf.cpp, MemProfCommon.cpp, MemProfSummary.cpp, MemProfSummaryBuilder.cpp and DataAccessProf.cpp, and of
// llvm/include/llvm/ProfileData/MemProf.h and IndexedMemProfData.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;

namespace BeefLLVM.ProfileData;

/// What the profile knows about the memory that was allocated at a place. The numbers of the fields are those in files.
struct MemInfo
{
	public const int cFields = 28;
	public const int cAllocCount = 1, cTotalSize = 5, cTotalLifetime = 10, cTotalLifetimeAccessDensity = 23;
	public const uint32 cAllFields = 0xFFFFFFE;
	/// The fields that decide whether memory is cold
	public const uint32 cHotColdFields = (1 << cAllocCount) | (1 << cTotalSize) | (1 << cTotalLifetime) | (1 << cTotalLifetimeAccessDensity);

	public static readonly String[cFields] cNames = .("", "AllocCount", "TotalAccessCount", "MinAccessCount", "MaxAccessCount", "TotalSize", "MinSize",
		"MaxSize", "AllocTimestamp", "DeallocTimestamp", "TotalLifetime", "MinLifetime", "MaxLifetime", "AllocCpuId", "DeallocCpuId", "NumMigratedCpu",
		"NumLifetimeOverlaps", "NumSameAllocCpu", "NumSameDeallocCpu", "DataTypeId", "TotalAccessDensity", "MinAccessDensity", "MaxAccessDensity",
		"TotalLifetimeAccessDensity", "MinLifetimeAccessDensity", "MaxLifetimeAccessDensity", "AccessHistogramSize", "AccessHistogram");
	const uint32 cWideFields = (1 << 2) | (1 << 3) | (1 << 4) | (1 << 5) | (1 << 10) | (1 << 19) | (1 << 20) | (1 << 23) | (1 << 27);

	uint64[cFields] mValues;
	/// A bit for each field that is known
	public uint32 mKnown;

	public static int GetSize(int field) => ((cWideFields & (1 << field)) != 0) ? 8 : 4;
	public uint64 this[int field] => mValues[field];

	public void Set(int field, uint64 value) mut
	{
		mValues[field] = (GetSize(field) == 8) ? value : (uint32)value;
		mKnown |= 1 << field;
	}

	public void Write(List<uint8> bytes, uint32 fields)
	{
		for (int i < cFields)
		{
			if ((fields & (1 << i)) != 0)
				OnDiskHashTable.Write(bytes, mValues[i], GetSize(i));
		}
	}
}

/// A call in the code: the hash of the function, the line from its start, and the column
struct MemFrame : this(uint64 mFunction, uint32 mLine, uint32 mColumn, bool mIsInline)
{
	public const int cSize = 17;

	/// What metadata say instead of the call
	public uint64 StackId
	{
		get
		{
			let hash = scope BLAKE3();
			AddTo(hash);
			return hash.Finish();
		}
	}

	public void AddTo(BLAKE3 hash)
	{
		hash.Add(mFunction);
		hash.Add(mLine, 4);
		hash.Add(mColumn, 4);
	}

	public uint64 Hash
	{
		get
		{
			let hash = scope BLAKE3();
			AddTo(hash);
			hash.Add(mIsInline ? 1 : 0, 1);
			return hash.Finish();
		}
	}
}

/// Ordered like the numbers in files: none of them stands for an unknown kind.
enum AllocationKind : uint8
{
	case None = 0;
	case NotCold = 1;
	case Cold = 2;
	case Hot = 4;

	public StringView Name => (this == .Cold) ? "cold" : (this == .Hot) ? "hot" : "notcold";
	public bool IsSingle => ((uint8)this & ((uint8)this - 1)) == 0;
}

/// When memory counts as cold or hot
struct HotColdLimits
{
	public float mMaxColdDensity = 0.05f;
	/// In seconds
	public uint32 mMinColdLifetime = 200;
	public uint32 mMinHotDensity = 1000;
	public bool mUsesHot = false;

	public AllocationKind GetKind(MemInfo info)
	{
		let density = (float)info[MemInfo.cTotalLifetimeAccessDensity] / (float)info[MemInfo.cAllocCount] / 100;
		if ((density < mMaxColdDensity) && ((float)info[MemInfo.cTotalLifetime] / (float)info[MemInfo.cAllocCount] >= (float)(mMinColdLifetime &* 1000)))
			return .Cold;
		return (mUsesHot && (density > (float)mMinHotDensity)) ? .Hot : .NotCold;
	}
}

/// The profile of a function: what it allocates, and its calls that lead to allocations. Stacks start with the innermost call.
class MemProfRecord
{
	public class Allocation
	{
		public List<MemFrame> mStack = new .() ~ delete _;
		public MemInfo mInfo;

		public uint64 FullStackId
		{
			get
			{
				let hash = scope BLAKE3();
				for (let frame in mStack)
					frame.AddTo(hash);
				return hash.Finish();
			}
		}
	}

	public class CallSite
	{
		public List<MemFrame> mStack = new .() ~ delete _;
		public List<uint64> mCallees = new .() ~ delete _;
	}

	public uint64 mFunction;
	public List<Allocation> mAllocations = new .() ~ DeleteContainerAndItems!(_);
	public List<CallSite> mCallSites = new .() ~ DeleteContainerAndItems!(_);

	public static uint64 GetGUID(StringView name) => InstrProfFormat.Hash(FunctionSamples.GetCanonicalName(name));
}

/// Profiles with numbers in place of stacks and calls, in the order in which they were found
class IndexedMemProfData
{
	public class CallSite
	{
		public uint64 mStack;
		public List<uint64> mCallees = new .() ~ delete _;
	}

	public class Record
	{
		public List<(uint64 stack, MemInfo info)> mAllocations = new .() ~ delete _;
		public List<CallSite> mCallSites = new .() ~ DeleteContainerAndItems!(_);
	}

	public InsertionMap<uint64, Record> mRecords = new .() ~ DeleteAll!(_);
	public InsertionMap<uint64, MemFrame> mFrames = new .() ~ delete _;
	public InsertionMap<uint64, List<uint64>> mStacks = new .() ~ DeleteAll!(_);

	static mixin DeleteAll(var map)
	{
		for (let item in map)
			delete item.value;
		delete map;
	}

	uint64 AddStack(List<MemFrame> frames)
	{
		let hash = scope BLAKE3();
		let ids = new List<uint64>();
		for (let frame in frames)
		{
			let id = frame.Hash;
			mFrames.TryAdd(id, frame);
			ids.Add(id);
			hash.Add(id);
		}
		let result = hash.Finish();
		if (!mStacks.TryAdd(result, ids))
			delete ids;
		return result;
	}

	/// Only the first record of a function counts.
	public void Add(MemProfRecord source)
	{
		let record = new Record();
		for (let allocation in source.mAllocations)
			record.mAllocations.Add((AddStack(allocation.mStack), allocation.mInfo));
		for (let site in source.mCallSites)
		{
			let copy = new CallSite();
			copy.mStack = AddStack(site.mStack);
			copy.mCallees.AddRange(site.mCallees);
			record.mCallSites.Add(copy);
		}
		if (!mRecords.TryAdd(source.mFunction, record))
			delete record;
	}
}

/// How many stacks of each kind there are and how much was allocated for the largest of them
class MemProfSummary
{
	public const int cFields = 6;
	public const int cContexts = 0, cCold = 1, cHot = 2, cMaxCold = 3, cMaxWarm = 4, cMaxHot = 5;
	public uint64[cFields] mValues;
	/// Is not in files.
	public DataAccessProfile mAccesses;
	HashSet<uint64> mKnown = new .() ~ delete _;

	public void Add(uint64 stack, MemInfo info)
	{
		if (!mKnown.Add(stack))
			return;
		mValues[cContexts]++;
		let size = info[MemInfo.cTotalSize];
		switch (HotColdLimits().GetKind(info))
		{
		case .Cold:
			mValues[cCold]++;
			mValues[cMaxCold] = Math.Max(mValues[cMaxCold], size);
		case .Hot:
			mValues[cHot]++;
			mValues[cMaxHot] = Math.Max(mValues[cMaxHot], size);
		default: mValues[cMaxWarm] = Math.Max(mValues[cMaxWarm], size);
		}
	}

	/// As comments of a YAML document
	public void WriteText(String text)
	{
		text.AppendF($"# MemProfSummary:\n#   Total contexts: {mValues[cContexts]}\n#   Total cold contexts: {mValues[cCold]}\n#   Total hot contexts: {mValues[cHot]}\n");
		text.AppendF($"#   Maximum cold context total size: {mValues[cMaxCold]}\n#   Maximum warm context total size: {mValues[cMaxWarm]}\n");
		text.AppendF($"#   Maximum hot context total size: {mValues[cMaxHot]}\n");
		if (mAccesses == null)
			return;
		text.AppendF($"#   Num hot symbols and string literals: {mAccesses.mRecords.Count}\n#   Num known cold symbols: {mAccesses.mColdSymbols.Count}\n");
		text.AppendF($"#   Num known cold string literals: {mAccesses.mColdHashes.Count}\n");
	}
}

/// How often variables are used. String literals have no names but hashes of what they contain.
class DataAccessProfile
{
	/// Of a variable if it has a name, otherwise of a literal
	public class Record
	{
		public StringView mSymbol;
		public uint64 mHash, mCount;
		public List<(StringView file, uint32 line)> mPlaces = new .() ~ delete _;
	}

	TextArena mText = new .() ~ delete _;
	public List<Record> mRecords = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<StringView, Record> mBySymbol = new .() ~ delete _;
	HashSet<uint64> mRecordHashes = new .() ~ delete _;
	/// Names of variables and files with their numbers in files
	InsertionMap<StringView, uint64> mStrings = new .() ~ delete _;
	public InsertionMap<StringView, bool> mColdSymbols = new .() ~ delete _;
	public InsertionMap<uint64, bool> mColdHashes = new .() ~ delete _;

	public bool IsEmpty => mRecords.IsEmpty && mColdSymbols.IsEmpty && mColdHashes.IsEmpty;

	StringView Save(StringView text)
	{
		if (mStrings.TryGet(text, let index))
			return mStrings[(.)index].key;
		let owned = mText.Own(text);
		mStrings.TryAdd(owned, (.)mStrings.Count);
		return owned;
	}

	/// Null if the name is empty although the record is not one of a literal, or if there is a record already
	public Record Add(StringView symbol, uint64 hash, bool isLiteral, uint64 count)
	{
		if (!isLiteral && symbol.IsEmpty)
			return null;
		let record = new Record();
		record.mCount = count;
		bool isNew;
		if (isLiteral)
		{
			record.mHash = hash;
			isNew = mRecordHashes.Add(hash);
		}
		else
		{
			record.mSymbol = Save(InstrProfSymtab.GetCanonicalName(symbol));
			isNew = mBySymbol.TryAdd(record.mSymbol, record);
		}
		if (!isNew)
		{
			delete record;
			return null;
		}
		mRecords.Add(record);
		return record;
	}

	public void AddPlace(Record record, StringView file, uint32 line) => record.mPlaces.Add((Save(file), line));
	public void AddCold(StringView symbol) => mColdSymbols.TryAdd(Save(InstrProfSymtab.GetCanonicalName(symbol)), true);
	public void AddCold(uint64 hash) => mColdHashes.TryAdd(hash, true);

	public Record Find(StringView symbol) => mBySymbol.TryGetValue(InstrProfSymtab.GetCanonicalName(symbol), let record) ? record : null;

	static void Write(List<uint8> bytes, uint64 value, int size = 8) => OnDiskHashTable.Write(bytes, value, size);

	public void Write(List<uint8> bytes)
	{
		Write(bytes, (.)mStrings.Count);
		Write(bytes, (.)mColdSymbols.Count);
		let names = scope List<StringView>();
		for (let item in mStrings)
			names.Add(item.key);
		for (let item in mColdSymbols)
			names.Add(item.key);
		let encoded = scope List<uint8>();
		if (!names.IsEmpty)
			InstrProfSymtab.WriteNames(names, encoded);
		Write(bytes, (.)encoded.Count);
		bytes.AddRange(encoded);
		for (int i = encoded.Count; i % 8 != 0; i++)
			bytes.Add(0);
		Write(bytes, (.)mColdHashes.Count);
		for (let item in mColdHashes)
			Write(bytes, item.key);
		Write(bytes, (.)mRecords.Count);
		for (let record in mRecords)
		{
			let isLiteral = record.mSymbol.IsEmpty;
			Write(bytes, isLiteral ? record.mHash : GetIndex(record.mSymbol));
			Write(bytes, isLiteral ? 1 : 0, 1);
			Write(bytes, record.mCount);
			Write(bytes, (.)record.mPlaces.Count);
			for (let place in record.mPlaces)
			{
				Write(bytes, GetIndex(place.file));
				Write(bytes, place.line, 4);
			}
		}
	}

	uint64 GetIndex(StringView text)
	{
		mStrings.TryGet(text, let index);
		return index;
	}

	/// Returns false if the bytes do not make sense.
	public bool Read(Span<uint8> bytes)
	{
		int position = 0;
		bool isValid = true;
		uint64 Next(int size = 8)
		{
			uint64 value = 0;
			if (size > bytes.Length - position)
				isValid = false;
			else
			{
				for (int i < size)
					value |= (uint64)bytes[position + i] << (i * 8);
				position += size;
			}
			return value;
		}
		let strings = Next();
		Next();
		let size = Next();
		if (!isValid || (size > (uint64)(bytes.Length - position)))
			return false;
		let names = scope List<String>();
		defer { ClearAndDeleteItems!(names); }
		if (InstrProfSymtab.DecodeNames(bytes.Slice(position, (.)size), scope (name) =>
			{
				names.Add(new .(name));
				return .Success;
			}) != .Success)
			return false;
		for (let name in names)
		{
			if ((uint64)@name.Index < strings)
				Save(name);
			else
				mColdSymbols.TryAdd(mText.Own(name), true);
		}
		position += ((int)size + 7) / 8 * 8;
		for (var count = Next(); isValid && (count != 0); count--)
			mColdHashes.TryAdd(Next(), true);
		let saved = scope List<StringView>();
		for (let item in mStrings)
			saved.Add(item.key);
		for (var count = Next(); isValid && (count != 0); count--)
		{
			let id = Next();
			let isLiteral = Next(1) != 0;
			let accesses = Next();
			if (!isValid || (!isLiteral && (id >= (uint64)saved.Count)))
				return false;
			let record = Add(isLiteral ? "" : saved[(.)id], id, isLiteral, accesses);
			if (record == null)
				return false;
			for (var places = Next(); isValid && (places != 0); places--)
			{
				let file = Next();
				let line = Next(4);
				if (!isValid || (file >= (uint64)saved.Count))
					return false;
				record.mPlaces.Add((saved[(.)file], (.)line));
			}
		}
		return isValid;
	}
}
