// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/ProfileData/InstrProf.cpp, llvm/include/llvm/ProfileData/InstrProf.h and the formats in llvm/include/llvm/ProfileData/InstrProfData.inc
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.ProfileData;

enum InstrProfError
{
	case Success, EndOfFile, UnrecognizedFormat, BadMagic, BadHeader, UnsupportedVersion, UnsupportedHashType, TooLarge, Truncated, Malformed,
		MissingCorrelationInfo, UnexpectedCorrelationInfo, UnableToCorrelateProfile, UnknownFunction, InvalidProfile, HashMismatch, CountMismatch,
		BitmapMismatch, CounterOverflow, ValueSiteCountMismatch, CompressFailed, UncompressFailed, EmptyRawProfile, ZlibUnavailable,
		RawProfileVersionMismatch, CounterValueTooLarge, CannotOpen, Unsupported;

	public StringView Message
	{
		get
		{
			switch (this)
			{
			case .Success: return "success";
			case .EndOfFile: return "end of File";
			case .UnrecognizedFormat: return "unrecognized instrumentation profile encoding format";
			case .BadMagic: return "invalid instrumentation profile data (bad magic)";
			case .BadHeader: return "invalid instrumentation profile data (file header is corrupt)";
			case .UnsupportedVersion: return "unsupported instrumentation profile format version";
			case .UnsupportedHashType: return "unsupported instrumentation profile hash type";
			case .TooLarge: return "too much profile data";
			case .Truncated: return "truncated profile data";
			case .Malformed: return "malformed instrumentation profile data";
			case .MissingCorrelationInfo: return "debug info/binary for correlation is required";
			case .UnexpectedCorrelationInfo: return "debug info/binary for correlation is not necessary";
			case .UnableToCorrelateProfile: return "unable to correlate profile";
			case .UnknownFunction: return "no profile data available for function";
			case .InvalidProfile: return "invalid profile created. Please file a bug at: https://github.com/llvm/llvm-project/issues/ and include the profraw files that caused this error.";
			case .HashMismatch: return "function control flow change detected (hash mismatch)";
			case .CountMismatch: return "function basic block count change detected (counter mismatch)";
			case .BitmapMismatch: return "function bitmap size change detected (bitmap size mismatch)";
			case .CounterOverflow: return "counter overflow";
			case .ValueSiteCountMismatch: return "function value site count change detected (counter mismatch)";
			case .CompressFailed: return "failed to compress data (zlib)";
			case .UncompressFailed: return "failed to uncompress data (zlib)";
			case .EmptyRawProfile: return "empty raw profile file";
			case .ZlibUnavailable: return "profile uses zlib compression but the profile reader was built without zlib support";
			case .RawProfileVersionMismatch: return "raw profile version mismatch";
			case .CounterValueTooLarge: return "excessively large counter value suggests corrupted profile data";
			case .CannotOpen: return "";
			case .Unsupported: return "this is not supported yet";
			}
		}
	}

	public void GetText(StringView detail, String result)
	{
		result.Append(Message);
		if (!detail.IsEmpty)
			result.Append((this == .CannotOpen) ? "" : ": ", detail);
	}
}

enum InstrProfKind : uint32
{
	case Unknown = 0;
	case FrontendInstrumentation = 1;
	case IRInstrumentation = 2;
	case FunctionEntryInstrumentation = 4;
	case ContextSensitive = 8;
	case SingleByteCoverage = 0x10;
	case FunctionEntryOnly = 0x20;
	case MemProf = 0x40;
	case TemporalProfile = 0x80;
	case LoopEntriesInstrumentation = 0x100;

	/// Flags in the upper half of the version of a format
	public const uint64 cLoopEntriesMask = 1UL << 55, cIRMask = 1UL << 56, cCSIRMask = 1UL << 57, cEntryMask = 1UL << 58, cDebugCorrelateMask = 1UL << 59,
		cByteCoverageMask = 1UL << 60, cFunctionEntryOnlyMask = 1UL << 61, cMemProfMask = 1UL << 62, cTemporalMask = 1UL << 63;

	static (InstrProfKind, uint64)[?] sMasks = .((.IRInstrumentation, cIRMask), (.ContextSensitive, cCSIRMask), (.FunctionEntryInstrumentation, cEntryMask),
		(.LoopEntriesInstrumentation, cLoopEntriesMask), (.SingleByteCoverage, cByteCoverageMask), (.FunctionEntryOnly, cFunctionEntryOnlyMask),
		(.MemProf, cMemProfMask), (.TemporalProfile, cTemporalMask));

	public static InstrProfKind FromVersion(uint64 version)
	{
		InstrProfKind result = .Unknown;
		for (let entry in sMasks)
		{
			if ((version & entry.1) != 0)
				result |= entry.0;
		}
		return result;
	}

	public uint64 VersionFlags
	{
		get
		{
			uint64 result = 0;
			for (let entry in sMasks)
			{
				if (HasFlag(entry.0))
					result |= entry.1;
			}
			return result;
		}
	}
}

/// What is the same everywhere in the formats
static class InstrProfFormat
{
	public const int cIndexedVersion = 13, cRawVersion = 10;
	/// Values of these kinds can belong to one place: callees, sizes of memory intrinsics and virtual tables.
	public const int cIndirectCallTarget = 0, cMemOpSize = 1, cVTableTarget = 2, cValueKinds = 3;
	public const int cMaxValuesPerSite = 255;
	public const uint64 cMaxCount = uint64.MaxValue - 2;
	/// Instead of the first counter of a function of which only that is known
	public const uint64 cPseudoHot = uint64.MaxValue, cPseudoWarm = uint64.MaxValue - 1;
	/// In the hash of a function in profiles of code after inlining
	public const uint64 cCSFlag = 1UL << 60;
	public const String cExternalSymbol = "** External Symbol **";

	public static bool IsCS(uint64 hash) => (hash & cCSFlag) != 0;

	public static uint64 Hash(StringView name) => MCPseudoProbe.GetGUID(name);

	/// Sizes of memory intrinsics are counted by ranges. This is the number that stands for the one of a size.
	public static uint64 GetRangeValue(uint64 value)
	{
		if ((value <= 8) || ((value < 513) && ((value & (value - 1)) == 0)))
			return value;
		if (value >= 513)
			return 513;
		uint64 power = 8;
		while (power * 2 <= value)
			power *= 2;
		return power + 1;
	}

	public static bool IsSingleValueRange(uint64 value) => (value <= 8) || ((value & (value - 1)) == 0);
}

typealias ValueData = ValueProfile.Entry;

/// Called with what went wrong while counts were changed.
typealias InstrProfWarning = delegate void(InstrProfError error);

/// The sum of the counters of a profile or a function, or parts of it
struct CountSum
{
	public uint64 mEntries;
	public double mCounts;
	public double[InstrProfFormat.cValueKinds] mValues;
}

/// How much of a profile is the same in another one
class OverlapStats
{
	public CountSum mBase, mTest, mOverlap, mMismatch, mUnique;
	public bool mIsFunction, mIsValid;
	public String mBaseFile = new .() ~ delete _, mTestFile = new .() ~ delete _;
	public StringView mFunction;
	public uint64 mHash;

	public static double Score(uint64 a, uint64 b, double sumA, double sumB) => ((sumA < 1) || (sumB < 1)) ? 0 : Math.Min(a / sumA, b / sumB);

	void Add(ref CountSum sum, CountSum func)
	{
		sum.mEntries++;
		sum.mCounts += func.mCounts / mTest.mCounts;
		for (int i < InstrProfFormat.cValueKinds)
		{
			if (mTest.mValues[i] >= 1)
				sum.mValues[i] += func.mValues[i] / mTest.mValues[i];
		}
	}

	public void AddMismatch(CountSum func) => Add(ref mMismatch, func);
	public void AddUnique(CountSum func) => Add(ref mUnique, func);

	public void Dump(String result)
	{
		if (!mIsValid)
			return;
		let name = mIsFunction ? "edge counters" : "functions";
		if (mIsFunction)
			result.AppendF($"Function level:\n  Function: {mFunction} (Hash={mHash})\n");
		else
			result.AppendF($"Profile overlap information for base_profile: {mBaseFile} and test_profile: {mTestFile}\nProgram level:\n");
		result.AppendF($"  # of {name} overlap: {mOverlap.mEntries}\n");
		if (mMismatch.mEntries != 0)
			result.AppendF($"  # of {name} mismatch: {mMismatch.mEntries}\n");
		if (mUnique.mEntries != 0)
			result.AppendF($"  # of {name} only in test_profile: {mUnique.mEntries}\n");
		void AddNumber(StringView title, double number, int decimals, StringView end)
		{
			result.Append("  ", title, ": ");
			let stream = scope OutStream(result);
			stream.Fixed(number, decimals);
			stream.Write(end);
			stream.Flush();
		}
		void AddPart(StringView title, double overlap, double mismatch, double unique, double baseSum, double testSum)
		{
			AddNumber(scope $"{title} profile overlap", overlap * 100, 3, "%\n");
			if (mMismatch.mEntries != 0)
				AddNumber(scope $"Mismatched count percentage ({title})", mismatch * 100, 3, "%\n");
			if (mUnique.mEntries != 0)
				AddNumber(scope $"Percentage of {title} profile only in test_profile", unique * 100, 3, "%\n");
			AddNumber(scope $"{title} profile base count sum", baseSum, 0, "\n");
			AddNumber(scope $"{title} profile test count sum", testSum, 0, "\n");
		}
		AddPart("Edge", mOverlap.mCounts, mMismatch.mCounts, mUnique.mCounts, mBase.mCounts, mTest.mCounts);
		let kinds = String[?]("IndirectCall", "MemOP", "VTable");
		for (int i < InstrProfFormat.cValueKinds)
		{
			if ((mBase.mValues[i] >= 1) || (mTest.mValues[i] >= 1))
				AddPart(kinds[i], mOverlap.mValues[i], mMismatch.mValues[i], mUnique.mValues[i], mBase.mValues[i], mTest.mValues[i]);
		}
	}
}

/// The counters of a function
class InstrProfRecord
{
	public List<uint64> mCounts = new .() ~ delete _;
	public List<uint8> mBitmap = new .() ~ delete _;
	/// By kind and by place in the function
	List<List<ValueData>>[InstrProfFormat.cValueKinds] mSites ~ ClearValues();

	public void ClearValues()
	{
		for (var sites in ref mSites)
		{
			if (sites != null)
				DeleteContainerAndItems!(sites);
			sites = null;
		}
	}

	public void Clear()
	{
		mCounts.Clear();
		mBitmap.Clear();
		ClearValues();
	}

	public void CopyFrom(InstrProfRecord other)
	{
		Clear();
		mCounts.AddRange(other.mCounts);
		mBitmap.AddRange(other.mBitmap);
		for (int kind < InstrProfFormat.cValueKinds)
		{
			for (let site in other.GetSites(kind))
				AddSite(kind)..AddRange(site);
		}
	}

	public Span<List<ValueData>> GetSites(int kind) => (mSites[kind] == null) ? .() : mSites[kind];
	public int GetSiteCount(int kind) => mSites[kind]?.Count ?? 0;

	public List<ValueData> AddSite(int kind)
	{
		if (mSites[kind] == null)
			mSites[kind] = new .();
		let site = new List<ValueData>();
		mSites[kind].Add(site);
		return site;
	}

	public int KindCount
	{
		get
		{
			int count = 0;
			for (int kind < InstrProfFormat.cValueKinds)
				count += (GetSiteCount(kind) != 0) ? 1 : 0;
			return count;
		}
	}

	public bool IsPseudo => !mCounts.IsEmpty && (mCounts[0] >= InstrProfFormat.cPseudoWarm);

	static uint64 MultiplyAdd(uint64 a, uint64 weight, uint64 sum, ref bool overflows)
	{
		if ((a != 0) && (weight > uint64.MaxValue / a))
		{
			overflows = true;
			return uint64.MaxValue;
		}
		let product = a * weight;
		if (product > uint64.MaxValue - sum)
		{
			overflows = true;
			return uint64.MaxValue;
		}
		return product + sum;
	}

	static void SortByValue(List<ValueData> site) => UnstableSort.Sort<ValueData>(site, scope (a, b) => a.mValue <=> b.mValue);

	static void MergeSite(List<ValueData> site, List<ValueData> other, uint64 weight, InstrProfWarning warn)
	{
		SortByValue(site);
		SortByValue(other);
		let merged = scope List<ValueData>();
		int next = 0;
		for (let entry in other)
		{
			while ((next < site.Count) && (site[next].mValue < entry.mValue))
				merged.Add(site[next++]);
			if ((next == site.Count) || (site[next].mValue != entry.mValue))
			{
				merged.Add(entry);
				continue;
			}
			bool overflows = false;
			merged.Add(.(entry.mValue, MultiplyAdd(entry.mCount, weight, site[next++].mCount, ref overflows)));
			if (overflows)
				warn(.CounterOverflow);
		}
		while (next < site.Count)
			merged.Add(site[next++]);
		site.Set(merged);
	}

	public void Merge(InstrProfRecord other, uint64 weight, InstrProfWarning warn)
	{
		if ((mCounts.Count != other.mCounts.Count) || (IsPseudo != other.IsPseudo))
		{
			warn(.CountMismatch);
			return;
		}
		if (IsPseudo)
		{
			mCounts[0] = Math.Max(mCounts[0], other.mCounts[0]);
			return;
		}
		for (var count in ref mCounts)
		{
			bool overflows = false;
			count = MultiplyAdd(other.mCounts[@count.Index], weight, count, ref overflows);
			if (count > InstrProfFormat.cMaxCount)
			{
				count = InstrProfFormat.cMaxCount;
				overflows = true;
			}
			if (overflows)
				warn(.CounterOverflow);
		}
		if (mBitmap.Count != other.mBitmap.Count)
		{
			warn(.BitmapMismatch);
			return;
		}
		for (int i < mBitmap.Count)
			mBitmap[i] |= other.mBitmap[i];
		for (int kind < InstrProfFormat.cValueKinds)
		{
			if (GetSiteCount(kind) != other.GetSiteCount(kind))
			{
				warn(.ValueSiteCountMismatch);
				continue;
			}
			for (let site in GetSites(kind))
				MergeSite(site, other.GetSites(kind)[@site.Index], weight, warn);
		}
	}

	public void Scale(uint64 numerator, uint64 denominator, InstrProfWarning warn)
	{
		for (var count in ref mCounts)
		{
			bool overflows = false;
			count = MultiplyAdd(count, numerator, 0, ref overflows) / denominator;
			if (count > InstrProfFormat.cMaxCount)
			{
				count = InstrProfFormat.cMaxCount;
				overflows = true;
			}
			if (overflows)
				warn(.CounterOverflow);
		}
		for (int kind < InstrProfFormat.cValueKinds)
		{
			for (let site in GetSites(kind))
			{
				for (var entry in ref site)
				{
					bool overflows = false;
					entry.mCount = MultiplyAdd(entry.mCount, numerator, 0, ref overflows) / denominator;
					if (overflows)
						warn(.CounterOverflow);
				}
			}
		}
	}

	/// The most frequent values first. Files have no room for more than some of them.
	public void SortValues()
	{
		for (int kind < InstrProfFormat.cValueKinds)
		{
			for (let site in GetSites(kind))
			{
				StableSort.Sort<ValueData>(site, scope (a, b) => b.mCount <=> a.mCount);
				if (site.Count > InstrProfFormat.cMaxValuesPerSite)
					site.RemoveRange(InstrProfFormat.cMaxValuesPerSite, site.Count - InstrProfFormat.cMaxValuesPerSite);
			}
		}
	}

	public void AddTo(ref CountSum sum)
	{
		sum.mEntries += (.)mCounts.Count;
		uint64 total = 0;
		for (let count in mCounts)
			total = total &+ count;
		sum.mCounts += total;
		for (int kind < InstrProfFormat.cValueKinds)
		{
			total = 0;
			for (let site in GetSites(kind))
			{
				for (let entry in site)
					total = total &+ entry.mCount;
			}
			sum.mValues[kind] += total;
		}
	}

	public void Overlap(InstrProfRecord other, OverlapStats program, OverlapStats func, uint64 cutoff)
	{
		AddTo(ref func.mBase);
		bool isSame = mCounts.Count == other.mCounts.Count;
		for (int kind < InstrProfFormat.cValueKinds)
			isSame &= GetSiteCount(kind) == other.GetSiteCount(kind);
		if (!isSame)
		{
			program.AddMismatch(func.mTest);
			return;
		}
		for (int kind < InstrProfFormat.cValueKinds)
		{
			for (let site in GetSites(kind))
			{
				let otherSite = other.GetSites(kind)[@site.Index];
				SortByValue(site);
				SortByValue(otherSite);
				double score = 0, funcScore = 0;
				for (int i = 0, int j = 0; (i < site.Count) && (j < otherSite.Count);)
				{
					let a = site[i], b = otherSite[j];
					if (a.mValue == b.mValue)
					{
						score += OverlapStats.Score(a.mCount, b.mCount, program.mBase.mValues[kind], program.mTest.mValues[kind]);
						funcScore += OverlapStats.Score(a.mCount, b.mCount, func.mBase.mValues[kind], func.mTest.mValues[kind]);
					}
					if (a.mValue <= b.mValue)
						i++;
					if (a.mValue >= b.mValue)
						j++;
				}
				program.mOverlap.mValues[kind] += score;
				func.mOverlap.mValues[kind] += funcScore;
			}
		}
		double score = 0, funcScore = 0;
		uint64 max = 0;
		for (let count in other.mCounts)
		{
			score += OverlapStats.Score(mCounts[@count.Index], count, program.mBase.mCounts, program.mTest.mCounts);
			funcScore += OverlapStats.Score(mCounts[@count.Index], count, func.mBase.mCounts, func.mTest.mCounts);
			max = Math.Max(max, count);
		}
		program.mOverlap.mCounts += score;
		program.mOverlap.mEntries++;
		if (max >= cutoff)
		{
			func.mOverlap.mCounts = funcScore;
			func.mOverlap.mEntries = (.)other.mCounts.Count;
			func.mIsValid = true;
		}
	}

	static int GetHeaderSize(int siteCount) => Math.Align(8 + siteCount, 8);

	/// Size of the values in binary formats
	public int SerializedSize
	{
		get
		{
			int size = 8;
			for (int kind < InstrProfFormat.cValueKinds)
			{
				let sites = GetSites(kind);
				if (sites.IsEmpty)
					continue;
				size += GetHeaderSize(sites.Length);
				for (let site in sites)
					size += site.Count * 16;
			}
			return size;
		}
	}

	public void Serialize(List<uint8> bytes, bool isBigEndian)
	{
		void Write(uint64 value, int size)
		{
			for (int i < size)
				bytes.Add((uint8)(value >> (isBigEndian ? (size - 1 - i) * 8 : i * 8)));
		}
		Write((.)SerializedSize, 4);
		Write((.)KindCount, 4);
		for (int kind < InstrProfFormat.cValueKinds)
		{
			let sites = GetSites(kind);
			if (sites.IsEmpty)
				continue;
			Write((.)kind, 4);
			Write((.)sites.Length, 4);
			for (let site in sites)
				bytes.Add((.)site.Count);
			for (int padding < GetHeaderSize(sites.Length) - 8 - sites.Length)
				bytes.Add(0);
			for (let site in sites)
			{
				for (let entry in site)
				{
					Write(entry.mValue, 8);
					Write(entry.mCount, 8);
				}
			}
		}
	}

	/// Reads what Serialize writes, and replaces addresses by hashes of names if there is a table of symbols. size becomes that of the data.
	public InstrProfError Deserialize(Span<uint8> data, bool isBigEndian, InstrProfSymtab symbols, String detail, out int size)
	{
		size = 0;
		uint64 Read(int offset, int bytes)
		{
			uint64 value = 0;
			for (int i < bytes)
				value |= (uint64)data[offset + i] << (isBigEndian ? (bytes - 1 - i) * 8 : i * 8);
			return value;
		}
		if (data.Length < 8)
			return .Truncated;
		let total = (int)Read(0, 4);
		if (total > data.Length)
			return .TooLarge;
		let kinds = Read(4, 4);
		if (kinds > InstrProfFormat.cValueKinds)
		{
			detail.Set("number of value profile kinds is invalid");
			return .Malformed;
		}
		if (total % 8 != 0)
		{
			detail.Set("total size is not multiples of quardword");
			return .Malformed;
		}
		int offset = 8;
		for (int i < (int)kinds)
		{
			int end = offset + 8;
			if (end <= total)
			{
				if (Read(offset, 4) >= InstrProfFormat.cValueKinds)
				{
					detail.Set("value kind is invalid");
					return .Malformed;
				}
				let siteCount = (int)Read(offset + 4, 4);
				end = offset + GetHeaderSize(siteCount);
				if (end <= total)
				{
					for (int site < siteCount)
						end += (int)data[offset + 8 + site] * 16;
				}
			}
			if (end > total)
			{
				detail.Set("value profile address is greater than total size");
				return .Malformed;
			}
			offset = end;
		}
		offset = 8;
		for (int i < (int)kinds)
		{
			let kind = (int)Read(offset, 4);
			let siteCount = (int)Read(offset + 4, 4);
			let counts = offset + 8;
			offset += GetHeaderSize(siteCount);
			for (int site < siteCount)
			{
				let values = AddSite(kind);
				for (int j < (int)data[counts + site])
				{
					var value = Read(offset, 8);
					if (symbols != null)
						value = symbols.Remap(value, kind);
					values.Add(.(value, Read(offset + 8, 8)));
					offset += 16;
				}
			}
		}
		size = total;
		return .Success;
	}

	/// Whether no place has the same value twice.
	public bool IsValid
	{
		get
		{
			for (let site in GetSites(InstrProfFormat.cMemOpSize))
			{
				let seen = scope HashSet<uint64>();
				for (let entry in site)
				{
					if (!seen.Add(entry.mValue))
						return false;
				}
			}
			return true;
		}
	}
}

class NamedInstrProfRecord : InstrProfRecord
{
	public StringView mName;
	public uint64 mHash;
}

/// The order in which functions first ran
class TemporalTrace
{
	public List<uint64> mFunctions = new .() ~ delete _;
	public uint64 mWeight = 1;
}

/// Names in a profile by their hashes
class InstrProfSymtab
{
	TextArena mText = new .() ~ delete _;
	HashSet<StringView> mNames = new .() ~ delete _;
	Dictionary<uint64, StringView> mByHash = new .() ~ delete _;
	/// In the order they were added
	public List<StringView> mVTableNames = new .() ~ delete _;
	HashSet<StringView> mVTableSet = new .() ~ delete _;
	List<(uint64 address, uint64 hash)> mAddresses = new .() ~ delete _;
	List<(uint64 start, uint64 end, uint64 hash)> mVTables = new .() ~ delete _;
	bool mIsSorted = true;

	public InstrProfError AddName(StringView name, String detail)
	{
		if (name.IsEmpty)
		{
			detail.Set("symbol name is empty");
			return .Malformed;
		}
		if (!mNames.ContainsAlt(name))
		{
			let owned = mText.Own(name);
			mNames.Add(owned);
			mByHash.TryAdd(InstrProfFormat.Hash(owned), owned);
		}
		return .Success;
	}

	public InstrProfError AddVTableName(StringView name, String detail)
	{
		let error = AddName(name, detail);
		if (error != .Success)
			return error;
		let owned = mByHash[InstrProfFormat.Hash(name)];
		if (mVTableSet.Add(owned))
			mVTableNames.Add(owned);
		return .Success;
	}

	/// Empty if there is none.
	public StringView GetName(uint64 hash) => mByHash.TryGetValue(hash, let name) ? name : "";

	public StringView GetNameOrExternal(uint64 hash)
	{
		let name = GetName(hash);
		return name.IsEmpty ? InstrProfFormat.cExternalSymbol : name;
	}

	public void MapAddress(uint64 address, uint64 hash)
	{
		mAddresses.Add((address, hash));
		mIsSorted = false;
	}

	public void MapVTable(uint64 start, uint64 end, uint64 hash)
	{
		mVTables.Add((start, end, hash));
		mIsSorted = false;
	}

	/// The hash of the name of what an address belongs to, or 0
	public uint64 Remap(uint64 value, int kind)
	{
		if (!mIsSorted)
		{
			UnstableSort.Sort<(uint64 address, uint64 hash)>(mAddresses, scope (a, b) => a.address <=> b.address);
			mVTables.Sort(scope (a, b) => a.start <=> b.start);
			mIsSorted = true;
		}
		if (kind == InstrProfFormat.cIndirectCallTarget)
		{
			int low = 0, high = mAddresses.Count;
			while (low < high)
			{
				let middle = (low + high) / 2;
				if (mAddresses[middle].address < value)
					low = middle + 1;
				else
					high = middle;
			}
			return ((low < mAddresses.Count) && (mAddresses[low].address == value)) ? mAddresses[low].hash : 0;
		}
		if (kind == InstrProfFormat.cVTableTarget)
		{
			int low = 0, high = mVTables.Count;
			while (low < high)
			{
				let middle = (low + high) / 2;
				if (mVTables[middle].end <= value)
					low = middle + 1;
				else
					high = middle;
			}
			return ((low < mVTables.Count) && (mVTables[low].start <= value)) ? mVTables[low].hash : 0;
		}
		return value;
	}

	public InstrProfError AddEncodedNames(Span<uint8> data, bool areVTables, String detail) =>
		DecodeNames(data, scope (name) => areVTables ? AddVTableName(name, detail) : AddName(name, detail));

	/// Visits names as WriteNames writes them, and as upstream does after compression.
	public static InstrProfError DecodeNames(Span<uint8> data, delegate InstrProfError(StringView name) visit)
	{
		int offset = 0;
		while (offset < data.Length)
		{
			uint64 uncompressedSize = 0, compressedSize = 0;
			if (!ReadULEB(data, ref offset, out uncompressedSize) || !ReadULEB(data, ref offset, out compressedSize))
				return .Malformed;
			let uncompressed = scope List<uint8>();
			Span<uint8> names;
			let size = (compressedSize != 0) ? compressedSize : uncompressedSize;
			if (size > (uint64)(data.Length - offset))
				return .Truncated;
			names = data.Slice(offset, (int)size);
			offset += (int)size;
			if (compressedSize != 0)
			{
				if (Inflate.Zlib(names, (int)uncompressedSize, uncompressed) case .Err)
					return .UncompressFailed;
				names = uncompressed;
			}
			for (let name in StringView((char8*)names.Ptr, names.Length).Split('\x01'))
			{
				let error = visit(name);
				if (error != .Success)
					return error;
			}
			while ((offset < data.Length) && (data[offset] == 0))
				offset++;
		}
		return .Success;
	}

	static bool ReadULEB(Span<uint8> data, ref int offset, out uint64 value)
	{
		value = 0;
		for (int shift = 0; offset < data.Length; shift += 7)
		{
			let byte = data[offset++];
			if (shift < 64)
				value |= (uint64)(byte & 0x7F) << shift;
			if (byte < 0x80)
				return true;
		}
		return false;
	}

	/// Joins names in the way of the section for them in object files. They stay without compression, as with an upstream that was built without zlib.
	public static void WriteNames(Span<StringView> names, List<uint8> bytes)
	{
		int size = names.Length - 1;
		for (let name in names)
			size += name.Length;
		LEB128.EncodeULEB128((.)size, bytes);
		bytes.Add(0);
		for (let name in names)
		{
			if (@name.Index != 0)
				bytes.Add(1);
			bytes.AddRange(Span<uint8>((uint8*)name.Ptr, name.Length));
		}
	}

	/// Without what optimizations append to the name of a function
	public static StringView GetCanonicalName(StringView name)
	{
		let unique = name.IndexOf(".__uniq.");
		let dot = name.IndexOf('.', (unique < 0) ? 0 : unique + ".__uniq.".Length);
		return (dot > 0) ? name.Substring(0, dot) : name;
	}

	public void GetSortedNames(List<StringView> names)
	{
		for (let name in mNames)
			names.Add(name);
		names.Sort(scope (a, b) => a.CompareTo(b));
	}
}
