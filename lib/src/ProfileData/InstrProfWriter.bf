// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/ProfileData/InstrProfWriter.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.Support;

namespace BeefLLVM.ProfileData;

/// Merges profiles from counters and writes the result.
class InstrProfWriter
{
	/// std::mt19937, which decides about the traces to keep if there are too many
	struct Random
	{
		uint32[624] mState;
		int mIndex;

		public this()
		{
			this = default;
			mState[0] = 5489;
			for (int i = 1; i < 624; i++)
				mState[i] = 1812433253 &* (mState[i - 1] ^ (mState[i - 1] >> 30)) &+ (uint32)i;
			mIndex = 624;
		}

		public uint32 Next() mut
		{
			if (mIndex == 624)
			{
				for (int i < 624)
				{
					let bits = (mState[i] & 0x80000000) | (mState[(i + 1) % 624] & 0x7FFFFFFF);
					mState[i] = mState[(i + 397) % 624] ^ (bits >> 1) ^ (((bits & 1) != 0) ? 0x9908B0DF : 0);
				}
				mIndex = 0;
			}
			var value = mState[mIndex++];
			value ^= value >> 11;
			value ^= (value << 7) & 0x9D2C5680;
			value ^= (value << 15) & 0xEFC60000;
			return value ^ (value >> 18);
		}

		/// A number up to max, as std::uniform_int_distribution of libstdc++ chooses it
		public uint64 Next(uint64 max) mut
		{
			let range = (uint32)max + 1;
			var product = (uint64)Next() * range;
			if ((uint32)product < range)
			{
				let threshold = (0 &- range) % range;
				while ((uint32)product < threshold)
					product = (uint64)Next() * range;
			}
			return product >> 32;
		}
	}

	/// The records of a function by their hashes
	class FunctionData
	{
		public StringView mName;
		public List<NamedInstrProfRecord> mRecords = new .() ~ DeleteContainerAndItems!(_);

		public NamedInstrProfRecord Find(uint64 hash)
		{
			for (let record in mRecords)
			{
				if (record.mHash == hash)
					return record;
			}
			return null;
		}

		/// Upstream's order is that of a small hash map.
		public void GetOrder(List<NamedInstrProfRecord> order)
		{
			let buckets = scope List<NamedInstrProfRecord>();
			buckets.Resize(4);
			void Place(NamedInstrProfRecord record)
			{
				var hash = record.mHash &* 0xBF58476D1CE4E5B9UL;
				hash ^= hash >> 31;
				let mask = buckets.Count - 1;
				var bucket = (int)(uint32)hash & mask;
				for (int step = 1; buckets[bucket] != null; step++)
					bucket = (bucket + step) & mask;
				buckets[bucket] = record;
			}
			for (let record in mRecords)
			{
				if ((@record.Index + 1) * 4 >= buckets.Count * 3)
				{
					let old = scope List<NamedInstrProfRecord>()..AddRange(buckets);
					buckets.Clear();
					buckets.Resize(Math.Max(64, old.Count * 2));
					for (let entry in old)
					{
						if (entry != null)
							Place(entry);
					}
				}
				Place(record);
			}
			for (let record in buckets)
			{
				if (record != null)
					order.Add(record);
			}
		}
	}

	TextArena mText = new .() ~ delete _;
	List<FunctionData> mFunctions = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<StringView, FunctionData> mByName = new .() ~ delete _;
	public InstrProfKind mKind;
	/// Leaves out functions that never ran.
	public bool mIsSparse;
	/// Writes the version before the current one, which has no names of virtual tables.
	public bool mWritesPreviousVersion;
	List<TemporalTrace> mTraces = new .() ~ DeleteContainerAndItems!(_);
	uint64 mTraceStreamSize;
	public uint64 mMaxTraces, mMaxTraceLength;
	Random mRandom = .();
	List<Span<uint8>> mBinaryIds = new .() ~ delete _;
	List<StringView> mVTableNames = new .() ~ delete _;
	HashSet<StringView> mVTableSet = new .() ~ delete _;

	IndexedMemProfData mMemory ~ delete _;
	DataAccessProfile mAccesses ~ delete _;
	public int mMemoryVersion = 3;
	/// Writes everything that is known about allocations, not only what says whether they are cold.
	public bool mHasFullMemory;

	/// Takes over profiles.
	public void AddMemory(IndexedMemProfData data, DataAccessProfile accesses)
	{
		delete mAccesses;
		mAccesses = accesses;
		if ((mMemory == null) || mMemory.mFrames.IsEmpty)
		{
			delete mMemory;
			mMemory = data;
			return;
		}
		// Upstream takes the success of adding a call for an error, and leaves out the rest. Only its first call ends up in the file.
		if (!data.mFrames.IsEmpty)
			mMemory.mFrames.TryAdd(data.mFrames[0].key, data.mFrames[0].value);
		delete data;
	}

	public int FunctionCount => mFunctions.Count;

	/// Calls func for each record. Names stay valid as long as the writer.
	public void ForEach(delegate void(NamedInstrProfRecord record) func)
	{
		for (let entry in mFunctions)
		{
			for (let record in entry.mRecords)
				func(record);
		}
	}

	/// Leaves out functions by their names. Returns their number.
	public int Filter(delegate bool(StringView name) leavesOut)
	{
		int count = 0;
		for (int i = 0; i < mFunctions.Count;)
		{
			let func = mFunctions[i];
			if (!leavesOut(func.mName))
			{
				i++;
				continue;
			}
			mByName.Remove(func.mName);
			delete func;
			mFunctions.RemoveAtFast(i);
			count++;
		}
		return count;
	}

	/// detail is set after an error.
	public InstrProfError MergeKind(InstrProfKind other, String detail)
	{
		if (mKind == .Unknown)
		{
			mKind = other;
			return .Success;
		}
		bool AreIncompatible(InstrProfKind a, InstrProfKind b) => (mKind.HasFlag(a) && other.HasFlag(b)) || (mKind.HasFlag(b) && other.HasFlag(a));
		if (mKind.HasFlag(.FrontendInstrumentation) != other.HasFlag(.FrontendInstrumentation))
			return .UnsupportedVersion;
		if (AreIncompatible(.FunctionEntryOnly, .FunctionEntryInstrumentation) || AreIncompatible(.FunctionEntryOnly, .LoopEntriesInstrumentation))
		{
			detail.Set("cannot merge FunctionEntryOnly profiles and BB profiles together");
			return .UnsupportedVersion;
		}
		mKind |= other;
		return .Success;
	}

	/// Copies a record, or adds its counts to those of the same function.
	public void Add(NamedInstrProfRecord record, uint64 weight, InstrProfWarning warn)
	{
		FunctionData func;
		if (!mByName.TryGetValue(record.mName, out func))
		{
			func = new .();
			func.mName = mText.Own(record.mName);
			mFunctions.Add(func);
			mByName[func.mName] = func;
		}
		var target = func.Find(record.mHash);
		if (target == null)
		{
			target = new .();
			target.mName = func.mName;
			target.mHash = record.mHash;
			target.CopyFrom(record);
			func.mRecords.Add(target);
			if (weight > 1)
				target.Scale(weight, 1, warn);
		}
		else
			target.Merge(record, weight, warn);
		target.SortValues();
	}

	/// Compares a record with those that were added.
	public void Overlap(NamedInstrProfRecord other, OverlapStats program, OverlapStats func, uint64 cutoff, StringView filter)
	{
		other.AddTo(ref func.mTest);
		if (!mByName.TryGetValue(other.mName, let data))
		{
			program.AddUnique(func.mTest);
			return;
		}
		if (func.mTest.mCounts < 1)
		{
			program.mOverlap.mEntries++;
			return;
		}
		let record = data.Find(other.mHash);
		if (record == null)
		{
			program.AddMismatch(func.mTest);
			// Upstream adds an empty record then.
			data.mRecords.Add(new .() { mName = data.mName, mHash = other.mHash });
			return;
		}
		record.Overlap(other, program, func, (!filter.IsEmpty && other.mName.Contains(filter)) ? 0 : cutoff);
	}

	public void AddBinaryIds(List<Span<uint8>> ids)
	{
		for (let id in ids)
		{
			let copy = mText.Bytes(id.Length);
			id.CopyTo(copy);
			mBinaryIds.Add(copy);
		}
	}

	public void AddVTableNames(List<StringView> names)
	{
		for (let name in names)
		{
			if (mVTableSet.ContainsAlt(name))
				continue;
			let owned = mText.Own(name);
			mVTableSet.Add(owned);
			mVTableNames.Add(owned);
		}
	}

	/// Takes over traces. If there would be too many, each of all that were ever added stays with the same probability.
	public void AddTraces(List<TemporalTrace> traces, uint64 streamSize)
	{
		defer traces.Clear();
		for (int i = 0; i < traces.Count;)
		{
			let trace = traces[i];
			if ((uint64)trace.mFunctions.Count > mMaxTraceLength)
				trace.mFunctions.RemoveRange((.)mMaxTraceLength, trace.mFunctions.Count - (.)mMaxTraceLength);
			if (!trace.mFunctions.IsEmpty)
			{
				i++;
				continue;
			}
			delete trace;
			traces.RemoveAt(i);
		}
		if (traces.IsEmpty)
			return;
		int next = 0;
		while (((uint64)mTraces.Count < mMaxTraces) && (next < traces.Count))
			mTraces.Add(traces[next++]);
		for (int i = next; i + 1 < traces.Count; i++)
		{
			let other = i + (int)mRandom.Next() % (traces.Count - i);
			let trace = traces[i];
			traces[i] = traces[other];
			traces[other] = trace;
		}
		for (uint64 i = (.)mTraces.Count; (i < streamSize) && (next < traces.Count); i++)
		{
			let index = mRandom.Next(i);
			if (index < (uint64)mTraces.Count)
			{
				delete mTraces[(.)index];
				mTraces[(.)index] = traces[next++];
			}
		}
		for (; next < traces.Count; next++)
			delete traces[next];
		mTraceStreamSize += streamSize;
	}

	bool IsWritten(FunctionData func)
	{
		if (!mIsSparse)
			return true;
		for (let record in func.mRecords)
		{
			for (let count in record.mCounts)
			{
				if (count != 0)
					return true;
			}
			for (let byte in record.mBitmap)
			{
				if (byte != 0)
					return true;
			}
		}
		return false;
	}

	void GetWritten(List<FunctionData> functions)
	{
		for (let func in mFunctions)
		{
			if (IsWritten(func))
				functions.Add(func);
		}
		functions.Sort(scope (a, b) => a.mName.CompareTo(b.mName));
	}

	InstrProfError Validate()
	{
		for (let func in mFunctions)
		{
			for (let record in func.mRecords)
			{
				if (!record.IsValid)
					return .InvalidProfile;
			}
		}
		return .Success;
	}

	static void Write(List<uint8> bytes, uint64 value) => OnDiskHashTable.Write(bytes, value);
	static void Patch(List<uint8> bytes, int position, uint64 value) => OnDiskHashTable.Patch(bytes, position, value);

	/// The table of functions. Returns its position, which is that behind the entries.
	int WriteFunctions(List<uint8> bytes, ProfileSummaryBuilder summary, ProfileSummaryBuilder csSummary)
	{
		let functions = scope List<FunctionData>();
		GetWritten(functions);
		let hashes = scope List<uint64>();
		for (let func in functions)
			hashes.Add(InstrProfFormat.Hash(func.mName));
		let records = scope List<NamedInstrProfRecord>();
		return OnDiskHashTable.Write(bytes, hashes, scope [&](index) =>
			{
				let func = functions[index];
				Write(bytes, (.)func.mName.Length);
				let sizePosition = bytes.Count;
				Write(bytes, 0);
				bytes.AddRange(Span<uint8>((uint8*)func.mName.Ptr, func.mName.Length));
				let start = bytes.Count;
				records.Clear();
				func.GetOrder(records);
				for (let record in records)
				{
					(InstrProfFormat.IsCS(record.mHash) ? csSummary : summary).AddRecord(record);
					Write(bytes, record.mHash);
					Write(bytes, (.)record.mCounts.Count);
					for (let count in record.mCounts)
						Write(bytes, count);
					Write(bytes, (.)record.mBitmap.Count);
					for (let byte in record.mBitmap)
						Write(bytes, byte);
					record.Serialize(bytes, false);
				}
				Patch(bytes, sizePosition, (.)(bytes.Count - start));
			});
	}

	static void PatchSummary(List<uint8> bytes, int start, ProfileSummaryBuilder builder)
	{
		let summary = builder.GetSummary(.Instr);
		defer delete summary;
		var position = start;
		void Add(uint64 value)
		{
			Patch(bytes, position, value);
			position += 8;
		}
		Add(6);
		Add((.)summary.mDetailed.Count);
		Add(summary.mNumFunctions);
		Add(summary.mNumCounts);
		Add(summary.mMaxFunctionCount);
		Add(summary.mMaxCount);
		Add(summary.mMaxInternalCount);
		Add(summary.mTotalCount);
		for (let entry in summary.mDetailed)
		{
			Add(entry.mCutoff);
			Add(entry.mMinCount);
			Add(entry.mNumCounts);
		}
	}

	/// The format with an index
	public InstrProfError Write(List<uint8> bytes)
	{
		let hasCS = mKind.HasFlag(.ContextSensitive);
		Write(bytes, IndexedInstrProfReader.cMagic);
		Write(bytes, (uint64)(mWritesPreviousVersion ? 11 : InstrProfFormat.cIndexedVersion) | mKind.VersionFlags);
		// An unused field and the kind of hashes
		Write(bytes, 0);
		Write(bytes, 0);
		let offsets = bytes.Count;
		for (int i < (mWritesPreviousVersion ? 4 : 5))
			Write(bytes, 0);
		let summaryPosition = bytes.Count;
		let summarySize = 8 * (2 + 6 + 3 * ProfileSummaryBuilder.cDefaultCutoffs.Count);
		for (int i < summarySize * (hasCS ? 2 : 1))
			bytes.Add(0);
		let summary = scope ProfileSummaryBuilder(), csSummary = scope ProfileSummaryBuilder();
		Patch(bytes, offsets, (.)WriteFunctions(bytes, summary, csSummary));
		if (mKind.HasFlag(.MemProf))
		{
			Patch(bytes, offsets + 8, (.)bytes.Count);
			MemProfWriter.Write(bytes, mMemory ?? scope .(), mMemoryVersion, mHasFullMemory, mAccesses);
		}
		Patch(bytes, offsets + 16, (.)bytes.Count);
		WriteBinaryIds(bytes);
		if (!mWritesPreviousVersion)
		{
			Patch(bytes, offsets + 32, (.)bytes.Count);
			WriteVTableNames(bytes);
		}
		if (mKind.HasFlag(.TemporalProfile))
		{
			Patch(bytes, offsets + 24, (.)bytes.Count);
			Write(bytes, (.)mTraces.Count);
			Write(bytes, mTraceStreamSize);
			for (let trace in mTraces)
			{
				Write(bytes, trace.mWeight);
				Write(bytes, (.)trace.mFunctions.Count);
				for (let func in trace.mFunctions)
					Write(bytes, func);
			}
		}
		PatchSummary(bytes, summaryPosition, summary);
		if (hasCS)
			PatchSummary(bytes, summaryPosition + summarySize, csSummary);
		return Validate();
	}

	void WriteBinaryIds(List<uint8> bytes)
	{
		mBinaryIds.Sort(scope (a, b) => StringView((char8*)a.Ptr, a.Length).CompareTo(StringView((char8*)b.Ptr, b.Length)));
		let sizePosition = bytes.Count;
		Write(bytes, 0);
		Span<uint8> last = default;
		for (let id in mBinaryIds)
		{
			if (StringView((char8*)id.Ptr, id.Length) == StringView((char8*)last.Ptr, last.Length))
				continue;
			last = id;
			Write(bytes, (.)id.Length);
			bytes.AddRange(id);
			while ((bytes.Count - sizePosition) % 8 != 0)
				bytes.Add(0);
		}
		Patch(bytes, sizePosition, (.)(bytes.Count - sizePosition - 8));
	}

	void WriteVTableNames(List<uint8> bytes)
	{
		let names = scope List<uint8>();
		if (!mVTableNames.IsEmpty)
		{
			let order = scope StringMapOrder();
			for (let name in mVTableNames)
				order.Add(name);
			let indices = scope List<int>();
			order.GetOrder(indices);
			let sorted = scope List<StringView>();
			for (let index in indices)
				sorted.Add(mVTableNames[index]);
			InstrProfSymtab.WriteNames(sorted, names);
		}
		Write(bytes, (.)names.Count);
		bytes.AddRange(names);
		for (int i = names.Count; i % 8 != 0; i++)
			bytes.Add(0);
	}

	static readonly String[?] cKindNames = .("IPVK_IndirectCallTarget", "IPVK_MemOPSize", "IPVK_VTableTarget");

	public static void WriteText(InstrProfRecord record, StringView name, uint64 hash, InstrProfSymtab symbols, String result)
	{
		result.AppendF($"{name}\n# Func Hash:\n{hash}\n# Num Counters:\n{record.mCounts.Count}\n# Counter Values:\n");
		for (let count in record.mCounts)
			result.AppendF($"{count}\n");
		if (!record.mBitmap.IsEmpty)
		{
			result.AppendF($"# Num Bitmap Bytes:\n${record.mBitmap.Count}\n# Bitmap Byte Values:\n");
			for (let byte in record.mBitmap)
				result.AppendF($"0x{byte:x}\n");
			result.Append('\n');
		}
		if (record.KindCount != 0)
			result.AppendF($"# Num Value Kinds:\n{record.KindCount}\n");
		for (int kind < InstrProfFormat.cValueKinds)
		{
			let sites = record.GetSites(kind);
			if (sites.IsEmpty)
				continue;
			result.AppendF($"# ValueKind = {cKindNames[kind]}:\n{kind}\n# NumValueSites:\n{sites.Length}\n");
			for (let site in sites)
			{
				result.AppendF($"{site.Count}\n");
				for (let entry in site)
				{
					if (kind == InstrProfFormat.cMemOpSize)
						result.AppendF($"{entry.mValue}:{entry.mCount}\n");
					else
						result.AppendF($"{symbols.GetNameOrExternal(entry.mValue)}:{entry.mCount}\n");
				}
			}
		}
		result.Append('\n');
	}

	public InstrProfError WriteText(String result)
	{
		if (mKind.HasFlag(.ContextSensitive))
			result.Append("# CSIR level Instrumentation Flag\n:csir\n");
		else if (mKind.HasFlag(.IRInstrumentation))
			result.Append("# IR level Instrumentation Flag\n:ir\n");
		if (mKind.HasFlag(.FunctionEntryInstrumentation))
			result.Append("# Always instrument the function entry block\n:entry_first\n");
		if (mKind.HasFlag(.LoopEntriesInstrumentation))
			result.Append("# Always instrument the loop entry blocks\n:instrument_loop_entries\n");
		if (mKind.HasFlag(.SingleByteCoverage))
			result.Append("# Instrument block coverage\n:single_byte_coverage\n");
		let symbols = scope InstrProfSymtab();
		let detail = scope String();
		let functions = scope List<FunctionData>();
		GetWritten(functions);
		for (let func in functions)
		{
			let error = symbols.AddName(func.mName, detail);
			if (error != .Success)
				return error;
		}
		for (let name in mVTableNames)
			symbols.AddVTableName(name, detail);
		if (mKind.HasFlag(.TemporalProfile))
		{
			result.AppendF($":temporal_prof_traces\n# Num Temporal Profile Traces:\n{mTraces.Count}\n# Temporal Profile Trace Stream Size:\n{mTraceStreamSize}\n");
			for (let trace in mTraces)
			{
				result.AppendF($"# Weight:\n{trace.mWeight}\n");
				for (let func in trace.mFunctions)
					result.Append(symbols.GetName(func), ",");
				result.Append('\n');
			}
			result.Append('\n');
		}
		for (let func in functions)
		{
			let records = scope List<NamedInstrProfRecord>()..AddRange(func.mRecords);
			records.Sort(scope (a, b) => a.mHash <=> b.mHash);
			for (let record in records)
				WriteText(record, func.mName, record.mHash, symbols, result);
		}
		for (let func in functions)
		{
			for (let record in func.mRecords)
			{
				if (!record.IsValid)
					return .InvalidProfile;
			}
		}
		return .Success;
	}
}
