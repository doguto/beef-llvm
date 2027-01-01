// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ProfileData/MemProfYAML.h and of YAMLMemProfReader in llvm/lib/ProfileData/MemProfReader.cpp
using System;
using System.Collections;
using BeefLLVM.ProfileData;
using BeefLLVM.Support;

namespace BeefLLVM.Support
{
	extension YamlIO
	{
		/// The hash of a name, or the name itself. In contrast to other numbers it must have a prefix.
		uint64 ReadGUID()
		{
			let text = Scalar;
			bool isNumber = true;
			for (let c in text.RawChars)
				isNumber &= c.IsDigit;
			if (isNumber)
				Fail(mCurrent, "use a hexadecimal GUID or a function instead");
			else if (!text.StartsWith("0x", .OrdinalIgnoreCase))
				return MemProfRecord.GetGUID(text);
			else if (ParseNumber(text, let value))
				return value;
			else
				Fail(mCurrent, "invalid hex64 number");
			return 0;
		}

		public void GUID(StringView key, ref uint64 value)
		{
			if (!BeginKey(key, true, false))
				return;
			if (IsOutput)
				WriteScalar(scope $"0x{value:x}", false);
			else
				value = ReadGUID();
			EndKey();
		}

		public void GUIDs(StringView key, List<uint64> list)
		{
			if ((IsOutput && list.IsEmpty) || !BeginKey(key, false, false))
				return;
			if (IsOutput)
			{
				BeginFlowSequence();
				for (let guid in list)
				{
					if (@guid.Index > 0)
						Write(", ");
					Wrap(mFlowStart);
					WriteScalar(scope $"0x{guid:x}", false);
				}
				EndFlowSequence();
			}
			else
			{
				for (int i < CountElements())
				{
					BeginElement(i);
					list.Add(ReadGUID());
					EndElement();
				}
			}
			EndKey();
		}
	}
}

namespace BeefLLVM.ProfileData
{
	/// Profiles of allocations and of accesses to data as text
	static class MemProfYAML
	{
		struct Frame : IYamlMapping
		{
			public MemFrame mFrame;
			public this() { mFrame = .(0, 0, 0, false); }
			public bool IsFlow => true;

			public void Map(YamlIO io) mut
			{
				io.GUID("Function", ref mFrame.mFunction);
				uint64 line = mFrame.mLine, column = mFrame.mColumn;
				io.UInt("LineOffset", ref line, 0, uint32.MaxValue, true);
				io.UInt("Column", ref column, 0, uint32.MaxValue, true);
				mFrame.mLine = (.)line;
				mFrame.mColumn = (.)column;
				io.Require("IsInlineFrame");
				io.Bool("IsInlineFrame", ref mFrame.mIsInline);
			}
		}

		static void MapStack(YamlIO io, StringView key, List<MemFrame> stack)
		{
			let frames = scope List<Frame>();
			for (let frame in stack)
				frames.Add(.() { mFrame = frame });
			io.Require(key);
			io.List(key, frames);
			if (io.IsOutput)
				return;
			for (let frame in frames)
				stack.Add(frame.mFrame);
		}

		struct Info : IYamlMapping
		{
			public MemInfo mInfo;
			public this() { mInfo = default; }
			public bool IsFlow => false;

			public void Map(YamlIO io) mut
			{
				for (int i = 1; i < MemInfo.cFields; i++)
				{
					let isKnown = io.IsOutput ? ((mInfo.mKnown & (1 << i)) != 0) : io.HasKey(MemInfo.cNames[i]);
					if (!isKnown)
						continue;
					uint64 value = mInfo[i];
					io.UInt(MemInfo.cNames[i], ref value, 0, uint64.MaxValue, true);
					mInfo.Set(i, value);
				}
			}
		}

		struct Allocation : IYamlMapping
		{
			public MemProfRecord.Allocation mValue;
			public this() { mValue = null; }
			public bool IsFlow => false;

			public void Map(YamlIO io) mut
			{
				if (!io.IsOutput)
					mValue = new .();
				MapStack(io, "Callstack", mValue.mStack);
				Info info = .() { mInfo = mValue.mInfo };
				io.Require("MemInfoBlock");
				io.Map("MemInfoBlock", ref info);
				mValue.mInfo = info.mInfo;
			}
		}

		struct CallSite : IYamlMapping
		{
			public MemProfRecord.CallSite mValue;
			public this() { mValue = null; }
			public bool IsFlow => false;

			public void Map(YamlIO io) mut
			{
				if (!io.IsOutput)
					mValue = new .();
				MapStack(io, "Frames", mValue.mStack);
				io.GUIDs("CalleeGuids", mValue.mCallees);
			}
		}

		struct Record : IYamlMapping
		{
			public MemProfRecord mValue;
			public this() { mValue = null; }
			public bool IsFlow => false;

			public void Map(YamlIO io) mut
			{
				if (!io.IsOutput)
					mValue = new .();
				io.GUID("GUID", ref mValue.mFunction);
				let allocations = scope List<Allocation>();
				let sites = scope List<CallSite>();
				if (io.IsOutput)
				{
					for (let allocation in mValue.mAllocations)
						allocations.Add(.() { mValue = allocation });
					for (let site in mValue.mCallSites)
						sites.Add(.() { mValue = site });
				}
				io.List("AllocSites", allocations, false);
				io.List("CallSites", sites, false);
				if (io.IsOutput)
					return;
				for (let allocation in allocations)
					mValue.mAllocations.Add(allocation.mValue);
				for (let site in sites)
					mValue.mCallSites.Add(site.mValue);
			}
		}

		struct Place : IYamlMapping
		{
			public YamlText mFile;
			public uint64 mLine;
			public this() { mFile = .(); mLine = 0; }
			public bool IsFlow => false;

			public void Map(YamlIO io) mut
			{
				io.Text("FileName", ref mFile, io.IsOutput);
				io.UInt("Line", ref mLine, 0, uint32.MaxValue, io.IsOutput);
			}
		}

		struct DataRecord : IYamlMapping
		{
			public YamlText mSymbol;
			public uint64 mHash, mCount;
			public List<Place> mPlaces;
			public this() { mSymbol = .(); mHash = 0; mCount = 0; mPlaces = null; }
			public bool IsFlow => false;

			public void Map(YamlIO io) mut
			{
				if (mPlaces == null)
					mPlaces = new .();
				if (!io.IsOutput || !mSymbol.IsEmpty)
					io.Text("Symbol", ref mSymbol, io.IsOutput);
				if (!io.IsOutput || mSymbol.IsEmpty)
					io.UInt("Hash", ref mHash, 0, uint64.MaxValue, io.IsOutput);
				io.UInt("AccessCount", ref mCount, 0, uint64.MaxValue, true);
				io.List("Locations", mPlaces, false);
			}
		}

		struct DataProfile : IYamlMapping
		{
			public List<DataRecord> mRecords;
			public List<YamlText> mColdSymbols;
			public List<uint64> mColdHashes;
			public this() { mRecords = null; mColdSymbols = null; mColdHashes = null; }
			public bool IsFlow => false;

			public void Map(YamlIO io) mut
			{
				io.List("SampledRecords", mRecords, false);
				if (!io.IsOutput || !mColdSymbols.IsEmpty)
					io.Texts("KnownColdSymbols", mColdSymbols, false, false);
				io.Numbers("KnownColdStrHashes", mColdHashes);
			}
		}

		struct Document : IYamlMapping
		{
			public List<Record> mRecords;
			public DataProfile mData;
			public this() { mRecords = null; mData = .(); }
			public bool IsFlow => false;

			public void Map(YamlIO io) mut
			{
				if (!io.IsOutput || !mRecords.IsEmpty)
					io.List("HeapProfileRecords", mRecords, false);
				if (!io.IsOutput || !(mData.mRecords.IsEmpty && mData.mColdSymbols.IsEmpty && mData.mColdHashes.IsEmpty))
					io.Map("DataAccessProfiles", ref mData);
			}
		}

		static void Free(List<DataRecord> records)
		{
			for (let record in records)
				delete record.mPlaces;
		}

		public static bool HasFormat(StringView text) => text.StartsWith("---");

		/// Returns false after an error, which error then describes. accesses stays empty if the text has none.
		public static bool Read(StringView text, IndexedMemProfData data, DataAccessProfile accesses, String error)
		{
			let parser = scope YamlParser(text);
			let node = parser.NextDocument();
			defer { delete node; }
			if (parser.Failed)
			{
				error.Set(parser.mError);
				return false;
			}
			if (node == null)
				return true;
			let io = scope YamlIO(node);
			Document document = .();
			document.mRecords = scope .();
			document.mData.mRecords = scope .();
			document.mData.mColdSymbols = scope .();
			document.mData.mColdHashes = scope .();
			defer { Free(document.mData.mRecords); }
			io.Mapping(ref document);
			defer
			{
				for (let record in document.mRecords)
					delete record.mValue;
			}
			if (io.Failed)
			{
				error.Set(io.mError);
				return false;
			}
			for (let record in document.mRecords)
				data.Add(record.mValue);
			for (let record in document.mData.mRecords)
			{
				let added = accesses.Add(record.mSymbol.mText, record.mHash, record.mSymbol.IsEmpty, record.mCount);
				if (added == null)
				{
					error.Set("Duplicate symbol or string literal added. User of DataAccessProfData should aggregate count for the same symbol. ");
					return false;
				}
				for (let place in record.mPlaces)
					accesses.AddPlace(added, place.mFile.mText, (.)place.mLine);
			}
			for (let hash in document.mData.mColdHashes)
				accesses.AddCold(hash);
			for (let symbol in document.mData.mColdSymbols)
			{
				if (symbol.IsEmpty)
				{
					error.Set("Empty symbol name");
					return false;
				}
				accesses.AddCold(symbol.mText);
			}
			return true;
		}

		public static void Write(IndexedMemProfReader reader, String text)
		{
			let keys = scope List<uint64>();
			reader.GetFunctions(keys);
			let detail = scope String();
			let records = scope List<Record>();
			for (let key in keys)
			{
				if (reader.GetRecord(key, detail) case .Ok(let record))
					records.Add(.() { mValue = record });
			}
			defer
			{
				for (let record in records)
					delete record.mValue;
			}
			if (reader.mSummary != null)
				reader.mSummary.WriteText(text);
			else
			{
				let summary = scope MemProfSummary();
				for (let record in records)
				{
					for (let allocation in record.mValue.mAllocations)
						summary.Add(allocation.FullStackId, allocation.mInfo);
				}
				summary.WriteText(text);
			}
			Document document = .();
			document.mRecords = records;
			document.mData.mRecords = scope .();
			document.mData.mColdSymbols = scope .();
			document.mData.mColdHashes = scope .();
			defer { Free(document.mData.mRecords); }
			if (let accesses = reader.mAccesses)
			{
				for (let record in accesses.mRecords)
				{
					DataRecord copy = .() { mSymbol = record.mSymbol, mHash = record.mHash, mCount = record.mCount, mPlaces = new .() };
					for (let place in record.mPlaces)
						copy.mPlaces.Add(.() { mFile = place.file, mLine = place.line });
					document.mData.mRecords.Add(copy);
				}
				BeefLLVM.ADT.StableSort.Sort(document.mData.mRecords, scope (a, b) => b.mCount <=> a.mCount);
				let symbols = scope List<StringView>();
				for (let item in accesses.mColdSymbols)
					symbols.Add(item.key);
				symbols.Sort();
				for (let symbol in symbols)
					document.mData.mColdSymbols.Add(symbol);
				for (let item in accesses.mColdHashes)
					document.mData.mColdHashes.Add(item.key);
				document.mData.mColdHashes.Sort();
			}
			let io = scope YamlIO(text, false);
			io.mWrapColumn = 80;
			io.Document(ref document);
		}
	}
}
