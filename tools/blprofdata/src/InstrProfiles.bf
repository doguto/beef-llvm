// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/tools/llvm-profdata/llvm-profdata.cpp for profiles from counters
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.ProfileData;
using BeefLLVM.Support;

namespace blprofdata;

static class InstrProfiles
{
	[NoReturn]
	static void Fail(InstrProfError error, StringView detail, StringView file)
	{
		Program.Fail(error.GetText(detail, .. scope String()), file,
			(error == .UnrecognizedFormat) ? "Perhaps you forgot to use the --sample or --memory option?" : "");
	}

	/// The profile of memory as text
	public static void ShowMemory(StringView file)
	{
		if (Program.Flag("json") || (Program.Value("show-format") == "json"))
			Program.Fail("JSON output is not supported for MemProf");
		let bytes = scope List<uint8>();
		if ((System.IO.File.ReadAll(file, bytes) case .Ok) && StringView((char8*)bytes.Ptr, bytes.Count).StartsWith("\x81rforpm\xFF"))
			Program.Fail("raw profiles of memory are not supported yet", file);
		let reader = Open(file, file) as IndexedInstrProfReader;
		if (reader?.mMemory == null)
			Program.Fail("there is no profile of memory in this file", file);
		let text = scope String();
		MemProfYAML.Write(reader.mMemory, text);
		Program.WriteOutput(text);
		delete reader;
	}

	/// The files of a merge and what went wrong with them
	class Merger
	{
		public InstrProfWriter mWriter = new .() ~ delete _;
		List<(String text, StringView file)> mErrors = new .() ~ delete _;
		HashSet<InstrProfError> mReported = new .() ~ delete _;
		public Dictionary<StringView, StringView> mNames;

		public ~this()
		{
			for (let entry in mErrors)
				delete entry.text;
		}

		public int ErrorCount => mErrors.Count;

		void AddError(InstrProfError error, StringView detail, StringView file) => mErrors.Add((error.GetText(detail, .. new String()), file));

		void LoadMemory(StringView text, StringView file)
		{
			let data = new IndexedMemProfData();
			let accesses = new DataAccessProfile();
			let problem = scope String();
			if (!MemProfYAML.Read(text, data, accesses, problem))
				Program.sCommand.WriteError(scope $"{file}: error: {problem}\n");
			if (mWriter.MergeKind(.MemProf, problem) != .Success)
			{
				delete data;
				delete accesses;
				mErrors.Add((new String("Cannot merge MemProf profile with incompatible profile."), file));
				return;
			}
			if (data.mRecords.IsEmpty && accesses.IsEmpty)
				mErrors.Add((new String("The profile is empty."), file));
			if (!accesses.IsEmpty)
				mWriter.AddMemory(data, accesses);
			else
			{
				delete accesses;
				mWriter.AddMemory(data, null);
			}
		}

		public void Load(StringView file, uint64 weight)
		{
			let detail = scope String();
			let bytes = scope List<uint8>();
			if ((file != "-") && (System.IO.File.ReadAll(file, bytes) case .Ok))
			{
				let text = StringView((char8*)bytes.Ptr, bytes.Count);
				if (text.StartsWith("\x81rforpm\xFF"))
					Program.Fail("raw profiles of memory are not supported yet", file);
				if (MemProfYAML.HasFormat(text))
				{
					LoadMemory(text, file);
					return;
				}
			}
			InstrProfReader reader;
			switch (InstrProfReader.Create(file, detail))
			{
			case .Ok(out reader):
			case .Err(let error):
				if (error == .Unsupported)
					InstrProfiles.Fail(error, detail, file);
				if (error != .EmptyRawProfile)
					AddError(error, detail, file);
				return;
			}
			defer { delete reader; }
			String warning = null;
			defer { delete warning; }
			if (let raw = reader as RawInstrProfReader)
			{
				raw.mWarn = new [&](error, text) =>
					{
						if (warning == null)
							warning = error.GetText(text, .. new String());
					};
			}
			defer { if (let raw = reader as RawInstrProfReader) delete raw.mWarn; }
			if (mWriter.MergeKind(reader.mKind, detail) != .Success)
			{
				mErrors.Add((new String("Merge IR generated profile with Clang generated profile."), file));
				return;
			}
			InstrProfError error;
			while (true)
			{
				error = reader.Next(let record);
				if (error != .Success)
					break;
				if ((mNames != null) && mNames.TryGetValue(record.mName, let name))
					record.mName = name;
				bool isReported = false;
				mWriter.Add(record, weight, scope [&](problem) =>
					{
						if (isReported)
							return;
						isReported = true;
						let text = scope $"{file}: {record.mName}: {problem.Message}\n";
						if (mReported.Add(problem) && ((problem == .HashMismatch) || (problem == .CountMismatch) || (problem == .ValueSiteCountMismatch)))
							text.Append("Make sure that all profile data to be merged is generated from the same binary.\n");
						Program.sCommand.WriteError(text);
					});
			}
			if (Program.Flag("keep-vtable-symbols"))
				mWriter.AddVTableNames(reader.Symbols.mVTableNames);
			reader.FinishTraces(weight);
			if (!reader.mTraces.IsEmpty)
				mWriter.AddTraces(reader.mTraces, reader.mTraceStreamSize);
			if (error != .EndOfFile)
			{
				AddError(error, reader.mDetail, file);
				return;
			}
			mWriter.AddBinaryIds(reader.mBinaryIds);
			if (warning != null)
				mErrors.Add((new String(warning), file));
		}

		public void Report()
		{
			for (let entry in mErrors)
				Program.Warn(entry.text, entry.file);
		}
	}

	public static void Merge(List<Program.Input> inputs)
	{
		for (let option in StringView[?]("debug-info", "binary-file", "debug-file-directory", "correlate"))
		{
			if (!Program.Value(option).IsEmpty)
				Program.Fail(scope $"-{option} is not supported yet");
		}
		if (Program.Flag("gcc"))
			Program.Fail("unknown format is specified");
		let merger = scope Merger();
		merger.mNames = Program.ReadRemapping();
		defer { delete merger.mNames; }
		let writer = merger.mWriter;
		writer.mIsSparse = Program.Flag("sparse");
		writer.mWritesPreviousVersion = Program.Flag("write-prev-version");
		writer.mHasFullMemory = Program.Flag("memprof-full-schema");
		switch (Program.Value("memprof-version", default, "3"))
		{
		case "2": writer.mMemoryVersion = 2;
		case "3": writer.mMemoryVersion = 3;
		case "4": writer.mMemoryVersion = 4;
		default: Program.Fail("Cannot find option named for the version of the profile of memory!");
		}
		writer.mMaxTraces = Program.Number("temporal-profile-trace-reservoir-size") ?? 100;
		writer.mMaxTraceLength = Program.Number("temporal-profile-max-trace-length") ?? 10000;
		for (let input in inputs)
			merger.Load(input.mFile, input.mWeight);
		merger.Report();
		let mode = Program.Value("failure-mode", default, "any");
		if (((mode == "any") && (merger.ErrorCount > 0)) || ((mode == "all") && (merger.ErrorCount == inputs.Count)))
			Program.Fail("no profile can be merged");
		let filter = scope Program.NameFilter();
		if (filter.IsActive)
		{
			let count = writer.FunctionCount;
			let removed = writer.Filter(scope (name) => filter.LeavesOut(name, false));
			Program.sCommand.WriteError(scope $"{removed} of {count} functions in the original profile are filtered.\n");
		}
		InstrProfError error;
		if (Program.Flag("text"))
		{
			let text = scope String();
			error = writer.WriteText(text);
			Program.WriteOutput(text);
		}
		else
		{
			let bytes = scope List<uint8>();
			error = writer.Write(bytes);
			Program.WriteOutput(.((char8*)bytes.Ptr, bytes.Count));
		}
		if (error != .Success)
			Program.Warn(error.Message);
	}

	static InstrProfReader Open(StringView file, StringView place)
	{
		let detail = scope String();
		switch (InstrProfReader.Create(file, detail))
		{
		case .Ok(let reader): return reader;
		case .Err(let error): Fail(error, detail, place);
		}
	}

	public static void Overlap(StringView baseFile, StringView testFile)
	{
		let isCS = Program.Flag("cs");
		let text = scope String();
		let overlap = scope OverlapStats();
		overlap.mBaseFile.Set(baseFile);
		overlap.mTestFile.Set(testFile);
		overlap.mIsValid = true;
		void AddFile(StringView file, ref CountSum sum)
		{
			let reader = Open(file, "error in getting profile count sums");
			reader.AddTo(ref sum, isCS);
			delete reader;
		}
		AddFile(baseFile, ref overlap.mBase);
		AddFile(testFile, ref overlap.mTest);
		if ((overlap.mBase.mCounts < 1) || (overlap.mTest.mCounts < 1))
		{
			Program.WriteOutput(scope $"Sum of edge counts for profile {(overlap.mBase.mCounts < 1) ? baseFile : testFile} is 0.\n");
			return;
		}
		let merger = scope Merger();
		merger.Load(baseFile, 1);
		let reader = Open(testFile, testFile);
		defer { delete reader; }
		let cutoff = Program.Number("value-cutoff") ?? uint64.MaxValue;
		let filter = Program.Value("function");
		while (reader.Next(let record) == .Success)
		{
			let func = scope OverlapStats();
			func.mIsFunction = true;
			func.mFunction = record.mName;
			func.mHash = record.mHash;
			merger.mWriter.Overlap(record, overlap, func, cutoff, filter);
			func.Dump(text);
		}
		overlap.Dump(text);
		Program.WriteOutput(text);
	}

	class SiteStats
	{
		uint64 mSites, mSitesWithValues, mValues;
		/// By the number of values of a place
		List<uint32> mHistogram = new .() ~ delete _;

		static void Pad(String text, StringView number, int width)
		{
			text.Append(' ', Math.Max(width - number.Length, 0));
			text.Append(number);
		}

		public void Add(InstrProfRecord record, int kind, InstrProfSymtab symbols, String text)
		{
			for (let site in record.GetSites(kind))
			{
				mSites++;
				if (site.IsEmpty)
					continue;
				mSitesWithValues++;
				mValues += (.)site.Count;
				while (mHistogram.Count < site.Count)
					mHistogram.Add(0);
				mHistogram[site.Count - 1]++;
				uint64 sum = 0;
				for (let entry in site)
					sum = sum &+ entry.mCount;
				if (sum == 0)
					sum = 1;
				for (let entry in site)
				{
					text.Append("\t[ ");
					Pad(text, scope $"{@site.Index}", 2);
					text.Append(", ");
					if (symbols == null)
						Pad(text, scope $"{entry.mValue}", 4);
					else
						text.Append(symbols.GetName(entry.mValue));
					text.Append(", ");
					Pad(text, scope $"{(int64)entry.mCount}", 10);
					text.Append(" ] (");
					let stream = scope OutStream(text);
					stream.Fixed(entry.mCount * 100.0 / sum, 2);
					stream.Write("%)\n");
					stream.Flush();
				}
			}
		}

		public void Write(StringView title, String text)
		{
			text.AppendF($"Statistics for {title} profile:\n  Total number of sites: {mSites}\n  Total number of sites with values: {mSitesWithValues}\n");
			text.AppendF($"  Total number of profiled values: {mValues}\n  Value sites histogram:\n\tNumTargets, SiteCount\n");
			for (let count in mHistogram)
			{
				if (count > 0)
					text.AppendF($"\t{@count.Index + 1}, {count}\n");
			}
		}
	}

	public static void Show(StringView file)
	{
		let format = Program.Flag("json") ? "json" : Program.Value("show-format");
		if (format == "json")
			Program.Fail("JSON output is not supported for instr profiles");
		if (format == "yaml")
			Program.Fail("YAML output is not supported for instr profiles");
		let isDetailed = Program.Flag("detailed-summary"), listsHot = Program.Flag("hot-func-list"), isText = Program.Flag("text");
		let cutoffs = scope List<uint32>();
		let cutoffText = scope List<StringView>();
		Program.sCommand.Values("detailed-summary-cutoffs", cutoffText);
		for (let list in cutoffText)
		{
			for (let number in list.Split(','))
				cutoffs.Add((.)uint32.Parse(number).GetValueOrDefault());
		}
		if (cutoffs.IsEmpty && (isDetailed || listsHot))
			cutoffs.AddRange(ProfileSummaryBuilder.cDefaultCutoffs);
		let builder = scope ProfileSummaryBuilder(cutoffs);
		let reader = Open(file, file);
		defer { delete reader; }
		let isIR = reader.mKind.HasFlag(.IRInstrumentation);
		let text = scope String();
		let limit = Program.Number("value-cutoff") ?? 0;
		let listsBelow = Program.Flag("list-below-cutoff"), showsAll = Program.Flag("all-functions"), showsCovered = Program.Flag("covered");
		let showsCallees = Program.Flag("ic-targets"), showsVTables = Program.Flag("show-vtables"), showsSizes = Program.Flag("memop-sizes");
		let filter = Program.Value("function");
		if (!isText && listsBelow)
			text.AppendF($"The list of functions with the maximum counter less than {limit}:\n");
		if (isText && isIR)
			text.Append(":ir\n");
		int numShown = 0, numBelow = 0;
		let callees = scope SiteStats(), sizes = scope SiteStats(), vtables = scope SiteStats();
		let maxCounts = scope List<(String name, uint64 max)>();
		defer { for (let entry in maxCounts) delete entry.name; }
		let topCount = (int)(Program.Number("topn") ?? 0);
		InstrProfError error;
		while (true)
		{
			error = reader.Next(let func);
			if (error != .Success)
				break;
			if (isIR && (InstrProfFormat.IsCS(func.mHash) != Program.Flag("showcs")))
				continue;
			let isShown = showsAll || (!filter.IsEmpty && func.mName.Contains(filter));
			if (isShown && isText)
			{
				InstrProfWriter.WriteText(func, func.mName, func.mHash, reader.Symbols, text);
				continue;
			}
			builder.AddRecord(func);
			uint64 max = 0, sum = 0;
			for (let count in func.mCounts)
			{
				max = Math.Max(max, count);
				sum = sum &+ count;
			}
			if (showsCovered)
			{
				if (max > 0)
					text.AppendF($"{func.mName}\n");
				continue;
			}
			void AddTitle()
			{
				if (numShown == 0)
					text.Append("Counters:\n");
				text.AppendF($"  {func.mName}:\n    Hash: 0x{func.mHash:x16}\n    Counters: {func.mCounts.Count}");
			}
			if (func.IsPseudo)
			{
				if (isShown)
				{
					AddTitle();
					numShown++;
					text.Append((func.mCounts[0] == InstrProfFormat.cPseudoHot) ? "    <PseudoHot>\n" : "    <PseudoWarm>\n");
				}
				continue;
			}
			if (max < limit)
			{
				numBelow++;
				if (listsBelow)
					text.AppendF($"  {func.mName}: (Max = {max} Sum = {sum})\n");
				continue;
			}
			if (listsBelow)
				continue;
			if ((topCount != 0) || listsHot)
				maxCounts.Add((new String(func.mName), max));
			if (!isShown)
				continue;
			AddTitle();
			numShown++;
			text.Append('\n');
			if (!isIR)
				text.AppendF($"    Function count: {func.mCounts[0]}\n");
			if (showsCallees)
				text.AppendF($"    Indirect Call Site Count: {func.GetSiteCount(InstrProfFormat.cIndirectCallTarget)}\n");
			if (showsVTables)
				text.AppendF($"    Number of instrumented vtables: {func.GetSiteCount(InstrProfFormat.cVTableTarget)}\n");
			let sizeCount = func.GetSiteCount(InstrProfFormat.cMemOpSize);
			if (showsSizes && (sizeCount > 0))
				text.AppendF($"    Number of Memory Intrinsics Calls: {sizeCount}\n");
			if (Program.Flag("counts"))
			{
				text.Append("    Block counts: [");
				let start = isIR ? 0 : 1;
				for (int i = start; i < func.mCounts.Count; i++)
				{
					if (i != start)
						text.Append(", ");
					text.AppendF($"{func.mCounts[i]}");
				}
				text.Append("]\n");
			}
			if (showsCallees)
			{
				text.Append("    Indirect Target Results:\n");
				callees.Add(func, InstrProfFormat.cIndirectCallTarget, reader.Symbols, text);
			}
			if (showsVTables)
			{
				text.Append("    VTable Results:\n");
				vtables.Add(func, InstrProfFormat.cVTableTarget, reader.Symbols, text);
			}
			if (showsSizes && (sizeCount > 0))
			{
				text.Append("    Memory Intrinsic Size Results:\n");
				sizes.Add(func, InstrProfFormat.cMemOpSize, null, text);
			}
		}
		if (error != .EndOfFile)
		{
			Program.WriteOutput(text);
			Fail(error, reader.mDetail, file);
		}
		if (isText || showsCovered)
		{
			Program.WriteOutput(text);
			return;
		}
		let summary = builder.GetSummary(.Instr);
		defer delete summary;
		text.Append("Instrumentation level: ", isIR ? "IR" : "Front-end");
		if (isIR)
		{
			int Number(InstrProfKind kind) => reader.mKind.HasFlag(kind) ? 1 : 0;
			text.AppendF($"  entry_first = {Number(.FunctionEntryInstrumentation)}  instrument_loop_entries = {Number(.LoopEntriesInstrumentation)}");
		}
		text.Append('\n');
		if (showsAll || !filter.IsEmpty)
			text.AppendF($"Functions shown: {numShown}\n");
		SampleProfiles.WriteTotals(summary, text);
		if (limit > 0)
		{
			text.AppendF($"Number of functions with maximum count (< {limit}): {numBelow}\n");
			text.AppendF($"Number of functions with maximum count (>= {limit}): {(int)summary.mNumFunctions - numBelow}\n");
		}
		StableSort.Sort<(String name, uint64 max)>(maxCounts, scope (a, b) => b.max <=> a.max);
		if (topCount != 0)
		{
			text.AppendF($"Top {topCount} functions with the largest internal block counts: \n");
			for (int i < Math.Min(topCount, maxCounts.Count))
				text.AppendF($"  {maxCounts[i].name}, max count = {maxCounts[i].max}\n");
		}
		if (listsHot)
		{
			uint64 threshold = 0;
			for (let entry in summary.mDetailed)
			{
				threshold = entry.mMinCount;
				if (entry.mCutoff >= 990000)
					break;
			}
			text.AppendF($"# Hot count threshold: {threshold}\n");
			for (let entry in maxCounts)
			{
				if (entry.max < threshold)
					break;
				text.AppendF($"{entry.name}\n");
			}
		}
		if (numShown > 0)
		{
			if (showsCallees)
				callees.Write("indirect call sites", text);
			if (showsVTables)
				vtables.Write("vtable", text);
			if (showsSizes)
				sizes.Write("memory intrinsic calls sizes", text);
		}
		if (isDetailed)
			SampleProfiles.WriteDetailedSummary(summary, text);
		if (Program.Flag("binary-ids") && (!reader.mBinaryIds.IsEmpty || (reader is IndexedInstrProfReader)))
			reader.PrintBinaryIds(text);
		if (Program.Flag("profile-version"))
			text.AppendF($"Profile version: {reader.mVersion}\n");
		if (Program.Flag("temporal-profile-traces"))
		{
			reader.FinishTraces(1);
			text.AppendF($"Temporal Profile Traces (samples={reader.mTraces.Count} seen={reader.mTraceStreamSize}):\n");
			for (let trace in reader.mTraces)
			{
				text.AppendF($"  Temporal Profile Trace {@trace.Index} (weight={trace.mWeight} count={trace.mFunctions.Count}):\n");
				for (let func in trace.mFunctions)
					text.AppendF($"    {reader.Symbols.GetName(func)}\n");
			}
		}
		Program.WriteOutput(text);
	}
}
