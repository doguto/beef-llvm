// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/tools/llvm-profdata/llvm-profdata.cpp for sample profiles, and of the output of JSON in llvm/lib/Support/JSON.cpp that they use
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.ProfileData;
using BeefLLVM.Support;

namespace blprofdata;

static class SampleProfiles
{
	static int Pass
	{
		get
		{
			switch (Program.Value("fs-discriminator-pass"))
			{
			case "Base": return 0;
			case "Pass1": return 1;
			case "Pass2": return 2;
			case "Pass3": return 3;
			default: return 4;
			}
		}
	}

	/// Null after an error.
	static SampleProfileReader Open(StringView file, ProfileDiagnostics diagnostics, bool isFatal)
	{
		switch (SampleProfileReader.Create(file, diagnostics, Pass))
		{
		case .Ok(let reader): return reader;
		case .Err(let error):
			sReportError(file, error, diagnostics, isFatal);
			return null;
		}
	}

	static void sReportError(StringView file, SampleProfError error, ProfileDiagnostics diagnostics, bool isFatal)
	{
		Flush(diagnostics);
		if (isFatal)
			Program.Fail(error.Message, file);
		Program.Warn(error.Message, file);
	}

	static void Flush(ProfileDiagnostics diagnostics)
	{
		if (!diagnostics.mText.IsEmpty)
			Program.sCommand.WriteError(diagnostics.mText);
		diagnostics.mText.Clear();
	}

	static FunctionId Map(Dictionary<StringView, StringView> names, FunctionId func)
	{
		if (func.IsName && names.TryGetValue(func.Name, let name))
			return .(name);
		return func;
	}

	static FunctionSamples Remap(FunctionSamples samples, Dictionary<StringView, StringView> names, ref SampleProfError error)
	{
		let result = new FunctionSamples();
		result.mContext.SetFunction(Map(names, samples.Function));
		result.AddTotal(samples.mTotalSamples);
		result.AddHead(samples.mHeadSamples);
		let bits = 8 + 6 * Pass;
		let mask = (uint32)((bits >= 32) ? uint32.MaxValue : (1U << bits) - 1);
		for (let entry in samples.mBody)
		{
			let record = result.GetBody(.(entry.key.mLine, entry.key.mDiscriminator & mask));
			record.AddSamples(entry.value.mSamples);
			if (entry.value.mTargets != null)
			{
				for (let target in entry.value.mTargets)
					record.AddTarget(Map(names, target.key), target.value);
			}
		}
		for (let site in samples.mCallsites)
		{
			result.GetCallees(site.key);
			for (let callee in site.value)
			{
				let mapped = Remap(callee.value, names, ref error);
				error.Merge(result.GetCallee(site.key, mapped.Function).Merge(mapped));
				delete mapped;
			}
		}
		return result;
	}

	public static void Merge(List<Program.Input> inputs)
	{
		let isFatal = Program.Value("failure-mode", default, "any") == "any";
		let names = Program.ReadRemapping();
		defer { delete names; }
		var profiles = new SampleProfileMap();
		defer { delete profiles; }
		// The names in the profiles belong to these.
		let readers = scope List<SampleProfileReader>();
		defer { ClearAndDeleteItems!(readers); }
		let symbols = scope ProfileSymbolList();
		let diagnostics = scope ProfileDiagnostics();
		bool? isProbeBased = null, isCS = null;
		for (let input in inputs)
		{
			let reader = Open(input.mFile, diagnostics, isFatal);
			if (reader == null)
				continue;
			let error = reader.Read();
			if (error != .Success)
			{
				sReportError(input.mFile, error, diagnostics, isFatal);
				delete reader;
				continue;
			}
			readers.Add(reader);
			Flush(diagnostics);
			if ((isProbeBased != null) && (isProbeBased != FunctionSamples.sIsProbeBased))
				Program.Fail("cannot merge probe-based profile with non-probe-based profile");
			isProbeBased = FunctionSamples.sIsProbeBased;
			if ((isCS != null) && (isCS != FunctionSamples.sIsCS))
				Program.Fail("cannot merge CS profile with non-CS profile");
			isCS = FunctionSamples.sIsCS;
			for (let entry in reader.mProfiles)
			{
				var result = SampleProfError.Success;
				let samples = (names != null) ? Remap(entry.value, names, ref result) : entry.value;
				result.Merge(profiles.GetOrAdd(samples.mContext).Merge(samples, input.mWeight));
				if (result != .Success)
					Program.sCommand.WriteError(scope $"{input.mFile}: {samples.mContext}: {result.Message}\n");
				if (names != null)
					delete samples;
			}
			if (!Program.Flag("drop-profile-symbol-list"))
			{
				if (let list = reader.TakeSymbolList())
				{
					symbols.Merge(list);
					delete list;
				}
			}
		}
		let merges = Program.Flag("sample-merge-cold-context"), trims = Program.Flag("sample-trim-cold-context");
		if (isCS.GetValueOrDefault() && (merges || trims))
		{
			let summary = ProfileSummaryBuilder.ComputeForSamples(profiles);
			let threshold = Program.Number("profile-summary-cold-count") ??
				summary.GetEntry(Program.Number("profile-summary-cutoff-cold") ?? 999999).mMinCount;
			delete summary;
			profiles.TrimAndMergeCold(threshold, trims, merges, (.)(Program.Number("sample-frame-depth-for-cold-context") ?? 1), false);
		}
		switch (Program.Value("convert-sample-profile-layout"))
		{
		case "flat":
			ProfileConverter.Flatten(ref profiles, FunctionSamples.sIsCS);
			FunctionSamples.sIsCS = false;
		case "nest":
			if (!isCS.GetValueOrDefault())
				break;
			scope ProfileConverter(profiles).ConvertCS();
			FunctionSamples.sIsCS = false;
		default:
		}
		let filter = scope Program.NameFilter();
		if (filter.IsActive)
		{
			let count = profiles.Count;
			let unwanted = scope List<uint64>();
			for (let entry in profiles)
			{
				let name = scope String();
				entry.value.mContext.ToString(name);
				if (filter.LeavesOut(name, FunctionSamples.sUseMD5))
					unwanted.Add(entry.key);
			}
			for (let hash in unwanted)
				profiles.Delete(hash);
			Program.sCommand.WriteError(scope $"{unwanted.Count} of {count} functions in the original profile are filtered.\n");
		}
		var format = SampleProfileFormat.ExtBinary;
		for (let arg in Program.sCommand.mArgs)
		{
			switch (arg.name)
			{
			case "text": format = .Text;
			case "binary": format = .Binary;
			case "gcc": format = .GCC;
			case "extbinary": format = .ExtBinary;
			}
		}
		let path = Program.Value("output", "o", "-");
		SampleProfileWriter writer = null;
		switch (SampleProfileWriter.Create(format))
		{
		case .Ok(out writer):
		case .Err(let error): Program.Fail(error.Message, path);
		}
		defer { delete writer; }
		SetOptions(writer, format, symbols);
		let error = writer.WriteWithSizeLimit(profiles, (.)(Program.Number("output-size-limit") ?? 0));
		if (error != .Success)
			Program.Fail(error.Message);
		Program.WriteOutput(.((char8*)writer.mBytes.Ptr, writer.mBytes.Count));
	}

	static void SetOptions(SampleProfileWriter writer, SampleProfileFormat format, ProfileSymbolList symbols)
	{
		if (Program.Flag("split-layout"))
		{
			if (format == .Binary)
				Program.Warn("-split-layout is ignored. Specify -extbinary to enable it");
			else
				writer.SetSplitLayout();
		}
		Program.ReadSymbolList(symbols);
		let isExt = format == .ExtBinary;
		if ((symbols.Count > 0) && !isExt)
			Program.Warn("Profile Symbol list is not empty but the output format is not ExtBinary format. The list will be lost in the output. ");
		writer.SetSymbolList(symbols);
		bool Wants(StringView option)
		{
			if (!Program.Flag(option))
				return false;
			if (!isExt)
				Program.Warn(scope $"-{(option == "compress-all-sections") ? "compress-all-section" : option} is ignored. Specify -extbinary to enable it");
			return isExt;
		}
		if (Wants("compress-all-sections"))
			writer.SetCompressAllSections();
		if (Wants("use-md5"))
			writer.SetUseMD5();
		if (Wants("gen-partial-profile"))
			writer.SetPartialProfile();
	}

	/// Like %.6g of printf for numbers from 0.0001 to 99999.
	static void AppendSignificant(String text, double value)
	{
		if (value == 0)
		{
			text.Append('0');
			return;
		}
		let decimals = 5 - (int)Math.Floor(Math.Log10(value));
		uint64 scale = 1;
		for (int i < decimals)
			scale *= 10;
		let number = (uint64)Math.Round(value * scale);
		text.AppendF($"{number / scale}.");
		for (var rest = scale / 10; rest != 0; rest /= 10)
			text.Append((char8)('0' + (int)(number / rest % 10)));
		while (text.EndsWith('0'))
			text.RemoveFromEnd(1);
		if (text.EndsWith('.'))
			text.RemoveFromEnd(1);
	}

	static void AppendPercent(String text, double value)
	{
		let stream = scope OutStream(text);
		stream.Fixed(value, 2);
		stream.Write('%');
		stream.Flush();
	}

	public static void WriteTotals(ProfileSummary summary, String text)
	{
		text.AppendF($"Total functions: {summary.mNumFunctions}\nMaximum function count: {summary.mMaxFunctionCount}\n");
		text.AppendF($"Maximum internal block count: {summary.mMaxInternalCount}\nTotal number of blocks: {summary.mNumCounts}\n");
		text.AppendF($"Total count: {summary.mTotalCount}\n");
	}

	public static void WriteSummary(ProfileSummary summary, String text)
	{
		WriteTotals(summary, text);
		WriteDetailedSummary(summary, text);
	}

	public static void WriteDetailedSummary(ProfileSummary summary, String text)
	{
		text.Append("Detailed summary:\n");
		for (let entry in summary.mDetailed)
		{
			text.AppendF($"{entry.mNumCounts} blocks (");
			AppendPercent(text, (summary.mNumCounts != 0) ? 100f * entry.mNumCounts / summary.mNumCounts : 0);
			text.AppendF($") with count >= {entry.mMinCount} account for ");
			let percent = scope String();
			AppendSignificant(percent, 100f * entry.mCutoff / 1000000);
			text.Append(percent, "% of the total counts.\n");
		}
	}

	static void PadTo(String text, int column)
	{
		text.Append(' ', Math.Max(column - (text.Length - text.LastIndexOf('\n') - 1), 1));
	}

	static void WriteHotFunctions(SampleProfileReader reader, int limit, String text)
	{
		uint64 threshold = 0;
		for (let entry in reader.mSummary.mDetailed)
		{
			if (entry.mCutoff == 990000)
			{
				threshold = entry.mMinCount;
				break;
			}
		}
		let hot = scope List<(FunctionSamples samples, uint64 max, int order)>();
		uint64 total = 0, hotTotal = 0;
		for (let entry in reader.mProfiles)
		{
			total += entry.value.mTotalSamples;
			let max = entry.value.GetMaxCountInside();
			if (max < threshold)
				continue;
			hot.Add((entry.value, max, hot.Count));
			hotTotal += entry.value.mTotalSamples;
		}
		hot.Sort(scope (a, b) => (a.samples.mTotalSamples != b.samples.mTotalSamples) ? b.samples.mTotalSamples <=> a.samples.mTotalSamples : a.order <=> b.order);
		text.AppendF($"{hot.Count} out of {reader.mProfiles.Count} functions with profile (");
		AppendPercent(text, (double)hot.Count / reader.mProfiles.Count * 100);
		text.AppendF($") are considered hot functions (max sample >= {threshold}).\n{hotTotal} out of {total} profile counts (");
		AppendPercent(text, (total > 0) ? (double)hotTotal / total * 100 : 0);
		text.Append(") are from hot functions.\n Total sample (%)");
		PadTo(text, 24);
		text.Append("Max sample");
		PadTo(text, 42);
		text.Append("Entry sample");
		PadTo(text, 58);
		text.Append("Function name\n");
		for (let entry in hot)
		{
			if ((limit != 0) && (@entry.Index == limit))
				break;
			text.AppendF($" {entry.samples.mTotalSamples} (");
			AppendPercent(text, (total > 0) ? entry.samples.mTotalSamples * 100.0 / total : 0);
			text.Append(')');
			PadTo(text, 24);
			text.AppendF($"{entry.max}");
			PadTo(text, 42);
			text.AppendF($"{entry.samples.HeadSamplesEstimate}");
			PadTo(text, 58);
			text.AppendF($"{entry.samples.mContext}\n");
		}
	}

	public static void Show(StringView file)
	{
		let isJSON = Program.Flag("json") || (Program.Value("show-format") == "json");
		if (Program.Value("show-format") == "yaml")
			Program.Fail("YAML output is not supported for sample profiles");
		let diagnostics = scope ProfileDiagnostics();
		let reader = Open(file, diagnostics, true);
		defer { delete reader; }
		let text = scope String();
		if (Program.Flag("show-sec-info-only"))
		{
			if (!reader.DumpSections(text))
				Program.Warn("-show-sec-info-only is only supported for sample profile in extbinary format and is ignored for other formats.");
			Program.WriteOutput(text);
			return;
		}
		let error = reader.Read();
		if (error != .Success)
			sReportError(file, error, diagnostics, true);
		Flush(diagnostics);
		let name = Program.Value("function");
		if (Program.Flag("all-functions") || name.IsEmpty)
		{
			if (isJSON)
				WriteJSON(reader, text);
			else
				reader.Dump(text);
		}
		else
		{
			if (isJSON)
				Program.Fail("the JSON format is supported only when all functions are to be printed");
			reader.DumpFunction(reader.GetSamplesFor(name) ?? scope:: FunctionSamples(), text);
		}
		if (Program.Flag("show-prof-sym-list"))
		{
			let symbols = reader.TakeSymbolList() ?? new ProfileSymbolList();
			symbols.Dump(text);
			delete symbols;
		}
		if (Program.Flag("detailed-summary"))
			WriteSummary(reader.mSummary, text);
		let limit = (int)(Program.Number("topn") ?? 0);
		if (Program.Flag("hot-func-list") || (limit != 0))
			WriteHotFunctions(reader, limit, text);
		Program.WriteOutput(text);
	}

	/// Puts each value on a line of its own.
	class JSONWriter
	{
		String mText;
		int mIndent;
		bool mHasValue;

		public this(String text) { mText = text; }

		void NewLine()
		{
			mText.Append('\n');
			mText.Append(' ', mIndent);
		}

		public void Item()
		{
			if (mHasValue)
				mText.Append(',');
			NewLine();
			mHasValue = true;
		}

		public void Begin(char8 bracket)
		{
			mText.Append(bracket);
			mIndent += 2;
			mHasValue = false;
		}

		public void End(char8 bracket)
		{
			mIndent -= 2;
			if (mHasValue)
				NewLine();
			mText.Append(bracket);
			mHasValue = true;
		}

		public void Name(StringView name)
		{
			Item();
			mText.AppendF("\"{}\": ", name);
		}

		public void Attribute(StringView name, uint64 value)
		{
			Name(name);
			value.ToString(mText);
		}

		public void Attribute(StringView name, FunctionId value)
		{
			Name(name);
			mText.Append('"');
			for (let c in value.ToString(.. scope String()).RawChars)
			{
				switch (c)
				{
				case '"', '\\': mText..Append('\\').Append(c);
				case '\t': mText.Append("\\t");
				case '\n': mText.Append("\\n");
				case '\r': mText.Append("\\r");
				default:
					if (c < ' ')
						mText.AppendF("\\u{:x4}", (int)c);
					else
						mText.Append(c);
				}
			}
			mText.Append('"');
		}
	}

	static void WriteJSON(SampleProfileReader reader, String text)
	{
		let sorted = scope List<(uint64 hash, FunctionSamples samples)>();
		reader.mProfiles.GetSorted(sorted);
		let writer = scope JSONWriter(text);
		writer.Begin('[');
		for (let entry in sorted)
			WriteJSON(writer, entry.samples, true);
		writer.End(']');
		text.Append('\n');
	}

	static void WriteLocation(JSONWriter writer, LineLocation location)
	{
		writer.Attribute("line", location.mLine);
		if (location.mDiscriminator != 0)
			writer.Attribute("discriminator", location.mDiscriminator);
	}

	static void WriteJSON(JSONWriter writer, FunctionSamples samples, bool isTop)
	{
		writer.Item();
		writer.Begin('{');
		writer.Attribute("name", samples.Function);
		writer.Attribute("total", samples.mTotalSamples);
		if (isTop)
			writer.Attribute("head", samples.mHeadSamples);
		if (!samples.mBody.IsEmpty)
		{
			writer.Name("body");
			writer.Begin('[');
			for (let entry in samples.mBody)
			{
				writer.Item();
				writer.Begin('{');
				WriteLocation(writer, entry.key);
				writer.Attribute("samples", entry.value.mSamples);
				if (entry.value.HasCalls)
				{
					writer.Name("calls");
					writer.Begin('[');
					let targets = scope List<(FunctionId target, uint64 count)>();
					SampleRecord.Sort(entry.value.mTargets, targets);
					for (let (target, count) in targets)
					{
						writer.Item();
						writer.Begin('{');
						writer.Attribute("function", target);
						writer.Attribute("samples", count);
						writer.End('}');
					}
					writer.End(']');
				}
				writer.End('}');
			}
			writer.End(']');
		}
		if (!samples.mCallsites.IsEmpty)
		{
			writer.Name("callsites");
			writer.Begin('[');
			for (let site in samples.mCallsites)
			{
				for (let callee in site.value)
				{
					writer.Item();
					writer.Begin('{');
					WriteLocation(writer, site.key);
					writer.Name("samples");
					writer.Begin('[');
					WriteJSON(writer, callee.value, false);
					writer.End(']');
					writer.End('}');
				}
			}
			writer.End(']');
		}
		writer.End('}');
	}
}
