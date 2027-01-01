// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of parts of llvm/tools/llvm-profdata/llvm-profdata.cpp
using System;
using System.Collections;
using System.IO;
using BeefLLVM.Analysis;
using BeefLLVM.MC;
using BeefLLVM.ProfileData;
using BeefLLVM.Support;

namespace blprofdata;

static class Program
{
	/// Options without a value, and those with one. Some of the former can have =0 or =1.
	const String cFlags = """
		sample instr memory text binary extbinary gcc use-md5 compress-all-sections sample-merge-cold-context sample-trim-cold-context
		gen-partial-profile split-layout drop-profile-symbol-list sparse dump-input-file-list generate-merged-base-profiles
		profile-isfs extbinary-write-vtable-type-prof profile-summary-contextless json all-functions detailed-summary hot-func-list
		show-prof-sym-list show-sec-info-only counts ic-targets memop-sizes show-vtables showcs covered list-below-cutoff
		binary-ids temporal-profile-traces profile-version write-prev-version keep-vtable-symbols cs debuginfod memprof-full-schema
		""";
	const String cValues = """
		output o weighted-input input-files f remapping-file r sample-frame-depth-for-cold-context output-size-limit function no-function
		failure-mode prof-sym-list convert-sample-profile-layout fs-discriminator-pass profile-summary-cold-count profile-summary-hot-count
		profile-summary-cutoff-cold profile-summary-cutoff-hot profile-symbol-list-cutoff show-format topn value-cutoff num-threads j
		detailed-summary-cutoffs temporal-profile-trace-reservoir-size temporal-profile-max-trace-length supplement-instr-with-sample
		zero-counter-threshold suppl-min-size-threshold instr-prof-cold-threshold max-debug-info-correlation-warnings similarity-cutoff num-test-traces
		debug-info binary-file debug-file-directory correlate profiled-binary memprof-version
		""";

	public static CommandLine sCommand;
	static List<StringView> sInputs;

	public static bool Flag(StringView name, bool fallback = false)
	{
		for (let arg in sCommand.mArgs.Reversed)
		{
			if (arg.name == name)
				return !((arg.value == "0") || (arg.value == "false"));
		}
		return fallback;
	}

	public static StringView Value(StringView name, StringView shortName = default, StringView fallback = "")
	{
		for (let arg in sCommand.mArgs.Reversed)
		{
			if ((arg.name == name) || (!shortName.IsEmpty && (arg.name == shortName)))
				return arg.value;
		}
		return fallback;
	}

	public static uint64? Number(StringView name)
	{
		let text = Value(name);
		if (text.IsEmpty)
			return null;
		if (!CommandLine.ParseNumber(text, let number))
			Fail(scope $"'{text}' value invalid for uint argument!", name);
		return number;
	}

	static void Message(StringView kind, StringView message, StringView file, StringView hint)
	{
		let text = scope String(kind);
		if (!file.IsEmpty)
			text.Append(file, ": ");
		text.Append(message, "\n");
		if (!hint.IsEmpty)
			text.Append("note: ", hint, "\n");
		sCommand.WriteError(text);
	}

	[NoReturn]
	public static void Fail(StringView message, StringView file = "", StringView hint = "")
	{
		Message("error: ", message, file, hint);
		sCommand.Exit(1);
	}

	public static void Warn(StringView message, StringView file = "", StringView hint = "") { Message("warning: ", message, file, hint); }

	public static void WriteOutput(StringView bytes)
	{
		let path = Value("output", "o", "-");
		if (path == "-")
			sCommand.mOut.Write(bytes);
		else if (File.WriteAllText(path, bytes) case .Err)
			Fail("No such file or directory", path);
	}

	static StringView ReadText(StringView path)
	{
		switch (sCommand.ReadFile(path))
		{
		case .Ok(let bytes): return .((char8*)bytes.Ptr, bytes.Length);
		case .Err(let message): Fail(message, path);
		}
	}

	public class Input : this(StringView mFile, uint64 mWeight);

	static void AddInput(List<Input> inputs, StringView file, uint64 weight)
	{
		if (Directory.Exists(file))
		{
			let pending = scope List<StringView>() { file };
			while (!pending.IsEmpty)
			{
				let directory = pending.PopBack();
				for (let entry in Directory.EnumerateFiles(directory))
				{
					let path = entry.GetFilePath(.. scope String());
					inputs.Add(new .(sCommand.mText.Own(path), weight));
				}
				for (let entry in Directory.EnumerateDirectories(directory))
				{
					let path = entry.GetFilePath(.. scope String());
					pending.Add(sCommand.mText.Own(path));
				}
			}
			return;
		}
		if ((file != "-") && !File.Exists(file))
			Fail("No such file or directory", file);
		inputs.Add(new .(file, weight));
	}

	static void AddWeighted(List<Input> inputs, StringView text)
	{
		let comma = text.IndexOf(',');
		let weight = (comma < 0) ? 0 : uint64.Parse(text.Substring(0, comma)).GetValueOrDefault();
		if (weight < 1)
			Fail("input weight must be a positive integer");
		AddInput(inputs, text.Substring(comma + 1), weight);
	}

	static void Merge()
	{
		let inputs = scope List<Input>();
		defer { ClearAndDeleteItems!(inputs); }
		for (let file in sInputs)
			AddInput(inputs, file, 1);
		let weighted = scope List<StringView>();
		sCommand.Values("weighted-input", weighted);
		for (let text in weighted)
			AddWeighted(inputs, text);
		let list = Value("input-files", "f");
		if (!list.IsEmpty)
		{
			for (var line in ReadText(list).Split('\n'))
			{
				line.Trim();
				if (line.IsEmpty || line.StartsWith('#'))
					continue;
				if (line.Contains(','))
					AddWeighted(inputs, line);
				else
					AddInput(inputs, line, 1);
			}
		}
		if (inputs.IsEmpty)
			Fail(scope $"no input files specified. See {Path.GetFileName(sCommand.mTool, .. scope String())} merge -help");
		if (Flag("dump-input-file-list"))
		{
			for (let input in inputs)
				sCommand.mOut.F("{},{}\n", input.mWeight, input.mFile);
			return;
		}
		if (!Value("supplement-instr-with-sample").IsEmpty)
		{
			if (Flag("sample"))
				Fail("-supplement-instr-with-sample can only work with -instr. ");
			Fail("-supplement-instr-with-sample is not supported yet");
		}
		if (Flag("sample"))
			SampleProfiles.Merge(inputs);
		else
			InstrProfiles.Merge(inputs);
	}

	/// From old names to new ones
	public static Dictionary<StringView, StringView> ReadRemapping()
	{
		let path = Value("remapping-file", "r");
		if (path.IsEmpty)
			return null;
		let result = new Dictionary<StringView, StringView>();
		int number = 0;
		for (let line in ReadText(path).Split('\n'))
		{
			number++;
			if (line.IsEmpty || line.StartsWith('#'))
				continue;
			let space = line.IndexOf(' ');
			if ((space <= 0) || (space + 1 == line.Length) || (line.IndexOf(' ', space + 1) >= 0))
				Fail("unexpected line in remapping file", scope $"{path}:{number}", "expected 'old_symbol new_symbol'");
			result.TryAdd(line.Substring(0, space), line.Substring(space + 1));
		}
		return result;
	}

	public static void ReadSymbolList(ProfileSymbolList symbols)
	{
		let path = Value("prof-sym-list");
		if (path.IsEmpty)
			return;
		for (var line in ReadText(path).Split('\n', .RemoveEmptyEntries))
			symbols.Add(line..Trim());
	}

	/// Whether the options for names leave out a function.
	public class NameFilter
	{
		Regex mWanted ~ delete _, mUnwanted ~ delete _;
		String mWantedHash = new .() ~ delete _, mUnwantedHash = new .() ~ delete _;

		public bool IsActive => (mWanted != null) || (mUnwanted != null);

		static Regex Create(StringView pattern, String hash)
		{
			if (pattern.IsEmpty)
				return null;
			MCPseudoProbe.GetGUID(pattern).ToString(hash);
			let text = scope String();
			if (pattern.StartsWith('?'))
			{
				// A mangled name of Microsoft's compiler
				for (let c in pattern.RawChars)
				{
					if ("()^$|*+?.[]\\{}".Contains(c))
						text.Append('\\');
					text.Append(c);
				}
			}
			else
				text.Append(pattern);
			let regex = new Regex(text);
			if (!regex.IsValid)
				Fail(regex.Error);
			return regex;
		}

		public this()
		{
			mWanted = Create(Value("function"), mWantedHash);
			mUnwanted = Create(Value("no-function"), mUnwantedHash);
		}

		public bool LeavesOut(StringView name, bool isMD5) =>
			((mUnwanted != null) && (mUnwanted.Match(name) || (isMD5 && (mUnwantedHash == name)))) ||
			((mWanted != null) && !(mWanted.Match(name) || (isMD5 && (mWantedHash == name))));
	}

	static void Overlap()
	{
		if (sInputs.Count != 2)
			Fail("overlap needs two files");
		if (Flag("sample"))
			Fail("overlap of sample profiles is not supported yet");
		InstrProfiles.Overlap(sInputs[0], sInputs[1]);
	}

	static void Show()
	{
		for (let option in StringView[?]("debug-info"))
		{
			if (!Value(option).IsEmpty)
				Fail(scope $"-{option} is not supported yet");
		}
		if (sInputs.IsEmpty)
			Fail("the positional argument '<profdata-file>' is required unless '--debug-info' is provided");
		let file = sInputs[0];
		if (file == Value("output", "o", "-"))
		{
			sCommand.WriteError(scope $"{Path.GetFileName(sCommand.mTool, .. scope String())} show: Input file name cannot be the same as the output file name!\n");
			sCommand.Exit(1);
		}
		if (Flag("all-functions") && !Value("function").IsEmpty)
			Warn("-function argument ignored: showing all functions");
		if (Flag("sample"))
			SampleProfiles.Show(file);
		else if (Flag("memory"))
			InstrProfiles.ShowMemory(file);
		else
			InstrProfiles.Show(file);
	}

	public static void Main(String[] args)
	{
		let table = scope String();
		for (let name in cFlags.Split(char8[?](' ', '\n', '\t'), .RemoveEmptyEntries))
			table.AppendF($"{name} --{name} -{name} --{name}= -{name}=\n");
		for (let name in cValues.Split(char8[?](' ', '\n', '\t'), .RemoveEmptyEntries))
			table.AppendF($"{name} --{name}= -{name}= --{name}_ -{name}_\n");
		sCommand = scope CommandLine(table);
		sCommand.Parse(args);
		sInputs = scope List<StringView>()..AddRange(sCommand.mInputs);
		if (sInputs.IsEmpty)
		{
			let tool = Path.GetFileName(sCommand.mTool, .. scope String());
			sCommand.WriteError(scope $"{tool}: No subcommand specified! Run {tool} --help for usage.\n");
			sCommand.Exit(1);
		}
		let command = sInputs.PopFront();
		SampleProfileReader.sIsFS = Flag("profile-isfs");
		SampleProfileWriter.sWritesTypes = Flag("extbinary-write-vtable-type-prof");
		ProfileConverter.sGeneratesMergedBase = Flag("generate-merged-base-profiles", true);
		if (sCommand.Has("profile-summary-contextless"))
			ProfileSummaryBuilder.sIsContextless = Flag("profile-summary-contextless");
		if (let limit = Number("profile-symbol-list-cutoff"))
			ProfileSymbolList.sCutoff = limit;
		switch (command)
		{
		case "merge": Merge();
		case "show": Show();
		case "overlap": Overlap();
		default: Fail(scope $"the command {command} is not supported yet");
		}
		sCommand.mOut.Flush();
	}
}
