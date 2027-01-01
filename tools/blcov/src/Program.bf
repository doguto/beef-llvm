// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of parts of llvm/tools/llvm-cov/CodeCoverage.cpp
using System;
using System.Collections;
using System.IO;
using BeefLLVM.ProfileData.Coverage;
using BeefLLVM.Support;

namespace blcov;

static class Program
{
	/// Options without a value, and those with one. Some of the former can have =0 or =1.
	const String cFlags = """
		dump-collected-objects dump-collected-paths empty-profile dump debuginfod use-color show-region-summary show-branch-summary
		show-mcdc-summary show-instantiation-summary summary-only check-binary-ids show-functions skip-expansions skip-functions
		skip-branches unify-instantiations
		""";
	const String cValues = """
		object instr-profile arch debug-file-directory format path-equivalence name name-allowlist name-regex ignore-filename-regex
		region-coverage-lt region-coverage-gt line-coverage-lt line-coverage-gt Xdemangler num-threads j compilation-dir sources
		""";

	static CommandLine sCommand;

	static bool Flag(StringView name, bool fallback = false)
	{
		for (let arg in sCommand.mArgs.Reversed)
		{
			if (arg.name == name)
				return !((arg.value == "0") || (arg.value == "false"));
		}
		return fallback;
	}

	/// Whether messages are red, which upstream has for HTML only if it does not write to a terminal
	static bool sHasColors;

	static void Message(StringView kind, StringView message, StringView file)
	{
		let text = scope String();
		if (sHasColors)
			text.Append("\x1B[0;31m");
		text.Append(kind, ": ");
		if (!file.IsEmpty)
			text.Append(file, ": ");
		text.Append(message, "\n");
		if (sHasColors)
			text.Append("\x1B[0m");
		sCommand.WriteError(text);
	}

	static void Warn(StringView message, StringView file = "") => Message("warning", message, file);

	static void Error(StringView message, StringView file = "") => Message("error", message, file);

	[NoReturn]
	static void Fail(StringView message, StringView file = "")
	{
		Error(message, file);
		sCommand.Exit(1);
	}

	/// The files that the command names, and those in the directories it names
	class SourceFiles
	{
		public List<StringView> mFiles = new .() ~ delete _;
		public List<Regex> mIgnored = new .() ~ DeleteContainerAndItems!(_);
		public List<(StringView from, StringView to)> mRemappings = new .() ~ delete _;

		public bool IsIgnored(StringView file)
		{
			for (let regex in mIgnored)
			{
				if (regex.Match(file))
					return true;
			}
			return false;
		}

		void AddFile(StringView path)
		{
			let full = scope String();
			if (!path.StartsWith('/'))
				Directory.GetCurrentDirectory(full);
			SysPath.Append(full, path);
			SysPath.RemoveDots(full);
			if (!IsIgnored(full))
				mFiles.Add(sCommand.mText.Own(full));
		}

		public void Add(StringView path)
		{
			if (Directory.Exists(path))
			{
				for (let entry in Directory.Enumerate(scope $"{path}/*", .Files | .Directories))
					Add(entry.GetFilePath(.. scope String()));
			}
			else if (File.Exists(path) || !mRemappings.IsEmpty)
				AddFile(path);
			else
				Warn("Source file doesn't exist, proceeded by ignoring it.", path);
		}

		static StringView WithSeparator(StringView path)
		{
			let result = scope String(path);
			SysPath.RemoveDots(result);
			if (!result.IsEmpty && !result.EndsWith('/'))
				result.Append('/');
			return sCommand.mText.Own(result);
		}

		/// Replaces the files by the names that the mapping has for them, and drops those it does not know.
		public void Map(CoverageMapping coverage)
		{
			if (mFiles.IsEmpty)
				return;
			let known = scope List<StringView>();
			coverage.GetFiles(known);
			let original = scope Dictionary<StringView, StringView>();
			let seen = scope HashSet<StringView>();
			for (let remapping in mRemappings)
			{
				let from = WithSeparator(remapping.from), to = WithSeparator(remapping.to);
				for (let file in known)
				{
					let path = scope String(file);
					SysPath.RemoveDots(path);
					if (!path.StartsWith(from) || !seen.Add(file))
						continue;
					original[sCommand.mText.Own(scope $"{to}{path.Substring(from.Length)}")] = file;
				}
			}
			let names = scope HashSet<StringView>();
			for (let file in known)
				names.Add(file);
			for (var file in ref mFiles)
			{
				if (original.TryGetValue(file, let name))
					file = name;
			}
			mFiles.RemoveAll(scope (file) => !names.Contains(file));
		}
	}

	static void Run(StringView command)
	{
		for (let option in StringView[?]("debuginfod", "use-color", "dump-collected-paths"))
		{
			if (Flag(option))
				Fail(scope $"-{option} is not supported yet");
		}
		for (let option in StringView[?]("Xdemangler", "name-allowlist"))
		{
			if (sCommand.Has(option))
				Fail(scope $"-{option} is not supported yet");
		}
		let profile = sCommand.Value("instr-profile");
		if (!profile.IsEmpty == Flag("empty-profile"))
			Fail("exactly one of -instr-profile and -empty-profile must be specified");
		let objects = scope List<StringView>(), debugDirs = scope List<StringView>(), arches = scope List<StringView>();
		let inputs = scope List<StringView>()..AddRange(sCommand.mInputs);
		inputs.PopFront();
		if (!inputs.IsEmpty)
			objects.Add(inputs.PopFront());
		sCommand.Values("object", objects);
		sCommand.Values("debug-file-directory", debugDirs);
		sCommand.Values("arch", arches);
		sCommand.Values("sources", inputs);
		if (objects.IsEmpty && debugDirs.IsEmpty)
		{
			sCommand.WriteError("No filenames specified!\n");
			sCommand.Exit(1);
		}
		if (Flag("dump-collected-objects"))
		{
			for (let object in objects)
				sCommand.mOut.Write(object).Write('\n');
			return;
		}
		let files = scope SourceFiles();
		let options = scope List<StringView>();
		sCommand.Values("path-equivalence", options);
		for (let option in options)
		{
			let comma = option.IndexOf(',');
			if ((comma <= 0) || (comma + 1 == option.Length))
				Fail(scope $"invalid argument '{option}', must be in format 'from,to'", "-path-equivalence");
			files.mRemappings.Add((option.Substring(0, comma), option.Substring(comma + 1)));
		}
		sCommand.Values("ignore-filename-regex", options..Clear());
		for (let option in options)
			files.mIgnored.Add(new Regex(option));
		if ((arches.Count > 1) && (arches.Count != objects.Count))
			Fail("number of architectures doesn't match the number of objects");
		for (let input in inputs)
			files.Add(input);

		let isReport = command == "report";
		let format = sCommand.Value("format", "text");
		if ((format != "text") && (format != "lcov") && (format != "html"))
			Fail(scope $"the format {format} is not supported yet");
		sHasColors = format == "html";
		if (isReport && (format == "html"))
			Fail("HTML output for summary reports is not yet supported.");
		if (isReport && (format == "lcov"))
			Fail("lcov format should be used with 'llvm-cov export'.");
		if (format == "html")
			Fail("coverage data can only be exported as textual JSON or an lcov tracefile.");

		if (!profile.IsEmpty)
		{
			if (!File.Exists(profile))
				Fail("could not read profile data!No such file or directory", profile);
			for (let object in objects)
			{
				if (!(File.GetLastWriteTimeUtc(object) case .Ok(let objectTime)))
					continue;
				if (!(File.GetLastWriteTimeUtc(profile) case .Ok(let profileTime)))
					continue;
				if (objectTime > profileTime)
					Warn("profile data may be out of date - object is newer", object);
			}
		}
		let error = scope String();
		let coverage = CoverageMapping.Load(objects, profile.IsEmpty ? null : (StringView?)profile, arches, sCommand.Value("compilation-dir"), debugDirs,
			Flag("check-binary-ids"), error);
		if (coverage == null)
		{
			Error(scope $"failed to load coverage: {error}");
			if (!isReport)
				Error("could not load coverage information");
			sCommand.Exit(1);
		}
		defer delete coverage;
		if (!coverage.mMismatches.IsEmpty)
		{
			Warn(scope $"{coverage.mMismatches.Count} functions have mismatched data");
			if (Flag("dump"))
			{
				for (let mismatch in coverage.mMismatches)
					sCommand.WriteError(scope $"hash-mismatch: No profile record found for '{mismatch.name}' with hash = 0x{mismatch.hash:X}\n");
			}
		}
		files.Map(coverage);
		let hasFiles = !files.mFiles.IsEmpty;
		let chosen = scope List<StringView>();
		if (hasFiles)
			chosen.AddRange(files.mFiles);
		else
		{
			let all = scope List<StringView>();
			coverage.GetFiles(all);
			for (let file in all)
			{
				if (!files.IsIgnored(file))
					chosen.Add(file);
			}
		}

		if (!isReport)
		{
			let exporter = scope CoverageExporter(sCommand.mOut, coverage);
			exporter.mOnlySummary = Flag("summary-only");
			exporter.mSkipsExpansions = Flag("skip-expansions");
			exporter.mSkipsFunctions = Flag("skip-functions");
			exporter.mSkipsBranches = Flag("skip-branches");
			exporter.mUnifies = Flag("unify-instantiations", true);
			if (format == "text")
				exporter.JSON(chosen);
			else
				exporter.Lcov(chosen);
			return;
		}
		let report = scope CoverageReport(sCommand.mOut, coverage);
		report.mShowsRegions = Flag("show-region-summary", true);
		report.mShowsBranches = Flag("show-branch-summary", true);
		report.mShowsConditions = Flag("show-mcdc-summary");
		report.mShowsInstantiations = Flag("show-instantiation-summary");
		report.mDumps = Flag("dump");
		if (!Flag("show-functions"))
			report.Files(chosen);
		else if (hasFiles)
			report.Functions(chosen);
		else
			Fail("source files must be specified when -show-functions=true is specified");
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
		if (sCommand.mInputs.IsEmpty)
		{
			sCommand.WriteError("No command specified. This tool has the commands export and report.\n");
			sCommand.Exit(1);
		}
		let command = sCommand.mInputs[0];
		if ((command != "export") && (command != "report"))
			Fail(scope $"the command {command} is not supported yet");
		Run(command);
		sCommand.mOut.Flush();
	}
}
