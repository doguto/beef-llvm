// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/tools/llvm-dwarfdump/llvm-dwarfdump.cpp and SectionSizes.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.DebugInfo;
using BeefLLVM.Object;
using BeefLLVM.Support;

namespace bldwarfdump;

class Program
{
	const String cOptions = """
		--all -a
		--debug-abbrev
		--debug-addr
		--debug-aranges
		--debug-info= --debug-info
		--debug-types= --debug-types
		--debug-line= --debug-line
		--debug-line-str
		--debug-loc= --debug-loc
		--debug-loclists= --debug-loclists
		--debug-frame= --debug-frame --eh-frame= --eh-frame
		--debug-macro
		--debug-names
		--debug-pubnames
		--debug-pubtypes
		--debug-gnu-pubnames
		--debug-gnu-pubtypes
		--debug-ranges
		--debug-rnglists
		--debug-str
		--debug-str-offsets
		--debug-cu-index
		--debug-tu-index
		--apple-names
		--apple-types
		--apple-namespaces
		--apple-objc
		--gdb-index
		--uuid -u
		--arch= --arch_
		--color= --color
		--diff
		--dwo
		--error-display= --error-display_
		--filter-child-tag= --filter-child-tag_ -t= -t_
		--find= --find_ -f= -f_
		--find-all-apple
		--ignore-case -i
		--lookup= --lookup_
		--manually-generate-unit-index
		--name= --name_ -n= -n_
		--out-file= --out-file_ -o= -o_
		--parent-recurse-depth= --parent-recurse-depth_
		--quiet
		--recurse-depth= --recurse-depth_ -r= -r_
		--regex -x
		--show-children -c
		--show-form -F
		--show-parents -p
		--show-section-sizes
		--show-sources
		--statistics
		--summarize-types
		--verbose -v
		--verify
		--verify-json= --verify-json_
		--verify-num-threads= --verify-num-threads_
		--help
		""";

	static CommandLine sCommand;
	static OutStream sOut;
	static DIDumpOptions sOptions;
	static uint64?[DWARFDumpKind.cCount] sOffsets;
	static HashSet<StringView> sNames;
	static List<StringView> sFinds;
	static List<Regex> sPatterns;
	static uint64 sLookup;
	static bool sHasFailed, sUsesRegex, sIgnoresCase, sVerifies;

	static void Print(StringView kind, StringView text)
	{
		let lines = scope String();
		for (let part in text.Split(DWARFContext.cSeparator))
			lines.Append(kind, ": ", part, "\n");
		sOut.Flush();
		sCommand.WriteError(lines);
	}

	[NoReturn]
	static void Fail(StringView prefix, StringView error)
	{
		Print("error", scope String()..Append(prefix, ": ", error));
		sOut.Flush();
		sCommand.Exit(1);
	}

	/// The option parser of upstream's tool takes long options with one dash too.
	static void NormalizeArguments(String[] args)
	{
		let names = scope HashSet<StringView>();
		for (let word in cOptions.Split('\n', ' ', '\t'))
		{
			if (!word.IsEmpty)
				names.Add(word.EndsWith('=') || word.EndsWith('_') ? word.Substring(0, word.Length - 1) : word);
		}
		for (let arg in args)
		{
			if (!arg.StartsWith('-') || (arg.Length < 3))
				continue;
			let end = arg.IndexOf('=');
			let name = (end < 0) ? StringView(arg) : StringView(arg, 0, end);
			if (arg.StartsWith("--"))
			{
				if (names.Contains(name.Substring(1)))
					arg.Remove(0, 1);
			}
			else if (names.Contains(scope String("-")..Append(name)))
				arg.Insert(0, '-');
		}
	}

	static uint64 Number(StringView option, StringView text, uint64 limit, StringView kind)
	{
		if (!CommandLine.ParseNumber(text, let value) || (value > limit))
		{
			sCommand.WriteError(scope $"{sCommand.mTool}: for the --{option} option: '{text}' value invalid for {kind} argument\n");
			sCommand.Exit(1);
		}
		return value;
	}

	static bool NameMatches(StringView name)
	{
		if (sUsesRegex)
		{
			for (let pattern in sPatterns)
			{
				if (!pattern.IsValid)
				{
					sCommand.WriteError(scope $"error in regular expression: {pattern.Error}\n");
					sCommand.Exit(1);
				}
				if (pattern.Match(name))
					return true;
			}
			return false;
		}
		return sNames.Contains(sIgnoresCase ? scope:: String(name)..ToLower() : name);
	}

	static void PrintByName(DWARFUnit unit)
	{
		let count = (uint32)unit.Entries.Count;
		for (uint32 i < count)
		{
			let entry = DWARFDie(unit, i);
			let name = entry.ShortName;
			if ((name.Ptr != null) && NameMatches(name))
			{
				entry.Dump(sOut, 0, sOptions);
				continue;
			}
			let linkageName = entry.LinkageName;
			if ((linkageName.Ptr != null) && NameMatches(linkageName))
				entry.Dump(sOut, 0, sOptions);
		}
	}

	static void PrintByName(DWARFUnitVector units)
	{
		for (let unit in units.mUnits)
		{
			PrintByName(unit);
			if (!sOptions.mDumpNonSkeleton)
				continue;
			let root = unit.Root(false);
			let split = unit.NonSkeletonRoot(false);
			if (split.IsValid && (split != root))
				PrintByName(split.mUnit);
		}
	}

	/// By the tables of names. Those of functions and the like only have the offset of the entry.
	static void PrintByTables(DWARFContext context)
	{
		let found = scope List<DWARFDie>();
		void Add(DWARFDie entry)
		{
			if (entry.IsValid)
				found.Add(entry);
		}
		for (let name in sFinds)
		{
			let offsets = scope List<uint64>();
			context.AppleNames.Find(name, offsets);
			context.AppleTypes.Find(name, offsets);
			context.AppleNamespaces.Find(name, offsets);
			for (let offset in offsets)
				Add(context.EntryForOffset(offset));
			context.DebugNames.Find(name, scope (entry) =>
				{
					let unitOffset = entry.CUOffset;
					let offset = entry.UnitOffsetOfEntry;
					if ((unitOffset == null) || (offset == null))
						return;
					var unit = context.CompileUnitForOffset(unitOffset.Value);
					if ((unit != null) && (unit.DWOId != null))
						unit = context.DWOUnitForHash(unit.DWOId.Value);
					if (unit != null)
						Add(unit.EntryForOffset(unit.mOffset &+ offset.Value));
				});
		}
		PrintSorted(found);
	}

	static void PrintSorted(List<DWARFDie> entries, bool isSorted = true)
	{
		if (isSorted)
			StableSort.Sort(entries, scope (a, b) => a.Offset <=> b.Offset);
		for (let entry in entries)
		{
			if ((@entry.Index == 0) || (entry != entries[@entry.Index - 1]))
				entry.Dump(sOut, 0, sOptions);
		}
	}

	static void PrintAllApple(DWARFContext context)
	{
		let names = scope List<StringView>();
		let entries = scope Dictionary<StringView, List<DWARFDie>>();
		defer { for (let list in entries.Values) delete list; }
		void Collect(AppleAcceleratorTable table)
		{
			table.ForEach(scope (name, offset) =>
				{
					let entry = context.EntryForOffset(offset);
					if (!entry.IsValid || (name.Ptr == null))
						return;
					if (entries.TryAdd(name, ?, let list))
					{
						*list = new .();
						names.Add(name);
					}
					(*list).Add(entry);
				});
		}
		Collect(context.AppleNames);
		Collect(context.AppleNamespaces);
		Collect(context.AppleTypes);
		for (let name in names)
		{
			sOut.Write("\nApple accelerator entries with name = \"").Write(name).Write("\":\n");
			// Upstream's set keeps up to two in the order they came.
			let list = entries[name];
			let known = scope HashSet<DWARFDie>();
			let unique = scope List<DWARFDie>();
			for (let entry in list)
			{
				if (known.Add(entry))
					unique.Add(entry);
			}
			PrintSorted(unique, unique.Count > 2);
		}
	}

	static bool PrintLookup(DWARFContext context)
	{
		let found = context.EntriesForAddress(sLookup, sOptions.mDumpNonSkeleton);
		if (found.mUnit == null)
			return false;
		var options = sOptions;
		options.mChildRecurseDepth = 0;
		options.mRegisterNames = null;
		found.mUnit.Dump(sOut, options);
		if (found.mFunction.IsValid)
			found.mFunction.Dump(sOut, 2, options);
		if (found.mBlock.IsValid)
			found.mBlock.Dump(sOut, 4, options);
		let line = scope DILineInfo();
		if (context.LineInfoForAddress(.(sLookup, SectionedAddress.cNoSection), .None, .RawValue, false, line) && !line.IsEmpty)
			line.Dump(sOut);
		return true;
	}

	static bool AddSources(DWARFLineTable table, StringView directory, List<String> sources)
	{
		let prologue = table.mPrologue;
		var isComplete = true;
		if (prologue.mFiles.IsEmpty)
			return true;
		let last = (uint64)prologue.mFiles.Count - ((prologue.Version >= 5) ? 1 : 0);
		for (uint64 i = prologue.HasFile(0) ? 0 : 1; i <= last; i++)
		{
			let path = new String();
			isComplete &= prologue.FileNameByIndex(i, directory, .AbsoluteFilePath, path);
			sources.Add(path);
		}
		return isComplete;
	}

	static bool PrintSources(DWARFContext context, StringView file)
	{
		var isComplete = true;
		var hasUnits = false;
		let sources = scope List<String>();
		defer { ClearAndDeleteItems!(sources); }
		for (let unit in context.InfoUnits)
		{
			if (unit.IsTypeUnit)
				continue;
			hasUnits = true;
			let table = context.LineTableForUnit(unit);
			let directory = unit.CompilationDir;
			if (table != null)
			{
				isComplete &= AddSources(table, directory, sources);
				continue;
			}
			let name = unit.Root().ShortName;
			if (name.Ptr == null)
			{
				Print("warning", scope $"{file}: missing name for compilation unit");
				continue;
			}
			let path = new String();
			if (!SysPath.IsAbsoluteAnywhere(name))
				path.Append(directory);
			SysPath.Append(path, name);
			sources.Add(path);
		}
		if (!hasUnits)
		{
			Span<DWARFUnit> units = context.NormalUnits.mUnits;
			let parser = scope DWARFLineSectionParser(context, .(context.mObject, context.mObject.mLine, 0), units);
			while (!parser.mIsDone)
			{
				let table = parser.Next(scope [&] (error) =>
					{
						isComplete = false;
						Print("error", error);
					}, scope (error) =>
					{
						Print("error", error);
						sCommand.Exit(1);
					});
				isComplete &= AddSources(table, "", sources);
				delete table;
			}
		}
		StableSort.Sort(sources, scope (a, b) => String.Compare(a, b, false));
		for (let source in sources)
		{
			if ((@source.Index == 0) || (source != sources[@source.Index - 1]))
				sOut.Write(source).Write('\n');
		}
		return isComplete;
	}

	static bool PrintSectionSizes(ELFObjectFile object, StringView file)
	{
		const StringView cLine = "----------------------------------------------------\n";
		let names = scope List<StringView>();
		let sizes = scope Dictionary<StringView, uint64>();
		uint64 total = 0;
		if (object.mELF.Sections() case .Ok(let sections))
		{
			for (let section in sections)
			{
				StringView name = "";
				switch (object.mELF.SectionName(section))
				{
				case .Ok(out name):
				case .Err(let error): Print("warning", scope $"'{file}': {error}");
				}
				// The section with index 0 is no section for upstream's interface.
				if ((@section.Index == 0) || !object.IsDebugSection(section))
					continue;
				total &+= section.mSize;
				if (sizes.TryAdd(name, ?, let size))
				{
					names.Add(name);
					*size = 0;
				}
				*size &+= section.mSize;
			}
		}
		int nameWidth = 7, sizeWidth = 8;
		for (let name in names)
		{
			nameWidth = Math.Max(nameWidth, name.Length);
			sizeWidth = Math.Max(sizeWidth, scope String()..AppendF("{}", sizes[name]).Length);
		}
		let fileSize = (double)object.mELF.Size;
		sOut.Write(cLine).Write("file: ").Write(file).Write('\n').Write(cLine).Left("SECTION", nameWidth + 2).Write("SIZE (b)\n");
		sOut.Repeat('-', nameWidth).Write("  ").Repeat('-', sizeWidth).Write('\n');
		for (let name in names)
			sOut.Left(name, nameWidth).Write("  ").DecRight(sizes[name], sizeWidth).Write(" (").Fixed((double)sizes[name] / fileSize * 100, 2).Write("%)\n");
		sOut.F("\n Total Size: {0}  (", total).Fixed((double)total / fileSize * 100, 2).F("%)\n Total File Size: {0}\n", object.mELF.Size).Write(cLine);
		return true;
	}

	static bool Dump(ELFObjectFile object, DWARFContext context, StringView file)
	{
		let architecture = object.ArchName;
		DwarfRegisters.ForArchitecture(architecture, true, let registersEH);
		if (!DwarfRegisters.ForArchitecture(architecture, false, let registers))
		{
			sOut.Flush();
			sCommand.WriteError(scope $"{file}: Error in creating MCRegInfo\n");
		}
		let register = scope String();
		sOptions.mRegisterNames = scope (number, isEH) =>
			{
				for (let run in isEH ? registersEH : registers)
				{
					if ((number < run.mFirst) || (number - run.mFirst >= run.mCount))
						continue;
					if (run.mSuffix < 0)
						return run.mName;
					register..Set(run.mName).AppendF("{}", run.mSuffix + (.)(number - run.mFirst));
					return register;
				}
				return "";
			};
		if (((sOptions.mDumpType & DWARFDumpKind.UUID.Bit) == 0) || (sOptions.mDumpType == DWARFDumpKind.cAll))
			sOut.Write(file).Write(":\tfile format ").Write(object.FormatName).Write('\n');
		if (sLookup != 0)
			return PrintLookup(context);
		if (!sNames.IsEmpty)
		{
			PrintByName(context.NormalUnits);
			PrintByName(context.DWOUnits);
		}
		else if (!sFinds.IsEmpty)
			PrintByTables(context);
		else if (sCommand.Has("find-all-apple"))
			PrintAllApple(context);
		else
			context.Dump(sOut, sOptions, sOffsets);
		return true;
	}

	static bool Verify(ELFObjectFile object, DWARFContext context, StringView file)
	{
		let nothing = scope String();
		let stream = sCommand.Has("quiet") ? scope OutStream(nothing) : sOut;
		stream.Write("Verifying ").Write(file).Write(":\tfile format ").Write(object.FormatName).Write('\n');
		let isGood = scope DWARFVerifier(stream, context, sOptions).Verify();
		stream.Write(isGood ? "No errors.\n" : "Errors detected.\n");
		stream.Flush();
		return isGood;
	}

	static void HandleObject(ELFObjectFile object, StringView file)
	{
		// Upstream compares the architecture for Mach-O files only and leaves out all others.
		if (sCommand.Has("arch"))
			return;
		let context = scope DWARFContext(object, file, scope (error) =>
			{
				sHasFailed = true;
				Print("error", error);
			}, scope (warning) => Print("warning", warning), scope (error) => Print("error", error));
		bool isGood;
		if (sVerifies)
			isGood = Verify(object, context, file);
		else if (sCommand.Has("show-section-sizes"))
			isGood = PrintSectionSizes(object, file);
		else if (sCommand.Has("show-sources"))
			isGood = PrintSources(context, file);
		else
			isGood = Dump(object, context, file);
		if (!isGood)
			sHasFailed = true;
	}

	static void HandleData(StringView file, Span<uint8> data)
	{
		let error = scope String();
		let binary = Binary.Create(data, file, error);
		if (binary == null)
			Fail(file, error);
		defer delete binary;
		if (binary.mObject != null)
		{
			HandleObject(binary.mObject, file);
			return;
		}
		let archive = binary.mArchive;
		var child = Check!(file, archive.First());
		while (child != null)
		{
			let member = Check!(file, archive.Member(child.Value, let shortName));
			let name = Check!(file, archive.Name(child.Value));
			HandleData(scope String()..Append(file, "(", name, ")"), member);
			child = Check!(file, archive.Next(child.Value));
		}
	}

	static mixin Check(StringView file, var result)
	{
		if (result case .Err(let error))
			Fail(file, error);
		result.Value
	}

	public static int Main(String[] args)
	{
		NormalizeArguments(args);
		sCommand = scope .(cOptions);
		sCommand.Parse(args);
		if (sCommand.Has("help"))
		{
			sCommand.PrintHelp("pretty-print DWARF debug information in object files and debug info archives.", " [options] <input object files>", cOptions);
			return 0;
		}
		for (let name in StringView[?]("statistics", "manually-generate-unit-index"))
		{
			if (sCommand.Has(name))
				sCommand.Fail(scope $"--{name} is not supported");
		}
		let errorDisplay = sCommand.Value("error-display");
		if (sCommand.Has("error-display") && (StringView[?]("quiet", "summary", "details", "full").IndexOf(errorDisplay) < 0))
			sCommand.Fail(scope $"--error-display: cannot find option named '{errorDisplay}'");
		sVerifies = sCommand.Has("verify") || sCommand.Has("error-display") || !sCommand.Value("verify-json").IsEmpty;
		let isVerbose = sCommand.Has("verbose");
		if (sCommand.Has("diff") && isVerbose)
		{
			sCommand.WriteError("error: incompatible arguments: specifying both -diff and -verbose is currently not supported");
			return 1;
		}

		let outputPath = sCommand.Value("out-file", "-");
		let output = scope String();
		sOut = (outputPath == "-") ? sCommand.mOut : scope:: OutStream(output);
		sNames = scope .();
		sFinds = scope .();
		sPatterns = scope .();
		defer { ClearAndDeleteItems!(sPatterns); }
		sUsesRegex = sCommand.Has("regex");
		sIgnoresCase = sCommand.Has("ignore-case");
		let tags = scope List<uint32>();
		sOptions = .() { mVerbose = isVerbose, mShowAddresses = !sCommand.Has("diff"), mShowChildren = sCommand.Has("show-children"), mShowParents = sCommand.Has("show-parents"),
			mShowForm = sCommand.Has("show-form"), mSummarizeTypes = sCommand.Has("summarize-types"), mDumpNonSkeleton = sCommand.Has("dwo") };
		uint32 kinds = 0;
		var hasOffset = false;
		for (let (name, value) in sCommand.mArgs)
		{
			switch (name)
			{
			case "name":
				sNames.Add(sIgnoresCase ? sCommand.mText.Own(scope String(value)..ToLower()) : value);
				sPatterns.Add(new .(value, sIgnoresCase));
			case "find": sFinds.Add(value);
			case "lookup": sLookup = Number(name, value, uint64.MaxValue, "ulong");
			case "recurse-depth": sOptions.mChildRecurseDepth = (.)Number(name, value, uint32.MaxValue, "uint");
			case "parent-recurse-depth": sOptions.mParentRecurseDepth = (.)Number(name, value, uint32.MaxValue, "uint");
			case "filter-child-tag":
				uint32 number = ~0u;
				for (let (tag, tagNumber) in DwarfNames.cTag)
				{
					if (value == tag)
						number = tagNumber;
				}
				tags.Add(number);
			default:
				let kind = KindOf(name);
				if (kind == null)
					break;
				kinds |= kind.Value.Bit;
				if (!value.IsEmpty)
				{
					sOffsets[(int)kind.Value] = Number(name, value, uint64.MaxValue, "integer");
					hasOffset = true;
				}
			}
		}
		sOptions.mFilterChildTags = tags;
		if (sCommand.Has("all"))
			kinds = DWARFDumpKind.cAll;
		if (kinds == 0)
			kinds = (isVerbose || sVerifies) ? DWARFDumpKind.cAll : DWARFDumpKind.DebugInfo.Bit;
		sOptions.mDumpType = kinds;
		if (!sVerifies && !hasOffset && sNames.IsEmpty && sFinds.IsEmpty && !sCommand.Has("find-all-apple"))
			sOptions.mShowChildren = true;

		if (sVerifies)
		{
			sOptions.mVerbose = (errorDisplay != "summary") && (errorDisplay != "quiet");
			sOptions.mShowAggregateErrors = (errorDisplay != "details") && (errorDisplay != "summary");
			sOptions.mJsonErrorSummaryFile = sCommand.Value("verify-json");
			sOptions = sOptions.NoImplicitRecursion;
		}

		if (sCommand.mInputs.IsEmpty)
			sCommand.mInputs.Add("a.out");
		for (let input in sCommand.mInputs)
		{
			switch (sCommand.ReadFile(input))
			{
			case .Ok(let data): HandleData(input, data);
			case .Err(let error): Fail(input, error);
			}
		}
		sOut.Flush();
		if ((outputPath != "-") && (System.IO.File.WriteAllText(outputPath, output) case .Err))
			Fail(scope $"unable to open output file {outputPath}", "the file can not be written");
		return sHasFailed ? 1 : 0;
	}

	static DWARFDumpKind? KindOf(StringView option)
	{
		switch (option)
		{
		case "debug-abbrev": return .DebugAbbrev;
		case "debug-addr": return .DebugAddr;
		case "debug-aranges": return .DebugAranges;
		case "debug-info": return .DebugInfo;
		case "debug-types": return .DebugTypes;
		case "debug-line": return .DebugLine;
		case "debug-line-str": return .DebugLineStr;
		case "debug-loc": return .DebugLoc;
		case "debug-loclists": return .DebugLoclists;
		case "debug-frame": return .DebugFrame;
		case "debug-macro": return .DebugMacro;
		case "debug-names": return .DebugNames;
		case "debug-pubnames": return .DebugPubnames;
		case "debug-pubtypes": return .DebugPubtypes;
		case "debug-gnu-pubnames": return .DebugGnuPubnames;
		case "debug-gnu-pubtypes": return .DebugGnuPubtypes;
		case "debug-ranges": return .DebugRanges;
		case "debug-rnglists": return .DebugRnglists;
		case "debug-str": return .DebugStr;
		case "debug-str-offsets": return .DebugStrOffsets;
		case "debug-cu-index": return .DebugCUIndex;
		case "debug-tu-index": return .DebugTUIndex;
		case "apple-names": return .AppleNames;
		case "apple-types": return .AppleTypes;
		case "apple-namespaces": return .AppleNamespaces;
		case "apple-objc": return .AppleObjC;
		case "gdb-index": return .GdbIndex;
		case "uuid": return .UUID;
		default: return null;
		}
	}
}
