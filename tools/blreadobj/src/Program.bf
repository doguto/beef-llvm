// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/tools/llvm-readobj/llvm-readobj.cpp
using System;
using System.Collections;
using BeefLLVM.Object;
using BeefLLVM.Support;

namespace blreadobj;

class Program
{
	/// The first spelling is the name; the others are aliases. See CommandLine for the last characters.
	const String cOptions = """
		--addrsig
		--all -a
		--arch-specific -A
		--bb-addr-map
		--pretty-pgo-analysis-map
		--cg-profile --elf-cg-profile
		--decompress -z
		--demangle -C
		--no-demangle
		--dependent-libraries
		--dyn-relocations
		--dyn-syms --dt --dyn-symbols
		--expand-relocs
		--extra-sym-info -X
		--file-header -h --file-headers
		--headers -e
		--hex-dump= --hex-dump_ -x*
		--pretty-print
		--offloading
		--relocs -r --relocations
		--section-data --sd
		--section-details -t
		--section-headers -S --sections
		--section-mapping
		--no-section-mapping --section-mapping=false
		--section-relocations --sr
		--section-symbols --st
		--sort-symbols= --sort-symbols_
		--stack-sizes
		--stackmap
		--string-dump= --string-dump_ -p*
		--string-table
		--symbols -s --syms
		--unwind -u
		--dynamic-table -d --dynamic
		--elf-linker-options
		--elf-output-style= --elf-output-style_
		--histogram -I --elf-hash-histogram
		--section-groups -g --elf-section-groups
		--gnu-hash-table
		--hash-symbols
		--hash-table
		--memtag
		--needed-libs
		--notes -n
		--program-headers -l --segments
		--sframe= --sframe
		--version-info -V
		--wide -W
		--help
		""";

	/// Which options -a stands for.
	static readonly StringView[?] cAll = .("file-header", "program-headers", "section-headers", "symbols", "relocs", "dynamic-table", "notes", "version-info", "offloading", "unwind",
		"section-groups", "histogram", "memtag");

	static CommandLine sCommand;
	static ScopedPrinter sWriter;
	static bool sIsGNU, sHasSortKeys;
	static HashSet<StringView> sOptions;

	static bool Has(StringView option) => sOptions.Contains(option);

	static void ParseOptions()
	{
		let command = sCommand;
		for (let arg in command.mArgs)
			sOptions.Add(arg.name);
		if (Has("help"))
		{
			command.PrintHelp("LLVM Object Reader", " [options] <input object files>", cOptions);
			command.Exit(0);
		}
		// The name decides unless an option does.
		var tool = StringView(command.mTool);
		tool.RemoveFromStart(tool.LastIndexOf('/') + 1);
		sIsGNU = tool.Contains("readelf");
		if (Has("elf-output-style"))
		{
			let style = command.Value("elf-output-style");
			if (style == "JSON")
				command.Fail("the JSON output style is not supported");
			if ((style != "LLVM") && (style != "GNU"))
				command.Fail(scope String()..AppendF("--elf-output-style value should be either 'LLVM', 'GNU', or 'JSON', but was '{}'", style));
			sIsGNU = style == "GNU";
		}
		for (let key in command.Value("sort-symbols", "").Split(','))
		{
			if (!Has("sort-symbols"))
				break;
			if ((key != "name") && (key != "type"))
				command.Fail(scope String()..AppendF("--sort-symbols value should be 'name' or 'type', but was '{}'", key));
			sHasSortKeys = true;
		}
		for (let option in StringView[?]("bb-addr-map", "pretty-pgo-analysis-map", "sframe"))
		{
			if (Has(option))
				command.Fail(scope String()..AppendF("--{} is not supported", option));
		}
		if (Has("demangle") && !WinsOver("no-demangle", "demangle"))
			command.Fail("--demangle is not supported");
		if (command.mInputs.IsEmpty)
			command.Fail("no input files specified");
		if (Has("all"))
		{
			for (let option in cAll)
				sOptions.Add(option);
			if (!sIsGNU)
			{
				sOptions.Add("addrsig");
				sOptions.Add("stack-sizes");
			}
		}
		if (Has("headers"))
		{
			for (int i < 3)
				sOptions.Add(cAll[i]);
		}
	}

	/// Whether the first of two options comes last.
	static bool WinsOver(StringView option, StringView other)
	{
		for (let arg in sCommand.mArgs.Reversed)
		{
			if (arg.name == option)
				return true;
			if (arg.name == other)
				return false;
		}
		return false;
	}

	[NoReturn]
	static void Fail(StringView file, StringView message) => sCommand.Fail(scope String()..Append("'", file, "': ", message));

	static void DumpObject(ELFObjectFile object, StringView archive)
	{
		let name = scope String();
		if (archive.IsEmpty)
			name.Append(object.mName);
		else
			name.Append(archive, "(", object.mName, ")");
		StringView contentError = default;
		let hasContent = !(object.InitContent() case .Err(out contentError));
		ELFDumper dumper;
		if (sIsGNU)
			dumper = new GNUDumper(sCommand, sWriter, object);
		else
			dumper = new LLVMDumper(sCommand, sWriter, object);
		defer delete dumper;
		if (hasContent)
			dumper.Load();
		if (sHasSortKeys)
			sCommand.Warning(scope String()..Append("'", name, "': --sort-symbols is not supported yet for this format"));
		dumper.PrintFileSummary(name, archive.IsEmpty && (sCommand.mInputs.Count == 1));
		if (Has("file-header"))
			dumper.PrintFileHeaders();
		if (!hasContent)
			Fail(name, scope String()..Append("unable to continue dumping, the file is corrupt: ", contentError));
		let hasDetails = Has("section-details");
		if (hasDetails && sIsGNU)
			dumper.PrintSectionDetails();
		else if (hasDetails || Has("section-headers"))
			dumper.PrintSectionHeaders();
		if (Has("hash-symbols"))
			dumper.PrintHashSymbols();
		let mapping = Has("section-mapping") ? Mapping.Yes : Has("no-section-mapping") ? Mapping.No : Mapping.Default;
		if (Has("program-headers") || (mapping == .Yes))
			dumper.PrintProgramHeaders(Has("program-headers"), mapping);
		if (Has("dynamic-table"))
			dumper.PrintDynamicTable();
		if (Has("needed-libs"))
			dumper.PrintNeededLibraries();
		if (Has("relocs"))
			dumper.PrintRelocations();
		if (Has("dyn-relocations"))
			dumper.PrintDynamicRelocations();
		if (Has("unwind"))
			dumper.PrintUnwindInfo();
		if (Has("symbols") || Has("dyn-syms"))
			dumper.PrintSymbols(Has("symbols"), Has("dyn-syms"), Has("extra-sym-info"));
		let sections = scope List<StringView>();
		sCommand.Values("string-dump", sections);
		if (!sections.IsEmpty)
			dumper.PrintSectionsAsString(sections, Has("decompress"));
		sections.Clear();
		sCommand.Values("hex-dump", sections);
		if (!sections.IsEmpty)
			dumper.PrintSectionsAsHex(sections, Has("decompress"));
		if (Has("hash-table"))
			dumper.PrintHashTable();
		if (Has("gnu-hash-table"))
			dumper.PrintGnuHashTable();
		if (Has("version-info"))
			dumper.PrintVersionInfo();
		if (Has("offloading"))
			dumper.PrintOffloading();
		if (Has("dependent-libraries"))
			dumper.PrintDependentLibraries();
		if (Has("elf-linker-options"))
			dumper.PrintLinkerOptions();
		if (Has("arch-specific"))
			dumper.PrintArchSpecificInfo();
		if (Has("section-groups"))
			dumper.PrintGroups();
		if (Has("histogram"))
			dumper.PrintHashHistograms();
		if (Has("cg-profile"))
			dumper.PrintCGProfile();
		if (Has("addrsig"))
			dumper.PrintAddrsig();
		if (Has("notes"))
			dumper.PrintNotes();
		if (Has("memtag"))
			dumper.PrintMemtag();
		if (Has("stackmap"))
			dumper.PrintStackMap();
		if (Has("stack-sizes"))
			dumper.PrintStackSizes();
	}

	static void DumpArchive(Span<uint8> data, StringView name)
	{
		let error = scope String();
		let archive = Archive.Create(data, name, error);
		if (archive == null)
			Fail(name, error);
		defer delete archive;
		mixin Check(var result)
		{
			if (result case .Err(let reason))
				Fail(name, reason);
			result.Value
		}
		Archive.Child? child = null;
		while (true)
		{
			child = Check!((child == null) ? archive.First() : archive.Next(child.Value));
			if (child == null)
				break;
			StringView member;
			let content = Check!(archive.Member(child.Value, out member));
			let magic = FileMagic.Identify(content);
			if (magic == .Archive)
			{
				sCommand.Warning(scope String()..Append("'", name, "': ", member, " has an unsupported file type"));
				continue;
			}
			error.Clear();
			if (!magic.IsELF)
			{
				magic.AppendError(error);
				if (error != FileMagic.cInvalidFileType)
					Fail(name, error);
				continue;
			}
			let object = ELFObjectFile.Create(content, member, error);
			if (object == null)
				Fail(name, error);
			DumpObject(object, name);
			delete object;
		}
	}

	static void DumpInput(StringView path)
	{
		let file = (path == "-") ? "<stdin>" : path;
		let arena = scope TextArena();
		Span<uint8> data;
		switch (CommandLine.ReadFile(path, arena))
		{
		case .Err(let error): Fail(file, error);
		case .Ok(out data):
		}
		let magic = FileMagic.Identify(data);
		if (magic == .Bitcode)
		{
			sCommand.Warning(scope String()..Append("'", file, "': bitcode files are not supported"));
			return;
		}
		if (magic == .Archive)
		{
			DumpArchive(data, file);
			return;
		}
		let error = scope String();
		if (!magic.IsELF)
		{
			magic.AppendError(error);
			Fail(file, error);
		}
		let object = ELFObjectFile.Create(data, file, error);
		if (object == null)
			Fail(file, error);
		DumpObject(object, "");
		delete object;
	}

	public static int Main(String[] args)
	{
		sCommand = scope .(cOptions);
		sWriter = scope .(sCommand.mOut);
		sOptions = scope .();
		sCommand.Parse(args);
		ParseOptions();
		for (let input in sCommand.mInputs)
			DumpInput(input);
		sCommand.mOut.Flush();
		return 0;
	}
}
