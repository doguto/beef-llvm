// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/tools/llvm-objdump/llvm-objdump.cpp and ELFDump.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.DebugInfo;
using BeefLLVM.Object;
using BeefLLVM.Support;

namespace blobjdump;

class Program
{
	const String cOptions = """
		--adjust-vma=
		--all-headers -x
		--archive-headers -a
		--demangle -C
		--disassemble -d
		--disassemble-all -D
		--disassemble-symbols=
		--disassemble-zeroes -z
		--disassembler-options= -M*
		--dwarf=
		--dynamic-reloc -R
		--dynamic-syms -T
		--fault-map-section
		--file-headers -f
		--full-contents -s
		--help
		--line-numbers -l
		--offloading
		--private-headers -p
		--raw-clang-ast
		--reloc -r
		--section= --section_ -j*
		--section-headers --headers -h
		--show-lma
		--source -S
		--start-address=
		--stop-address=
		--syms -t
		--unwind-info -u
		--wide -w
		""";

	static CommandLine sCommand;
	static uint64 sAdjustVMA, sStart, sStop = uint64.MaxValue;
	static bool sHasStart, sHasStop;
	static List<StringView> sFilter;
	static HashSet<StringView> sFoundSections;

	static bool Has(StringView option) => sCommand.Has(option);

	/// The options that --all-headers includes.
	static bool HasHeader(StringView option) => Has(option) || Has("all-headers");

	static uint64 Number(StringView option, uint64 fallback)
	{
		if (!Has(option))
			return fallback;
		let text = sCommand.Value(option);
		var digits = text;
		uint64 radix = 10;
		if (digits.StartsWith("0x") || digits.StartsWith("0X"))
		{
			radix = 16;
			digits.RemoveFromStart(2);
		}
		else if (digits.StartsWith("0b") || digits.StartsWith("0B"))
		{
			radix = 2;
			digits.RemoveFromStart(2);
		}
		else if (digits.StartsWith("0o"))
		{
			radix = 8;
			digits.RemoveFromStart(2);
		}
		else if (digits.StartsWith("0") && (digits.Length > 1) && digits[1].IsDigit)
		{
			radix = 8;
			digits.RemoveFromStart(1);
		}
		uint64 result = 0;
		bool isValid = !digits.IsEmpty;
		for (let c in digits.RawChars)
		{
			let digit = c.IsDigit ? (uint64)(c - '0') : c.IsLetter ? (uint64)(c.ToLower - 'a') + 10 : 99;
			if ((digit >= radix) || (result > (uint64.MaxValue - digit) / radix))
			{
				isValid = false;
				break;
			}
			result = result * radix + digit;
		}
		if (!isValid)
			sCommand.Fail(scope String()..Append("--", option, "=: expected a non-negative integer, but got '", text, "'"));
		return result;
	}

	public static int Main(String[] args)
	{
		sCommand = scope .(cOptions);
		sCommand.Parse(args);
		void Help()
		{
			sCommand.PrintHelp("llvm object file dumper", " [options] <input object files>", cOptions);
		}
		if ((args.Count == 0) || Has("help"))
		{
			Help();
			return 0;
		}
		sAdjustVMA = Number("adjust-vma", 0);
		sStart = Number("start-address", 0);
		sStop = Number("stop-address", uint64.MaxValue);
		sHasStart = Has("start-address");
		sHasStop = Has("stop-address");
		if (sStart >= sStop)
			sCommand.Fail("start address should be less than stop address");
		StringView[10] unsupported = .("demangle", "disassemble", "disassemble-all", "disassemble-symbols", "line-numbers", "source", "fault-map-section", "offloading", "raw-clang-ast", "disassembler-options");
		for (let option in unsupported)
		{
			if (Has(option))
				sCommand.Fail(scope String()..Append("--", option, " is not supported"));
		}
		if (Has("dwarf") && (sCommand.Value("dwarf") != "frames"))
			sCommand.Fail(scope String()..Append("'", sCommand.Value("dwarf"), "' is not a valid value for '--dwarf='"));
		sFilter = scope .();
		sFoundSections = scope .();
		sCommand.Values("section", sFilter);

		StringView[11] actions = .("all-headers", "archive-headers", "dwarf", "dynamic-reloc", "dynamic-syms", "file-headers", "full-contents", "private-headers", "reloc", "section-headers", "syms");
		bool hasAction = Has("unwind-info");
		for (let option in actions)
			hasAction |= Has(option);
		if (!hasAction)
		{
			Help();
			return 2;
		}
		if (sCommand.mInputs.IsEmpty)
			sCommand.mInputs.Add("a.out");
		for (let input in sCommand.mInputs)
			DumpFile(input);
		WarnOfMissingSections();
		sCommand.mOut.Flush();
		return 0;
	}

	static void WarnOfMissingSections()
	{
		for (let name in sFilter)
		{
			if (sFoundSections.Contains(name))
				return;
		}
		let missing = scope HashSet<StringView>();
		for (let name in sFilter)
		{
			if (!name.IsEmpty && missing.Add(name))
				sCommand.Warning(scope String()..Append("section '", name, "' mentioned in a -j/--section option, but not found in any input file"));
		}
	}

	/// Whether the section is among those of the --section options, and whether it counts for the indices.
	public static bool IsSelected(ELFObjectFile object, ELFSection section, out bool isCounted)
	{
		isCounted = true;
		if (sFilter.IsEmpty)
			return true;
		if (!(object.mELF.SectionName(section) case .Ok(let name)))
		{
			isCounted = false;
			return false;
		}
		if (sFilter.IndexOf(name) < 0)
			return false;
		if (!name.IsEmpty)
			sFoundSections.Add(sCommand.mText.Own(name));
		return true;
	}

	static void DumpFile(StringView path)
	{
		let arena = scope TextArena();
		Span<uint8> data;
		switch (CommandLine.ReadFile(path, arena))
		{
		case .Err(let error): sCommand.Fail(scope String()..Append("'", path, "': ", error));
		case .Ok(out data):
		}
		let error = scope String();
		let binary = Binary.Create(data, (path == "-") ? "<stdin>" : path, error);
		if (binary == null)
			sCommand.Fail(scope String()..Append("'", path, "': ", error));
		defer delete binary;
		if (binary.mObject != null)
		{
			Dump(binary.mObject, null, default);
			return;
		}
		let archive = binary.mArchive;
		int index = -1;
		mixin ArchiveError(StringView reason)
		{
			sCommand.Fail(scope String()..Append("'", archive.mName, "': ", reason));
		}
		var next = archive.First();
		while (true)
		{
			index++;
			Archive.Child child;
			switch (next)
			{
			case .Err(let reason): ArchiveError!(reason);
			case .Ok(let value):
				if (value == null)
					return;
				child = value.Value;
			}
			Span<uint8> contents = default;
			StringView name = "";
			Binary member = null;
			error.Clear();
			if (archive.Member(child, out name) case .Ok(out contents))
				member = Binary.Create(contents, name, error);
			else if (archive.Member(child, out name) case .Err(let reason))
				error.Append(reason);
			if (member != null)
			{
				if (member.mObject == null)
					ArchiveError!(FileMagic.cInvalidFileType);
				Dump(member.mObject, archive, child);
				delete member;
			}
			else if (error != FileMagic.cInvalidFileType)
			{
				let shown = scope String();
				if (archive.Name(child) case .Ok(let found))
					shown.Append(found);
				else
					shown.AppendF("<file index: {}>", index);
				sCommand.Fail(scope String()..Append(archive.mName, "(", shown, "): ", error));
			}
			next = archive.Next(child);
		}
	}

	static void Dump(ELFObjectFile object, Archive archive, Archive.Child child)
	{
		let stream = sCommand.mOut;
		stream.Write('\n');
		if (archive != null)
			stream.Write(archive.mName).Write('(').Write(object.mName).Write(')');
		else
			stream.Write(object.mName);
		stream.Write(":\tfile format ").Write(object.FormatName).Write('\n');
		let dumper = scope ObjectDumper(object, (archive != null) ? archive.mName : "", sCommand);
		if (sHasStart || sHasStop)
			dumper.CheckAddresses(sStart, sStop, sHasStart, sHasStop);
		if ((archive != null) && HasHeader("archive-headers"))
			PrintChild(archive, child);
		if (HasHeader("file-headers"))
		{
			stream.Write("architecture: ").Write(object.ArchName).Write("\nstart address: 0x").HexDigits(object.mELF.mHeader.mEntry, dumper.mDigits).Write('\n');
		}
		if (HasHeader("private-headers"))
			dumper.PrintPrivateHeaders();
		if (HasHeader("section-headers"))
			dumper.PrintSectionHeaders(sAdjustVMA, Has("show-lma"));
		if (HasHeader("syms"))
			dumper.PrintSymbols(false, sAdjustVMA, sStart, sStop);
		if (Has("dynamic-syms"))
			dumper.PrintSymbols(true, sAdjustVMA, sStart, sStop);
		if (Has("dwarf"))
			DumpFrames(object);
		if (HasHeader("reloc"))
			dumper.PrintRelocations(sStart, sStop);
		if (Has("dynamic-reloc"))
			dumper.PrintDynamicRelocations();
		if (Has("full-contents"))
			dumper.PrintContents();
		if (Has("unwind-info"))
		{
			stream.Write("Unwind info:\n\n");
			sCommand.Error("This operation is only currently supported for COFF and MachO object files.");
		}
	}

	static void DumpFrames(ELFObjectFile object)
	{
		void Print(bool isError, StringView text)
		{
			let line = scope String(text)..Replace(DWARFContext.cSeparator, isError ? "\nerror: " : "\nwarning: ");
			sCommand.mOut.Flush();
			sCommand.WriteError(scope String()..Append(isError ? "error: " : "warning: ", line, "\n"));
		}
		let context = scope DWARFContext(object, object.mName, scope (error) => Print(true, error), scope (warning) => Print(false, warning));
		var options = DIDumpOptions();
		options.mDumpType = DWARFDumpKind.DebugFrame.Bit;
		let offsets = scope uint64?[DWARFDumpKind.cCount];
		context.Dump(sCommand.mOut, options, offsets);
	}

	[CLink]
	static extern char8* ctime(int64* time);

	static void PrintChild(Archive archive, Archive.Child child)
	{
		let stream = sCommand.mOut;
		mixin Check(var result)
		{
			if (result case .Err(let reason))
				sCommand.Fail(scope String()..Append("'", archive.mName, "': ", reason));
			result.Value
		}
		if (!(archive.AccessMode(child) case .Ok(let mode)))
		{
			sCommand.Error("ill-formed archive entry.");
			return;
		}
		StringView letters = "rwxrwxrwx";
		for (int i < 9)
			stream.Write((((mode >> (8 - i)) & 1) != 0) ? letters[i] : '-');
		let uid = Check!(archive.UID(child)), gid = Check!(archive.GID(child)), size = Check!(archive.RawSize(child));
		stream.Write(' ').SDec((int32)uid).Write('/').SDec((int32)gid).Write(' ').DecRight(size, 6).Write(' ');
		let raw = archive.RawLastModified(child);
		if ((archive.LastModified(child) case .Ok(let time)) && (time <= uint32.MaxValue))
		{
			var seconds = (int64)time;
			var text = StringView(ctime(&seconds));
			if (text.Length > 24)
				text = text.Substring(0, 24);
			stream.Write(text).Write(' ');
		}
		else
			stream.Write("(date: \"").Write(raw).Write("\" contains non-decimal chars) ");
		if (archive.Name(child) case .Ok(let name))
			stream.Write(name);
		else
			stream.Write(Check!(archive.RawName(child.mOffset)));
		stream.Write('\n');
	}
}
