// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/tools/llvm-nm/llvm-nm.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Object;
using BeefLLVM.Support;

namespace blnm;

struct NMSymbol
{
	public uint64 mAddress, mSize;
	public char8 mType;
	public StringView mName, mSection, mTypeName;
	public ELFObjectFile.SymbolFlags mFlags;

	/// Undefined for the output; mFlags decides for the filters.
	public bool IsDefined => (mType != 'U') && (mType != 'w') && (mType != 'v');
}

class Program
{
	const String cOptions = """
		-X*
		--debug-syms -a
		--defined-only -U
		--demangle -C
		--no-demangle
		--dynamic -D
		--export-symbols
		--extern-only -g
		--format= --format_ -f*
		--help -h
		--line-numbers -l
		--no-llvm-bc
		--no-sort -p
		--no-weak -W
		--numeric-sort -n -v
		--print-armap -M
		--print-file-name -A -o
		--print-size -S
		--quiet
		--radix= --radix_ -t*
		--reverse-sort -r
		--size-sort
		--special-syms
		--undefined-only -u
		--without-aliases
		--add-dyldinfo
		--add-inlinedinfo
		--arch= --arch_ -arch_
		--dyldinfo-only
		--no-dyldinfo
		-x
		--no-rsrc
		--just-symbol-name -j
		--portability -P
		-B
		-m
		""";

	enum Format { case BSD, SysV, Posix, Darwin, JustSymbols; }

	static CommandLine sCommand;
	static Format sFormat = .BSD;
	static char8 sRadix = 'x';
	static StringView sBits = "any";
	static bool sHasFailed, sHasManyFiles;
	static bool sDebugSyms, sDefinedOnly, sDynamic, sExport, sExternOnly, sNoSort, sNoWeak, sNumericSort, sArchiveMap, sPrintFileName, sPrintSize, sQuiet, sReverse,
		sSizeSort, sSpecialSyms, sUndefinedOnly, sWithoutAliases, sPrintAddress = true;

	static void Error(StringView message, StringView path = "")
	{
		sHasFailed = true;
		sCommand.Error(scope String()..Append(path, ": ", message));
	}

	// The characters for the kinds of symbols.

	static char8 SectionChar(ELFObjectFile object, ELFSymbol symbol, ELFSection? section)
	{
		if (symbol.Binding == ELF.STB_GNU_UNIQUE)
			return 'u';
		if ((symbol.Binding != ELF.STB_GLOBAL) && (symbol.Binding != ELF.STB_LOCAL))
			return '?';
		if (section == null)
			return '?';
		let flags = section.Value.mFlags;
		if ((flags & ELF.SHF_EXECINSTR) != 0)
			return 't';
		if (section.Value.mType == ELF.SHT_NOBITS)
			return 'b';
		if ((flags & ELF.SHF_ALLOC) != 0)
			return ((flags & ELF.SHF_WRITE) != 0) ? 'd' : 'r';
		if (!(object.mELF.SectionName(section.Value) case .Ok(let name)))
			return '?';
		if (name.StartsWith(".debug"))
			return 'N';
		return ((flags & ELF.SHF_WRITE) == 0) ? 'n' : '?';
	}

	static char8 TypeChar(ELFObjectFile object, ELFSection table, ELFSymbol symbol, ELFObjectFile.SymbolFlags flags, ref StringView sectionName)
	{
		let found = object.SymbolSection(table, symbol);
		if (flags.HasFlag(.Absolute))
			sectionName = "*ABS*";
		else if (flags.HasFlag(.Common))
			sectionName = "*COM*";
		else if (flags.HasFlag(.Undefined))
			sectionName = "*UND*";
		else
		{
			if (!(found case .Ok(let section)) || (section == null))
				return '?';
			if (!(object.mELF.SectionName(section.Value) case .Ok(out sectionName)))
				return '?';
		}
		let isObject = symbol.Type == ELF.STT_OBJECT;
		if (flags.HasFlag(.Undefined))
			return !flags.HasFlag(.Weak) ? 'U' : isObject ? 'v' : 'w';
		if (symbol.Type == ELF.STT_GNU_IFUNC)
			return 'i';
		if (flags.HasFlag(.Weak))
			return isObject ? 'V' : 'W';
		if (flags.HasFlag(.Common))
			return 'C';
		char8 result = 'a';
		if (!flags.HasFlag(.Absolute))
		{
			result = '?';
			if (found case .Ok(let section))
				result = SectionChar(object, symbol, section);
		}
		return ((symbol.Binding != ELF.STB_GNU_UNIQUE) && flags.HasFlag(.Global)) ? result.ToUpper : result;
	}

	// Collecting and sorting.

	static bool GetSymbols(ELFObjectFile object, List<NMSymbol> symbols)
	{
		let table = sDynamic ? object.mDynSym : object.mSymtab;
		let versions = scope List<(StringView name, bool isVerDef)>();
		if (sDynamic && (object.ReadDynsymVersions(versions) case .Err(let error)))
		{
			sCommand.Warning(scope String()..Append("unable to read symbol versions: ", error));
			versions.Clear();
		}
		if (table == null)
			return true;
		let hasMappingSymbols = (object.Machine == ELF.EM_ARM) || (object.Machine == ELF.EM_AARCH64) || (object.Machine == ELF.EM_CSKY) || (object.Machine == ELF.EM_RISCV);
		for (uint32 i = 1; i < object.SymbolCount(table); i++)
		{
			ELFSymbol symbol;
			ELFObjectFile.SymbolFlags flags = .None;
			switch (object.GetSymbol(table.Value, i))
			{
			case .Ok(out symbol):
			case .Err(let error):
				Error(scope String()..Append(error, "\n"), object.mName);
				return false;
			}
			switch (object.Flags(table.Value, symbol))
			{
			case .Ok(out flags):
			case .Err(let error):
				Error(scope String()..Append(error, "\n"), object.mName);
				return false;
			}
			if (!hasMappingSymbols && !sDebugSyms && flags.HasFlag(.FormatSpecific))
				continue;
			if (sWithoutAliases && flags.HasFlag(.Indirect))
				continue;
			NMSymbol result = default;
			result.mSize = symbol.mSize;
			result.mFlags = flags;
			if (sPrintAddress && !(object.SymbolAddress(table.Value, symbol) case .Ok(out result.mAddress)))
				break;
			result.mTypeName = ELFObjectFile.SymbolTypeName(symbol.Type);
			result.mSection = "";
			result.mType = TypeChar(object, table.Value, symbol, flags, ref result.mSection);
			result.mName = "";
			switch (object.SymbolName(table.Value, symbol))
			{
			case .Ok(out result.mName):
			case .Err(let error): Error(scope String()..Append(error, "\n"), object.mName);
			}
			if ((i <= versions.Count) && !versions[i - 1].name.IsEmpty)
				result.mName = object.mELF.Text("{}{}{}", result.mName, versions[i - 1].isVerDef ? "@@" : "@", versions[i - 1].name);
			symbols.Add(result);
		}
		return true;
	}

	static bool ShouldPrint(NMSymbol symbol)
	{
		let isUndefined = symbol.mFlags.HasFlag(.Undefined);
		return (isUndefined || !sUndefinedOnly) && (!isUndefined || !sDefinedOnly) && (symbol.mFlags.HasFlag(.Global) || !sExternOnly)
			&& !(symbol.mFlags.HasFlag(.Weak) && sNoWeak) && (!symbol.mFlags.HasFlag(.FormatSpecific) || sSpecialSyms || sDebugSyms);
	}

	static int Compare(NMSymbol a, NMSymbol b)
	{
		let names = StringView.Compare(a.mName, b.mName, false);
		if (sNumericSort)
		{
			let isDefined = !a.mFlags.HasFlag(.Undefined), isOtherDefined = !b.mFlags.HasFlag(.Undefined);
			if (isDefined != isOtherDefined)
				return isDefined ? 1 : -1;
			if (a.mAddress != b.mAddress)
				return a.mAddress <=> b.mAddress;
			return (names != 0) ? names : (a.mSize <=> b.mSize);
		}
		if (sSizeSort && (a.mSize != b.mSize))
			return a.mSize <=> b.mSize;
		if (names != 0)
			return names;
		if (sExport)
			return 0;
		return (a.mSize != b.mSize) ? (a.mSize <=> b.mSize) : (a.mAddress <=> b.mAddress);
	}

	static void Sort(List<NMSymbol> symbols)
	{
		if (!sNoSort)
			StableSort.Sort<NMSymbol>(symbols, scope (a, b) => sReverse ? Compare(b, a) : Compare(a, b));
	}

	// Output.

	static void WriteFileName(StringView file, StringView archive, String strBuffer)
	{
		if ((sFormat == .Posix) && !archive.IsEmpty)
		{
			strBuffer.Append(archive, "[", file, "]: ");
			return;
		}
		if (!archive.IsEmpty)
			strBuffer.Append(archive, ":");
		strBuffer.Append(file, ": ");
	}

	static void AppendNumber(uint64 value, int digits, String strBuffer)
	{
		let start = strBuffer.Length;
		if (sRadix == 'x')
			OutStream.AppendHex(strBuffer, value);
		else if (sRadix == 'd')
			((int64)value).ToString(strBuffer);
		else
		{
			var rest = value;
			repeat
			{
				strBuffer.Insert(start, (char8)('0' + (int)(rest & 7)));
				rest >>= 3;
			}
			while (rest != 0);
		}
		let place = ((strBuffer.Length > start) && (strBuffer[start] == '-')) ? (start + 1) : start;
		while (strBuffer.Length - start < digits)
			strBuffer.Insert(place, '0');
	}

	static void PrintSymbols(ELFObjectFile object, List<NMSymbol> symbols, bool printsName, StringView archive)
	{
		let stream = sCommand.mOut;
		let is64 = object.mELF.mIs64;
		if (!sPrintFileName)
		{
			if (((sFormat == .BSD) || (sFormat == .Posix) || (sFormat == .JustSymbols)) && sHasManyFiles && printsName)
				stream.Write('\n').Write(object.mName).Write(":\n");
			else if (sFormat == .SysV)
				stream.Write("\n\nSymbols from ").Write(object.mName).Write(is64 ? ":\n\nName                  Value           Class        Type         Size             Line  Section\n"
					: ":\n\nName                  Value   Class        Type         Size     Line  Section\n");
		}
		let digits = is64 ? 16 : 8;
		let prefix = scope String();
		if (sPrintFileName)
			WriteFileName(object.mName, archive, prefix);
		let address = scope String();
		let size = scope String();
		for (let symbol in symbols)
		{
			if (!ShouldPrint(symbol))
				continue;
			stream.Write(prefix);
			if (sFormat == .JustSymbols)
			{
				stream.Write(symbol.mName).Write('\n');
				continue;
			}
			address.Clear();
			size.Clear();
			if (symbol.IsDefined || (sFormat == .Posix))
			{
				AppendNumber(symbol.mAddress, (sFormat == .Posix) ? 0 : digits, address);
				AppendNumber(symbol.mSize, (sFormat == .Posix) ? 0 : digits, size);
				// The upstream code has room for 22 characters.
				if (address.Length > 22)
					address.RemoveToEnd(22);
				if (size.Length > 22)
					size.RemoveToEnd(22);
			}
			else
			{
				address.Append(' ', digits);
				size.Append(' ', digits);
			}
			switch (sFormat)
			{
			case .Posix: stream.Write(symbol.mName).Write(' ').Write(symbol.mType).Write(' ').Write(address).Write(' ').Write(size);
			case .SysV: stream.Left(symbol.mName, 20).Write('|').Write(address).Write("|   ").Write(symbol.mType).Write("  |").Right(symbol.mTypeName, 18).Write('|').Write(size)
					.Write("|     |").Write(symbol.mSection);
			default:
				if (sPrintAddress)
					stream.Write(address).Write(' ');
				if (sPrintSize)
					stream.Write(size).Write(' ');
				stream.Write(symbol.mType).Write(' ').Write(symbol.mName);
			}
			stream.Write('\n');
		}
	}

	static bool IsWanted(ELFObjectFile object) => object.mELF.mIs64 ? (sBits != "32") : (sBits != "64");

	/// Relocatable files can come with bitcode, which stands for the file then.
	static bool HasBitcode(ELFObjectFile object)
	{
		if (!object.IsRelocatable || sCommand.Has("no-llvm-bc"))
			return false;
		if (!(object.mELF.Sections() case .Ok(let sections)))
			return false;
		for (let section in sections)
		{
			if ((section.mSize != 0) && (object.mELF.SectionName(section) case .Ok(let name)) && (name == ".llvm.lto"))
				return true;
		}
		return false;
	}

	/// With exported, collects the symbols there instead of printing them.
	static void DumpObject(ELFObjectFile object, StringView archive, List<NMSymbol> exported, TextArena names)
	{
		if (!IsWanted(object))
			return;
		if (HasBitcode(object))
		{
			Error("bitcode in object files is not supported\n", object.mName);
			return;
		}
		if (!archive.IsEmpty && !sPrintFileName && !sExport)
			sCommand.mOut.Write('\n').Write(object.mName).Write(":\n");
		let symbols = scope List<NMSymbol>();
		if (!GetSymbols(object, symbols))
			return;
		if (exported != null)
		{
			for (var symbol in symbols)
			{
				symbol.mName = names.Own(symbol.mName);
				exported.Add(symbol);
			}
			return;
		}
		let table = sDynamic ? object.mDynSym : object.mSymtab;
		if ((object.SymbolCount(table) <= 1) && symbols.IsEmpty && !sQuiet)
		{
			let text = scope String();
			WriteFileName(object.mName, archive, text);
			sCommand.WriteError(text..Append("no symbols\n"));
		}
		Sort(symbols);
		PrintSymbols(object, symbols, archive.IsEmpty, archive);
	}

	static void DumpArchiveMap(Archive archive, StringView path)
	{
		let stream = sCommand.mOut;
		let symbols = scope List<(StringView name, uint64 member)>();
		if (archive.Symbols(symbols) case .Err(let error))
			Error(error, path);
		if (symbols.IsEmpty)
			return;
		stream.Write("Archive map\n");
		for (let symbol in symbols)
		{
			StringView member = default;
			mixin Check(var result)
			{
				if (result case .Err(let error))
				{
					Error(scope String()..Append(error, "\n"), path);
					break;
				}
				result.Value
			}
			member = Check!(archive.Name(Check!(archive.MemberAt(symbol.member))));
			stream.Write(symbol.name).Write(" in ").Write(member).Write('\n');
		}
		stream.Write('\n');
	}

	static void DumpFile(StringView path, List<NMSymbol> exported, TextArena names)
	{
		let arena = scope TextArena();
		Span<uint8> data;
		switch (CommandLine.ReadFile(path, arena))
		{
		case .Err(let error):
			Error(error, path);
			return;
		case .Ok(out data):
		}
		if (sExport && StringView((char8*)data.Ptr, data.Length).StartsWith("#!"))
			return;
		let error = scope String();
		let binary = Binary.Create(data, (path == "-") ? "<stdin>" : path, error);
		if (binary == null)
		{
			Error(error..Append("\n"), path);
			return;
		}
		defer delete binary;
		if (binary.mObject != null)
		{
			DumpObject(binary.mObject, "", exported, names);
			return;
		}
		let archive = binary.mArchive;
		if (sArchiveMap)
			DumpArchiveMap(archive, path);
		let result = archive.ForEachObject(scope (object) =>
			{
				DumpObject(object, path, exported, names);
				return true;
			}, scope (child, reason) =>
			{
				let name = (archive.Name(child) case .Ok(let found)) ? found : "???";
				Error(scope String()..Append(reason, "\n"), scope String()..Append(path, "(", name, ")"));
			});
		if (result case .Err(let reason))
			Error(scope String()..Append(reason, "\n"), archive.mName);
	}

	static void ExportSymbols()
	{
		let symbols = scope List<NMSymbol>();
		let names = scope TextArena();
		for (let input in sCommand.mInputs)
			DumpFile(input, symbols, names);
		let shown = scope List<NMSymbol>();
		for (let symbol in symbols)
		{
			if (ShouldPrint(symbol))
				shown.Add(symbol);
		}
		Sort(shown);
		for (let symbol in shown)
		{
			if ((@symbol.Index == 0) || (Compare(shown[@symbol.Index - 1], symbol) != 0))
				sCommand.mOut.Write(symbol.mName).Write('\n');
		}
	}

	static void ParseOptions()
	{
		let command = sCommand;
		for (let arg in command.mArgs)
		{
			switch (arg.name)
			{
			case "format":
				switch (arg.value)
				{
				case "bsd": sFormat = .BSD;
				case "posix": sFormat = .Posix;
				case "sysv": sFormat = .SysV;
				case "darwin": sFormat = .Darwin;
				case "just-symbols": sFormat = .JustSymbols;
				default:
					if (command.Value("format") == arg.value)
						Error("--format value should be one of: bsd, posix, sysv, darwin, just-symbols");
				}
			case "B": sFormat = .BSD;
			case "m": sFormat = .Darwin;
			case "just-symbol-name": sFormat = .JustSymbols;
			case "portability": sFormat = .Posix;
			case "demangle", "no-demangle":
			}
		}
		for (let arg in command.mArgs.Reversed)
		{
			if (arg.name == "demangle")
				command.Fail("demangling of names is not supported");
			if (arg.name == "no-demangle")
				break;
		}
		if (command.Has("line-numbers"))
			command.Fail("--line-numbers is not supported");
		sDebugSyms = command.Has("debug-syms");
		sExport = command.Has("export-symbols");
		sDefinedOnly = sExport || command.Has("defined-only");
		sExternOnly = sExport || command.Has("extern-only");
		sDynamic = command.Has("dynamic");
		sNoSort = command.Has("no-sort");
		sNoWeak = command.Has("no-weak");
		sNumericSort = command.Has("numeric-sort");
		sArchiveMap = command.Has("print-armap");
		sPrintFileName = command.Has("print-file-name");
		sPrintSize = command.Has("print-size");
		sReverse = command.Has("reverse-sort");
		sQuiet = command.Has("quiet");
		sSizeSort = command.Has("size-sort");
		sSpecialSyms = command.Has("special-syms");
		sUndefinedOnly = command.Has("undefined-only");
		sWithoutAliases = command.Has("without-aliases");
		let radix = command.Value("radix", "x");
		if ((radix == "o") || (radix == "d") || (radix == "x"))
			sRadix = radix[0];
		else
			Error("--radix value should be one of: 'o' (octal), 'd' (decimal), 'x' (hexadecimal)");
		sBits = command.Value("X", "any");
		if ((sBits != "32") && (sBits != "64") && (sBits != "32_64") && (sBits != "any"))
			Error("-X value should be one of: 32, 64, 32_64, (default) any");
		if (sSizeSort && !sPrintSize)
			sPrintAddress = false;
		if ((sFormat == .SysV) || sSizeSort)
			sPrintSize = true;
	}

	public static int Main(String[] args)
	{
		sCommand = scope .(cOptions);
		sCommand.Parse(args);
		if (sCommand.Has("help"))
		{
			sCommand.PrintHelp("LLVM symbol table dumper", " [options] <input object files>", cOptions);
			return 0;
		}
		ParseOptions();
		if (sCommand.mInputs.IsEmpty)
			sCommand.mInputs.Add("a.out");
		sHasManyFiles = sCommand.mInputs.Count > 1;
		if (sExport)
			ExportSymbols();
		else
		{
			for (let input in sCommand.mInputs)
				DumpFile(input, null, null);
		}
		sCommand.mOut.Flush();
		return sHasFailed ? 1 : 0;
	}
}
