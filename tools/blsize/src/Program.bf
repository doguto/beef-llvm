// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/tools/llvm-size/llvm-size.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Object;
using BeefLLVM.Support;

namespace blsize;

class Program
{
	const String cOptions = """
		--common
		--format= --format_
		--help -h
		--radix= --radix_
		--totals -t
		--arch= --arch_ -arch_
		--long -l
		--exclude-pagezero
		-A
		-B
		-m
		-d
		-o
		-x
		""";

	static CommandLine sCommand;
	static StringView sFormat = "berkeley", sRadix = "10";
	static bool sHasFailed, sWantsCommon, sWantsTotals, sHasHeader;
	static uint64 sText, sData, sBSS, sTotal;

	static void Error(StringView file, StringView message, bool isFileError = true)
	{
		sHasFailed = true;
		let text = scope String();
		if (!file.IsEmpty)
			text.Append("'", file, "': ");
		text.Append(message);
		if (isFileError)
			text.Append("\n");
		sCommand.Error(text);
	}

	/// A number in the chosen radix, with its prefix, like the # flag of printf.
	static void Number(uint64 value, int width)
	{
		let text = scope String();
		switch (sRadix)
		{
		case "16":
			if (value != 0)
				text.Append("0x");
			OutStream.AppendHex(text, value);
		case "8": AppendOctal(value, text, true);
		default: OutStream.AppendDec(text, value);
		}
		sCommand.mOut.Right(text, width);
	}

	static void AppendOctal(uint64 value, String strBuffer, bool hasPrefix)
	{
		let start = strBuffer.Length;
		for (var rest = value; rest != 0; rest >>= 3)
			strBuffer.Insert(start, (char8)('0' + (int)(rest & 7)));
		if ((hasPrefix && (value != 0)) || (value == 0))
			strBuffer.Insert(start, '0');
	}

	/// With the prefix, unlike what the columns are filled with.
	static int NumberLength(uint64 value)
	{
		let text = scope String();
		switch (sRadix)
		{
		case "16":
			text.Append("0x");
			OutStream.AppendHex(text, value);
		case "8": AppendOctal(value, text, value != 0);
		default: OutStream.AppendDec(text, value);
		}
		return text.Length + (((sRadix == "8") && (value == 0)) ? 1 : 0);
	}

	static bool IsConsidered(ELFSection section)
	{
		switch (section.mType)
		{
		case ELF.SHT_NULL, ELF.SHT_SYMTAB: return false;
		case ELF.SHT_STRTAB, ELF.SHT_REL, ELF.SHT_RELA: return (section.mFlags & ELF.SHF_ALLOC) != 0;
		default: return true;
		}
	}

	static Result<uint64, StringView> CommonSize(ELFObjectFile object)
	{
		uint64 total = 0;
		for (uint32 i = 1; i < object.SymbolCount(object.mSymtab); i++)
		{
			let symbol = Try!(object.GetSymbol(object.mSymtab.Value, i));
			if (Try!(object.Flags(object.mSymtab.Value, symbol)).HasFlag(.Common))
				total &+= symbol.mSize;
		}
		return total;
	}

	static Result<void, StringView> PrintSysV(ELFObjectFile object)
	{
		let stream = sCommand.mOut;
		uint64 total = 0;
		int nameWidth = 7, sizeWidth = 4, addressWidth = 4;
		let sections = Try!(object.mELF.Sections());
		for (let section in sections)
		{
			if (!IsConsidered(section))
				continue;
			total &+= section.mSize;
			nameWidth = Math.Max(nameWidth, Try!(object.mELF.SectionName(section)).Length);
			sizeWidth = Math.Max(sizeWidth, NumberLength(section.mSize));
			addressWidth = Math.Max(addressWidth, NumberLength(section.mAddr));
		}
		nameWidth += 2;
		sizeWidth += 2;
		addressWidth += 2;
		stream.Left("section", nameWidth).Write(' ').Right("size", sizeWidth).Write(' ').Right("addr", addressWidth).Write('\n');
		void Row(StringView name, uint64 size, uint64 address)
		{
			stream.Left(name, nameWidth).Write(' ');
			Number(size, sizeWidth);
			stream.Write(' ');
			Number(address, addressWidth);
			stream.Write('\n');
		}
		for (let section in sections)
		{
			if (IsConsidered(section))
				Row(Try!(object.mELF.SectionName(section)), section.mSize, section.mAddr);
		}
		if (sWantsCommon)
		{
			let size = Try!(CommonSize(object));
			total &+= size;
			Row("*COM*", size, 0);
		}
		stream.Left("Total", nameWidth).Write(' ');
		Number(total, sizeWidth);
		stream.Write("\n\n\n");
		return .Ok;
	}

	static void PrintBerkeleyRow(uint64 text, uint64 data, uint64 bss, uint64 total)
	{
		let stream = sCommand.mOut;
		uint64[3] numbers = .(text, data, bss);
		for (let number in numbers)
		{
			Number(number, 7);
			stream.Write('\t');
		}
		let digits = scope String();
		if (sRadix == "8")
			AppendOctal(total, digits, false);
		else
			OutStream.AppendDec(digits, total);
		stream.Right(digits, 7).Write('\t');
		digits.Clear();
		OutStream.AppendHex(digits, total);
		stream.Right(digits, 7).Write('\t');
	}

	static Result<void, StringView> PrintBerkeley(ELFObjectFile object)
	{
		uint64 text = 0, data = 0, bss = 0;
		if (object.mELF.Sections() case .Ok(let sections))
		{
			for (let section in sections)
			{
				if (ELFObjectFile.IsBerkeleyText(section))
					text &+= section.mSize;
				else if (ELFObjectFile.IsBerkeleyData(section))
					data &+= section.mSize;
				else if (ELFObjectFile.IsBSS(section))
					bss &+= section.mSize;
			}
		}
		if (sWantsCommon)
			bss &+= Try!(CommonSize(object));
		let total = text &+ data &+ bss;
		if (sWantsTotals)
		{
			sText &+= text;
			sData &+= data;
			sBSS &+= bss;
			sTotal &+= total;
		}
		if (!sHasHeader)
			sCommand.mOut.Write("   text\t   data\t    bss\t    ").Write((sRadix == "8") ? "oct" : "dec").Write("\t    hex\tfilename\n");
		sHasHeader = true;
		PrintBerkeleyRow(text, data, bss, total);
		return .Ok;
	}

	static void PrintSizes(ELFObjectFile object)
	{
		if (((sFormat == "sysv") ? PrintSysV(object) : PrintBerkeley(object)) case .Err(let error))
			Error(object.mName, error);
	}

	static void DumpFile(StringView path)
	{
		let stream = sCommand.mOut;
		let file = (path == "-") ? "<stdin>" : path;
		let error = scope String();
		let arena = scope TextArena();
		Span<uint8> data;
		switch (CommandLine.ReadFile(path, arena))
		{
		case .Err(let reason):
			Error(path, reason);
			return;
		case .Ok(out data):
		}
		let binary = Binary.Create(data, file, error);
		if (binary == null)
		{
			Error(path, error);
			return;
		}
		defer delete binary;
		let archive = binary.mArchive;
		if (archive == null)
		{
			let object = binary.mObject;
			if (sFormat == "sysv")
				stream.Write(object.mName).Write("  :\n");
			PrintSizes(object);
			if (sFormat == "darwin")
				stream.Write(object.mName).Write('\n');
			else if (sFormat == "berkeley")
				stream.Write(object.mName).Write('\n');
			return;
		}
		let result = archive.ForEachObject(scope (object) =>
			{
				if (sFormat == "sysv")
					stream.Write(object.mName).Write("   (ex ").Write(file).Write("):\n");
				PrintSizes(object);
				if (sFormat != "sysv")
					stream.Write(object.mName).Write(" (ex ").Write(file).Write(")\n");
				return true;
			}, scope (child, reason) =>
			{
				sHasFailed = true;
				let name = (archive.Name(child) case .Ok(let found)) ? found : "???";
				sCommand.Error(scope String()..Append("'", file, "'(", name, "): ", reason, "\n"));
			});
		if (result case .Err(let reason))
			Error(file, reason);
	}

	public static int Main(String[] args)
	{
		sCommand = scope .(cOptions);
		sCommand.Parse(args);
		if (sCommand.Has("help"))
		{
			sCommand.PrintHelp("LLVM object size dumper", " [options] <input object files>", cOptions);
			return 0;
		}
		sWantsCommon = sCommand.Has("common");
		sWantsTotals = sCommand.Has("totals");
		for (let arg in sCommand.mArgs)
		{
			switch (arg.name)
			{
			case "format": sFormat = arg.value;
			case "A": sFormat = "sysv";
			case "B": sFormat = "berkeley";
			case "m": sFormat = "darwin";
			case "radix": sRadix = arg.value;
			case "d": sRadix = "10";
			case "o": sRadix = "8";
			case "x": sRadix = "16";
			}
		}
		if ((sFormat != "berkeley") && (sFormat != "darwin") && (sFormat != "sysv"))
		{
			Error("", "--format value should be one of: 'berkeley', 'darwin', 'sysv'", false);
			sFormat = "berkeley";
		}
		if ((sRadix != "8") && (sRadix != "10") && (sRadix != "16"))
		{
			Error("", "--radix value should be one of: 8, 10, 16 ", false);
			sRadix = "10";
		}
		if (sCommand.mInputs.IsEmpty)
			sCommand.mInputs.Add("a.out");
		for (let input in sCommand.mInputs)
			DumpFile(input);
		if (sWantsTotals && (sFormat == "berkeley"))
		{
			PrintBerkeleyRow(sText, sData, sBSS, sTotal);
			sCommand.mOut.Write("(TOTALS)\n");
		}
		sCommand.mOut.Flush();
		return sHasFailed ? 1 : 0;
	}
}
