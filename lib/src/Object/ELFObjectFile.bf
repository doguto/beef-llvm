// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Object/ELFObjectFile.h and parts of llvm/lib/Object/ObjectFile.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.Object;

/// An ELF file as the tools see any object file: symbols with format independent flags, names, contents.
class ELFObjectFile
{
	[AllowDuplicates]
	public enum SymbolFlags : uint32
	{
		None = 0,
		Undefined = 1 << 0,
		Global = 1 << 1,
		Weak = 1 << 2,
		Absolute = 1 << 3,
		Common = 1 << 4,
		Indirect = 1 << 5,
		Exported = 1 << 6,
		/// Not a symbol of the program: the names of files and sections, mapping symbols.
		FormatSpecific = 1 << 7,
		Thumb = 1 << 8,
		Hidden = 1 << 9
	}

	public readonly ELFFile mELF ~ delete _;
	public readonly StringView mName;
	public ELFSection? mDynSym, mSymtab, mShndx;

	/// Takes the file; refers to the name.
	public this(ELFFile elf, StringView name)
	{
		mELF = elf;
		mName = name;
	}

	/// Without InitContent, only what does not need the section headers works. A failure appends to error.
	public static ELFObjectFile Create(Span<uint8> data, StringView name, String error)
	{
		// Archives can have members at odd offsets; like the upstream reader, this one rejects them.
		if (((int)(void*)data.Ptr & 1) != 0)
		{
			error.Append("Insufficient alignment");
			return null;
		}
		let elf = ELFFile.Create(data, error);
		return (elf == null) ? null : new .(elf, name);
	}

	public Result<void, StringView> InitContent()
	{
		for (let section in Try!(mELF.Sections()))
		{
			switch (section.mType)
			{
			case ELF.SHT_DYNSYM:
				if (mDynSym == null)
					mDynSym = section;
			case ELF.SHT_SYMTAB:
				if (mSymtab == null)
					mSymtab = section;
			case ELF.SHT_SYMTAB_SHNDX:
				if (mShndx == null)
					mShndx = section;
			default:
			}
		}
		return .Ok;
	}

	public int BytesInAddress => mELF.WordSize;
	public uint32 Machine => mELF.mHeader.mMachine;
	public bool IsRelocatable => mELF.mHeader.mType == ELF.ET_REL;

	public StringView FormatName
	{
		get
		{
			let isLE = mELF.mIsLE;
			if (!mELF.mIs64)
			{
				switch (Machine)
				{
				case ELF.EM_68K: return "elf32-m68k";
				case ELF.EM_386: return "elf32-i386";
				case ELF.EM_IAMCU: return "elf32-iamcu";
				case ELF.EM_X86_64: return "elf32-x86-64";
				case ELF.EM_ARM: return isLE ? "elf32-littlearm" : "elf32-bigarm";
				case ELF.EM_AVR: return "elf32-avr";
				case ELF.EM_HEXAGON: return "elf32-hexagon";
				case ELF.EM_LANAI: return "elf32-lanai";
				case ELF.EM_MIPS: return "elf32-mips";
				case ELF.EM_MSP430: return "elf32-msp430";
				case ELF.EM_PPC: return isLE ? "elf32-powerpcle" : "elf32-powerpc";
				case ELF.EM_RISCV: return isLE ? "elf32-littleriscv" : "elf32-bigriscv";
				case ELF.EM_CSKY: return "elf32-csky";
				case ELF.EM_SPARC, ELF.EM_SPARC32PLUS: return "elf32-sparc";
				case ELF.EM_AMDGPU: return "elf32-amdgpu";
				case ELF.EM_LOONGARCH: return "elf32-loongarch";
				case ELF.EM_XTENSA: return "elf32-xtensa";
				default: return "elf32-unknown";
				}
			}
			switch (Machine)
			{
			case ELF.EM_386: return "elf64-i386";
			case ELF.EM_X86_64: return "elf64-x86-64";
			case ELF.EM_AARCH64: return isLE ? "elf64-littleaarch64" : "elf64-bigaarch64";
			case ELF.EM_PPC64: return isLE ? "elf64-powerpcle" : "elf64-powerpc";
			case ELF.EM_RISCV: return isLE ? "elf64-littleriscv" : "elf64-bigriscv";
			case ELF.EM_S390: return "elf64-s390";
			case ELF.EM_SPARCV9: return "elf64-sparc";
			case ELF.EM_MIPS: return "elf64-mips";
			case ELF.EM_AMDGPU: return "elf64-amdgpu";
			case ELF.EM_BPF: return "elf64-bpf";
			case ELF.EM_VE: return "elf64-ve";
			case ELF.EM_LOONGARCH: return "elf64-loongarch";
			default: return "elf64-unknown";
			}
		}
	}

	/// The name of the architecture as in a target triple.
	public StringView ArchName
	{
		get
		{
			let is64 = mELF.mIs64;
			let isLE = mELF.mIsLE;
			switch (Machine)
			{
			case ELF.EM_68K: return "m68k";
			case ELF.EM_386, ELF.EM_IAMCU: return "i386";
			case ELF.EM_X86_64: return "x86_64";
			case ELF.EM_AARCH64: return isLE ? "aarch64" : "aarch64_be";
			case ELF.EM_ARM: return "arm";
			case ELF.EM_AVR: return "avr";
			case ELF.EM_HEXAGON: return "hexagon";
			case ELF.EM_LANAI: return "lanai";
			case ELF.EM_MIPS: return is64 ? (isLE ? "mips64el" : "mips64") : (isLE ? "mipsel" : "mips");
			case ELF.EM_MSP430: return "msp430";
			case ELF.EM_PPC: return isLE ? "powerpcle" : "powerpc";
			case ELF.EM_PPC64: return isLE ? "powerpc64le" : "powerpc64";
			case ELF.EM_RISCV: return is64 ? (isLE ? "riscv64" : "riscv64be") : (isLE ? "riscv32" : "riscv32be");
			case ELF.EM_S390: return "s390x";
			case ELF.EM_SPARC, ELF.EM_SPARC32PLUS: return isLE ? "sparcel" : "sparc";
			case ELF.EM_SPARCV9: return "sparcv9";
			case ELF.EM_AMDGPU:
				let mach = mELF.mHeader.mFlags & ELF.EF_AMDGPU_MACH;
				if (isLE && (mach >= ELF.EF_AMDGPU_MACH_R600_FIRST) && (mach <= ELF.EF_AMDGPU_MACH_R600_LAST))
					return "r600";
				if (isLE && (mach >= ELF.EF_AMDGPU_MACH_AMDGCN_FIRST) && (mach <= ELF.EF_AMDGPU_MACH_AMDGCN_LAST))
					return "amdgcn";
				return "unknown";
			case ELF.EM_CUDA: return is64 ? "nvptx64" : "nvptx";
			case ELF.EM_BPF: return isLE ? "bpfel" : "bpfeb";
			case ELF.EM_VE: return "ve";
			case ELF.EM_CSKY: return "csky";
			case ELF.EM_LOONGARCH: return is64 ? "loongarch64" : "loongarch32";
			case ELF.EM_XTENSA: return "xtensa";
			default: return "unknown";
			}
		}
	}

	// Sections.

	/// Nothing for sections without contents in the file.
	public Result<Span<uint8>, StringView> SectionContents(ELFSection section)
	{
		if (section.mType == ELF.SHT_NOBITS)
			return Span<uint8>();
		if ((section.mOffset &+ section.mSize < section.mOffset) || (section.mOffset &+ section.mSize > mELF.Size))
			return .Err("The end of the file was unexpectedly encountered");
		return mELF.mData.Slice((int)section.mOffset, (int)section.mSize);
	}

	public static bool IsText(ELFSection section) => (section.mFlags & ELF.SHF_EXECINSTR) != 0;
	public static bool IsData(ELFSection section) => ((section.mFlags & ELF.SHF_ALLOC) != 0) && ((section.mFlags & ELF.SHF_EXECINSTR) == 0) && (section.mType != ELF.SHT_NOBITS);
	public static bool IsBSS(ELFSection section) => ((section.mFlags & ELF.SHF_ALLOC) != 0) && (section.mType == ELF.SHT_NOBITS);
	public static bool IsBerkeleyText(ELFSection section) => ((section.mFlags & ELF.SHF_ALLOC) != 0) && (((section.mFlags & ELF.SHF_EXECINSTR) != 0) || ((section.mFlags & ELF.SHF_WRITE) == 0));
	public static bool IsBerkeleyData(ELFSection section) => !IsBerkeleyText(section) && (section.mType != ELF.SHT_NOBITS) && ((section.mFlags & ELF.SHF_ALLOC) != 0);

	public bool IsDebugSection(ELFSection section)
	{
		if (!(mELF.SectionName(section) case .Ok(let name)))
			return false;
		return name.StartsWith(".debug") || name.StartsWith(".zdebug") || (name == ".gdb_index");
	}

	// Relocations.

	/// The section that the relocations of a section are for, if it has any.
	public Result<ELFSection?, StringView> RelocatedSection(ELFSection section)
	{
		if (!section.IsRelocations)
			return (ELFSection?)null;
		return (ELFSection?)Try!(mELF.GetSection(section.mInfo));
	}

	public bool HasRelocations(ELFSection section) => section.IsRelocations && ((section.mType == ELF.SHT_CREL) || (section.mEntSize == 0) || (section.mSize >= section.mEntSize));

	/// The relocations of any section; those without any have none.
	public Result<void, StringView> SectionRelocations(ELFSection section, List<ELFReloc> relocs)
	{
		if (!section.IsRelocations)
			return .Ok;
		if (section.mType == ELF.SHT_CREL)
			return mELF.DecodeCrel(Try!(SectionContents(section)), relocs, let hasAddend);
		if (section.mEntSize == 0)
			return .Err(mELF.Text("{} has invalid sh_entsize: 0", mELF.Describe(section)));
		Try!(mELF.GetSection(section.mLink));
		let hasAddend = section.mType == ELF.SHT_RELA;
		for (uint64 i < section.mSize / section.mEntSize)
			relocs.Add(mELF.DecodeReloc(Try!(mELF.GetEntry(section, (.)i, hasAddend ? mELF.RelaSize : mELF.RelSize)), hasAddend));
		return .Ok;
	}

	/// The sections with relocations that the dynamic section refers to.
	public Result<void, StringView> DynamicRelocationSections(List<ELFSection> found)
	{
		let addresses = scope HashSet<uint64>();
		let sections = Try!(mELF.Sections());
		for (let section in sections)
		{
			if (section.mType != ELF.SHT_DYNAMIC)
				continue;
			for (var place = section.mOffset; (place <= mELF.Size) && (mELF.Size - place >= (.)mELF.DynSize); place += (.)mELF.DynSize)
			{
				let entry = mELF.DecodeDyn(place);
				if (entry.mTag == ELF.DT_NULL)
					break;
				if ((entry.mTag == ELF.DT_REL) || (entry.mTag == ELF.DT_RELA) || (entry.mTag == ELF.DT_JMPREL))
					addresses.Add(entry.mValue);
			}
		}
		for (let section in sections)
		{
			if (addresses.Contains(section.mAddr))
				found.Add(section);
		}
		return .Ok;
	}

	/// What a relocation adds up, as objdump shows it.
	public Result<void, StringView> RelocationValue(ELFSection section, ELFReloc reloc, String strBuffer)
	{
		// The upstream code does not look at the order of the fields of little endian mips64 here.
		let hasSymbol = (section.mType == ELF.SHT_CREL) ? (reloc.mSymbol != 0) : ((reloc.mInfo >> (mELF.mIs64 ? 32 : 8)) != 0);
		if (!section.IsRelocations)
			return .Err(FileMagic.cParseFailed);
		if (!hasSymbol)
			strBuffer.Append("*ABS*");
		else
		{
			ELFSection table;
			ELFSymbol symbol;
			if (reloc.mSymbol != 0)
			{
				// Tables that are damaged only matter once there is a symbol to be taken from them.
				symbol = Try!(mELF.GetSymbolEntry(table = Try!(mELF.GetSection(section.mLink)), reloc.mSymbol));
			}
			else
			{
				table = (mSymtab != null) ? mSymtab.Value : Try!(mELF.GetSection(0));
				symbol = Try!(mELF.GetSymbolEntry(table, SymbolCount(mSymtab)));
			}
			if (symbol.Type == ELF.STT_SECTION)
			{
				let target = Try!(SymbolSection(table, symbol));
				if (target == null)
					return .Err("a relocation refers to a section symbol without a section");
				strBuffer.Append(Try!(mELF.SectionName(target.Value)));
			}
			else
				strBuffer.Append(Try!(SymbolName(table, symbol)));
		}
		if (reloc.mHasAddend && (reloc.mAddend != 0))
		{
			strBuffer.Append((reloc.mAddend < 0) ? "-0x" : "+0x");
			OutStream.AppendHex(strBuffer, (reloc.mAddend < 0) ? (0UL &- (uint64)reloc.mAddend) : (uint64)reloc.mAddend);
		}
		return .Ok;
	}

	// Symbols, each along with the table it is in.

	/// As GNU nm names the types.
	public static StringView SymbolTypeName(uint8 type)
	{
		StringView[16] names = .("NOTYPE", "OBJECT", "FUNC", "SECTION", "FILE", "COMMON", "TLS", "<unknown>: 7", "<unknown>: 8", "<unknown>: 9", "IFUNC", "<OS specific>: 11",
			"<OS specific>: 12", "<processor specific>: 13", "<processor specific>: 14", "<processor specific>: 15");
		return names[type & 15];
	}

	/// The number of symbols of a table, including the empty one at the start. Cut to 32 bits, as in the upstream code.
	public uint32 SymbolCount(ELFSection? table) => (table == null) ? 0 : (uint32)(table.Value.mSize / (uint64)mELF.SymbolSize);

	public Result<ELFSymbol, StringView> GetSymbol(ELFSection table, uint32 index) => mELF.GetSymbolEntry(table, index);

	/// The section a symbol is in, if any.
	public Result<ELFSection?, StringView> SymbolSection(ELFSection table, ELFSymbol symbol)
	{
		ELFWords shndx = default;
		if (mShndx != null)
			shndx = Try!(mELF.SHNDXTable(mShndx.Value));
		return mELF.SectionOf(symbol, shndx);
	}

	/// Symbols of sections without a name of their own have the one of the section.
	public Result<StringView, StringView> SymbolName(ELFSection table, ELFSymbol symbol)
	{
		let strings = Try!(mELF.StringTable(Try!(mELF.GetSection(table.mLink))));
		let name = mELF.SymbolName(symbol, strings);
		if (name case .Ok(let text))
		{
			if (!text.IsEmpty)
				return text;
		}
		if (symbol.Type == ELF.STT_SECTION)
		{
			let section = Try!(SymbolSection(table, symbol));
			// The upstream code takes the header after the last one for a symbol without a section.
			if (section == null)
				return StringView("");
			return mELF.SectionName(section.Value);
		}
		return name;
	}

	public Result<SymbolFlags, StringView> Flags(ELFSection table, ELFSymbol symbol)
	{
		SymbolFlags flags = .None;
		if (symbol.Binding != ELF.STB_LOCAL)
			flags |= .Global;
		if (symbol.Binding == ELF.STB_WEAK)
			flags |= .Weak;
		if (symbol.mShndx == ELF.SHN_ABS)
			flags |= .Absolute;
		if ((symbol.Type == ELF.STT_FILE) || (symbol.Type == ELF.STT_SECTION))
			flags |= .FormatSpecific;
		if (mSymtab != null)
			Try!(mELF.Symbols(mSymtab));
		if (mDynSym != null)
			Try!(mELF.Symbols(mDynSym));
		if (symbol.mIndex == 0)
			flags |= .FormatSpecific;

		switch (Machine)
		{
		case ELF.EM_AARCH64, ELF.EM_ARM, ELF.EM_CSKY, ELF.EM_RISCV:
			if (SymbolName(table, symbol) case .Ok(let name))
			{
				bool isMapping = name.StartsWith("$d");
				switch (Machine)
				{
				case ELF.EM_AARCH64: isMapping |= name.StartsWith("$x");
				case ELF.EM_ARM: isMapping |= name.IsEmpty || name.StartsWith("$t") || name.StartsWith("$a");
				case ELF.EM_CSKY: isMapping |= name.StartsWith("$t");
				default: isMapping |= (name == ".L0 ") || name.StartsWith("$x");
				}
				if (isMapping)
					flags |= .FormatSpecific;
			}
			if ((Machine == ELF.EM_ARM) && (symbol.Type == ELF.STT_FUNC) && ((symbol.mValue & 1) == 1))
				flags |= .Thumb;
		default:
		}

		if (symbol.IsUndefined)
			flags |= .Undefined;
		if (symbol.IsCommon)
			flags |= .Common;
		if (symbol.IsExported)
			flags |= .Exported;
		if (symbol.Type == ELF.STT_GNU_IFUNC)
			flags |= .Indirect;
		if (symbol.Visibility == ELF.STV_HIDDEN)
			flags |= .Hidden;
		return flags;
	}

	/// The value; the size for common symbols.
	public Result<uint64, StringView> SymbolValue(ELFSection table, ELFSymbol symbol)
	{
		let flags = Try!(Flags(table, symbol));
		if (flags.HasFlag(.Undefined))
			return 0;
		if (flags.HasFlag(.Common))
			return symbol.mSize;
		if ((symbol.mShndx != ELF.SHN_ABS) && ((Machine == ELF.EM_ARM) || (Machine == ELF.EM_MIPS)) && (symbol.Type == ELF.STT_FUNC))
			return symbol.mValue & ~1UL;
		return symbol.mValue;
	}

	public Result<uint64, StringView> SymbolAddress(ELFSection table, ELFSymbol symbol)
	{
		let value = Try!(SymbolValue(table, symbol));
		if ((symbol.mShndx == ELF.SHN_COMMON) || (symbol.mShndx == ELF.SHN_UNDEF) || (symbol.mShndx == ELF.SHN_ABS) || !IsRelocatable)
			return value;
		let section = Try!(SymbolSection(table, symbol));
		return (section == null) ? value : (value &+ section.Value.mAddr);
	}

	/// The versions of the dynamic symbols after the empty one. No entries if the file has none.
	public Result<void, StringView> ReadDynsymVersions(List<(StringView name, bool isVerDef)> versions)
	{
		ELFSection? verSym = null;
		ELFSection? verNeed = null;
		ELFSection? verDef = null;
		for (let section in Try!(mELF.Sections()))
		{
			switch (section.mType)
			{
			case ELF.SHT_GNU_versym: verSym = section;
			case ELF.SHT_GNU_verdef: verDef = section;
			case ELF.SHT_GNU_verneed: verNeed = section;
			default:
			}
		}
		if (verSym == null)
			return .Ok;
		let map = scope List<ELFVersionEntry>();
		Try!(mELF.LoadVersionMap(verNeed, verDef, map));
		let count = SymbolCount(mDynSym);
		for (uint32 i = 1; i < count; i++)
		{
			let entry = mELF.GetEntry(verSym.Value, i, 2);
			if (entry case .Err(let error))
				return .Err(mELF.Text("unable to read an entry with index {} from {}: {}", i, mELF.Describe(verSym.Value), error));
			var offset = entry.Value;
			let index = mELF.Data.U16(ref offset);
			uint32 flags = 0;
			switch (GetSymbol(mDynSym.Value, i))
			{
			case .Err(let reason): return .Err(mELF.Text("unable to read flags for symbol with index {}: {}", i, reason));
			case .Ok(let symbol): flags = symbol.IsUndefined ? 1 : 0;
			}
			switch (mELF.SymbolVersionByIndex(index, map, flags != 0, let isDefault))
			{
			case .Err(let reason): return .Err(mELF.Text("unable to get a version for entry {} of {}: {}", i, mELF.Describe(verSym.Value), reason));
			case .Ok(let name): versions.Add((name, isDefault));
			}
		}
		return .Ok;
	}
}
