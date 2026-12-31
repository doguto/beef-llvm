// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/tools/llvm-readobj/{ELFDumper,ObjDumper}.cpp: what both output styles share
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Object;
using BeefLLVM.Support;

namespace blreadobj;

/// A table that the dynamic section describes, or that a section header does.
struct DynRegion
{
	/// The place in the file, if it is known.
	public uint64 mOffset;
	public bool mIsPresent;
	public uint64 mSize, mEntSize;
	/// What messages call the table and its sizes.
	public StringView mContext;
	public StringView mSizeName = "size";
	public StringView mEntSizeName = "entry size";

	public this()
	{
		mOffset = 0;
		mIsPresent = false;
		mSize = 0;
		mEntSize = 0;
		mContext = "";
	}
}

/// The name of a relocation's symbol and the symbol, if there is one.
typealias RelSymbol = (ELFSymbol? symbol, StringView name);

class GroupSection
{
	public StringView mName, mSignature;
	public uint32 mShName, mIndex, mLink, mInfo, mType;
	public List<(StringView name, uint32 index)> mMembers = new .() ~ delete _;

	public StringView TypeName => ((mType & ELF.GRP_COMDAT) != 0) ? "COMDAT" : "(unknown)";
}

enum Mapping { case Default, Yes, No; }

abstract class ELFDumper
{
	public static readonly EnumEntry[?] cElfSymbolTypes = .(
		.("None", "NOTYPE", ELF.STT_NOTYPE),
		.("Object", "OBJECT", ELF.STT_OBJECT),
		.("Function", "FUNC", ELF.STT_FUNC),
		.("Section", "SECTION", ELF.STT_SECTION),
		.("File", "FILE", ELF.STT_FILE),
		.("Common", "COMMON", ELF.STT_COMMON),
		.("TLS", "TLS", ELF.STT_TLS),
		.("Unknown", "<unknown>: 7", 7),
		.("Unknown", "<unknown>: 8", 8),
		.("Unknown", "<unknown>: 9", 9),
		.("GNU_IFunc", "IFUNC", ELF.STT_GNU_IFUNC),
		.("OS Specific", "<OS specific>: 11", 11),
		.("OS Specific", "<OS specific>: 12", 12),
		.("Proc Specific", "<processor specific>: 13", 13),
		.("Proc Specific", "<processor specific>: 14", 14),
		.("Proc Specific", "<processor specific>: 15", 15));

	protected CommandLine mCommand;
	protected ELFObjectFile mObject;
	protected ELFFile mELF;
	protected ScopedPrinter W;
	protected OutStream OS;
	protected bool mIsGNU;
	HashSet<StringView> mWarnings = new .() ~ delete _;
	protected ELFFile.WarningHandler mWarn = new => Warn ~ delete _;

	protected DynRegion mDynRel = .(), mDynRela = .(), mDynCrel = .(), mDynRelr = .(), mDynPLTRel = .(), mDynSymShndx = .(), mDynamicTable = .();
	protected DynRegion? mDynSym;
	protected List<ELFDyn> mDynamic = new .() ~ delete _;
	/// The pointer is null without a table.
	protected StringView mDynamicStrings;
	protected uint64? mHashTable, mGnuHashTable;
	protected ELFSection? mSymtabSection, mDynsymSection, mAddrsigSection;
	protected ELFSection? mVersymSection, mVerneedSection, mVerdefSection;
	Dictionary<uint32, ELFWords> mShndxTables = new .() ~ delete _;
	uint64? mSONameOffset;
	Dictionary<uint64, List<uint32>> mAddressToSymbols ~ if (_ != null) DeleteDictionaryAndValues!(_);
	List<ELFVersionEntry> mVersionMap = new .() ~ delete _;
	StringView mRISCVVendorSymbol = "";
	uint64 mRISCVVendorOffset;

	protected uint32 Machine => mELF.mHeader.mMachine;
	protected Span<ELFSection> Sections => Unwrap(mELF.Sections());
	protected StringView Text(StringView format, params Span<Object> args) => mELF.mText.Format(format, params args);
	protected StringView Describe(ELFSection section) => mELF.Describe(section);
	protected int AddressDigits => mELF.mIs64 ? 16 : 8;

	// Messages.

	/// Each message appears once per file.
	public void Warn(StringView message)
	{
		if (mWarnings.Contains(message))
			return;
		mWarnings.Add(mELF.mText.Own(message));
		ReportWarning(message);
	}

	protected void Warn(StringView format, params Span<Object> args) => Warn(Text(format, params args));
	protected void ReportWarning(StringView message) => mCommand.Warning(scope String()..Append("'", (mObject.mName == "-") ? "<stdin>" : mObject.mName, "': ", message));

	[NoReturn]
	protected void Fail(StringView message) => mCommand.Fail(scope String()..Append("'", (mObject.mName == "-") ? "<stdin>" : mObject.mName, "': ", message));

	protected T Unwrap<T>(Result<T, StringView> result)
	{
		if (result case .Err(let error))
			Fail(error);
		return result.Value;
	}

	// Setup.

	public this(CommandLine command, ScopedPrinter writer, ELFObjectFile object, bool isGNU)
	{
		mCommand = command;
		mObject = object;
		mELF = object.mELF;
		W = writer;
		OS = writer.mOut;
		mIsGNU = isGNU;
	}

	/// Finds the tables that the section headers and the dynamic section name.
	public void Load()
	{
		let sections = Sections;
		for (let section in sections)
		{
			switch (section.mType)
			{
			case ELF.SHT_SYMTAB:
				if (mSymtabSection == null)
					mSymtabSection = section;
			case ELF.SHT_DYNSYM:
				if (mDynsymSection == null)
					mDynsymSection = section;
				if (mDynSym != null)
					break;
				switch (MakeRegion(section.mOffset, section.mSize, section.mEntSize))
				{
				case .Err(let error): Warn("unable to read dynamic symbols from {}: {}", Describe(section), error);
				case .Ok(var region):
					region.mContext = Describe(section);
					mDynSym = region;
					switch (mELF.StringTableForSymtab(section))
					{
					case .Ok(let strings): mDynamicStrings = strings;
					case .Err(let error): Warn("unable to get the string table for the {}: {}", Describe(section), error);
					}
				}
			case ELF.SHT_SYMTAB_SHNDX:
				let symtab = section.mLink;
				if (symtab >= sections.Length)
				{
					Warn("unable to get the associated symbol table for {}: sh_link ({}) is greater than or equal to the total number of sections ({})", Describe(section), symtab, sections.Length);
					break;
				}
				switch (mELF.SHNDXTable(section))
				{
				case .Ok(let words):
					if (!mShndxTables.TryAdd(symtab, words))
						Warn("multiple SHT_SYMTAB_SHNDX sections are linked to {}", Describe(section));
				case .Err(let error): Warn(error);
				}
			case ELF.SHT_GNU_versym:
				if (mVersymSection == null)
					mVersymSection = section;
			case ELF.SHT_GNU_verdef:
				if (mVerdefSection == null)
					mVerdefSection = section;
			case ELF.SHT_GNU_verneed:
				if (mVerneedSection == null)
					mVerneedSection = section;
			case ELF.SHT_LLVM_ADDRSIG:
				if (mAddrsigSection == null)
					mAddrsigSection = section;
			default:
			}
		}
		LoadDynamicTable();
	}

	Result<DynRegion, StringView> MakeRegion(uint64 offset, uint64 size, uint64 entSize)
	{
		if ((offset &+ size < offset) || (offset &+ size > mELF.Size))
			return .Err(Text("offset (0x{0:x}) + size (0x{1:x}) is greater than the file size (0x{2:x})", offset, size, mELF.Size));
		var region = DynRegion();
		region.mOffset = offset;
		region.mIsPresent = true;
		region.mSize = size;
		region.mEntSize = entSize;
		return region;
	}

	/// The number of entries of a table. Zero with a warning if its sizes are wrong.
	protected uint64 EntryCount(DynRegion region, int itemSize)
	{
		if (!region.mIsPresent)
			return 0;
		if (region.mSize > mELF.Size - region.mOffset)
		{
			Warn("unable to read data at 0x{0:x} of size 0x{1:x} ({2}): it goes past the end of the file of size 0x{3:x}", region.mOffset, region.mSize, region.mSizeName, mELF.Size);
			return 0;
		}
		if ((region.mEntSize == (uint64)itemSize) && (region.mSize % region.mEntSize == 0))
			return region.mSize / region.mEntSize;
		let message = scope String();
		if (!region.mContext.IsEmpty)
			message.Append(region.mContext, " has ");
		message.AppendF("invalid {} (0x{1:x})", region.mSizeName, region.mSize);
		if (!region.mEntSizeName.IsEmpty)
			message.AppendF(" or {} (0x{1:x})", region.mEntSizeName, region.mEntSize);
		Warn(message);
		return 0;
	}

	protected ELFSymbols DynamicSymbols
	{
		get
		{
			if (mDynSym == null)
				return .(mELF, 0, 0);
			return .(mELF, mDynSym.Value.mOffset, EntryCount(mDynSym.Value, mELF.SymbolSize));
		}
	}

	/// The section indices of dynamic symbols. How many there are is not known.
	protected ELFWords DynamicShndx => mDynSymShndx.mIsPresent ? ELFWords.Open(mELF, mDynSymShndx.mOffset) : default;

	protected ELFWords ShndxOf(ELFSection? symtab)
	{
		if ((symtab != null) && mShndxTables.TryGetValue(symtab.Value.mIndex, let words))
			return words;
		return default;
	}

	void LoadDynamicTable()
	{
		ELFSegment? segment = null;
		switch (mELF.Segments())
		{
		case .Ok(let segments):
			for (let candidate in segments)
			{
				if (candidate.mType == ELF.PT_DYNAMIC)
				{
					segment = candidate;
					break;
				}
			}
		case .Err(let error): Warn("unable to read program headers to locate the PT_DYNAMIC segment: {}", error);
		}
		ELFSection? section = null;
		for (let candidate in Sections)
		{
			if (candidate.mType == ELF.SHT_DYNAMIC)
			{
				section = candidate;
				break;
			}
		}
		if (segment != null)
		{
			let s = segment.Value;
			let end = mELF.Wrap(s.mOffset &+ s.mFileSize);
			if ((end > mELF.Size) || (end < s.mOffset))
			{
				Warn("PT_DYNAMIC segment offset (0x{0:x}) + file size (0x{1:x}) exceeds the size of the file (0x{2:x})", s.mOffset, s.mFileSize, mELF.Size);
				segment = null;
			}
			else if (section != null)
			{
				let t = section.Value;
				if ((mELF.Wrap(t.mAddr &+ t.mSize) > mELF.Wrap(s.mVAddr &+ s.mMemSize)) || (t.mAddr < s.mVAddr))
					Warn("{} is not contained within the PT_DYNAMIC segment", Describe(t));
				if (t.mAddr != s.mVAddr)
					Warn("{} is not at the start of PT_DYNAMIC segment", Describe(t));
			}
		}
		if ((segment == null) && (section == null))
			return;

		DynRegion fromSegment = .(), fromSection = .();
		bool isSegmentValid = false, isSectionValid = false;
		if (segment != null)
		{
			fromSegment = MakeRegion(segment.Value.mOffset, segment.Value.mFileSize, (.)mELF.DynSize).Value;
			fromSegment.mSizeName = "PT_DYNAMIC size";
			fromSegment.mEntSizeName = "";
			isSegmentValid = EntryCount(fromSegment, mELF.DynSize) != 0;
		}
		if (section != null)
		{
			switch (MakeRegion(section.Value.mOffset, section.Value.mSize, (.)mELF.DynSize))
			{
			case .Ok(out fromSection):
				fromSection.mContext = Describe(section.Value);
				fromSection.mEntSizeName = "";
				isSectionValid = EntryCount(fromSection, mELF.DynSize) != 0;
			case .Err(let error): Warn("unable to read the dynamic table from {}: {}", Describe(section.Value), error);
			}
		}
		if ((segment != null) && (section != null))
		{
			if ((fromSegment.mOffset != fromSection.mOffset) || !fromSection.mIsPresent)
				Warn("SHT_DYNAMIC section header and PT_DYNAMIC program header disagree about the location of the dynamic table");
			if (isSegmentValid != isSectionValid)
				Warn(isSegmentValid ? "SHT_DYNAMIC dynamic table is invalid: PT_DYNAMIC will be used" : "PT_DYNAMIC dynamic table is invalid: SHT_DYNAMIC will be used");
		}
		if (!isSegmentValid && !isSectionValid)
		{
			Warn("no valid dynamic table was found");
			return;
		}
		mDynamicTable = isSegmentValid ? fromSegment : fromSection;
		let count = EntryCount(mDynamicTable, mELF.DynSize);
		for (uint64 i < count)
		{
			let entry = mELF.DecodeDyn(mDynamicTable.mOffset + i * (uint64)mELF.DynSize);
			mDynamic.Add(entry);
			if (entry.mTag == ELF.DT_NULL)
				break;
		}
		ParseDynamicTable();
	}

	protected StringView TagName(int64 tag)
	{
		let name = scope String();
		ELFFile.AppendDynamicTag(Machine, mELF.Wrap((uint64)tag), name);
		return mELF.mText.Own(name);
	}

	void ParseDynamicTable()
	{
		uint64? Mapped(ELFDyn entry)
		{
			switch (mELF.ToMappedOffset(entry.mValue, mWarn))
			{
			case .Ok(let offset): return offset;
			case .Err(let error):
				Warn("unable to parse DT_{}: {}", TagName(entry.mTag), error);
				return null;
			}
		}
		void SetPlace(ref DynRegion region, ELFDyn entry)
		{
			let place = Mapped(entry);
			region.mIsPresent = place != null;
			region.mOffset = place.GetValueOrDefault();
		}
		uint64? stringTable = null;
		uint64 stringTableSize = 0;
		DynRegion? symbols = null;
		for (let entry in mDynamic)
		{
			let value = entry.mValue;
			if (Machine == ELF.EM_AARCH64)
			{
				if (entry.mTag == ELF.DT_AARCH64_AUTH_RELRSZ)
				{
					mDynRelr.mSize = value;
					mDynRelr.mSizeName = "DT_AARCH64_AUTH_RELRSZ value";
					continue;
				}
				if (entry.mTag == ELF.DT_AARCH64_AUTH_RELRENT)
				{
					mDynRelr.mEntSize = value;
					mDynRelr.mEntSizeName = "DT_AARCH64_AUTH_RELRENT value";
					continue;
				}
			}
			switch (entry.mTag)
			{
			case ELF.DT_HASH: mHashTable = Mapped(entry);
			case ELF.DT_GNU_HASH: mGnuHashTable = Mapped(entry);
			case ELF.DT_STRTAB: stringTable = Mapped(entry);
			case ELF.DT_STRSZ: stringTableSize = value;
			case ELF.DT_SYMTAB:
				let place = Mapped(entry);
				if (place == null)
					break;
				var region = DynRegion();
				region.mOffset = place.Value;
				region.mIsPresent = true;
				region.mEntSize = (.)mELF.SymbolSize;
				region.mEntSizeName = "";
				symbols = region;
			case ELF.DT_SYMENT:
				if (value != (uint64)mELF.SymbolSize)
					Warn("DT_SYMENT value of 0x{0:x} is not the size of a symbol (0x{1:x})", value, mELF.SymbolSize);
			case ELF.DT_RELA: SetPlace(ref mDynRela, entry);
			case ELF.DT_RELASZ:
				mDynRela.mSize = value;
				mDynRela.mSizeName = "DT_RELASZ value";
			case ELF.DT_RELAENT:
				mDynRela.mEntSize = value;
				mDynRela.mEntSizeName = "DT_RELAENT value";
			case ELF.DT_CREL: SetPlace(ref mDynCrel, entry);
			case ELF.DT_SONAME: mSONameOffset = value;
			case ELF.DT_REL: SetPlace(ref mDynRel, entry);
			case ELF.DT_RELSZ:
				mDynRel.mSize = value;
				mDynRel.mSizeName = "DT_RELSZ value";
			case ELF.DT_RELENT:
				mDynRel.mEntSize = value;
				mDynRel.mEntSizeName = "DT_RELENT value";
			case ELF.DT_RELR, ELF.DT_ANDROID_RELR, ELF.DT_AARCH64_AUTH_RELR: SetPlace(ref mDynRelr, entry);
			case ELF.DT_RELRSZ, ELF.DT_ANDROID_RELRSZ, ELF.DT_AARCH64_AUTH_RELRSZ:
				mDynRelr.mSize = value;
				mDynRelr.mSizeName = (entry.mTag == ELF.DT_RELRSZ) ? "DT_RELRSZ value" : "DT_ANDROID_RELRSZ value";
			case ELF.DT_RELRENT, ELF.DT_ANDROID_RELRENT, ELF.DT_AARCH64_AUTH_RELRENT:
				mDynRelr.mEntSize = value;
				mDynRelr.mEntSizeName = (entry.mTag == ELF.DT_RELRENT) ? "DT_RELRENT value" : "DT_ANDROID_RELRENT value";
			case ELF.DT_PLTREL:
				switch (value)
				{
				case ELF.DT_REL: mDynPLTRel.mEntSize = (.)mELF.RelSize;
				case ELF.DT_RELA: mDynPLTRel.mEntSize = (.)mELF.RelaSize;
				case ELF.DT_CREL: mDynPLTRel.mEntSize = 1;
				default: Warn("unknown DT_PLTREL value of {}", value);
				}
				mDynPLTRel.mEntSizeName = "PLTREL entry size";
			case ELF.DT_JMPREL: SetPlace(ref mDynPLTRel, entry);
			case ELF.DT_PLTRELSZ:
				mDynPLTRel.mSize = value;
				mDynPLTRel.mSizeName = "DT_PLTRELSZ value";
			case ELF.DT_SYMTAB_SHNDX: SetPlace(ref mDynSymShndx, entry);
			default:
			}
		}
		if (stringTable != null)
		{
			let offset = stringTable.Value;
			if (stringTableSize > mELF.Size - offset)
				Warn("the dynamic string table at 0x{0:x} goes past the end of the file (0x{1:x}) with DT_STRSZ = 0x{2:x}", offset, mELF.Size, stringTableSize);
			else
				mDynamicStrings = .((char8*)mELF.mData.Ptr + (int)offset, (int)stringTableSize);
		}
		let hasHash = (mHashTable != null) && (HashEntrySize == 4);
		let chainCount = hasHash ? ELFWords(mELF, mHashTable.Value, 2)[1] : 0;
		if (mDynSym != null)
		{
			let region = mDynSym.Value;
			if ((symbols != null) && (symbols.Value.mOffset != region.mOffset))
				Warn("SHT_DYNSYM section header and DT_SYMTAB disagree about the location of the dynamic symbol table");
			if (hasHash)
			{
				if (region.mEntSize == 0)
					Warn("SHT_DYNSYM section has sh_entsize == 0");
				else if (chainCount != region.mSize / region.mEntSize)
					Warn("hash table nchain ({}) differs from symbol count derived from SHT_DYNSYM section header ({})", chainCount, region.mSize / region.mEntSize);
			}
		}
		if (symbols != null)
		{
			// The dynamic table wins, but it does not tell the size.
			if (mDynSym != null)
			{
				var region = mDynSym.Value;
				region.mOffset = symbols.Value.mOffset;
				region.mEntSize = symbols.Value.mEntSize;
				region.mEntSizeName = symbols.Value.mEntSizeName;
				symbols = region;
			}
			mDynSym = symbols;
		}
		if (hasHash && (mDynSym != null))
		{
			var region = mDynSym.Value;
			let size = chainCount &* region.mEntSize;
			if (size > mELF.Size - region.mOffset)
				Warn("the size (0x{0:x}) of the dynamic symbol table at 0x{1:x}, derived from the hash table, goes past the end of the file (0x{2:x}) and will be ignored", size, region.mOffset, mELF.Size);
			else
			{
				region.mSize = size;
				mDynSym = region;
			}
		}
	}

	int HashEntrySize => ((Machine == ELF.EM_S390) || (Machine == ELF.EM_ALPHA)) ? 8 : 4;

	// Names.

	protected ELFSection? FindSection(StringView name)
	{
		for (let section in Sections)
		{
			switch (mELF.SectionName(section))
			{
			case .Ok(let found):
				if (found == name)
					return section;
			case .Err(let error): Warn("unable to read the name of {}: {}", Describe(section), error);
			}
		}
		return null;
	}

	protected ELFSection? FindNotEmptySection(uint64 address)
	{
		for (let section in Sections)
		{
			if ((section.mAddr == address) && (section.mSize > 0))
				return section;
		}
		return null;
	}

	protected StringView PrintableName(ELFSection section)
	{
		switch (mELF.SectionName(section, mWarn))
		{
		case .Ok(let name): return name;
		case .Err(let error):
			Warn("unable to get the name of {}: {}", Describe(section), error);
			return "<?>";
		}
	}

	protected StringView DynamicString(uint64 value)
	{
		let table = mDynamicStrings;
		if (table.Ptr == null)
		{
			Warn("string table was not found");
			return "<?>";
		}
		let offset = (uint64)((uint8*)table.Ptr - mELF.mData.Ptr);
		if (value >= (uint64)table.Length)
			Warn("string table at offset 0x{0:x}: unable to read the string at 0x{1:x}: it goes past the end of the table (0x{2:x})", offset, offset &+ value, offset + (uint64)table.Length);
		else if (table[table.Length - 1] != '\0')
			Warn("string table at offset 0x{0:x}: unable to read the string at 0x{1:x}: the string table is not null-terminated", offset, offset &+ value);
		else
			return ELFFile.CStr(table, value);
		return "<?>";
	}

	protected (ELFSymbols symbols, StringView? strings) SymtabAndStrings()
	{
		StringView? strings = null;
		switch (mELF.StringTableForSymtab(mSymtabSection.Value))
		{
		case .Ok(let table): strings = table;
		case .Err(let error): Warn("unable to get the string table for the SHT_SYMTAB section: {}", error);
		}
		switch (mELF.Symbols(mSymtabSection))
		{
		case .Ok(let symbols): return (symbols, strings);
		case .Err(let error):
			Warn("unable to read symbols from the SHT_SYMTAB section: {}", error);
			return (.(mELF, 0, 0), strings);
		}
	}

	protected StringView StaticSymbolName(uint32 index)
	{
		Result<StringView, StringView> Find()
		{
			ELFSymbol symbol = default;
			if (mSymtabSection != null)
				symbol = Try!(mELF.GetSymbol(mSymtabSection.Value, index));
			else
				return .Err(Text("invalid symbol index ({})", index));
			return mELF.SymbolName(symbol, Try!(mELF.StringTableForSymtab(mSymtabSection.Value)));
		}
		switch (Find())
		{
		case .Ok(let name): return name;
		case .Err(let error):
			Warn("unable to read the name of symbol with index {}: {}", index, error);
			return "<?>";
		}
	}

	protected Result<uint32, StringView> SymbolSectionIndex(ELFSymbol symbol, ELFWords shndx)
	{
		let index = symbol.mShndx;
		if (index == ELF.SHN_XINDEX)
			return mELF.ExtendedSectionIndex(symbol, shndx);
		if ((index != ELF.SHN_UNDEF) && (index < ELF.SHN_LORESERVE))
			return (uint32)index;
		StringView name;
		int offset = -1;
		if (symbol.IsProcessorSpecific)
		{
			name = "SHN_LOPROC";
			offset = (int)index - ELF.SHN_LOPROC;
		}
		else if (symbol.IsOSSpecific)
		{
			name = "SHN_LOOS";
			offset = (int)index - ELF.SHN_LOOS;
		}
		else if (index == ELF.SHN_UNDEF)
			name = "SHN_UNDEF";
		else if (index == ELF.SHN_ABS)
			name = "SHN_ABS";
		else if (index == ELF.SHN_COMMON)
			name = "SHN_COMMON";
		else
		{
			name = "SHN_LORESERVE";
			offset = (int)index - ELF.SHN_LORESERVE;
		}
		if (offset >= 0)
			name = Text("{}+0x{1:x}", name, offset);
		return .Err(Text("unable to get section index for symbol with st_shndx = 0x{0:x} ({1})", index, name));
	}

	protected Result<StringView, StringView> SymbolSectionName(uint32 section) => mELF.SectionName(Try!(mELF.GetSection(section)));

	protected StringView FullSymbolName(ELFSymbol symbol, ELFWords shndx, StringView? strings, bool isDynamic)
	{
		if (strings == null)
			return "<?>";
		StringView name;
		switch (mELF.SymbolName(symbol, strings.Value))
		{
		case .Ok(out name):
		case .Err(let error):
			Warn(error);
			return "<?>";
		}
		if (name.IsEmpty && (symbol.Type == ELF.STT_SECTION))
		{
			switch (SymbolSectionIndex(symbol, shndx))
			{
			case .Err(let error):
				Warn(error);
				return "<?>";
			case .Ok(let index):
				switch (SymbolSectionName(index))
				{
				case .Ok(let sectionName): return sectionName;
				case .Err(let error):
					Warn(error);
					return Text("<section {}>", index);
				}
			}
		}
		if (!isDynamic)
			return name;
		switch (SymbolVersion(symbol, let isDefault))
		{
		case .Err(let error):
			Warn(error);
			return Text("{}@<corrupt>", name);
		case .Ok(let version): return version.IsEmpty ? name : Text("{}{}{}", name, isDefault ? "@@" : "@", version);
		}
	}

	// Versions.

	protected Result<List<ELFVersionEntry>, StringView> VersionMap()
	{
		if (mVersionMap.IsEmpty && (mDynSym != null) && (mVersymSection != null))
		{
			let map = scope List<ELFVersionEntry>();
			Try!(mELF.LoadVersionMap(mVerneedSection, mVerdefSection, map));
			mVersionMap.AddRange(map);
		}
		return mVersionMap;
	}

	Result<StringView, StringView> SymbolVersion(ELFSymbol symbol, out bool isDefault)
	{
		isDefault = false;
		if (mVersymSection == null)
			return StringView("");
		let index = (symbol.mPlace &- mDynSym.GetValueOrDefault().mOffset) / (uint64)mELF.SymbolSize;
		let offset = Try!(mELF.GetEntry(mVersymSection.Value, (uint32)index, 2));
		let version = (uint32)ELFWords(mELF, offset, 1, 2)[0];
		if ((version == ELF.VER_NDX_LOCAL) || (version == ELF.VER_NDX_GLOBAL))
			return StringView("");
		return mELF.SymbolVersionByIndex(version, Try!(VersionMap()), symbol.IsUndefined, out isDefault);
	}

	/// The entries of a SHT_GNU_versym section and, if the caller wants them, the symbols they belong to.
	protected Result<ELFWords, StringView> VersionTable(ELFSection section, out ELFSymbols symbols, out StringView strings, out ELFSection? symtab)
	{
		symbols = .(mELF, 0, 0);
		strings = "";
		symtab = null;
		if (section.mOffset % 2 != 0)
			return .Err(Text("the {} is misaligned", Describe(section)));
		ELFWords versions;
		switch (mELF.ContentsRange(section, 2))
		{
		case .Err(let error): return .Err(Text("cannot read content of {}: {}", Describe(section), error));
		case .Ok(let range): versions = .(mELF, range.start, range.count, 2);
		}
		Result<ELFSymbols, StringView> Link(ref StringView strings, ref ELFSection? symtab)
		{
			ELFSection linked;
			switch (mELF.GetSection(section.mLink))
			{
			case .Err(let error): return .Err(Text("invalid section linked to {}: {}", Describe(section), error));
			case .Ok(out linked):
			}
			if (linked.mType != ELF.SHT_DYNSYM)
				return .Err(Text("invalid section linked to {}: expected SHT_DYNSYM, but got {}", Describe(section), mELF.SectionTypeName(linked.mType)));
			StringView table;
			switch (mELF.LinkAsStrtab(linked))
			{
			case .Err(let error): return .Err(Text("can't get a string table for the symbol table linked to {}: {}", Describe(section), error));
			case .Ok(out table):
			}
			switch (mELF.Symbols(linked))
			{
			case .Err(let error): return .Err(Text("unable to read symbols from the {}: {}", Describe(section), error));
			case .Ok(let found):
				strings = table;
				symtab = linked;
				return found;
			}
		}
		switch (Link(ref strings, ref symtab))
		{
		case .Err(let error): Warn(error);
		case .Ok(let found):
			symbols = found;
			if (found.mCount != versions.mCount)
				Warn("{}: the number of entries ({}) does not match the number of symbols ({}) in the symbol table with index {}", Describe(section), versions.mCount, found.mCount, section.mLink);
		}
		return versions;
	}

	public void PrintVersionInfo()
	{
		if (mVersymSection != null)
			PrintVersionSymbols(mVersymSection.Value);
		else
			PrintNoVersionSection("VersionSymbols");
		if (mVerdefSection != null)
			PrintVersionDefinitions(mVerdefSection.Value);
		else
			PrintNoVersionSection("VersionDefinitions");
		if (mVerneedSection != null)
			PrintVersionDependencies(mVerneedSection.Value);
		else
			PrintNoVersionSection("VersionRequirements");
	}

	// Symbols.

	protected void PrintSymbolTable(bool isDynamic, bool extraInfo)
	{
		StringView? strings = null;
		uint64 entries = 0;
		ELFSymbols symbols = .(mELF, 0, 0);
		if (isDynamic)
		{
			strings = mDynamicStrings;
			symbols = DynamicSymbols;
			entries = symbols.mCount;
		}
		else if (mSymtabSection != null)
		{
			(symbols, strings) = SymtabAndStrings();
			let section = mSymtabSection.Value;
			entries = (section.mEntSize == 0) ? 0 : (section.mSize / section.mEntSize);
		}
		if (symbols.mCount == 0)
			return;
		bool usesOther = false;
		for (uint64 i < symbols.mCount)
		{
			if ((symbols[i].mOther & ~3) != 0)
			{
				usesOther = true;
				break;
			}
		}
		let shndx = isDynamic ? DynamicShndx : ShndxOf(mSymtabSection);
		PrintSymtabMessage(isDynamic ? mDynsymSection : mSymtabSection, entries, usesOther, extraInfo);
		for (uint64 i < symbols.mCount)
			PrintSymbol(symbols[i], shndx, strings, isDynamic, usesOther, extraInfo);
	}

	protected void OtherFlags(ELFSymbol symbol, List<EnumEntry> flags)
	{
		void Add(Span<EnumEntry> entries) => flags.AddRange(entries);
		Add(ELFEnums.cElfSymOtherFlags);
		switch (Machine)
		{
		case ELF.EM_MIPS:
			if ((symbol.mOther & ELF.STO_MIPS_MIPS16) == ELF.STO_MIPS_MIPS16)
				Add(ELFEnums.cElfMips16SymOtherFlags);
			else
				Add(ELFEnums.cElfMipsSymOtherFlags);
		case ELF.EM_AARCH64: Add(ELFEnums.cElfAArch64SymOtherFlags);
		case ELF.EM_RISCV: Add(ELFEnums.cElfRISCVSymOtherFlags);
		default:
		}
	}

	protected Span<EnumEntry> SymbolTypes(ELFSymbol symbol)
	{
		if ((Machine == ELF.EM_AMDGPU) && (symbol.Type >= ELF.STT_LOOS) && (symbol.Type < ELF.STT_HIOS))
			return ELFEnums.cAMDGPUSymbolTypes;
		return cElfSymbolTypes;
	}

	// Relocations.

	protected static bool IsRelrType(uint32 machine, uint32 type) => (type == ELF.SHT_RELR) || (type == ELF.SHT_ANDROID_RELR) || ((machine == ELF.EM_AARCH64) && (type == ELF.SHT_AARCH64_AUTH_RELR));
	protected bool IsRelocationSection(ELFSection section) => section.IsRelocations || (section.mType == ELF.SHT_ANDROID_REL) || (section.mType == ELF.SHT_ANDROID_RELA) || IsRelrType(Machine, section.mType);

	protected Result<RelSymbol, StringView> RelocationTarget(ELFReloc reloc, ELFSection? symtab)
	{
		if (reloc.mSymbol == 0)
			return ((ELFSymbol?)null, StringView(""));
		if (symtab == null)
			return .Err("there is no symbol table");
		ELFSymbol symbol;
		switch (mELF.GetSymbolEntry(symtab.Value, reloc.mSymbol))
		{
		case .Err(let error): return .Err(Text("unable to read an entry with index {} from {}: {}", reloc.mSymbol, Describe(symtab.Value), error));
		case .Ok(out symbol):
		}
		let strings = Try!(mELF.StringTableForSymtab(symtab.Value));
		return ((ELFSymbol?)symbol, FullSymbolName(symbol, ShndxOf(symtab), strings, symtab.Value.mType == ELF.SHT_DYNSYM));
	}

	protected void ForEachRelocation(ELFSection section, delegate void(ELFReloc reloc, uint32 index, ELFSection? symtab) action)
	{
		ELFSection? symtab = null;
		let isRelr = IsRelrType(Machine, section.mType);
		if (!isRelr)
		{
			switch (mELF.GetSection(section.mLink))
			{
			case .Ok(let table): symtab = table;
			case .Err(let error):
				Warn("unable to locate a symbol table for {}: {}", Describe(section), error);
				return;
			}
		}
		let relocs = scope List<ELFReloc>();
		Result<void, StringView> result = .Ok;
		switch (section.mType)
		{
		case ELF.SHT_REL, ELF.SHT_RELA: result = mELF.Relocations(section, relocs);
		case ELF.SHT_CREL:
			switch (mELF.Contents(section))
			{
			case .Err(let error): result = .Err(error);
			case .Ok(let content): result = mELF.DecodeCrel(content, relocs, ?);
			}
		case ELF.SHT_ANDROID_REL, ELF.SHT_ANDROID_RELA: result = mELF.AndroidRelocations(section, relocs);
		default:
			if (!isRelr)
				break;
			switch (mELF.ContentsRange(section, mELF.WordSize))
			{
			case .Err(let error): result = .Err(error);
			case .Ok(let range): mELF.DecodeRelrs(.(mELF, range.start, range.count, mELF.WordSize), relocs);
			}
		}
		if (result case .Err(let error))
		{
			Warn("unable to read relocations from {}: {}", Describe(section), error);
			return;
		}
		for (let reloc in relocs)
			action(reloc, (.)@reloc.Index, symtab);
	}

	protected void PrintRelocationsOf(ELFSection section)
	{
		ForEachRelocation(section, scope (reloc, index, symtab) =>
			{
				switch (RelocationTarget(reloc, symtab))
				{
				case .Err(let error): Warn("unable to print relocation {} in {}: {}", index, Describe(section), error);
				case .Ok(let target):
					if (Machine == ELF.EM_RISCV)
					{
						if (reloc.mType == ELF.R_RISCV_VENDOR)
						{
							mRISCVVendorSymbol = target.name;
							mRISCVVendorOffset = reloc.mOffset;
						}
						else if ((reloc.mOffset != mRISCVVendorOffset) || !IsRISCVCustom(reloc.mType))
							mRISCVVendorSymbol = "";
					}
					PrintReloc(reloc, target);
				}
			});
	}

	static bool IsRISCVCustom(uint32 type) => (type >= ELF.R_RISCV_CUSTOM192) && (type <= ELF.R_RISCV_CUSTOM255);

	protected StringView RelocTypeName(uint32 type)
	{
		if ((Machine == ELF.EM_RISCV) && IsRISCVCustom(type) && !mRISCVVendorSymbol.IsEmpty)
		{
			let name = ELFFile.RISCVVendorRelocationTypeName(type, mRISCVVendorSymbol);
			mRISCVVendorSymbol = "";
			if (name != "Unknown")
				return name;
		}
		let name = scope String();
		mELF.AppendRelocationTypeName(type, name);
		return mELF.mText.Own(name);
	}

	RelSymbol DynamicRelocationTarget(ELFReloc reloc)
	{
		StringView reason;
		ELFSymbol? found = null;
		let symbols = DynamicSymbols;
		let offset = symbols.mStart + (uint64)reloc.mSymbol * (uint64)mELF.SymbolSize;
		if ((mDynSym == null) || !mDynSym.Value.mIsPresent)
			reason = "no dynamic symbol table found";
		else if ((symbols.mCount != 0) && (reloc.mSymbol >= symbols.mCount))
			reason = Text("index is greater than or equal to the number of dynamic symbols ({})", symbols.mCount);
		else if (offset + (uint64)mELF.SymbolSize > mELF.Size)
			reason = Text("symbol at 0x{0:x} goes past the end of the file (0x{1:x})", offset, mELF.Size);
		else
		{
			let symbol = symbols[reloc.mSymbol];
			found = symbol;
			switch (mELF.SymbolName(symbol, mDynamicStrings))
			{
			case .Ok(let name): return ((reloc.mSymbol == 0) ? null : found, name);
			case .Err(out reason):
			}
		}
		Warn("unable to get name of the dynamic symbol with index {}: {}", reloc.mSymbol, reason);
		return (found, "<corrupt>");
	}

	protected void PrintDynamicRelocationTables()
	{
		void Print(List<ELFReloc> relocs)
		{
			for (let reloc in relocs)
				PrintReloc(reloc, DynamicRelocationTarget(reloc));
		}
		void PrintTable(DynRegion region, bool hasAddend)
		{
			let relocs = scope List<ELFReloc>();
			let size = hasAddend ? mELF.RelaSize : mELF.RelSize;
			let count = EntryCount(region, size);
			for (uint64 i < count)
				relocs.Add(mELF.DecodeReloc(region.mOffset + i * (uint64)size, hasAddend));
			Print(relocs);
		}
		void PrintCrel(ref DynRegion region)
		{
			region.mSize = 1;
			region.mEntSize = 1;
			if (EntryCount(region, 1) == 0)
				return;
			let relocs = scope List<ELFReloc>();
			if (mELF.DecodeCrel(mELF.mData.Slice((int)region.mOffset), relocs, ?) case .Err(let error))
				Warn(error);
			else
				Print(relocs);
		}
		if (mDynCrel.mIsPresent)
		{
			PrintDynamicRelocHeader(ELF.SHT_CREL, "CREL", mDynCrel);
			PrintCrel(ref mDynCrel);
		}
		if (mDynRela.mSize > 0)
		{
			PrintDynamicRelocHeader(ELF.SHT_RELA, "RELA", mDynRela);
			PrintTable(mDynRela, true);
		}
		if (mDynRel.mSize > 0)
		{
			PrintDynamicRelocHeader(ELF.SHT_REL, "REL", mDynRel);
			PrintTable(mDynRel, false);
		}
		if (mDynRelr.mSize > 0)
		{
			PrintDynamicRelocHeader(ELF.SHT_REL, "RELR", mDynRelr);
			let relocs = scope List<ELFReloc>();
			mELF.DecodeRelrs(.(mELF, mDynRelr.mOffset, EntryCount(mDynRelr, mELF.WordSize), mELF.WordSize), relocs);
			Print(relocs);
		}
		if (mDynPLTRel.mSize == 0)
			return;
		if (mDynPLTRel.mEntSize == 1)
		{
			PrintCrel(ref mDynPLTRel);
			return;
		}
		let hasAddend = mDynPLTRel.mEntSize == (uint64)mELF.RelaSize;
		PrintDynamicRelocHeader(hasAddend ? ELF.SHT_RELA : ELF.SHT_REL, "PLT", mDynPLTRel);
		PrintTable(mDynPLTRel, hasAddend);
	}

	// Groups.

	protected void Groups(List<GroupSection> groups)
	{
		for (let section in Sections)
		{
			if (section.mType != ELF.SHT_GROUP)
				continue;
			StringView signature = "<?>";
			switch (mELF.GetSection(section.mLink))
			{
			case .Err(let error): Warn("unable to get the symbol table for {}: {}", Describe(section), error);
			case .Ok(let symtab):
				switch (mELF.GetSymbolEntry(symtab, section.mInfo))
				{
				case .Err(let error): Warn("unable to get the signature symbol for {}: {}", Describe(section), error);
				case .Ok(let symbol):
					switch (mELF.StringTableForSymtab(symtab))
					{
					case .Err(let error): Warn("unable to get the string table for {}: {}", Describe(symtab), error);
					case .Ok(let strings):
						if (symbol.mName >= strings.Length)
							Warn("unable to get the name of the symbol with index {0}: st_name (0x{1:x}) is past the end of the string table of size 0x{2:x}", section.mInfo, symbol.mName, strings.Length);
						else
							signature = ELFFile.CStr(strings, symbol.mName);
					}
				}
			}
			ELFWords data = default;
			switch (mELF.ContentsRange(section, 4))
			{
			case .Err(let error): Warn("unable to get the content of the {}: {}", Describe(section), error);
			case .Ok(let range):
				if (range.count == 0)
					Warn("unable to read the section group flag from the {}: the section is empty", Describe(section));
				else
					data = .(mELF, range.start, range.count);
			}
			let group = new GroupSection();
			groups.Add(group);
			group.mName = PrintableName(section);
			group.mSignature = signature;
			group.mShName = section.mName;
			group.mIndex = section.mIndex;
			group.mLink = section.mLink;
			group.mInfo = section.mInfo;
			group.mType = (data.mCount == 0) ? 0 : (uint32)data[0];
			for (uint64 i = 1; i < data.mCount; i++)
			{
				let index = (uint32)data[i];
				switch (mELF.GetSection(index))
				{
				case .Ok(let member): group.mMembers.Add((PrintableName(member), index));
				case .Err(let error):
					Warn("unable to get the section with index {} when dumping the {}: {}", index, Describe(section), error);
					group.mMembers.Add(("<?>", index));
				}
			}
		}
	}

	/// The first group of each section that is in one.
	protected static void MapSectionsToGroups(List<GroupSection> groups, Dictionary<uint32, GroupSection> map)
	{
		for (let group in groups)
		{
			for (let member in group.mMembers)
				map.TryAdd(member.index, group);
		}
	}

	protected void CheckGroupMember(GroupSection group, uint32 index, Dictionary<uint32, GroupSection> map)
	{
		let first = map[index];
		if (first != group)
			Warn("section with index {}, included in the group section with index {}, was also found in the group section with index {}", index, first.mIndex, group.mIndex);
	}

	// Hash tables.

	Result<void, StringView> CheckHashTable(uint64 offset, out bool isHeaderValid)
	{
		isHeaderValid = false;
		if (HashEntrySize == 8)
		{
			EnumEntry.Find(ELFEnums.cElfMachineType, Machine, let machine);
			return .Err(Text("the hash table at 0x{0:x} is not supported: it contains non-standard 8 byte entries on {1} platform", offset, machine.mAltName));
		}
		let rest = mELF.Size - offset;
		isHeaderValid = rest >= 8;
		if (!isHeaderValid)
			return .Err(Text("the hash table at offset 0x{0:x} goes past the end of the file (0x{1:x})", offset, mELF.Size));
		let header = ELFWords(mELF, offset, 2);
		if (rest - 8 < (header[0] + header[1]) * 4)
			return .Err(Text("the hash table at offset 0x{0:x} goes past the end of the file (0x{1:x}), nbucket = {2}, nchain = {3}", offset, mELF.Size, header[0], header[1]));
		return .Ok;
	}

	Result<void, StringView> CheckGnuHashTable(uint64 offset, out bool isHeaderValid)
	{
		isHeaderValid = offset + 16 < mELF.Size;
		let header = ELFWords(mELF, offset, 4);
		if (offset + 16 + header[0] * 4 + header[2] * (uint64)mELF.WordSize >= mELF.Size)
			return .Err(Text("unable to dump the SHT_GNU_HASH section at 0x{0:x}: it goes past the end of the file", offset));
		return .Ok;
	}

	protected struct HashTable
	{
		public ELFWords mBuckets, mChains;
	}

	protected struct GnuHashTable
	{
		public ELFWords mFilter, mBuckets;
		public uint64 mFirstSymbol;
		/// Where the hash values are.
		public uint64 mValues;
	}

	protected HashTable HashTableAt(uint64 offset)
	{
		let header = ELFWords(mELF, offset, 2);
		HashTable table;
		table.mBuckets = .(mELF, offset + 8, header[0]);
		table.mChains = .(mELF, offset + 8 + header[0] * 4, header[1]);
		return table;
	}

	protected GnuHashTable GnuHashTableAt(uint64 offset)
	{
		let header = ELFWords(mELF, offset, 4);
		GnuHashTable table;
		table.mFirstSymbol = header[1];
		table.mFilter = .(mELF, offset + 16, header[2], mELF.WordSize);
		let buckets = offset + 16 + header[2] * (uint64)mELF.WordSize;
		table.mBuckets = .(mELF, buckets, header[0]);
		table.mValues = buckets + header[0] * 4;
		return table;
	}

	protected Result<ELFWords, StringView> GnuHashChains(GnuHashTable table)
	{
		if (mDynSym == null)
			return .Err("no dynamic symbol table found");
		let count = DynamicSymbols.mCount;
		if (count == 0)
			return .Err("the dynamic symbol table is empty");
		if (table.mFirstSymbol < count)
			return ELFWords(mELF, table.mValues, count - table.mFirstSymbol);
		// Without any symbol, only empty buckets make sense.
		for (uint64 i < table.mBuckets.mCount)
		{
			if (table.mBuckets[i] != 0)
				return .Err(Text("the first hashed symbol index ({}) is greater than or equal to the number of dynamic symbols ({})", table.mFirstSymbol, count));
		}
		return ELFWords(mELF, table.mValues, 0);
	}

	/// The table, unless it is not usable, which leads to a warning.
	protected HashTable? CheckedHashTable()
	{
		if (CheckHashTable(mHashTable.Value, ?) case .Err(let error))
		{
			Warn(error);
			return null;
		}
		return HashTableAt(mHashTable.Value);
	}

	protected GnuHashTable? CheckedGnuHashTable()
	{
		if (CheckGnuHashTable(mGnuHashTable.Value, ?) case .Err(let error))
		{
			Warn(error);
			return null;
		}
		return GnuHashTableAt(mGnuHashTable.Value);
	}

	void PrintWords(StringView label, ELFWords words, bool isHex)
	{
		W.StartLine().Write(label).Write(": [");
		for (uint64 i < words.mCount)
		{
			OS.Write((i == 0) ? "" : ", ");
			if (isHex)
				OS.HexNumber(words[i]);
			else
				OS.Dec(words[i]);
		}
		OS.Write("]\n");
	}

	public void PrintHashTable()
	{
		W.ObjectBegin("HashTable");
		defer W.ObjectEnd();
		if (mHashTable == null)
			return;
		let result = CheckHashTable(mHashTable.Value, let isHeaderValid);
		if (isHeaderValid)
		{
			let header = ELFWords(mELF, mHashTable.Value, 2);
			W.Number("Num Buckets", header[0]);
			W.Number("Num Chains", header[1]);
		}
		if (result case .Err(let error))
		{
			Warn(error);
			return;
		}
		let table = HashTableAt(mHashTable.Value);
		PrintWords("Buckets", table.mBuckets, false);
		PrintWords("Chains", table.mChains, false);
	}

	public void PrintGnuHashTable()
	{
		W.ObjectBegin("GnuHashTable");
		defer W.ObjectEnd();
		if (mGnuHashTable == null)
			return;
		let result = CheckGnuHashTable(mGnuHashTable.Value, let isHeaderValid);
		if (isHeaderValid)
		{
			let header = ELFWords(mELF, mGnuHashTable.Value, 4);
			W.Number("Num Buckets", header[0]);
			W.Number("First Hashed Symbol Index", header[1]);
			W.Number("Num Mask Words", header[2]);
			W.Number("Shift Count", header[3]);
		}
		if (result case .Err(let error))
		{
			Warn(error);
			return;
		}
		let table = GnuHashTableAt(mGnuHashTable.Value);
		PrintWords("Bloom Filter", table.mFilter, true);
		PrintWords("Buckets", table.mBuckets, false);
		switch (GnuHashChains(table))
		{
		case .Ok(let chains): PrintWords("Values", chains, true);
		case .Err(let reason): Warn("unable to dump 'Values' for the SHT_GNU_HASH section: {}", reason);
		}
	}

	/// Calls action for the symbols of each bucket. Chains with a cycle end where it closes.
	protected void ForEachHashed(HashTable table, delegate void(uint32 bucket, uint64 symbol) action)
	{
		// The last bucket in which each symbol was seen.
		let seen = scope List<uint32>()..Resize((int)table.mChains.mCount);
		for (uint64 bucket < table.mBuckets.mCount)
		{
			uint64 i = table.mBuckets[bucket];
			while ((i < table.mChains.mCount) && (i != ELF.STN_UNDEF))
			{
				if (seen[(int)i] == bucket + 1)
				{
					Warn(".hash section is invalid: bucket {}: a cycle was detected in the linked chain", i);
					break;
				}
				seen[(int)i] = (uint32)bucket + 1;
				action((.)bucket, i);
				i = table.mChains[i];
			}
		}
	}

	public void PrintHashHistograms()
	{
		if (mHashTable != null)
		{
			let table = CheckedHashTable();
			if (table != null)
				PrintHashHistogram(table.Value);
		}
		if (mGnuHashTable != null)
		{
			let table = CheckedGnuHashTable();
			if (table != null)
				PrintGnuHashHistogram(table.Value);
		}
	}

	void PrintHistogram(List<uint64> lengths, uint64 maxChain, uint64 total, bool isGnu)
	{
		if (total == 0)
			return;
		let count = scope List<uint64>()..Resize((int)maxChain);
		for (let length in lengths)
			count[(int)length]++;
		PrintHistogramStats((.)lengths.Count, total, count, isGnu);
	}

	void PrintHashHistogram(HashTable table)
	{
		if ((table.mBuckets.mCount == 0) || (table.mChains.mCount == 0))
			return;
		let lengths = scope List<uint64>()..Resize((int)table.mBuckets.mCount);
		uint64 maxChain = 1;
		uint64 total = 0;
		ForEachHashed(table, scope [&] (bucket, symbol) =>
			{
				lengths[bucket]++;
				total++;
				if (maxChain <= lengths[bucket])
					maxChain++;
			});
		PrintHistogram(lengths, maxChain, total, false);
	}

	void PrintGnuHashHistogram(GnuHashTable table)
	{
		ELFWords chains;
		switch (GnuHashChains(table))
		{
		case .Err(let error):
			Warn("unable to print the GNU hash table histogram: {}", error);
			return;
		case .Ok(out chains):
		}
		if ((chains.mCount == 0) || (table.mBuckets.mCount == 0))
			return;
		let lengths = scope List<uint64>()..Resize((int)table.mBuckets.mCount);
		uint64 maxChain = 1;
		uint64 total = 0;
		for (uint64 bucket < table.mBuckets.mCount)
		{
			let first = table.mBuckets[bucket];
			if (first == 0)
				continue;
			uint64 length = 1;
			for (uint64 i = first &- table.mFirstSymbol; (i < chains.mCount) && ((chains[i] & 1) == 0); i++)
				length++;
			maxChain = Math.Max(maxChain, length);
			lengths[(int)bucket] = length;
			total += length;
		}
		PrintHistogram(lengths, maxChain + 1, total, true);
	}

	// Smaller parts.

	/// How many sections there are. The first one tells it if the header has no room for the number.
	protected StringView SectionCountText()
	{
		let count = mELF.mHeader.mShNum;
		if (count != 0)
			return Text("{}", count);
		if (mELF.Sections() case .Ok(let sections))
			return sections.IsEmpty ? "0" : Text("0 ({})", sections[0].mSize);
		return "<?>";
	}

	protected StringView StringTableIndexText()
	{
		let index = mELF.mHeader.mShStrNdx;
		if (index != ELF.SHN_XINDEX)
			return Text("{}", index);
		if (mELF.Sections() case .Ok(let sections))
			return sections.IsEmpty ? "65535 (corrupt: out of range)" : Text("{} ({})", index, sections[0].mLink);
		return "<?>";
	}

	protected void SectionFlags(List<EnumEntry> known)
	{
		void Add(Span<EnumEntry> entries) => known.AddRange(entries);
		Add(ELFEnums.cElfSectionFlags);
		if (mELF.mHeader.mIdent[ELF.EI_OSABI] == ELF.ELFOSABI_SOLARIS)
			Add(ELFEnums.cElfSolarisSectionFlags);
		else
			Add(ELFEnums.cElfGNUSectionFlags);
		switch (Machine)
		{
		case ELF.EM_AARCH64: Add(ELFEnums.cElfAArch64SectionFlags);
		case ELF.EM_ARM: Add(ELFEnums.cElfARMSectionFlags);
		case ELF.EM_HEXAGON: Add(ELFEnums.cElfHexagonSectionFlags);
		case ELF.EM_MIPS: Add(ELFEnums.cElfMipsSectionFlags);
		case ELF.EM_X86_64: Add(ELFEnums.cElfX86_64SectionFlags);
		case ELF.EM_XCORE: Add(ELFEnums.cElfXCoreSectionFlags);
		}
	}

	public virtual void PrintFileSummary(StringView name, bool isAlone)
	{
		if (!name.IsEmpty)
		{
			OS.Write('\n');
			W.Text("File", name);
		}
		W.Text("Format", mObject.FormatName);
		W.Text("Arch", mObject.ArchName);
		W.StartLine().Write("AddressSize: ").Dec((.)mObject.BytesInAddress * 8).Write("bit\n");
		W.Text("LoadName", (mSONameOffset == null) ? "<Not found>" : DynamicString(mSONameOffset.Value));
	}

	public void PrintNeededLibraries()
	{
		let libraries = scope List<StringView>();
		for (let entry in mDynamic)
		{
			if (entry.mTag == ELF.DT_NEEDED)
				libraries.Add(DynamicString(entry.mValue));
		}
		libraries.Sort(scope (a, b) => StringView.Compare(a, b, false));
		W.ArrayBegin("NeededLibraries");
		for (let library in libraries)
			W.Text(library);
		W.ArrayEnd();
	}

	/// The sections with the given names or numbers, in the order of the file.
	void SectionsByNameOrIndex(List<StringView> wanted, List<ELFSection> found)
	{
		let names = scope List<(StringView name, bool isFound)>();
		let indices = scope List<(uint32 index, bool isFound)>();
		for (let text in wanted)
		{
			let index = ParseIndex(text);
			if (index != null)
			{
				if (indices.FindIndex(scope (x) => x.index == index.Value) < 0)
					indices.Add((index.Value, false));
			}
			else if (names.FindIndex(scope (x) => x.name == text) < 0)
				names.Add((text, false));
		}
		for (let section in Sections)
		{
			let name = Unwrap(mELF.SectionName(section));
			bool isWanted = false;
			for (var entry in ref names)
			{
				if (entry.name == name)
				{
					entry.isFound = true;
					isWanted = true;
				}
			}
			for (var entry in ref indices)
			{
				if (entry.index == section.mIndex)
				{
					entry.isFound = true;
					isWanted = true;
				}
			}
			if (isWanted)
				found.Add(section);
		}
		names.Sort(scope (a, b) => StringView.Compare(a.name, b.name, false));
		indices.Sort(scope (a, b) => a.index <=> b.index);
		for (let entry in names)
		{
			if (!entry.isFound)
				ReportWarning(Text("could not find section '{}'", entry.name));
		}
		for (let entry in indices)
		{
			if (!entry.isFound)
				ReportWarning(Text("could not find section {}", entry.index));
		}
	}

	/// Numbers as the C language writes them.
	static uint32? ParseIndex(StringView text)
	{
		uint32 radix = 10;
		var digits = text;
		if (digits.StartsWith("0x", .OrdinalIgnoreCase))
			radix = 16;
		else if (digits.StartsWith("0b", .OrdinalIgnoreCase))
			radix = 2;
		else if (digits.StartsWith("0o"))
			radix = 8;
		else if ((digits.Length > 1) && (digits[0] == '0') && digits[1].IsDigit)
		{
			radix = 8;
			digits.RemoveFromStart(1);
		}
		if ((radix != 10) && (digits.Length == text.Length))
			digits.RemoveFromStart(2);
		if (digits.IsEmpty)
			return null;
		uint64 value = 0;
		for (let c in digits.RawChars)
		{
			uint32 digit;
			if (c.IsDigit)
				digit = (.)(c - '0');
			else if ((c >= 'a') && (c <= 'z'))
				digit = (uint32)(c - 'a') + 10;
			else if ((c >= 'A') && (c <= 'Z'))
				digit = (uint32)(c - 'A') + 10;
			else
				return null;
			if (digit >= radix)
				return null;
			value = value * radix + digit;
			if (value > uint32.MaxValue)
				return null;
		}
		return (uint32)value;
	}

	/// The content of a section that is to be dumped after a heading.
	Span<uint8> StartDump(ELFSection section, StringView kind, bool decompress)
	{
		OS.Write('\n');
		W.StartLine().Write(kind).Write(" dump of section '").Write(Unwrap(mELF.SectionName(section))).Write("':\n");
		let content = Unwrap(mObject.SectionContents(section));
		if (decompress && ((section.mFlags & ELF.SHF_COMPRESSED) != 0))
			ReportWarning(CompressedSection.DescribeError(content, mELF));
		return content;
	}

	public void PrintSectionsAsString(List<StringView> wanted, bool decompress)
	{
		let sections = scope List<ELFSection>();
		SectionsByNameOrIndex(wanted, sections);
		for (let section in sections)
			PrintStringList(StartDump(section, "String", decompress), 0);
	}

	protected void PrintStringList(Span<uint8> content, uint64 start)
	{
		if (content.Length == 0)
			return;
		if ((uint64)content.Length < start)
		{
			Warn("offset (0x{0:x}) is past the end of the contents (size 0x{1:x})", start, content.Length);
			return;
		}
		int i = (.)start;
		while (i < content.Length)
		{
			if (content[i] == 0)
			{
				i++;
				continue;
			}
			int end = i + 1;
			while ((end < content.Length) && (content[end] != 0))
				end++;
			let offset = scope String();
			OutStream.AppendHex(offset, (.)i);
			W.StartLine().Write('[').Right(offset, 6).Write("] ").Printable(content.Slice(i, end - i)).Write('\n');
			i = end + 1;
		}
	}

	public void PrintSectionsAsHex(List<StringView> wanted, bool decompress)
	{
		let sections = scope List<ELFSection>();
		SectionsByNameOrIndex(wanted, sections);
		for (let section in sections)
		{
			let content = StartDump(section, "Hex", decompress);
			for (int start = 0; start < content.Length; start += 16)
			{
				let line = content.Slice(start, Math.Min(16, content.Length - start));
				W.StartLine().Hex(section.mAddr &+ (uint64)start, 10).Write(' ');
				for (int i < 16)
				{
					if (i < line.Length)
						OS.HexDigits(line[i], 2);
					else
						OS.Write("  ");
					if (i % 4 == 3)
						OS.Write(' ');
				}
				OS.Printable(line).Write('\n');
			}
		}
	}

	public void PrintOffloading()
	{
		for (let section in Sections)
		{
			Span<uint8> content;
			switch (mObject.SectionContents(section))
			{
			case .Err(let error):
				ReportWarning(error);
				return;
			case .Ok(out content):
			}
			let text = StringView((char8*)content.Ptr, content.Length);
			if (text.StartsWith("__CLANG_OFFLOAD_BUNDLE__") || text.StartsWith("CCOB"))
				Fail("offloading bundles are not supported");
		}
	}

	protected void ForEachDependentLibrary(delegate void(ELFSection section) start, delegate void(StringView name, uint64 offset) action)
	{
		for (let section in Sections)
		{
			if (section.mType != ELF.SHT_LLVM_DEPENDENT_LIBRARIES)
				continue;
			start(section);
			StringView error = "the content is not null-terminated";
			switch (mELF.Contents(section))
			{
			case .Err(out error):
			case .Ok(let content):
				if ((content.Length != 0) && (content[content.Length - 1] != 0))
					break;
				let text = StringView((char8*)content.Ptr, content.Length);
				int i = 0;
				while (i < content.Length)
				{
					let name = ELFFile.CStr(text, (.)i);
					action(name, (.)i);
					i += name.Length + 1;
				}
				continue;
			}
			Warn("SHT_LLVM_DEPENDENT_LIBRARIES section at index {} is broken: {}", section.mIndex, error);
		}
	}

	protected Result<void, StringView> AddrsigSymbols(List<uint64> symbols)
	{
		let section = mAddrsigSection.Value;
		let data = DataExtractor(Try!(mELF.Contents(section)), mELF.mIsLE);
		var c = DataExtractor.Cursor(0);
		while (!data.IsEnd(c))
		{
			symbols.Add(data.ULEB128(ref c));
			if (c.HasFailed)
				return .Err(Text("unable to decode {}: {}", Describe(section), c.mError.mDetail));
		}
		return .Ok;
	}

	protected void PrintDynamicEntry(OutStream stream, ELFDyn entry)
	{
		let type = (uint64)entry.mTag;
		let value = entry.mValue;
		void Hex() => stream.Write("0x").HexDigits(value, 0, !mIsGNU);
		void Flags(Span<EnumEntry> entries)
		{
			for (let flag in entries)
			{
				if ((flag.mValue != 0) && ((value & flag.mValue) == flag.mValue))
					stream.Write(flag.mName).Write(' ');
			}
		}
		switch (Machine)
		{
		case ELF.EM_AARCH64:
			switch (type)
			{
			case ELF.DT_AARCH64_BTI_PLT, ELF.DT_AARCH64_PAC_PLT, ELF.DT_AARCH64_VARIANT_PCS, ELF.DT_AARCH64_MEMTAG_GLOBALSSZ:
				stream.Dec(value);
				return;
			case ELF.DT_AARCH64_MEMTAG_MODE:
				stream.Write((value == 0) ? "Synchronous (" : (value == 1) ? "Asynchronous (" : "Unknown (").Dec(value).Write(')');
				return;
			case ELF.DT_AARCH64_MEMTAG_HEAP, ELF.DT_AARCH64_MEMTAG_STACK:
				stream.Write((value == 0) ? "Disabled (" : (value == 1) ? "Enabled (" : "Unknown (").Dec(value).Write(')');
				return;
			case ELF.DT_AARCH64_MEMTAG_GLOBALS:
				stream.Hex(value);
				return;
			}
		case ELF.EM_HEXAGON:
			if (type == ELF.DT_HEXAGON_VER)
			{
				stream.Dec(value);
				return;
			}
		case ELF.EM_MIPS:
			switch (type)
			{
			case ELF.DT_MIPS_RLD_VERSION, ELF.DT_MIPS_LOCAL_GOTNO, ELF.DT_MIPS_SYMTABNO, ELF.DT_MIPS_UNREFEXTNO:
				stream.Dec(value);
				return;
			case ELF.DT_MIPS_FLAGS:
				Flags(ELFEnums.cElfDynamicDTMipsFlags);
				return;
			case ELF.DT_MIPS_GOTSYM: // The number of DT_AARCH64_AUTH_RELRENT, which the upstream code knows for all machines.
				Hex();
				return;
			}
		}
		StringView label;
		switch (type)
		{
		case ELF.DT_PLTREL:
			if (value == ELF.DT_REL)
				stream.Write("REL");
			else if (value == ELF.DT_RELA)
				stream.Write("RELA");
			else if (value == ELF.DT_CREL)
				stream.Write("CREL");
			else
				Hex();
			return;
		case ELF.DT_RELACOUNT, ELF.DT_RELCOUNT, ELF.DT_VERDEFNUM, ELF.DT_VERNEEDNUM:
			stream.Dec(value);
			return;
		case ELF.DT_PLTRELSZ, ELF.DT_RELASZ, ELF.DT_RELAENT, ELF.DT_STRSZ, ELF.DT_SYMENT, ELF.DT_RELSZ, ELF.DT_RELENT, ELF.DT_INIT_ARRAYSZ, ELF.DT_FINI_ARRAYSZ,
			ELF.DT_PREINIT_ARRAYSZ, ELF.DT_RELRSZ, ELF.DT_RELRENT, ELF.DT_ANDROID_RELSZ, ELF.DT_ANDROID_RELASZ,
			ELF.DT_AARCH64_AUTH_RELRSZ, ELF.DT_AARCH64_AUTH_RELRENT:
			stream.Dec(value).Write(" (bytes)");
			return;
		case ELF.DT_NEEDED: label = "Shared library";
		case ELF.DT_SONAME: label = "Library soname";
		case ELF.DT_AUXILIARY: label = "Auxiliary library";
		case ELF.DT_USED: label = "Not needed object";
		case ELF.DT_FILTER: label = "Filter library";
		case ELF.DT_RPATH: label = "Library rpath";
		case ELF.DT_RUNPATH: label = "Library runpath";
		case ELF.DT_FLAGS:
			Flags(ELFEnums.cElfDynamicDTFlags);
			return;
		case ELF.DT_FLAGS_1:
			Flags(ELFEnums.cElfDynamicDTFlags1);
			return;
		default:
			Hex();
			return;
		}
		stream.Write(label).Write(": [").Write(DynamicString(value)).Write(']');
	}

	protected StringView DynamicEntryText(ELFDyn entry)
	{
		let text = scope String();
		let stream = scope OutStream(text);
		PrintDynamicEntry(stream, entry);
		stream.Flush();
		return mELF.mText.Own(text);
	}

	protected int MaxDynamicTagSize()
	{
		int max = 0;
		for (let entry in mDynamic)
			max = Math.Max(max, TagName(entry.mTag).Length);
		return max;
	}

	protected static StringView SegmentTypeName(uint32 machine, uint32 type)
	{
		switch (machine)
		{
		case ELF.EM_ARM:
			if (type == ELF.PT_ARM_EXIDX)
				return "PT_ARM_EXIDX";
		case ELF.EM_MIPS, ELF.EM_MIPS_RS3_LE:
			switch (type)
			{
			case ELF.PT_MIPS_REGINFO: return "PT_MIPS_REGINFO";
			case ELF.PT_MIPS_RTPROC: return "PT_MIPS_RTPROC";
			case ELF.PT_MIPS_OPTIONS: return "PT_MIPS_OPTIONS";
			case ELF.PT_MIPS_ABIFLAGS: return "PT_MIPS_ABIFLAGS";
			}
		case ELF.EM_RISCV:
			if (type == ELF.PT_RISCV_ATTRIBUTES)
				return "PT_RISCV_ATTRIBUTES";
		}
		switch (type)
		{
		case ELF.PT_NULL: return "PT_NULL";
		case ELF.PT_LOAD: return "PT_LOAD";
		case ELF.PT_DYNAMIC: return "PT_DYNAMIC";
		case ELF.PT_INTERP: return "PT_INTERP";
		case ELF.PT_NOTE: return "PT_NOTE";
		case ELF.PT_SHLIB: return "PT_SHLIB";
		case ELF.PT_PHDR: return "PT_PHDR";
		case ELF.PT_TLS: return "PT_TLS";
		case ELF.PT_GNU_EH_FRAME: return "PT_GNU_EH_FRAME";
		case ELF.PT_SUNW_UNWIND: return "PT_SUNW_UNWIND";
		case ELF.PT_GNU_STACK: return "PT_GNU_STACK";
		case ELF.PT_GNU_RELRO: return "PT_GNU_RELRO";
		case ELF.PT_GNU_PROPERTY: return "PT_GNU_PROPERTY";
		case ELF.PT_GNU_SFRAME: return "PT_GNU_SFRAME";
		case ELF.PT_OPENBSD_MUTABLE: return "PT_OPENBSD_MUTABLE";
		case ELF.PT_OPENBSD_RANDOMIZE: return "PT_OPENBSD_RANDOMIZE";
		case ELF.PT_OPENBSD_WXNEEDED: return "PT_OPENBSD_WXNEEDED";
		case ELF.PT_OPENBSD_NOBTCFI: return "PT_OPENBSD_NOBTCFI";
		case ELF.PT_OPENBSD_SYSCALLS: return "PT_OPENBSD_SYSCALLS";
		case ELF.PT_OPENBSD_BOOTDATA: return "PT_OPENBSD_BOOTDATA";
		default: return "";
		}
	}

	// Stack sizes.

	/// The function symbols at an address. With a section, only those in it.
	void SymbolsAtAddress(uint64 address, uint32? functionSection, List<uint32> found)
	{
		if (mAddressToSymbols == null)
		{
			mAddressToSymbols = new .();
			if (mSymtabSection != null)
			{
				let symtab = mSymtabSection.Value;
				switch (mELF.Symbols(symtab))
				{
				case .Err(let error): Warn("unable to read the symbol table: {}", error);
				case .Ok(let symbols):
					for (uint64 i < symbols.mCount)
					{
						let symbol = symbols[i];
						if (symbol.IsUndefined || (symbol.Type != ELF.STT_FUNC))
							continue;
						switch (mObject.SymbolAddress(symtab, symbol))
						{
						case .Err(let error):
							Warn("unable to get address of symbol '{}': {}", StaticSymbolName((.)i), error);
							return;
						case .Ok(let value):
							if (mAddressToSymbols.TryAdd(value, ?, let list))
								*list = new .();
							(*list).Add((.)i);
						}
					}
				}
			}
		}
		if (!mAddressToSymbols.TryGetValue(address, let indices))
			return;
		for (let index in indices)
		{
			if (functionSection != null)
			{
				let symtab = mSymtabSection.Value;
				switch (mELF.SectionOf(mELF.GetSymbol(symtab, index).Value, ShndxOf(symtab)))
				{
				case .Err(let error):
					Warn("unable to get section of symbol '{}': {}", StaticSymbolName(index), error);
					return;
				case .Ok(let section):
					if (IndexOf(section) != functionSection.Value)
						continue;
				}
			}
			found.Add(index);
		}
	}

	/// The index of a section, or one that no section has.
	static uint32 IndexOf(ELFSection? section) => (section == null) ? uint32.MaxValue : section.Value.mIndex;

	bool PrintFunctionStackSize(uint64 address, uint32? functionSection, ELFSection section, DataExtractor data, ref DataExtractor.Cursor c)
	{
		let symbols = scope List<uint32>();
		SymbolsAtAddress(address, functionSection, symbols);
		if (symbols.IsEmpty)
			Warn("could not identify function symbol for stack size entry in {}", Describe(section));
		let size = data.ULEB128(ref c);
		if (c.HasFailed)
		{
			Warn("could not extract a valid stack size from {}: {}", Describe(section), c.mError);
			return false;
		}
		let names = scope List<StringView>();
		for (let symbol in symbols)
			names.Add(StaticSymbolName(symbol));
		if (names.IsEmpty)
			names.Add("?");
		PrintStackSizeEntry(size, names);
		return true;
	}

	protected void PrintAllStackSizes(delegate void() printHeader)
	{
		if (mObject.IsRelocatable)
		{
			PrintRelocatableStackSizes(printHeader);
			return;
		}
		for (let section in Sections)
		{
			if (PrintableName(section) != ".stack_sizes")
				continue;
			printHeader();
			let data = DataExtractor(Unwrap(mELF.Contents(section)), mELF.mIsLE, (.)mELF.WordSize);
			var c = DataExtractor.Cursor(0);
			while (c.mOffset < data.Size)
			{
				if (!data.IsValidRange(c.mOffset, (.)mELF.WordSize + 1))
				{
					Warn("{} ended while trying to extract a stack size entry", Describe(section));
					break;
				}
				let address = data.Address(ref c);
				if (!PrintFunctionStackSize(address, null, section, data, ref c))
					break;
			}
		}
	}

	void PrintRelocatableStackSizes(delegate void() printHeader)
	{
		let pairs = scope List<(ELFSection section, ELFSection? relocs)>();
		if (mELF.SectionAndRelocations(scope (section) => (mELF.SectionName(section) case .Ok(let name)) && (name == ".stack_sizes"), pairs) case .Err(let error))
		{
			Warn("unable to get stack size map section(s): {}", error);
			return;
		}
		for (let pair in pairs)
		{
			printHeader();
			let section = pair.section;
			if (pair.relocs == null)
			{
				ReportWarning(Text(".stack_sizes ({}) does not have a corresponding relocation section", Describe(section)));
				continue;
			}
			let relocs = pair.relocs.Value;
			if (relocs.mType == ELF.SHT_CREL)
			{
				ReportWarning(Text(".stack_sizes ({}) has a corresponding CREL relocation section, which is not currently supported", Describe(section)));
				continue;
			}
			let functions = Unwrap(mELF.GetSection(section.mLink));
			let data = DataExtractor(Unwrap(mELF.Contents(section)), mELF.mIsLE, (.)mELF.WordSize);
			ForEachRelocation(relocs, scope (reloc, index, symtab) =>
				{
					if (RelocationResolver.Resolve(mELF, reloc.mType, 0, 0, 0, 0) == null)
						Warn("{} contains an unsupported relocation with index {}: {}", Describe(relocs), index, RelocTypeName(reloc.mType));
					else
						PrintStackSize(reloc, relocs, index, symtab, functions, section, data);
				});
		}
	}

	void PrintStackSize(ELFReloc reloc, ELFSection relocs, uint32 index, ELFSection? symtab, ELFSection functions, ELFSection section, DataExtractor data)
	{
		var functionSection = functions.mIndex;
		uint64 symbolValue = 0;
		switch (RelocationTarget(reloc, symtab))
		{
		case .Err(let error): Warn("unable to get the target of relocation with index {} in {}: {}", index, Describe(relocs), error);
		case .Ok(let target):
			if (target.symbol == null)
				break;
			switch (mELF.SectionOf(target.symbol.Value, ShndxOf(symtab)))
			{
			case .Err(let error): Warn("cannot identify the section for relocation symbol '{}': {}", target.name, error);
			case .Ok(let found):
				if (IndexOf(found) != functionSection)
				{
					Warn("relocation symbol '{}' is not in the expected section", target.name);
					functionSection = IndexOf(found);
				}
			}
			symbolValue = target.symbol.Value.mValue;
		}
		if (!data.IsValidRange(reloc.mOffset, (.)mELF.WordSize + 1))
		{
			Warn("found invalid relocation offset (0x{0:x}) into {1} while trying to extract a stack size entry", reloc.mOffset, Describe(section));
			return;
		}
		var c = DataExtractor.Cursor(reloc.mOffset);
		let local = data.Address(ref c);
		let address = RelocationResolver.Resolve(mELF, reloc.mType, reloc.mOffset, symbolValue, local, reloc.mAddend).Value;
		PrintFunctionStackSize(address, functionSection, section, data, ref c);
	}

	// What the styles do differently.

	public abstract void PrintFileHeaders();
	public abstract void PrintSectionHeaders();
	public virtual void PrintSectionDetails() => PrintSectionHeaders();
	public virtual void PrintHashSymbols() {}
	public abstract void PrintProgramHeaders(bool printHeaders, Mapping mapping);
	public abstract void PrintDynamicTable();
	public abstract void PrintRelocations();
	public abstract void PrintDynamicRelocations();
	public abstract void PrintSymbols(bool printSymbols, bool printDynamic, bool extraInfo);
	public abstract void PrintDependentLibraries();
	public abstract void PrintLinkerOptions();
	public abstract void PrintGroups();
	public abstract void PrintCGProfile();
	public abstract void PrintAddrsig();
	public abstract void PrintStackSizes();
	protected virtual void PrintSymtabMessage(ELFSection? symtab, uint64 entries, bool usesOther, bool extraInfo) {}
	protected abstract void PrintSymbol(ELFSymbol symbol, ELFWords shndx, StringView? strings, bool isDynamic, bool usesOther, bool extraInfo);
	/// The section index of a symbol: a table cell or a labelled value.
	protected virtual void PrintSymbolSection(ELFSymbol symbol, ELFWords shndx) {}
	protected abstract void PrintReloc(ELFReloc reloc, RelSymbol target);
	protected virtual void PrintDynamicRelocHeader(uint32 type, StringView name, DynRegion region) {}
	protected virtual void PrintNoVersionSection(StringView label) {}
	protected abstract void PrintVersionSymbols(ELFSection section);
	protected abstract void PrintVersionDefinitions(ELFSection section);
	protected abstract void PrintVersionDependencies(ELFSection section);
	protected abstract void PrintHistogramStats(uint64 buckets, uint64 total, List<uint64> count, bool isGnu);
	protected abstract void PrintStackSizeEntry(uint64 size, List<StringView> names);
	protected abstract void PrintMipsGOT(MipsGOT got);
	protected abstract void PrintMipsPLT(MipsGOT got);
	protected abstract void PrintMipsABIFlags();
}
