// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Object/ELF.h and llvm/lib/Object/ELF.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.Object;

/// Reads the structures of an ELF file of any class and byte order. Errors are texts that live as long as this.
class ELFFile
{
	/// Decides whether a problem that need not be fatal is only reported. Without one it is an error.
	public delegate void WarningHandler(StringView message);

	public readonly Span<uint8> mData;
	public readonly bool mIs64, mIsLE;
	public readonly ELFHeader mHeader;
	public TextArena mText = new .() ~ delete _;

	List<ELFSection> mSections = new .() ~ delete _;
	bool mHasSections;
	List<ELFSection> mFakeSections = new .() ~ delete _;
	String mFakeSectionStrings = new .() ~ delete _;
	List<ELFSegment> mSegments = new .() ~ delete _;
	bool mHasSegments;
	uint32? mRealPhNum, mRealShStrNdx;
	uint64? mRealShNum;

	public int WordSize => mIs64 ? 8 : 4;
	public int HeaderSize => mIs64 ? 64 : 52;
	public int SectionSize => mIs64 ? 64 : 40;
	public int SegmentSize => mIs64 ? 56 : 32;
	public int SymbolSize => mIs64 ? 24 : 16;
	public int RelSize => mIs64 ? 16 : 8;
	public int RelaSize => mIs64 ? 24 : 12;
	public int DynSize => mIs64 ? 16 : 8;
	public uint64 Size => (.)mData.Length;
	public DataExtractor Data => .(mData, mIsLE, (.)WordSize);
	public bool IsMips64 => (mHeader.mMachine == ELF.EM_MIPS) && mIs64;
	public bool IsMips64EL => IsMips64 && mIsLE;

	/// The buffer must hold at least the header of its class.
	this(Span<uint8> data, bool is64, bool isLE)
	{
		mData = data;
		mIs64 = is64;
		mIsLE = isLE;
		var c = DataExtractor.Cursor(16);
		let d = Data;
		ELFHeader h = default;
		for (int i < 16)
			h.mIdent[i] = data[i];
		h.mType = d.U16(ref c);
		h.mMachine = d.U16(ref c);
		h.mVersion = d.U32(ref c);
		h.mEntry = d.Address(ref c);
		h.mPhOff = d.Address(ref c);
		h.mShOff = d.Address(ref c);
		h.mFlags = d.U32(ref c);
		h.mEhSize = d.U16(ref c);
		h.mPhEntSize = d.U16(ref c);
		h.mPhNum = d.U16(ref c);
		h.mShEntSize = d.U16(ref c);
		h.mShNum = d.U16(ref c);
		h.mShStrNdx = d.U16(ref c);
		mHeader = h;
	}

	/// The class and byte order come from the identification. The caller owns the result; a failure appends to error.
	public static ELFFile Create(Span<uint8> data, String error)
	{
		let fileClass = (data.Length >= 16) ? data[4] : ELF.ELFCLASSNONE;
		let encoding = (data.Length >= 16) ? data[5] : ELF.ELFDATANONE;
		if ((fileClass != ELF.ELFCLASS32) && (fileClass != ELF.ELFCLASS64))
		{
			error.Append("Invalid ELF class");
			return null;
		}
		if ((encoding != ELF.ELFDATA2LSB) && (encoding != ELF.ELFDATA2MSB))
		{
			error.Append("Invalid ELF data");
			return null;
		}
		let is64 = fileClass == ELF.ELFCLASS64;
		let headerSize = is64 ? 64 : 52;
		if (data.Length < headerSize)
		{
			error.AppendF("invalid buffer: the size ({}) is smaller than an ELF header ({})", data.Length, headerSize);
			return null;
		}
		return new .(data, is64, encoding == ELF.ELFDATA2LSB);
	}

	public StringView Text(StringView format, params Span<Object> args) => mText.Format(format, params args);

	/// The value as the file's class computes it: sums wrap at the size of an address.
	[Inline]
	public uint64 Wrap(uint64 value) => mIs64 ? value : (uint32)value;

	/// The zero-terminated text at an offset of a table.
	public static StringView CStr(StringView table, uint64 offset)
	{
		if (offset >= (uint64)table.Length)
			return "";
		let rest = table.Substring((int)offset);
		let end = rest.IndexOf('\0');
		return (end < 0) ? rest : rest.Substring(0, end);
	}

	// The tables of headers.

	ELFSection DecodeSection(uint64 offset, uint32 index)
	{
		var c = DataExtractor.Cursor(offset);
		let d = Data;
		ELFSection s;
		s.mIndex = index;
		s.mName = d.U32(ref c);
		s.mType = d.U32(ref c);
		s.mFlags = d.Address(ref c);
		s.mAddr = d.Address(ref c);
		s.mOffset = d.Address(ref c);
		s.mSize = d.Address(ref c);
		s.mLink = d.U32(ref c);
		s.mInfo = d.U32(ref c);
		s.mAddrAlign = d.Address(ref c);
		s.mEntSize = d.Address(ref c);
		return s;
	}

	/// The counts of headers, which do not fit into the file header when they are large; the first section has them then.
	Result<void, StringView> ReadShdrZero()
	{
		let h = ref mHeader;
		if (((h.mPhNum == ELF.PN_XNUM) || (h.mShNum == 0) || (h.mShStrNdx == ELF.SHN_XINDEX)) && (h.mShOff != 0))
		{
			mRealShNum = 1;
			let first = GetSection(0);
			mHasSections = false;
			if (first case .Err(let error))
			{
				mRealShNum = null;
				return .Err(error);
			}
			let section = first.Value;
			mRealPhNum = (h.mPhNum == ELF.PN_XNUM) ? section.mInfo : h.mPhNum;
			mRealShNum = (h.mShNum == 0) ? section.mSize : h.mShNum;
			mRealShStrNdx = (h.mShStrNdx == ELF.SHN_XINDEX) ? section.mLink : h.mShStrNdx;
		}
		else
		{
			mRealPhNum = h.mPhNum;
			mRealShNum = h.mShNum;
			mRealShStrNdx = h.mShStrNdx;
		}
		return .Ok;
	}

	public Result<uint32, StringView> PhNum()
	{
		if (mRealPhNum == null)
			Try!(ReadShdrZero());
		return mRealPhNum.Value;
	}

	public Result<uint64, StringView> ShNum()
	{
		if (mRealShNum == null)
			Try!(ReadShdrZero());
		return mRealShNum.Value;
	}

	public Result<uint32, StringView> ShStrNdx()
	{
		if (mRealShStrNdx == null)
			Try!(ReadShdrZero());
		return mRealShStrNdx.Value;
	}

	public Result<Span<ELFSection>, StringView> Sections()
	{
		if (mHasSections)
			return Span<ELFSection>(mSections.Ptr, mSections.Count);
		let table = mHeader.mShOff;
		if (table == 0)
			return Span<ELFSection>(mFakeSections.Ptr, mFakeSections.Count);
		if (mHeader.mShEntSize != SectionSize)
			return .Err(Text("invalid e_shentsize in ELF header: {}", mHeader.mShEntSize));
		let entry = (uint64)SectionSize;
		if ((table &+ entry > Size) || (table &+ entry < table) || (Wrap(table &+ entry) < table))
			return .Err(Text("section header table goes past the end of the file: e_shoff = 0x{0:x}", table));
		let count = Wrap(Try!(ShNum()));
		if (count > uint64.MaxValue / entry)
			return .Err(Text("invalid number of sections specified in the NULL section's sh_size field ({})", count));
		let size = count * entry;
		if (table &+ size < table)
			return .Err(Text("invalid section header table offset (e_shoff = 0x{0:x}) or invalid number of sections specified in the first section header's sh_size field (0x{1:x})", table, count));
		if (table + size > Size)
			return .Err("section table goes past the end of file");
		mSections.Clear();
		mSections.Reserve((.)count);
		for (uint64 i < count)
			mSections.Add(DecodeSection(table + i * entry, (.)i));
		mHasSections = true;
		return Span<ELFSection>(mSections.Ptr, mSections.Count);
	}

	/// Executable segments stand in for the sections of a file without section headers.
	public void CreateFakeSections()
	{
		if (!mFakeSections.IsEmpty)
			return;
		if (!(Segments() case .Ok(let segments)))
			return;
		mFakeSectionStrings.Append('\0');
		for (let segment in segments)
		{
			if ((segment.mType != ELF.PT_LOAD) || ((segment.mFlags & ELF.PF_X) == 0))
				continue;
			ELFSection fake = default;
			fake.mIndex = (.)mFakeSections.Count;
			fake.mType = ELF.SHT_PROGBITS;
			fake.mFlags = ELF.SHF_ALLOC | ELF.SHF_EXECINSTR;
			fake.mAddr = segment.mVAddr;
			fake.mSize = segment.mMemSize;
			fake.mOffset = segment.mOffset;
			fake.mName = (.)mFakeSectionStrings.Length;
			mFakeSectionStrings.AppendF("PT_LOAD#{}", segment.mIndex);
			mFakeSectionStrings.Append('\0');
			mFakeSections.Add(fake);
		}
	}

	public Result<ELFSection, StringView> GetSection(uint32 index)
	{
		let sections = Try!(Sections());
		if (index >= sections.Length)
			return .Err(Text("invalid section index: {}", index));
		return sections[index];
	}

	public Result<Span<ELFSegment>, StringView> Segments()
	{
		if (mHasSegments)
			return Span<ELFSegment>(mSegments.Ptr, mSegments.Count);
		let count = Try!(PhNum());
		if ((count != 0) && (mHeader.mPhEntSize != SegmentSize))
			return .Err(Text("invalid e_phentsize: {}", mHeader.mPhEntSize));
		let size = (uint64)count * mHeader.mPhEntSize;
		let start = mHeader.mPhOff;
		if ((start &+ size < start) || (start &+ size > Size))
			return .Err(Text("program headers are longer than binary of size {}: e_phoff = 0x{1:x}, e_phnum = {2}, e_phentsize = {3}", Size, start, count, mHeader.mPhEntSize));
		mHasSegments = true;
		let d = Data;
		for (uint32 i < count)
		{
			var c = DataExtractor.Cursor(start + (uint64)i * (uint64)SegmentSize);
			ELFSegment s = default;
			s.mIndex = i;
			s.mType = d.U32(ref c);
			if (mIs64)
				s.mFlags = d.U32(ref c);
			s.mOffset = d.Address(ref c);
			s.mVAddr = d.Address(ref c);
			s.mPAddr = d.Address(ref c);
			s.mFileSize = d.Address(ref c);
			s.mMemSize = d.Address(ref c);
			if (!mIs64)
				s.mFlags = d.U32(ref c);
			s.mAlign = d.Address(ref c);
			mSegments.Add(s);
		}
		return Span<ELFSegment>(mSegments.Ptr, mSegments.Count);
	}

	// Texts that name sections in messages.

	public StringView SectionTypeName(uint32 type) => ELFNames.SectionType(mHeader.mMachine, type);

	StringView IndexForError(ELFSection section) => (Sections() case .Ok) ? Text("[index {}]", section.mIndex) : "[unknown index]";

	public StringView Describe(ELFSection section) => Text("{} section with index {}", SectionTypeName(section.mType), section.mIndex);

	// Contents.

	/// The place of a section's contents that consist of items of a size. A size of one goes without a check of sh_entsize.
	public Result<(uint64 start, uint64 count), StringView> ContentsRange(ELFSection section, int itemSize)
	{
		if ((section.mEntSize != (.)itemSize) && (itemSize != 1))
			return .Err(Text("section {} has invalid sh_entsize: expected {}, but got {}", IndexForError(section), itemSize, section.mEntSize));
		let offset = section.mOffset;
		let size = section.mSize;
		if (size % (uint64)itemSize != 0)
			return .Err(Text("section {} has an invalid sh_size ({}) which is not a multiple of its sh_entsize ({})", IndexForError(section), size, section.mEntSize));
		if (Wrap(uint64.MaxValue) - offset < size)
			return .Err(Text("section {0} has a sh_offset (0x{1:x}) + sh_size (0x{2:x}) that cannot be represented", IndexForError(section), offset, size));
		if (offset + size > Size)
			return .Err(Text("section {0} has a sh_offset (0x{1:x}) + sh_size (0x{2:x}) that is greater than the file size (0x{3:x})", IndexForError(section), offset, size, Size));
		return (offset, size / (uint64)itemSize);
	}

	public Result<Span<uint8>, StringView> Contents(ELFSection section)
	{
		let range = Try!(ContentsRange(section, 1));
		return mData.Slice((int)range.start, (int)range.count);
	}

	public Result<Span<uint8>, StringView> SegmentContents(ELFSegment segment)
	{
		let offset = segment.mOffset;
		let size = segment.mFileSize;
		if (Wrap(uint64.MaxValue) - offset < size)
			return .Err(Text("program header [index {0}] has a p_offset (0x{1:x}) + p_filesz (0x{2:x}) that cannot be represented", segment.mIndex, offset, size));
		if (offset + size > Size)
			return .Err(Text("program header  [index {0}] has a p_offset (0x{1:x}) + p_filesz (0x{2:x}) that is greater than the file size (0x{3:x})", segment.mIndex, offset, size, Size));
		return mData.Slice((int)offset, (int)size);
	}

	/// The contents with the terminator of the last string.
	public Result<StringView, StringView> StringTable(ELFSection section, WarningHandler warn = null)
	{
		if (section.mType != ELF.SHT_STRTAB)
		{
			let message = Text("invalid sh_type for string table section {}: expected SHT_STRTAB, but got {}", IndexForError(section), SectionTypeName(section.mType));
			if (warn == null)
				return .Err(message);
			warn(message);
		}
		let data = Try!(Contents(section));
		if (data.IsEmpty)
			return .Err(Text("SHT_STRTAB string table section {} is empty", IndexForError(section)));
		if (data[data.Length - 1] != 0)
			return .Err(Text("SHT_STRTAB string table section {} is non-null terminated", IndexForError(section)));
		return StringView((char8*)data.Ptr, data.Length);
	}

	public Result<StringView, StringView> SectionStringTable(WarningHandler warn = null)
	{
		let sections = Try!(Sections());
		let index = Try!(ShStrNdx());
		if ((index == ELF.SHN_XINDEX) && sections.IsEmpty)
			return .Err("e_shstrndx == SHN_XINDEX, but the section header table is empty");
		if (index == 0)
			return StringView(mFakeSectionStrings);
		if (index >= (.)sections.Length)
			return .Err(Text("section header string table index {} does not exist", index));
		return StringTable(sections[index], warn);
	}

	public Result<StringView, StringView> SectionName(ELFSection section, StringView table)
	{
		if (section.mName == 0)
			return StringView("");
		if (section.mName >= table.Length)
			return .Err(Text("a section {0} has an invalid sh_name (0x{1:x}) offset which goes past the end of the section name string table", IndexForError(section), section.mName));
		return CStr(table, section.mName);
	}

	public Result<StringView, StringView> SectionName(ELFSection section, WarningHandler warn = null) => SectionName(section, Try!(SectionStringTable(warn)));

	public Result<StringView, StringView> StringTableForSymtab(ELFSection section)
	{
		if ((section.mType != ELF.SHT_SYMTAB) && (section.mType != ELF.SHT_DYNSYM))
			return .Err("invalid sh_type for symbol table, expected SHT_SYMTAB or SHT_DYNSYM");
		return StringTable(Try!(GetSection(section.mLink)));
	}

	public Result<StringView, StringView> LinkAsStrtab(ELFSection section)
	{
		switch (GetSection(section.mLink))
		{
		case .Err(let error): return .Err(Text("invalid section linked to {}: {}", Describe(section), error));
		case .Ok(let table):
			if (StringTable(table) case .Err(let error))
				return .Err(Text("invalid string table linked to {}: {}", Describe(section), error));
			return StringTable(table);
		}
	}

	// Symbols.

	/// The symbol at a place that is known to be inside of the file.
	public ELFSymbol DecodeSymbol(uint64 offset, uint32 index)
	{
		var c = DataExtractor.Cursor(offset);
		let d = Data;
		ELFSymbol s;
		s.mIndex = index;
		s.mPlace = offset;
		s.mName = d.U32(ref c);
		if (mIs64)
		{
			s.mInfo = d.U8(ref c);
			s.mOther = d.U8(ref c);
			s.mShndx = d.U16(ref c);
			s.mValue = d.U64(ref c);
			s.mSize = d.U64(ref c);
		}
		else
		{
			s.mValue = d.U32(ref c);
			s.mSize = d.U32(ref c);
			s.mInfo = d.U8(ref c);
			s.mOther = d.U8(ref c);
			s.mShndx = d.U16(ref c);
		}
		return s;
	}

	public Result<ELFSymbols, StringView> Symbols(ELFSection? table)
	{
		if (table == null)
			return ELFSymbols(this, 0, 0);
		let range = Try!(ContentsRange(table.Value, SymbolSize));
		return ELFSymbols(this, range.start, range.count);
	}

	/// The place of an entry of a section.
	public Result<uint64, StringView> GetEntry(ELFSection section, uint32 entry, int itemSize)
	{
		let range = Try!(ContentsRange(section, itemSize));
		if (entry >= range.count)
			return .Err(Text("can't read an entry at 0x{0:x}: it goes past the end of the section (0x{1:x})", (uint64)entry * (.)itemSize, section.mSize));
		return range.start + (uint64)entry * (uint64)itemSize;
	}

	public Result<ELFSymbol, StringView> GetSymbolEntry(ELFSection section, uint32 entry) => DecodeSymbol(Try!(GetEntry(section, entry, SymbolSize)), entry);

	public Result<ELFSymbol, StringView> GetSymbol(ELFSection section, uint32 index)
	{
		let symbols = Try!(Symbols(section));
		if (index >= symbols.mCount)
			return .Err(Text("unable to get symbol from section {}: invalid symbol index ({})", IndexForError(section), index));
		return symbols[index];
	}

	public Result<StringView, StringView> SymbolName(ELFSymbol symbol, StringView strings)
	{
		if (symbol.mName >= strings.Length)
			return .Err(Text("st_name (0x{0:x}) is past the end of the string table of size 0x{1:x}", symbol.mName, strings.Length));
		return CStr(strings, symbol.mName);
	}

	public Result<ELFWords, StringView> SHNDXTable(ELFSection section)
	{
		let range = Try!(ContentsRange(section, 4));
		let table = Try!(GetSection(section.mLink));
		if ((table.mType != ELF.SHT_SYMTAB) && (table.mType != ELF.SHT_DYNSYM))
			return .Err(Text("SHT_SYMTAB_SHNDX section is linked with {} section (expected SHT_SYMTAB/SHT_DYNSYM)", SectionTypeName(table.mType)));
		let symbols = table.mSize / (uint64)SymbolSize;
		if (range.count != symbols)
			return .Err(Text("SHT_SYMTAB_SHNDX has {} entries, but the symbol table associated has {}", range.count, symbols));
		return ELFWords(this, range.start, range.count);
	}

	public Result<uint32, StringView> ExtendedSectionIndex(ELFSymbol symbol, ELFWords table)
	{
		if (table.mFile == null)
			return .Err(Text("found an extended symbol index ({}), but unable to locate the extended symbol index table", symbol.mIndex));
		if (table.Get(symbol.mIndex, let value) case .Err(let error))
			return .Err(Text("unable to read an extended symbol table at index {}: {}", symbol.mIndex, error));
		return value;
	}

	/// Zero for undefined symbols and those with a reserved index.
	public Result<uint32, StringView> SectionIndex(ELFSymbol symbol, ELFWords shndxTable)
	{
		if (symbol.mShndx == ELF.SHN_XINDEX)
			return ExtendedSectionIndex(symbol, shndxTable);
		return symbol.IsReserved ? 0 : (uint32)symbol.mShndx;
	}

	/// The section a symbol is in, if any.
	public Result<ELFSection?, StringView> SectionOf(ELFSymbol symbol, ELFWords shndxTable)
	{
		let index = Try!(SectionIndex(symbol, shndxTable));
		if (index == 0)
			return (ELFSection?)null;
		return (ELFSection?)Try!(GetSection(index));
	}

	// Relocations.

	/// Relocations at a place that is known to be inside of the file.
	public ELFReloc DecodeReloc(uint64 offset, bool hasAddend)
	{
		var c = DataExtractor.Cursor(offset);
		let d = Data;
		let place = d.Address(ref c);
		let info = d.Address(ref c);
		let addend = hasAddend ? d.Signed(ref c, WordSize) : 0;
		return MakeReloc(place, info, addend, hasAddend);
	}

	public ELFReloc MakeReloc(uint64 offset, uint64 info, int64 addend, bool hasAddend)
	{
		ELFReloc r;
		r.mOffset = offset;
		r.mInfo = info;
		r.mAddend = addend;
		r.mHasAddend = hasAddend;
		if (!mIs64)
		{
			r.mSymbol = (uint32)info >> 8;
			r.mType = (uint8)info;
			return r;
		}
		// Little endian mips64 has the symbol first and then the types from last to first, each in its own bytes.
		var rest = info;
		if (IsMips64EL)
			rest = (info << 32) | ((info >> 8) & 0xFF000000) | ((info >> 24) & 0x00FF0000) | ((info >> 40) & 0x0000FF00) | ((info >> 56) & 0x000000FF);
		r.mSymbol = (.)(rest >> 32);
		r.mType = (uint32)rest;
		return r;
	}

	/// The relocations of SHT_REL and SHT_RELA sections.
	public Result<void, StringView> Relocations(ELFSection section, List<ELFReloc> relocs)
	{
		let hasAddend = section.mType == ELF.SHT_RELA;
		let size = hasAddend ? RelaSize : RelSize;
		let range = Try!(ContentsRange(section, size));
		relocs.Reserve(relocs.Count + (int)range.count);
		for (uint64 i < range.count)
			relocs.Add(DecodeReloc(range.start + i * (uint64)size, hasAddend));
		return .Ok;
	}

	/// The words of a SHT_RELR section, or of the place in the file that the dynamic table names.
	public void DecodeRelrs(ELFWords words, List<ELFReloc> relocs)
	{
		let type = GetRelativeRelocationType(mHeader.mMachine);
		let size = (uint64)WordSize;
		uint64 base_ = 0;
		void Add(uint64 offset)
		{
			relocs.Add(.() { mOffset = Wrap(offset), mInfo = type, mType = type });
		}
		for (uint64 i < words.mCount)
		{
			var entry = words[i];
			if ((entry & 1) == 0)
			{
				Add(entry);
				base_ = entry &+ size;
				continue;
			}
			uint64 offset = base_;
			while (true)
			{
				entry >>= 1;
				if (entry == 0)
					break;
				if ((entry & 1) != 0)
					Add(offset);
				offset &+= size;
			}
			base_ &+= (8 * size - 1) * size;
		}
	}

	/// The number of relocations times eight, plus flags.
	public Result<uint64, StringView> CrelHeader(Span<uint8> content)
	{
		var c = DataExtractor.Cursor(0);
		let header = DataExtractor(content, mIsLE).ULEB128(ref c);
		return c.HasFailed ? .Err(Text("{}", c.mError)) : header;
	}

	/// The relocations up to the first error stay in the list.
	public Result<void, StringView> DecodeCrel(Span<uint8> content, List<ELFReloc> relocs, out bool hasAddend)
	{
		let d = DataExtractor(content, true, 8);
		var c = DataExtractor.Cursor(0);
		let header = d.ULEB128(ref c);
		hasAddend = (header & ELF.CREL_HDR_ADDEND) != 0;
		let flagBits = hasAddend ? 3 : 2;
		let shift = (int)(header % ELF.CREL_HDR_ADDEND);
		uint64 offset = 0;
		uint64 addend = 0;
		uint32 symbol = 0;
		uint32 type = 0;
		for (uint64 rest = header / 8; rest != 0; rest--)
		{
			let b = d.U8(ref c);
			offset &+= (uint64)b >> flagBits;
			if (b >= 0x80)
				offset &+= (d.ULEB128(ref c) << (7 - flagBits)) &- (0x80UL >> flagBits);
			if ((b & 1) != 0)
				symbol &+= (uint32)d.SLEB128(ref c);
			if ((b & 2) != 0)
				type &+= (uint32)d.SLEB128(ref c);
			if (((b & 4) & header) != 0)
				addend &+= (uint64)d.SLEB128(ref c);
			if (c.HasFailed)
				break;
			relocs.Add(.()
				{
					mOffset = Wrap(offset << shift),
					mInfo = mIs64 ? (((uint64)symbol << 32) | type) : (((uint64)(symbol & 0xFFFFFF) << 8) | (uint8)type),
					mSymbol = mIs64 ? symbol : (symbol & 0xFFFFFF),
					mType = mIs64 ? type : (uint8)type,
					mAddend = mIs64 ? (int64)addend : (int32)addend,
					mHasAddend = hasAddend
				});
		}
		return c.HasFailed ? .Err(Text("{}", c.mError)) : .Ok;
	}

	public Result<void, StringView> AndroidRelocations(ELFSection section, List<ELFReloc> relocs)
	{
		let content = Try!(Contents(section));
		if ((content.Length < 4) || (StringView((char8*)content.Ptr, 4) != "APS2"))
			return .Err("invalid packed relocation header");
		let d = DataExtractor(content, mIsLE, (.)WordSize);
		var c = DataExtractor.Cursor(4);
		var rest = (uint64)d.SLEB128(ref c);
		var offset = (uint64)d.SLEB128(ref c);
		uint64 addend = 0;
		if (c.HasFailed)
			return .Err(Text("{}", c.mError));
		while (rest != 0)
		{
			let inGroup = (uint64)d.SLEB128(ref c);
			if (c.HasFailed)
				return .Err(Text("{}", c.mError));
			if (inGroup > rest)
				return .Err("relocation group unexpectedly large");
			rest -= inGroup;
			let flags = (uint64)d.SLEB128(ref c);
			let byInfo = (flags & ELF.RELOCATION_GROUPED_BY_INFO_FLAG) != 0;
			let byOffsetDelta = (flags & ELF.RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG) != 0;
			let byAddend = (flags & ELF.RELOCATION_GROUPED_BY_ADDEND_FLAG) != 0;
			let hasAddend = (flags & ELF.RELOCATION_GROUP_HAS_ADDEND_FLAG) != 0;
			let offsetDelta = byOffsetDelta ? (uint64)d.SLEB128(ref c) : 0;
			let info = byInfo ? (uint64)d.SLEB128(ref c) : 0;
			if (byAddend && hasAddend)
				addend &+= (uint64)d.SLEB128(ref c);
			if (!hasAddend)
				addend = 0;
			for (uint64 i = 0; !c.HasFailed && (i != inGroup); i++)
			{
				offset &+= byOffsetDelta ? offsetDelta : (uint64)d.SLEB128(ref c);
				let relocInfo = byInfo ? info : (uint64)d.SLEB128(ref c);
				if (hasAddend && !byAddend)
					addend &+= (uint64)d.SLEB128(ref c);
				if (byInfo && byOffsetDelta && (!hasAddend || byAddend) && (inGroup > Size * 64))
					return .Err("relocation group unexpectedly large");
				relocs.Add(MakeReloc(Wrap(offset), Wrap(relocInfo), mIs64 ? (int64)addend : (int32)addend, true));
			}
			if (c.HasFailed)
				return .Err(Text("{}", c.mError));
		}
		return .Ok;
	}

	/// The sections that match along with their relocations, if any, in the order they were found.
	public Result<void, StringView> SectionAndRelocations(delegate bool(ELFSection section) isMatch, List<(ELFSection section, ELFSection? relocs)> pairs)
	{
		let places = scope Dictionary<uint32, int>();
		let errors = scope String();
		for (let section in Try!(Sections()))
		{
			if (isMatch(section) && places.TryAdd(section.mIndex, pairs.Count))
			{
				pairs.Add((section, null));
				continue;
			}
			if (!section.IsRelocations)
				continue;
			switch (GetSection(section.mInfo))
			{
			case .Err(let error):
				if (!errors.IsEmpty)
					errors.Append('\n');
				errors.AppendF("{}: failed to get a relocated section: {}", Describe(section), error);
			case .Ok(let target):
				if (!isMatch(target))
					break;
				if (places.TryAdd(target.mIndex, pairs.Count))
					pairs.Add((target, null));
				pairs[places[target.mIndex]].relocs = section;
			}
		}
		return errors.IsEmpty ? .Ok : .Err(mText.Own(errors));
	}

	public static uint32 GetRelativeRelocationType(uint32 machine)
	{
		switch (machine)
		{
		case ELF.EM_X86_64: return ELF.R_X86_64_RELATIVE;
		case ELF.EM_386, ELF.EM_IAMCU: return ELF.R_386_RELATIVE;
		case ELF.EM_AARCH64: return ELF.R_AARCH64_RELATIVE;
		case ELF.EM_ARM: return ELF.R_ARM_RELATIVE;
		case ELF.EM_ARC_COMPACT, ELF.EM_ARC_COMPACT2: return ELF.R_ARC_RELATIVE;
		case ELF.EM_HEXAGON: return ELF.R_HEX_RELATIVE;
		case ELF.EM_PPC64: return ELF.R_PPC64_RELATIVE;
		case ELF.EM_RISCV: return ELF.R_RISCV_RELATIVE;
		case ELF.EM_S390: return ELF.R_390_RELATIVE;
		case ELF.EM_SPARC, ELF.EM_SPARC32PLUS, ELF.EM_SPARCV9: return ELF.R_SPARC_RELATIVE;
		case ELF.EM_CSKY: return ELF.R_CKCORE_RELATIVE;
		case ELF.EM_VE: return ELF.R_VE_RELATIVE;
		case ELF.EM_LOONGARCH: return ELF.R_LARCH_RELATIVE;
		default: return 0;
		}
	}

	public static StringView RelocationTypeName(uint32 machine, uint32 type)
	{
		let names = ELFNames.RelocsOf(machine);
		// The numbers are close to the places in the table.
		if ((type < names.Length) && (names[type].1 == type))
			return names[type].0;
		int low = 0;
		int high = names.Length;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (names[middle].1 < type)
				low = middle + 1;
			else
				high = middle;
		}
		return ((low < names.Length) && (names[low].1 == type)) ? names[low].0 : "Unknown";
	}

	public void AppendRelocationTypeName(uint32 type, String strBuffer)
	{
		let machine = mHeader.mMachine;
		if (!IsMips64)
		{
			strBuffer.Append(RelocationTypeName(machine, type));
			return;
		}
		strBuffer.Append(RelocationTypeName(machine, type & 0xFF), "/", RelocationTypeName(machine, (type >> 8) & 0xFF), "/", RelocationTypeName(machine, (type >> 16) & 0xFF));
	}

	public static StringView RISCVVendorRelocationTypeName(uint32 type, StringView vendor)
	{
		for (let (name, reloc, value) in ELFNames.cRISCVVendorRelocs)
		{
			if ((value == type) && (name == vendor))
				return reloc;
		}
		return "Unknown";
	}

	// Dynamic linking.

	public static void AppendDynamicTag(uint32 machine, uint64 tag, String strBuffer)
	{
		Span<(StringView, uint32)> special = default;
		switch (machine)
		{
		case ELF.EM_AARCH64: special = ELFNames.cDynamicTagsAARCH64;
		case ELF.EM_HEXAGON: special = ELFNames.cDynamicTagsHEXAGON;
		case ELF.EM_MIPS: special = ELFNames.cDynamicTagsMIPS;
		case ELF.EM_PPC: special = ELFNames.cDynamicTagsPPC;
		case ELF.EM_PPC64: special = ELFNames.cDynamicTagsPPC64;
		case ELF.EM_RISCV: special = ELFNames.cDynamicTagsRISCV;
		default:
		}
		// The table of SPARC, unlike the others, is part of the list for all machines.
		Span<(StringView, uint32)>[3] tables = .(special, ELFNames.cDynamicTags, ELFNames.cDynamicTagsSPARC);
		for (let table in tables)
		{
			for (let (name, value) in table)
			{
				if (value == tag)
				{
					strBuffer.Append(name);
					return;
				}
			}
		}
		strBuffer.Append("<unknown:>0x");
		OutStream.AppendHex(strBuffer, tag);
	}

	public ELFDyn DecodeDyn(uint64 offset)
	{
		var c = DataExtractor.Cursor(offset);
		let d = Data;
		let tag = d.Signed(ref c, WordSize);
		return .(tag, d.Address(ref c));
	}

	/// The place and number of the entries of the dynamic table.
	public Result<(uint64 start, uint64 count), StringView> DynamicEntries()
	{
		(uint64 start, uint64 count) table = default;
		bool isFound = false;
		for (let segment in Try!(Segments()))
		{
			if (segment.mType != ELF.PT_DYNAMIC)
				continue;
			if (segment.mOffset > Size)
				return .Err("dynamic section offset past file size: corrupted ELF");
			table = (segment.mOffset, segment.mFileSize / (uint64)DynSize);
			// The upstream code reads on after the end of the file.
			if (table.count > (Size - segment.mOffset) / (uint64)DynSize)
				return .Err("dynamic section offset past file size: corrupted ELF");
			isFound = true;
			break;
		}
		if (table.count == 0)
		{
			for (let section in Try!(Sections()))
			{
				if (section.mType == ELF.SHT_DYNAMIC)
				{
					table = Try!(ContentsRange(section, DynSize));
					isFound = true;
					break;
				}
			}
			if (!isFound)
				return table;
		}
		if (table.count == 0)
			return .Err("invalid empty dynamic section");
		if (DecodeDyn(table.start + (table.count - 1) * (uint64)DynSize).mTag != ELF.DT_NULL)
			return .Err("dynamic sections must be DT_NULL terminated");
		return table;
	}

	/// The place in the file of an address, by the loadable segments.
	public Result<uint64, StringView> ToMappedOffset(uint64 address, WarningHandler warn = null)
	{
		let segments = Try!(Segments());
		let loads = scope List<ELFSegment>();
		bool isSorted = true;
		for (let segment in segments)
		{
			if (segment.mType != ELF.PT_LOAD)
				continue;
			if (!loads.IsEmpty && (segment.mVAddr < loads.Back.mVAddr))
				isSorted = false;
			loads.Add(segment);
		}
		if (!isSorted)
		{
			if (warn == null)
				return .Err("loadable segments are unsorted by virtual address");
			warn("loadable segments are unsorted by virtual address");
			loads.Sort(scope (a, b) => (a.mVAddr != b.mVAddr) ? (a.mVAddr <=> b.mVAddr) : (a.mIndex <=> b.mIndex));
		}
		ELFSegment? found = null;
		for (let segment in loads)
		{
			if (segment.mVAddr > address)
				break;
			found = segment;
		}
		if ((found == null) || (address - found.Value.mVAddr >= found.Value.mFileSize))
			return .Err(Text("virtual address is not in any segment: 0x{0:x}", address));
		let segment = found.Value;
		let offset = segment.mOffset &+ (address - segment.mVAddr);
		if (offset >= Size)
			return .Err(Text("can't map virtual address 0x{0:x} to the segment with index {1}: the segment ends at 0x{2:x}, which is greater than the file size (0x{3:x})", address, segment.mIndex + 1, Wrap(segment.mOffset &+ segment.mFileSize), Size));
		return offset;
	}

	/// The number of dynamic symbols where only the hash tables tell.
	public Result<uint64, StringView> DynSymtabSize()
	{
		let sections = Try!(Sections());
		for (let section in sections)
		{
			if (section.mType != ELF.SHT_DYNSYM)
				continue;
			if ((section.mEntSize == 0) || (section.mSize % section.mEntSize != 0))
				return .Err(Text("SHT_DYNSYM section has sh_size ({}) % sh_entsize ({}) that is not 0", section.mSize, section.mEntSize));
			return section.mSize / section.mEntSize;
		}
		if (!sections.IsEmpty)
			return 0;
		let table = Try!(DynamicEntries());
		uint64? hash = null;
		uint64? gnuHash = null;
		for (uint64 i < table.count)
		{
			let entry = DecodeDyn(table.start + i * (uint64)DynSize);
			if (entry.mTag == ELF.DT_HASH)
				hash = entry.mValue;
			else if (entry.mTag == ELF.DT_GNU_HASH)
				gnuHash = entry.mValue;
		}
		let d = Data;
		if (gnuHash != null)
		{
			let start = Try!(ToMappedOffset(gnuHash.Value));
			var c = DataExtractor.Cursor(start);
			let buckets = d.U32(ref c);
			let firstSymbol = d.U32(ref c);
			let maskWords = d.U32(ref c);
			if (buckets == 0)
				return (uint64)firstSymbol + 1;
			c.mOffset += 4 + (uint64)maskWords * (uint64)WordSize;
			uint64 last = 0;
			for (uint32 i = 0; (i < buckets) && !c.HasFailed; i++)
				last = Math.Max(last, d.U32(ref c));
			c.mOffset += (last - firstSymbol) * 4;
			while (((d.U32(ref c) & 1) == 0) && !c.HasFailed)
				last++;
			if (c.HasFailed)
				return .Err("no terminator found for GNU hash section before buffer end");
			return last + 1;
		}
		if (hash != null)
		{
			var offset = Try!(ToMappedOffset(hash.Value)) + 4;
			return d.U32(ref offset);
		}
		return 0;
	}

	// Notes.

	/// Calls action for each note. The error of a container that is not well-formed comes after the notes before it.
	public Result<void, StringView> ForEachNote(uint64 start, uint64 size, uint64 alignment, delegate Result<void, StringView>(ELFNote note) action)
	{
		if ((Wrap(start &+ size) > Size) || (Wrap(start &+ size) < start))
			return .Err(Text("invalid offset (0x{0:x}) or size (0x{1:x})", start, size));
		if ((alignment != 0) && (alignment != 1) && (alignment != 4) && (alignment != 8))
			return .Err(Text("alignment ({}) is not 4 or 8", alignment));
		let align = Math.Max(alignment, 4);
		let d = Data;
		uint64 rest = size;
		uint64 offset = start;
		while (rest != 0)
		{
			if (rest < 12)
				return .Err("ELF note overflows container");
			var c = DataExtractor.Cursor(offset);
			let nameSize = d.U32(ref c);
			let descSize = d.U32(ref c);
			ELFNote note = default;
			note.mType = d.U32(ref c);
			let descStart = (12 + (uint64)nameSize + align - 1) & ~(align - 1);
			let noteSize = descStart + (((uint64)descSize + align - 1) & ~(align - 1));
			if (noteSize > rest)
				return .Err("ELF note overflows container");
			if (nameSize != 0)
				note.mName = .((char8*)mData.Ptr + (int)offset + 12, nameSize - 1);
			if (descSize != 0)
				note.mDesc = mData.Slice((int)(offset + descStart), descSize);
			Try!(action(note));
			offset += noteSize;
			rest -= noteSize;
		}
		return .Ok;
	}

	// Versions.

	public Result<void, StringView> VersionDefinitions(ELFSection section, List<ELFVersion> versions, List<ELFVersionAux> auxes)
	{
		let strings = Try!(LinkAsStrtab(section));
		if (Contents(section) case .Err(let error))
			return .Err(Text("cannot read content of {}: {}", Describe(section), error));
		let content = Contents(section).Value;
		let d = DataExtractor(content, mIsLE);
		let size = (uint64)content.Length;
		uint64 offset = 0;
		for (uint32 i = 1; (i <= section.mInfo) && (i != 0); i++)
		{
			if (offset + 20 > size)
				return .Err(Text("invalid {}: version definition {} goes past the end of the section", Describe(section), i));
			if ((section.mOffset + offset) % 4 != 0)
				return .Err(Text("invalid {0}: found a misaligned version definition entry at offset 0x{1:x}", Describe(section), offset));
			var c = DataExtractor.Cursor(offset);
			let version = d.U16(ref c);
			if (version != 1)
				return .Err(Text("unable to dump {}: version {} is not yet supported", Describe(section), version));
			ELFVersion v = default;
			v.mOffset = (.)offset;
			v.mVersion = version;
			v.mFlags = d.U16(ref c);
			v.mIndex = d.U16(ref c);
			v.mCount = d.U16(ref c);
			v.mHash = d.U32(ref c);
			var auxOffset = offset + d.U32(ref c);
			let next = d.U32(ref c);
			v.mFirstAux = auxes.Count;
			for (uint32 k < v.mCount)
			{
				if ((section.mOffset + auxOffset) % 4 != 0)
					return .Err(Text("invalid {0}: found a misaligned auxiliary entry at offset 0x{1:x}", Describe(section), auxOffset));
				if (auxOffset + 8 > size)
					return .Err(Text("invalid {}: version definition {} refers to an auxiliary entry that goes past the end of the section", Describe(section), i));
				var a = DataExtractor.Cursor(auxOffset);
				let name = d.U32(ref a);
				auxOffset += d.U32(ref a);
				let text = (name < strings.Length) ? CStr(strings, name) : Text("<invalid vda_name: {}>", name);
				if (k == 0)
					v.mName = text;
				else
				{
					ELFVersionAux aux = default;
					aux.mOffset = (.)auxOffset;
					aux.mName = text;
					auxes.Add(aux);
				}
			}
			v.mAuxCount = auxes.Count - v.mFirstAux;
			versions.Add(v);
			offset += next;
		}
		return .Ok;
	}

	public Result<void, StringView> VersionDependencies(ELFSection section, List<ELFVersion> versions, List<ELFVersionAux> auxes, WarningHandler warn = null)
	{
		StringView strings = default;
		switch (LinkAsStrtab(section))
		{
		case .Ok(let table): strings = table;
		case .Err(let error):
			if (warn == null)
				return .Err(error);
			warn(error);
		}
		if (Contents(section) case .Err(let error))
			return .Err(Text("cannot read content of {}: {}", Describe(section), error));
		let content = Contents(section).Value;
		let d = DataExtractor(content, mIsLE);
		let size = (uint64)content.Length;
		uint64 offset = 0;
		for (uint32 i = 1; (i <= section.mInfo) && (i != 0); i++)
		{
			// The size is the one of a definition, as in the upstream code.
			if (offset + 20 > size)
				return .Err(Text("invalid {}: version dependency {} goes past the end of the section", Describe(section), i));
			if ((section.mOffset + offset) % 4 != 0)
				return .Err(Text("invalid {0}: found a misaligned version dependency entry at offset 0x{1:x}", Describe(section), offset));
			var c = DataExtractor.Cursor(offset);
			let version = d.U16(ref c);
			if (version != 1)
				return .Err(Text("unable to dump {}: version {} is not yet supported", Describe(section), version));
			ELFVersion v = default;
			v.mOffset = (.)offset;
			v.mVersion = version;
			v.mCount = d.U16(ref c);
			let file = d.U32(ref c);
			v.mName = (file < strings.Length) ? CStr(strings, file) : Text("<corrupt vn_file: {}>", file);
			var auxOffset = offset + d.U32(ref c);
			let next = d.U32(ref c);
			v.mFirstAux = auxes.Count;
			for (uint32 k < v.mCount)
			{
				if ((section.mOffset + auxOffset) % 4 != 0)
					return .Err(Text("invalid {0}: found a misaligned auxiliary entry at offset 0x{1:x}", Describe(section), auxOffset));
				if (auxOffset + 16 > size)
					return .Err(Text("invalid {}: version dependency {} refers to an auxiliary entry that goes past the end of the section", Describe(section), i));
				var a = DataExtractor.Cursor(auxOffset);
				ELFVersionAux aux;
				aux.mOffset = (.)auxOffset;
				aux.mHash = d.U32(ref a);
				aux.mFlags = d.U16(ref a);
				aux.mOther = d.U16(ref a);
				let name = d.U32(ref a);
				aux.mName = (name < strings.Length) ? CStr(strings, name) : "<corrupt>";
				auxes.Add(aux);
				auxOffset += d.U32(ref a);
			}
			v.mAuxCount = auxes.Count - v.mFirstAux;
			versions.Add(v);
			offset += next;
		}
		return .Ok;
	}

	/// The names of the version indices that the sections define.
	public Result<void, StringView> LoadVersionMap(ELFSection? verNeed, ELFSection? verDef, List<ELFVersionEntry> map)
	{
		map.Add(.("", false, true));
		map.Add(.("", false, true));
		void Insert(uint32 index, StringView name, bool isVerDef)
		{
			while (map.Count <= index)
				map.Add(.("", false, false));
			map[index] = .(name, isVerDef, true);
		}
		let versions = scope List<ELFVersion>();
		let auxes = scope List<ELFVersionAux>();
		if (verDef != null)
		{
			Try!(VersionDefinitions(verDef.Value, versions, auxes));
			for (let version in versions)
				Insert(version.mIndex & ELF.VERSYM_VERSION, version.mName, true);
		}
		if (verNeed != null)
		{
			versions.Clear();
			auxes.Clear();
			Try!(VersionDependencies(verNeed.Value, versions, auxes));
			for (let aux in auxes)
				Insert(aux.mOther & ELF.VERSYM_VERSION, aux.mName, false);
		}
		return .Ok;
	}

	public Result<StringView, StringView> SymbolVersionByIndex(uint32 index, List<ELFVersionEntry> map, bool isHidden, out bool isDefault)
	{
		isDefault = false;
		let version = index & ELF.VERSYM_VERSION;
		if ((version == ELF.VER_NDX_LOCAL) || (version == ELF.VER_NDX_GLOBAL))
			return StringView("");
		if ((version >= map.Count) || !map[version].mIsPresent)
			return .Err(Text("SHT_GNU_versym section refers to a version index {} which is missing", version));
		let entry = map[version];
		isDefault = entry.mIsVerDef && !isHidden && ((index & ELF.VERSYM_HIDDEN) == 0);
		return entry.mName;
	}

	// Segments and sections.

	bool CheckSectionOffsets(ELFSegment segment, ELFSection section)
	{
		if (section.mType == ELF.SHT_NOBITS)
			return true;
		if (section.mOffset < segment.mOffset)
			return false;
		let end = Wrap(segment.mOffset &+ segment.mFileSize);
		// Only non-empty sections can be at the end of a segment.
		return Wrap(section.mOffset &+ ((section.mSize == 0) ? 1 : section.mSize)) <= end;
	}

	bool CheckSectionVMA(ELFSegment segment, ELFSection section)
	{
		if ((section.mFlags & ELF.SHF_ALLOC) == 0)
			return true;
		if (section.mAddr < segment.mVAddr)
			return false;
		let isTbss = (section.mType == ELF.SHT_NOBITS) && ((section.mFlags & ELF.SHF_TLS) != 0);
		let isTbssInNonTLS = isTbss && (segment.mType != ELF.PT_TLS);
		let size = ((section.mSize == 0) || isTbssInNonTLS) ? 1 : section.mSize;
		return Wrap(section.mAddr &+ size) <= Wrap(segment.mVAddr &+ segment.mMemSize);
	}

	public bool IsSectionInSegment(ELFSegment segment, ELFSection section) => CheckSectionOffsets(segment, section) && CheckSectionVMA(segment, section);

	public static uint32 HashSysV(StringView name)
	{
		uint32 h = 0;
		for (let c in name.RawChars)
		{
			h = (h << 4) &+ (uint8)c;
			h ^= (h >> 24) & 0xF0;
		}
		return h & 0x0FFFFFFF;
	}

	public static uint32 HashGnu(StringView name)
	{
		uint32 h = 5381;
		for (let c in name.RawChars)
			h = h &* 33 &+ (uint8)c;
		return h;
	}
}

/// The symbols of a table inside of a file.
struct ELFSymbols
{
	public ELFFile mFile;
	public uint64 mStart, mCount;

	public this(ELFFile file, uint64 start, uint64 count)
	{
		mFile = file;
		mStart = start;
		mCount = count;
	}

	public ELFSymbol this[uint64 index] => mFile.DecodeSymbol(mStart + index * (uint64)mFile.SymbolSize, (.)index);
}

/// Words of a file, four bytes each unless mSize says otherwise. Without a file there is no table.
struct ELFWords
{
	public ELFFile mFile;
	public uint64 mStart, mCount;
	public int mSize;
	/// Whether the table has no known end other than that of the file.
	public bool mIsOpen;

	public this(ELFFile file, uint64 start, uint64 count, int size = 4)
	{
		mFile = file;
		mStart = start;
		mCount = count;
		mSize = size;
		mIsOpen = false;
	}

	/// The words from a place up to the end of the file.
	public static Self Open(ELFFile file, uint64 start, int size = 4)
	{
		var words = Self(file, start, (file.Size - start) / (uint64)size, size);
		words.mIsOpen = true;
		return words;
	}

	/// Zero outside of the file.
	public uint64 this[uint64 index]
	{
		get
		{
			var offset = mStart + index * (uint64)mSize;
			return mFile.Data.Unsigned(ref offset, mSize);
		}
	}

	public Result<void, StringView> Get(uint64 index, out uint32 value)
	{
		value = 0;
		if (mIsOpen)
		{
			if (mStart + (index + 1) * (uint64)mSize > mFile.Size)
				return .Err("can't read past the end of the file");
		}
		else if (index >= mCount)
			return .Err(mFile.Text("the index is greater than or equal to the number of entries ({})", mCount));
		value = (.)this[index];
		return .Ok;
	}
}
