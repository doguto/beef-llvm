// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/WinCOFFObjectWriter.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.MC;

/// Writes a COFF object. Images of Windows have this format, too, but the linker makes those.
abstract class WinCOFFObjectWriter : MCObjectWriter
{
	enum AuxiliaryKind : uint8
	{
		case None, WeakExternal, SectionDefinition, File;
	}

	class Symbol
	{
		public String mName = new .() ~ delete _;
		public MCSymbol mSource;
		public Section mSection;
		/// What a weak external symbol stands for if nothing else defines it.
		public Symbol mOther;
		public uint32 mValue;
		public int32 mSectionNumber;
		public uint16 mType;
		public uint8 mStorageClass;
		public uint32 mIndex;
		public AuxiliaryKind mAuxiliary;
		public uint32 mWeakCharacteristics;
		/// The contents of the auxiliary symbols of a file, padded with zeros
		public List<uint8> mFileName ~ delete _;

		// Of the definition of a section
		public uint32 mLength;
		public uint16 mRelocationCount;
		public uint32 mChecksum;
		public int32 mNumber;
		public uint8 mSelection;

		public this(StringView name)
		{
			mName.Set(name);
		}
	}

	struct Relocation
	{
		public uint32 mAddress;
		public Symbol mSymbol;
		public uint16 mType;
	}

	class Section
	{
		public MCSection mSource;
		public Symbol mSymbol;
		public int32 mNumber;
		public uint32 mCharacteristics;
		public uint32 mSize;
		public uint32 mDataOffset;
		public uint32 mRelocationOffset;
		public uint16 mRelocationCount;
		public List<Relocation> mRelocations = new .() ~ delete _;

		public bool IsUninitialized => (mCharacteristics & COFF.IMAGE_SCN_CNT_UNINITIALIZED_DATA) != 0;
		public bool IsAssociative => mSymbol.mSelection == COFF.IMAGE_COMDAT_SELECT_ASSOCIATIVE;
		/// Whether the first relocation has their number because it is too large for the header.
		public bool HasManyRelocations => mRelocations.Count >= 0xffff;
	}

	const int cNameSize = 8;
	const int cSectionSize = 40;
	const int cRelocationSize = 10;
	const int cMaxSections16 = 65279;
	const uint8[16] cBigObjMagic = .(0xc7, 0xa1, 0xba, 0xd1, 0xee, 0xba, 0xa9, 0x4b, 0xaf, 0x20, 0xfa, 0xf6, 0x6a, 0xa4, 0xdc, 0xb8);

	/// A COFF.IMAGE_FILE_MACHINE_ constant
	protected readonly uint16 mMachine;
	/// Notes the time in the file.
	public bool mIsIncrementalLinkerCompatible;

	List<Section> mSections = new .() ~ DeleteContainerAndItems!(_);
	List<Symbol> mSymbols = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<MCSection, Section> mSectionMap = new .() ~ delete _;
	Dictionary<MCSymbol, Symbol> mSymbolMap = new .() ~ delete _;
	List<Symbol> mWeakDefaults = new .() ~ delete _;
	List<String> mFileNames = new .() ~ DeleteContainerAndItems!(_);
	StringTableBuilder mStrings = new .(.COFF) ~ delete _;
	/// How often a function calls another one
	public List<(MCSymbol from, MCSymbol to, uint64 count)> mCGProfile = new .() ~ delete _;
	/// There are more sections than the usual header can count.
	bool mUsesBigObj;
	uint32 mSymbolTableOffset;
	uint32 mSymbolCount;

	int SymbolSize => mUsesBigObj ? 20 : 18;

	protected this(MCContext context, List<uint8> output, uint16 machine) : base(context, output)
	{
		mMachine = machine;
	}

	protected abstract uint16 GetRelocType(MCValue target, MCFixup fixup, bool isCrossSection);

	public override void AddFileName(StringView name) => mFileNames.Add(new .(name));

	// Linkers depend on relocations between functions, even in the same section: /INCREMENTAL makes them point to thunks, and /GUARD:CF takes them for a
	// list of the functions whose address is taken.
	static bool IsFunction(MCSymbol symbol) => (symbol.mCOFFType >> COFF.SCT_COMPLEX_TYPE_SHIFT) == COFF.IMAGE_SYM_DTYPE_FUNCTION;

	public override bool IsPCRelFullyResolved(MCSymbol symbol, MCFragment from) => !IsFunction(symbol) && (symbol.Section == from.mParent);

	public override bool IsSymbolRefDifferenceFullyResolved(MCSymbol symbol, MCSymbol from, bool inSet)
	{
		if (symbol.IsUndefined || from.IsUndefined || !symbol.IsInSection || !from.IsInSection)
			return false;
		return !IsFunction(symbol) && (symbol.Section == from.Section);
	}

	/// The number of a section, once the layout is final.
	public int32 GetSectionNumber(MCSection section) => mSectionMap[section].mNumber;

	Symbol CreateSymbol(StringView name) => mSymbols.Add(.. new .(name));

	Symbol GetOrCreateSymbol(MCSymbol source)
	{
		if (!mSymbolMap.TryGetValue(source, var symbol))
		{
			symbol = CreateSymbol(source.mName);
			mSymbolMap[source] = symbol;
		}
		return symbol;
	}

	// Before the relocations

	void DefineSection(MCSection source)
	{
		let section = mSections.Add(.. new .());
		let symbol = CreateSymbol(source.mName);
		section.mSource = source;
		section.mSymbol = symbol;
		mSymbolMap[source.mBegin] = symbol;
		mSectionMap[source] = section;
		symbol.mSection = section;
		symbol.mStorageClass = (.)COFF.IMAGE_SYM_CLASS_STATIC;
		symbol.mAuxiliary = .SectionDefinition;
		symbol.mSelection = (.)source.mSelection;
		if ((source.mSelection != COFF.IMAGE_COMDAT_SELECT_ASSOCIATIVE) && (source.mGroup != null))
		{
			let comdat = GetOrCreateSymbol(source.mGroup);
			if (comdat.mSection != null)
				Runtime.FatalError("two sections have the same comdat");
			comdat.mSection = section;
		}
		if (source.mAlignment > 8192)
			Runtime.FatalError(scope $"section '{source.mName}': an alignment of {source.mAlignment} bytes is too large for a COFF file");
		section.mCharacteristics = source.mFlags | (COFF.IMAGE_SCN_ALIGN_1BYTES * (uint32)(MathExtras.Log2(source.mAlignment) + 1));
	}

	uint32 GetSymbolValue(MCSymbol symbol)
	{
		if (symbol.IsCommon && symbol.mIsExternal)
			return (.)symbol.CommonSize;
		return mAsm.TryGetSymbolOffset(symbol, let offset) ? (.)offset : 0;
	}

	/// What an alias stands for, if that is visible outside of the file.
	Symbol GetLinkedSymbol(MCSymbol symbol)
	{
		let target = symbol.IsVariable ? symbol.mValue as MCSymbolRefExpr : null;
		if (target == null)
			return null;
		return (target.mSymbol.IsUndefined || target.mSymbol.mIsExternal) ? GetOrCreateSymbol(target.mSymbol) : null;
	}

	void DefineSymbol(MCSymbol source)
	{
		let baseSymbol = mAsm.GetBaseSymbol(source);
		Section section = null;
		if ((baseSymbol != null) && baseSymbol.IsInSection)
			mSectionMap.TryGetValue(baseSymbol.Section, out section);

		let symbol = GetOrCreateSymbol(source);
		Symbol local = null;
		if (source.mWeakCharacteristics != 0)
		{
			symbol.mStorageClass = (.)COFF.IMAGE_SYM_CLASS_WEAK_EXTERNAL;
			symbol.mSection = null;
			var fallback = GetLinkedSymbol(source);
			if (fallback == null)
			{
				fallback = CreateSymbol(scope $".weak.{source.mName}.default");
				if (section == null)
					fallback.mSectionNumber = COFF.IMAGE_SYM_ABSOLUTE;
				else
					fallback.mSection = section;
				mWeakDefaults.Add(fallback);
				local = fallback;
			}
			symbol.mOther = fallback;
			symbol.mAuxiliary = .WeakExternal;
			symbol.mWeakCharacteristics = source.mWeakCharacteristics;
		}
		else
		{
			if (baseSymbol == null)
				symbol.mSectionNumber = COFF.IMAGE_SYM_ABSOLUTE;
			else
				symbol.mSection = section;
			local = symbol;
		}

		if (local != null)
		{
			local.mValue = GetSymbolValue(source);
			local.mType = source.mCOFFType;
			local.mStorageClass = (.)source.mCOFFClass;
			if (local.mStorageClass == COFF.IMAGE_SYM_CLASS_NULL)
			{
				let isExternal = source.mIsExternal || (source.IsUndefined && !source.IsVariable);
				local.mStorageClass = (.)(isExternal ? COFF.IMAGE_SYM_CLASS_EXTERNAL : COFF.IMAGE_SYM_CLASS_STATIC);
			}
		}
		symbol.mSource = source;
	}

	public override void ExecutePostLayoutBinding()
	{
		for (let section in mAsm.mSections)
			DefineSection(section);
		for (let symbol in mAsm.mSymbols)
		{
			// Private variables are temporary, but static.
			if (!symbol.mIsTemporary || (symbol.mCOFFClass == COFF.IMAGE_SYM_CLASS_STATIC))
				DefineSymbol(symbol);
		}
		mUsesBigObj = mSections.Count > cMaxSections16;

		// link.exe cannot handle references from associative sections to ones behind them.
		int32 number = 1;
		for (let isAssociative in bool[?](false, true))
		{
			for (let section in mSections)
			{
				if (section.IsAssociative != isAssociative)
					continue;
				section.mNumber = number;
				section.mSymbol.mSectionNumber = number;
				section.mSymbol.mNumber = number;
				number++;
			}
		}
	}

	public override void RecordRelocation(MCFragment fragment, MCFixup fixup, MCValue target, ref uint64 fixedValue)
	{
		let symbol = target.mAddSym;
		if (symbol == null)
		{
			mContext.ReportError("unsupported relocation type", fixup.mValue.mLocation);
			return;
		}
		if (!symbol.mIsRegistered)
		{
			mContext.ReportError(scope $"symbol '{symbol.mName}' can not be undefined", fixup.mValue.mLocation);
			return;
		}
		if (symbol.mIsTemporary && symbol.IsUndefined)
		{
			mContext.ReportError(scope $"assembler label '{symbol.mName}' can not be undefined", fixup.mValue.mLocation);
			return;
		}
		let address = fragment.mOffset + (.)fixup.mOffset;
		if (let subtrahend = target.mSubSym)
		{
			if (subtrahend.IsUndefined)
			{
				mContext.ReportError(scope $"symbol '{subtrahend.mName}' can not be undefined in a subtraction expression", fixup.mValue.mLocation);
				return;
			}
			fixedValue = address - mAsm.GetSymbolOffset(subtrahend) &+ (.)target.mConstant;
		}
		else
			fixedValue = (.)target.mConstant;

		var relocation = Relocation();
		relocation.mAddress = (.)address;
		// Those for temporary symbols refer to the section.
		if (!mSymbolMap.TryGetValue(symbol, out relocation.mSymbol))
		{
			relocation.mSymbol = mSectionMap[symbol.Section].mSymbol;
			fixedValue &+= mAsm.GetSymbolOffset(symbol);
		}
		relocation.mType = GetRelocType(target, fixup, target.mSubSym != null);
		// These are relative to the end of the relocation, not to the start.
		if ((mMachine == COFF.IMAGE_FILE_MACHINE_AMD64) && (relocation.mType == COFF.IMAGE_REL_AMD64_REL32) ||
			(mMachine == COFF.IMAGE_FILE_MACHINE_I386) && (relocation.mType == COFF.IMAGE_REL_I386_REL32))
			fixedValue &+= 4;
		// The fixed value never makes sense for section indices.
		if (fixup.mKind == FixupKind.FK_SecRel_2)
			fixedValue = 0;
		mSectionMap[fragment.mParent].mRelocations.Add(relocation);
	}

	// The file

	/// Defaults of weak symbols must not clash with those in other files, so they get the name of something only this file should have.
	void SetWeakDefaultNames()
	{
		if (mWeakDefaults.IsEmpty)
			return;
		Symbol FindUnique(bool allowsComdat)
		{
			for (let symbol in mSymbols)
			{
				if (mWeakDefaults.Contains(symbol) || (symbol.mStorageClass != COFF.IMAGE_SYM_CLASS_EXTERNAL))
					continue;
				if ((symbol.mSection == null) && (symbol.mSectionNumber != COFF.IMAGE_SYM_ABSOLUTE))
					continue;
				if (!allowsComdat && (symbol.mSection != null) && ((symbol.mSection.mCharacteristics & COFF.IMAGE_SCN_LNK_COMDAT) != 0))
					continue;
				return symbol;
			}
			return null;
		}
		let unique = FindUnique(false) ?? FindUnique(true);
		if (unique == null)
			return;
		for (let symbol in mWeakDefaults)
			symbol.mName.AppendF($".{unique.mName}");
	}

	void CreateFileSymbols()
	{
		for (let name in mFileNames)
		{
			let symbol = CreateSymbol(".file");
			symbol.mSectionNumber = COFF.IMAGE_SYM_DEBUG;
			symbol.mStorageClass = (.)COFF.IMAGE_SYM_CLASS_FILE;
			symbol.mAuxiliary = .File;
			symbol.mFileName = new .();
			symbol.mFileName.AddRange(Span<uint8>((.)name.Ptr, name.Length));
			while (symbol.mFileName.Count % SymbolSize != 0)
				symbol.mFileName.Add(0);
		}
	}

	uint32 GetAuxiliaryCount(Symbol symbol)
	{
		switch (symbol.mAuxiliary)
		{
		case .None: return 0;
		case .WeakExternal, .SectionDefinition: return 1;
		case .File: return (.)(symbol.mFileName.Count / SymbolSize);
		}
	}

	void LinkAssociativeSections()
	{
		for (let section in mSections)
		{
			if (!section.IsAssociative)
				continue;
			let symbol = section.mSource.mGroup;
			if (!symbol.IsInSection)
			{
				mContext.ReportError(scope $"cannot make section {section.mSource.mName} associative with sectionless symbol {symbol.mName}");
				continue;
			}
			section.mSymbol.mNumber = mSectionMap[symbol.Section].mNumber;
		}
	}

	/// Sets the contents of a section that the streamer left empty.
	void SetContents(StringView name, List<uint8> bytes)
	{
		let section = mContext.GetCOFFSection(name, COFF.IMAGE_SCN_LNK_REMOVE);
		section.mContents.AddRange(bytes);
		section.mLast.mFixedSize += (.)bytes.Count;
	}

	void CreateTables()
	{
		let bytes = scope List<uint8>();
		if (mEmitsAddrsig)
		{
			for (let symbol in mAddrsigSymbols)
			{
				if (!symbol.mIsRegistered)
					continue;
				LEB128.EncodeULEB128(symbol.mIsTemporary ? mSectionMap[symbol.Section].mSymbol.mIndex : symbol.mIndex, bytes);
			}
			SetContents(".llvm_addrsig", bytes);
		}
		if (!mCGProfile.IsEmpty)
		{
			bytes.Clear();
			for (let (from, to, count) in mCGProfile)
			{
				var words = uint32[?](from.mIndex, to.mIndex, (.)count, (.)(count >> 32));
				bytes.AddRange(Span<uint8>((.)&words, sizeof(decltype(words))));
			}
			SetContents(".llvm.call-graph-profile", bytes);
		}
	}

	void AssignFileOffsets()
	{
		var offset = mOut.Count + (mUsesBigObj ? 56 : 20) + cSectionSize * mSections.Count;
		for (let section in mSections)
		{
			section.mSize = (.)mAsm.GetSectionAddressSize(section.mSource);
			if (!section.IsUninitialized)
			{
				section.mDataOffset = (.)offset;
				offset += section.mSize;
			}
			if (!section.mRelocations.IsEmpty)
			{
				section.mRelocationCount = (.)Math.Min(section.mRelocations.Count, 0xffff);
				section.mRelocationOffset = (.)offset;
				offset += cRelocationSize * (section.mRelocations.Count + (section.HasManyRelocations ? 1 : 0));
			}
			section.mSymbol.mLength = section.mSize;
			section.mSymbol.mRelocationCount = section.mRelocationCount;
		}
		mSymbolTableOffset = (.)offset;
	}

	void WriteZeros(int count)
	{
		for (int i < count)
			mOut.Add(0);
	}

	/// Writes eight bytes: a name, or what stands for one in the string table.
	void WriteName(StringView name)
	{
		mOut.AddRange(Span<uint8>((.)name.Ptr, name.Length));
		WriteZeros(cNameSize - name.Length);
	}

	void WriteFileHeader()
	{
		var time = (uint32)0;
		if (mIsIncrementalLinkerCompatible)
			time = (.)Math.Clamp(DateTimeOffset(DateTime.UtcNow).ToUnixTimeSeconds(), 0, uint32.MaxValue);
		if (mUsesBigObj)
		{
			Write<uint16>((.)COFF.IMAGE_FILE_MACHINE_UNKNOWN);
			Write<uint16>(0xffff);
			Write<uint16>((.)COFF.MinBigObjectVersion);
			Write<uint16>(mMachine);
			Write<uint32>(time);
			for (let byte in cBigObjMagic)
				mOut.Add(byte);
			WriteZeros(16);
			Write<uint32>((.)mSections.Count);
			Write<uint32>(mSymbolTableOffset);
			Write<uint32>(mSymbolCount);
			return;
		}
		Write<uint16>(mMachine);
		Write<uint16>((.)mSections.Count);
		Write<uint32>(time);
		Write<uint32>(mSymbolTableOffset);
		Write<uint32>(mSymbolCount);
		Write<uint16>(0); // size of the optional header
		Write<uint16>(0); // characteristics
	}

	void WriteSectionHeaders()
	{
		let sorted = scope List<Section>(mSections.GetEnumerator());
		sorted.Sort(scope (a, b) => a.mNumber <=> b.mNumber);
		for (let section in sorted)
		{
			let name = section.mSource.mName;
			if (name.Length <= cNameSize)
				WriteName(name);
			else
			{
				var offset = mStrings.GetOffset(name);
				let encoded = scope String();
				if (offset <= 9999999)
					encoded.AppendF($"/{offset}");
				else
				{
					// Base 64, with the digits of highest value first
					const StringView cDigits = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
					for (int i < 6)
					{
						encoded.Insert(0, cDigits[offset % 64]);
						offset /= 64;
					}
					encoded.Insert(0, "//");
				}
				WriteName(encoded);
			}
			Write<uint32>(0); // size and address in memory
			Write<uint32>(0);
			Write<uint32>(section.mSize);
			Write<uint32>(section.mDataOffset);
			Write<uint32>(section.mRelocationOffset);
			Write<uint32>(0); // line numbers
			Write<uint16>(section.mRelocationCount);
			Write<uint16>(0);
			Write<uint32>(section.mCharacteristics | (section.HasManyRelocations ? COFF.IMAGE_SCN_LNK_NRELOC_OVFL : 0));
		}
	}

	/// The CRC-32 of data without the inversions before and after.
	static uint32 GetChecksum(Span<uint8> data)
	{
		uint32 crc = 0;
		for (let byte in data)
			crc = (crc >> 8) ^ sCRCTable[(crc ^ byte) & 0xff];
		return crc;
	}

	static uint32[256] sCRCTable = CreateCRCTable();

	static uint32[256] CreateCRCTable()
	{
		uint32[256] table = ?;
		for (uint32 i = 0; i < 256; i++)
		{
			var value = i;
			for (int bit < 8)
				value = ((value & 1) != 0) ? ((value >> 1) ^ 0xedb88320) : (value >> 1);
			table[i] = value;
		}
		return table;
	}

	void WriteSection(Section section)
	{
		let start = mOut.Count;
		// For uninitialized data this only looks for errors.
		mAsm.WriteSectionData(mOut, section.mSource);
		if (!section.IsUninitialized)
			section.mSymbol.mChecksum = GetChecksum(.(mOut.Ptr + start, mOut.Count - start));
		void WriteRelocation(uint32 address, uint32 symbol, uint16 type)
		{
			Write(address);
			Write(symbol);
			Write(type);
		}
		if (section.HasManyRelocations)
			WriteRelocation((.)section.mRelocations.Count + 1, 0, 0);
		for (let relocation in section.mRelocations)
			WriteRelocation(relocation.mAddress, relocation.mSymbol.mIndex, relocation.mType);
	}

	void WriteSymbol(Symbol symbol)
	{
		if (symbol.mName.Length <= cNameSize)
			WriteName(symbol.mName);
		else
		{
			Write<uint32>(0);
			Write<uint32>(mStrings.GetOffset(symbol.mName));
		}
		Write<uint32>(symbol.mValue);
		if (mUsesBigObj)
			Write<int32>(symbol.mSectionNumber);
		else
			Write<int16>((.)symbol.mSectionNumber);
		Write<uint16>(symbol.mType);
		Write<uint8>(symbol.mStorageClass);
		Write<uint8>((.)GetAuxiliaryCount(symbol));
		switch (symbol.mAuxiliary)
		{
		case .None:
		case .WeakExternal:
			Write<uint32>(symbol.mOther.mIndex);
			Write<uint32>(symbol.mWeakCharacteristics);
			WriteZeros(SymbolSize - 8);
		case .SectionDefinition:
			Write<uint32>(symbol.mLength);
			Write<uint16>(symbol.mRelocationCount);
			Write<uint16>(0); // line numbers
			Write<uint32>(symbol.mChecksum);
			Write<uint16>((.)symbol.mNumber);
			Write<uint8>(symbol.mSelection);
			Write<uint8>(0);
			Write<uint16>((.)(symbol.mNumber >> 16));
			WriteZeros(SymbolSize - 18);
		case .File:
			mOut.AddRange(symbol.mFileName);
		}
	}

	public override void WriteObject()
	{
		SetWeakDefaultNames();
		CreateFileSymbols();
		for (let symbol in mSymbols)
		{
			if (symbol.mSection != null)
				symbol.mSectionNumber = symbol.mSection.mNumber;
			symbol.mIndex = mSymbolCount;
			if (symbol.mSource != null)
				symbol.mSource.mIndex = symbol.mIndex;
			mSymbolCount += 1 + GetAuxiliaryCount(symbol);
		}
		for (let section in mSections)
		{
			if (section.mSource.mName.Length > cNameSize)
				mStrings.Add(section.mSource.mName);
		}
		for (let symbol in mSymbols)
		{
			if (symbol.mName.Length > cNameSize)
				mStrings.Add(symbol.mName);
		}
		mStrings.Finalize();
		LinkAssociativeSections();
		CreateTables();
		AssignFileOffsets();

		WriteFileHeader();
		WriteSectionHeaders();
		for (let section in mSections)
			WriteSection(section);
		for (let symbol in mSymbols)
			WriteSymbol(symbol);
		mOut.AddRange(mStrings.Data);
	}
}
