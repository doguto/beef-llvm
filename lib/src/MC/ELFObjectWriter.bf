// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/ELFObjectWriter.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.MC;

/// Collects relocations and writes a relocatable ELF object.
abstract class ELFObjectWriter
{
	struct Relocation
	{
		public uint64 mOffset;
		public MCSymbol mSymbol;
		public uint32 mType;
		public int64 mAddend;
	}

	/// A symbol about to be written.
	struct SymbolData
	{
		public MCSymbol mSymbol;
		public StringView mName;
		public uint32 mSectionIndex;
		public int mOrder;
	}

	class Group
	{
		public MCSection mSection;
		public List<uint32> mMembers = new .() ~ delete _;
	}

	/// Whether addresses and sizes have 64 bits. (ELFCLASS64)
	readonly bool mIs64Bit;
	/// An ELF.EM_ constant.
	readonly uint16 mMachine;
	/// Whether relocations have the addend, so that the section does not.
	readonly bool mHasAddends;
	int HeaderSize => mIs64Bit ? 64 : 52;

	/// Names with versions, and whether the name without it stays.
	public List<(MCSymbol mSymbol, StringView mName, bool mKeepsOriginal, char8* mLocation)> mSymvers = new .() ~ delete _;
	/// Symbols that others with a version replace.
	Dictionary<MCSymbol, MCSymbol> mRenames = new .() ~ delete _;
	/// Whether the linker gets to know the symbols whose addresses matter.
	public bool mEmitsAddrsig;
	public List<MCSymbol> mAddrsigSymbols = new .() ~ delete _;
	int SectionHeaderSize => mIs64Bit ? 64 : 40;
	uint32 SymbolSize => mIs64Bit ? 24 : 16;
	uint32 GetRelocationSize(bool hasAddend) => (mIs64Bit ? 8 : 4) * (hasAddend ? 3 : 2);
	/// The alignment of tables with addresses.
	uint64 WordAlignment => mIs64Bit ? 8 : 4;

	protected MCContext mContext;
	public MCAssembler mAsm;
	/// Uses extensions only the GNU ABI has.
	public bool mSeenGnuAbi;
	public List<MCSymbol> mWeakrefs = new .() ~ delete _;
	List<(String name, int order)> mFileNames = new .() ~ { for (let file in _) delete file.name; delete _; };
	Dictionary<MCSection, List<Relocation>> mRelocations = new .() ~ DeleteDictionaryAndValues!(_);

	List<uint8> mOut;
	List<MCSection> mSectionTable = new .() ~ delete _;
	StringTableBuilder mStrings = new .() ~ delete _;
	/// Index of the section of a group by its signature.
	Dictionary<MCSymbol, uint32> mGroupIndices = new .() ~ delete _;
	uint32 mStringTableIndex;
	uint32 mSymbolTableIndex;
	uint32 mFirstExternalSymbol;
	/// Section indices that do not fit in the symbol table, one per symbol if there are any.
	List<uint32> mLargeIndices = new .() ~ delete _;
	int mSymbolCount;

	/// Appends the object to output, which must be empty.
	protected this(MCContext context, List<uint8> output, uint16 machine, bool is64Bit, bool hasAddends)
	{
		mMachine = machine;
		mIs64Bit = is64Bit;
		mHasAddends = hasAddends;
		mContext = context;
		mOut = output;
		if (!output.IsEmpty)
			Runtime.FatalError("an object must start at the beginning of its output");
	}

	protected abstract uint32 GetRelocType(MCFixup fixup, MCValue target, bool isPCRel);
	/// Whether the linker needs to know the symbol even if it is local.
	protected abstract bool NeedsRelocateWithSymbol(MCValue target);

	/// The name of a source file, for the symbol table.
	public void AddFileName(StringView name) => mFileNames.Add((new .(name), mAsm.mSymbols.Count));

	/// Whether the distance to a symbol in the section of from is known.
	public bool IsPCRelFullyResolved(MCSymbol symbol, MCFragment from) =>
		(symbol.Binding == .Local) && (symbol.mType != .GNUIFunc) && (symbol.Section == from.mParent);

	/// Whether the linker cannot change symbol - from.
	public bool IsSymbolRefDifferenceFullyResolved(MCSymbol symbol, MCSymbol from, bool inSet)
	{
		if (symbol.IsUndefined || from.IsUndefined)
			return false;
		if (!symbol.IsInSection || !from.IsInSection)
			return false;
		return symbol.Section == from.Section;
	}

	public void ExecutePostLayoutBinding()
	{
		for (let symver in mSymvers)
		{
			let symbol = symver.mSymbol;
			let at = symver.mName.IndexOf('@');
			let version = symver.mName.Substring(at);
			// Three signs stand for two if the symbol has a definition here, and for one otherwise.
			let name = scope String()..Append(symver.mName.Substring(0, at));
			name.Append(!version.StartsWith("@@@") ? version : version.Substring(symbol.IsUndefined ? 2 : 1));
			let alias = mContext.GetOrCreateSymbol(name);
			mAsm.RegisterSymbol(alias);
			alias.SetVariableValue(MCSymbolRefExpr.Create(symbol, mContext));
			// This is the first place where these are final.
			alias.Binding = symbol.Binding;
			alias.mVisibility = symbol.mVisibility;
			if (!symbol.IsUndefined && symver.mKeepsOriginal)
				continue;
			if (symbol.IsUndefined && version.StartsWith("@@") && !version.StartsWith("@@@"))
			{
				mContext.ReportError(scope $"default version symbol {symver.mName} must be defined", symver.mLocation);
				continue;
			}
			if (mRenames.TryGetValue(symbol, let other) && (other != alias))
			{
				mContext.ReportError(scope $"multiple versions for {symbol.mName}", symver.mLocation);
				continue;
			}
			mRenames[symbol] = alias;
		}
		for (var symbol in ref mAddrsigSymbols)
		{
			if (mRenames.TryGetValue(symbol, let renamed))
				symbol = renamed;
			// Those without an entry in the symbol table make the whole section significant.
			if (symbol.IsInSection && symbol.mName.StartsWith(".L"))
				symbol = symbol.Section.mBegin;
			symbol.mIsUsedInReloc = true;
		}
		for (let alias in mWeakrefs)
		{
			// Only targets that nothing else refers to become weak.
			if (alias.mIsRegistered && (let target = alias.mValue as MCSymbolRefExpr) && mAsm.RegisterSymbol(target.mSymbol))
				target.mSymbol.Binding = .Weak;
		}
	}

	bool UseSectionSymbol(MCValue target, MCSymbol symbol, uint64 addend, uint32 type)
	{
		if (symbol.mType == .GNUIFunc)
			return false;
		if (symbol.IsInSection)
		{
			// The linker finds the entity to merge by the symbol value.
			if (((symbol.Section.mFlags & ELF.SHF_MERGE) != 0) && (addend != 0))
				return false;
			// gold before 2.34 ignores the addend there.
			if (((symbol.Section.mFlags & ELF.SHF_MERGE) != 0) && (mMachine == ELF.EM_386) && (type == ELF.R_386_GOTOFF))
				return false;
			if ((symbol.Section.mFlags & ELF.SHF_TLS) != 0)
				return false;
		}
		return !NeedsRelocateWithSymbol(target);
	}

	/// fixedValue becomes what to store in the section.
	public void RecordRelocation(MCFragment fragment, MCFixup fixup, MCValue target, ref uint64 fixedValue)
	{
		let section = fragment.mParent;
		var symbol = target.mAddSym;
		var isPCRel = fixup.mPCRel;
		let offset = fragment.mOffset + (.)fixup.mOffset;
		var addend = (uint64)target.mConstant;
		if (let subtrahend = target.mSubSym)
		{
			if (subtrahend.IsUndefined)
			{
				mContext.ReportError(scope $"symbol '{subtrahend.mName}' can not be undefined in a subtraction expression", fixup.mValue.mLocation);
				return;
			}
			if (subtrahend.IsAbsolute || (subtrahend.Section != section))
			{
				mContext.ReportError("Cannot represent a difference across sections", fixup.mValue);
				return;
			}
			if (isPCRel)
			{
				mContext.ReportError("Cannot represent a difference relative to the instruction", fixup.mValue);
				return;
			}
			isPCRel = true;
			addend &+= offset - mAsm.GetSymbolOffset(subtrahend);
		}

		let isLiteral = FixupKind.IsRelocation(fixup.mKind);
		let type = isLiteral ? (uint32)(fixup.mKind - FixupKind.FirstLiteralRelocationKind) : GetRelocType(fixup, target, isPCRel);
		if ((symbol != null) && !isLiteral && (symbol.Binding == .Local) && !symbol.IsUndefined && UseSectionSymbol(target, symbol, addend, type))
		{
			addend &+= mAsm.GetSymbolOffset(symbol);
			symbol = symbol.IsInSection ? symbol.Section.mBegin : null;
		}
		else if ((symbol != null) && mRenames.TryGetValue(symbol, let renamed))
			symbol = renamed;
		if (symbol != null)
			symbol.mIsUsedInReloc = true;
		fixedValue = (mContext.mUsesCrel || HasAddends(section)) ? 0 : addend;
		if (!mRelocations.ContainsKey(section))
			mRelocations[section] = new .();
		mRelocations[section].Add(.() { mOffset = offset, mSymbol = symbol, mType = type, mAddend = (.)addend });
	}

	void Write<T>(T value) where T : struct
	{
		var value;
		mOut.AddRange(Span<uint8>((.)&value, sizeof(T)));
	}

	/// Writes an address, an offset or a size.
	void WriteWord(uint64 value)
	{
		if (mIs64Bit)
			Write(value);
		else
			Write((uint32)value);
	}

	uint64 Align(uint64 alignment)
	{
		let start = MathExtras.AlignTo((.)mOut.Count, alignment);
		let count = (int)start - mOut.Count;
		Internal.MemSet(mOut.GrowUninitialized(count), 0, count);
		return start;
	}

	uint32 AddToSectionTable(MCSection section)
	{
		mSectionTable.Add(section);
		mStrings.Add(section.mName);
		return (.)mSectionTable.Count;
	}

	void WriteHeader()
	{
		Write<uint32>(0x464C457F); // 0x7F "ELF"
		Write<uint8>(mIs64Bit ? ELF.ELFCLASS64 : ELF.ELFCLASS32);
		Write<uint8>(ELF.ELFDATA2LSB);
		Write<uint8>(ELF.EV_CURRENT);
		Write<uint8>((mSeenGnuAbi && (mContext.mOSABI == ELF.ELFOSABI_NONE)) ? ELF.ELFOSABI_GNU : mContext.mOSABI);
		Write<uint64>(0); // ABI version and padding
		Write<uint16>(ELF.ET_REL);
		Write<uint16>(mMachine);
		Write<uint32>(ELF.EV_CURRENT);
		WriteWord(0); // entry point
		WriteWord(0); // program headers
		WriteWord(0); // section headers, set at the end
		Write<uint32>(0); // flags
		Write<uint16>((.)HeaderSize);
		Write<uint16>(0); // size and number of program headers
		Write<uint16>(0);
		Write<uint16>((.)SectionHeaderSize);
		Write<uint16>(0); // number of section headers, set at the end
		Write<uint16>((.)mStringTableIndex);
	}

	/// Appends a symbol. isReserved marks section indices with special meaning.
	void WriteSymbol(uint32 name, uint8 info, uint64 value, uint64 size, uint8 other, uint32 sectionIndex, bool isReserved)
	{
		let isLarge = (sectionIndex >= ELF.SHN_LORESERVE) && !isReserved;
		if (isLarge)
			mLargeIndices.Resize(mSymbolCount);
		if (isLarge || !mLargeIndices.IsEmpty)
			mLargeIndices.Add(isLarge ? sectionIndex : 0);
		Write(name);
		if (!mIs64Bit)
		{
			WriteWord(value);
			WriteWord(size);
		}
		Write(info);
		Write(other);
		Write((uint16)(isLarge ? ELF.SHN_XINDEX : sectionIndex));
		if (mIs64Bit)
		{
			WriteWord(value);
			WriteWord(size);
		}
		mSymbolCount++;
	}

	/// The type of an alias of type origType for something of type newType.
	static ELF.SymbolType MergeTypeForSet(ELF.SymbolType origType, ELF.SymbolType newType)
	{
		switch (origType)
		{
		case .GNUIFunc:
			switch (newType)
			{
			case .Func, .Object, .NoType, .TLS: return .GNUIFunc;
			default: return newType;
			}
		case .Func:
			switch (newType)
			{
			case .Object, .NoType, .TLS: return .Func;
			default: return newType;
			}
		case .Object: return (newType == .NoType) ? .Object : newType;
		case .TLS:
			switch (newType)
			{
			case .Object, .NoType, .GNUIFunc, .Func: return .TLS;
			default: return newType;
			}
		default: return newType;
		}
	}

	static bool IsIFunc(MCSymbol symbol)
	{
		var symbol;
		while (symbol.mType != .GNUIFunc)
		{
			if (!symbol.IsVariable)
				return false;
			let value = symbol.mValue as MCSymbolRefExpr;
			if ((value == null) || (value.mSpecifier != 0) || (MergeTypeForSet(symbol.mType, .GNUIFunc) != .GNUIFunc))
				return false;
			symbol = value.mSymbol;
		}
		return true;
	}

	void WriteSymbol(uint32 name, SymbolData data)
	{
		let symbol = data.mSymbol;
		let baseSymbol = mAsm.GetBaseSymbol(symbol);
		var type = IsIFunc(symbol) ? ELF.SymbolType.GNUIFunc : symbol.mType;
		if (baseSymbol != null)
			type = MergeTypeForSet(type, baseSymbol.mType);

		uint64 value = 0;
		if (symbol.IsCommon)
			value = symbol.CommonAlignment;
		else if (!mAsm.TryGetSymbolOffset(symbol, out value))
			value = 0;

		var sizeExpr = symbol.mSize;
		if ((sizeExpr == null) && (baseSymbol != null))
		{
			// The size of the first symbol with one on the way to what the alias stands for.
			sizeExpr = baseSymbol.mSize;
			var current = symbol;
			while (current.IsVariable)
			{
				let target = current.mValue as MCSymbolRefExpr;
				if (target == null)
					break;
				current = target.mSymbol;
				if (current.mSize != null)
				{
					sizeExpr = current.mSize;
					break;
				}
			}
		}
		uint64 size = 0;
		if (sizeExpr != null)
		{
			if (sizeExpr.EvaluateKnownAbsolute(let result, mAsm))
				size = (.)result;
			else
				mContext.ReportError(scope $"the size of {symbol.mName} is not absolute");
		}
		WriteSymbol(name, (uint8)(((uint8)symbol.Binding << 4) | (uint8)type), value, size, (.)symbol.mVisibility, data.mSectionIndex,
			(baseSymbol == null) || symbol.IsCommon);
	}

	bool IsInSymtab(MCSymbol symbol)
	{
		if (symbol.mIsUsedInReloc || symbol.mIsSignature)
			return true;
		if (mRenames.ContainsKey(symbol))
			return false;
		if (symbol.IsVariable)
		{
			if (symbol.mIsWeakref || (symbol.mValue.mKind == .Register))
				return false;
			if (symbol.IsUndefined)
			{
				// Reports aliases that cannot be represented.
				mAsm.GetBaseSymbol(symbol);
				return false;
			}
		}
		return !symbol.mIsTemporary && (symbol.mType != .Section);
	}

	void WriteFileSymbols(ref int file, int order)
	{
		for (; (file < mFileNames.Count) && (((file == 0) ? 0 : mFileNames[file].order) <= order); file++)
			WriteSymbol(mStrings.GetOffset(mFileNames[file].name), (uint8)ELF.SymbolType.File, 0, 0, 0, ELF.SHN_ABS, true);
	}

	void WriteSymbolTable()
	{
		let table = mContext.GetELFSection(".symtab", ELF.SHT_SYMTAB, 0, SymbolSize);
		table.mAlignment = WordAlignment;
		mSymbolTableIndex = AddToSectionTable(table);
		table.mStartOffset = Align(table.mAlignment);
		WriteSymbol(0, 0, 0, 0, 0, 0, false);

		let locals = scope List<SymbolData>();
		let externals = scope List<SymbolData>();
		for (let file in mFileNames)
			mStrings.Add(file.name);
		var hasLargeIndex = false;
		for (int i < mAsm.mSymbols.Count)
		{
			let symbol = mAsm.mSymbols[i];
			if (!IsInSymtab(symbol))
				continue;
			if (symbol.mIsTemporary && symbol.IsUndefined)
			{
				mContext.ReportError(scope $"Undefined temporary symbol {symbol.mName}");
				continue;
			}
			SymbolData data = .();
			data.mSymbol = symbol;
			data.mOrder = i;
			if (symbol.IsAbsolute)
				data.mSectionIndex = ELF.SHN_ABS;
			else if (symbol.IsCommon)
				data.mSectionIndex = ELF.SHN_COMMON;
			else
			{
				if (!symbol.IsUndefined)
					data.mSectionIndex = symbol.Section.mOrdinal;
				else if (symbol.mIsSignature && !symbol.mIsUsedInReloc)
					data.mSectionIndex = mGroupIndices[symbol];
				hasLargeIndex |= data.mSectionIndex >= ELF.SHN_LORESERVE;
			}
			if (symbol.mType != .Section)
			{
				data.mName = symbol.mName.IsEmpty ? ".L0 " : symbol.mName;
				mStrings.Add(data.mName);
			}
			((symbol.Binding == .Local) ? locals : externals).Add(data);
		}

		MCSection largeIndexSection = null;
		if (hasLargeIndex)
		{
			largeIndexSection = mContext.GetELFSection(".symtab_shndx", ELF.SHT_SYMTAB_SHNDX, 0, 4);
			largeIndexSection.mAlignment = 4;
			AddToSectionTable(largeIndexSection);
		}
		mStrings.Finalize();

		int file = 0;
		for (let data in locals)
		{
			WriteFileSymbols(ref file, data.mOrder);
			data.mSymbol.mIndex = (.)mSymbolCount;
			WriteSymbol((data.mSymbol.mType == .Section) ? 0 : mStrings.GetOffset(data.mName), data);
		}
		WriteFileSymbols(ref file, int.MaxValue);
		mFirstExternalSymbol = (.)mSymbolCount;
		for (let data in externals)
		{
			data.mSymbol.mIndex = (.)mSymbolCount;
			WriteSymbol(mStrings.GetOffset(data.mName), data);
		}
		table.mEndOffset = (.)mOut.Count;

		if (largeIndexSection != null)
		{
			largeIndexSection.mStartOffset = (.)mOut.Count;
			for (let index in mLargeIndices)
				Write(index);
			largeIndexSection.mEndOffset = (.)mOut.Count;
		}
	}

	/// The relocations of call graph profiles only name symbols.
	bool HasAddends(MCSection section) => mHasAddends && (section.mType != ELF.SHT_LLVM_CALL_GRAPH_PROFILE);

	MCSection CreateRelocationSection(MCSection section)
	{
		if (!mRelocations.ContainsKey(section))
			return null;
		if (mContext.mUsesCrel)
			return mContext.CreateSection(scope $".crel{section.mName}", ELF.SHT_CREL,
				((section.mFlags & ELF.SHF_GROUP) != 0) ? ELF.SHF_GROUP : ELF.SHF_INFO_LINK, 1, section.mGroup, false, MCSection.cNonUniqueID, section.mBegin);
		let hasAddends = HasAddends(section);
		let result = mContext.CreateSection(scope $"{hasAddends ? ".rela" : ".rel"}{section.mName}", hasAddends ? ELF.SHT_RELA : ELF.SHT_REL,
			((section.mFlags & ELF.SHF_GROUP) != 0) ? ELF.SHF_GROUP : ELF.SHF_INFO_LINK, GetRelocationSize(hasAddends), section.mGroup, false,
			MCSection.cNonUniqueID, section.mBegin);
		result.mAlignment = WordAlignment;
		return result;
	}

	/// Writes relocations as differences to the one before, in bytes that only have as many as they need.
	void EncodeCrel(List<Relocation> relocations)
	{
		uint64 offsets = 8;
		for (let relocation in relocations)
			offsets |= relocation.mOffset;
		var shift = 0;
		while (((offsets >> shift) & 1) == 0)
			shift++;
		let bytes = scope List<uint8>();
		LEB128.EncodeULEB128((uint64)relocations.Count * 8 + ELF.CREL_HDR_ADDEND + (uint64)shift, bytes);
		uint64 offset = 0;
		int64 addend = 0;
		uint32 symbol = 0, type = 0;
		for (let relocation in relocations)
		{
			let newSymbol = (relocation.mSymbol != null) ? (uint32)relocation.mSymbol.mIndex : 0;
			let delta = (relocation.mOffset &- offset) >> shift;
			offset = relocation.mOffset;
			let head = (uint8)((delta << 3) & 0xFF) | (uint8)((newSymbol != symbol) ? 1 : 0) | (uint8)((relocation.mType != type) ? 2 : 0) |
				(uint8)(((int64)relocation.mAddend != addend) ? 4 : 0);
			if (delta < 0x10)
				bytes.Add(head);
			else
			{
				bytes.Add(head | 0x80);
				LEB128.EncodeULEB128(delta >> 4, bytes);
			}
			if ((head & 1) != 0)
				LEB128.EncodeSLEB128((int32)(newSymbol &- symbol), bytes);
			if ((head & 2) != 0)
				LEB128.EncodeSLEB128((int32)(relocation.mType &- type), bytes);
			if ((head & 4) != 0)
				LEB128.EncodeSLEB128((int64)relocation.mAddend &- addend, bytes);
			symbol = newSymbol;
			type = relocation.mType;
			addend = (int64)relocation.mAddend;
		}
		mOut.AddRange(bytes);
	}

	void WriteRelocations(MCSection section)
	{
		let relocations = mRelocations[section];
		if (mContext.mUsesCrel)
		{
			EncodeCrel(relocations);
			return;
		}
		for (let relocation in relocations)
		{
			let symbol = (uint64)((relocation.mSymbol != null) ? relocation.mSymbol.mIndex : 0);
			WriteWord(relocation.mOffset);
			WriteWord(mIs64Bit ? ((symbol << 32) | relocation.mType) : ((symbol << 8) | (relocation.mType & 0xFF)));
			if (HasAddends(section))
				WriteWord((.)relocation.mAddend);
		}
	}

	void WriteSectionHeader(uint32 name, uint32 type, uint64 flags, uint64 offset, uint64 size, uint32 link, uint32 info, uint64 alignment,
		uint64 entrySize)
	{
		Write(name);
		Write(type);
		WriteWord(flags);
		WriteWord(0); // address
		WriteWord(offset);
		WriteWord(size);
		Write(link);
		Write(info);
		WriteWord(alignment);
		WriteWord(entrySize);
	}

	void WriteSectionHeaders()
	{
		let count = mSectionTable.Count + 1;
		WriteSectionHeader(0, ELF.SHT_NULL, 0, 0, (count >= ELF.SHN_LORESERVE) ? (.)count : 0, 0, 0, 0, 0);
		for (let section in mSectionTable)
		{
			uint32 link = 0;
			uint32 info = 0;
			switch (section.mType)
			{
			case ELF.SHT_RELA, ELF.SHT_REL, ELF.SHT_CREL:
				link = mSymbolTableIndex;
				info = section.mLinkedToSym.Section.mOrdinal;
			case ELF.SHT_SYMTAB:
				link = mStringTableIndex;
				info = mFirstExternalSymbol;
			case ELF.SHT_SYMTAB_SHNDX, ELF.SHT_LLVM_ADDRSIG, ELF.SHT_LLVM_CALL_GRAPH_PROFILE:
				link = mSymbolTableIndex;
			case ELF.SHT_GROUP:
				link = mSymbolTableIndex;
				info = section.mGroup.mIndex;
			}
			if (((section.mFlags & ELF.SHF_LINK_ORDER) != 0) && (section.mLinkedToSym != null) && section.mLinkedToSym.IsInSection)
				link = section.mLinkedToSym.Section.mOrdinal;
			WriteSectionHeader(mStrings.GetOffset(section.mName), section.mType, section.mFlags, section.mStartOffset,
				section.IsBss ? mAsm.GetSectionAddressSize(section) : (section.mEndOffset - section.mStartOffset), link, info, section.mAlignment,
				section.mEntrySize);
		}
	}

	public void WriteObject()
	{
		let stringSection = mContext.GetELFSection(".strtab", ELF.SHT_STRTAB, 0);
		mStringTableIndex = AddToSectionTable(stringSection);
		WriteHeader();

		let groups = scope List<Group>();
		defer { ClearAndDeleteItems!(groups); }
		let groupsBySymbol = scope Dictionary<MCSymbol, Group>();
		let relocationSections = scope List<MCSection>();
		for (let section in mAsm.mSections)
		{
			section.mStartOffset = Align(section.mAlignment);
			mAsm.WriteSectionData(mOut, section);
			section.mEndOffset = (.)mOut.Count;
			let relocationSection = CreateRelocationSection(section);
			Group group = null;
			if ((section.mGroup != null) && !groupsBySymbol.TryGetValue(section.mGroup, out group))
			{
				group = new Group();
				group.mSection = mContext.CreateSection(".group", ELF.SHT_GROUP, 0, 4, section.mGroup, section.mIsComdat);
				group.mSection.mAlignment = 4;
				mGroupIndices[section.mGroup] = AddToSectionTable(group.mSection);
				groups.Add(group);
				groupsBySymbol[section.mGroup] = group;
			}
			section.mOrdinal = AddToSectionTable(section);
			group?.mMembers.Add(section.mOrdinal);
			if (relocationSection != null)
			{
				relocationSection.mOrdinal = AddToSectionTable(relocationSection);
				relocationSections.Add(relocationSection);
				group?.mMembers.Add(relocationSection.mOrdinal);
			}
		}
		for (let group in groups)
		{
			group.mSection.mStartOffset = Align(4);
			Write<uint32>(group.mSection.mIsComdat ? ELF.GRP_COMDAT : 0);
			for (let member in group.mMembers)
				Write(member);
			group.mSection.mEndOffset = (.)mOut.Count;
		}

		MCSection addrsigSection = null;
		if (mEmitsAddrsig)
		{
			addrsigSection = mContext.GetELFSection(".llvm_addrsig", ELF.SHT_LLVM_ADDRSIG, ELF.SHF_EXCLUDE);
			AddToSectionTable(addrsigSection);
		}
		WriteSymbolTable();
		for (let section in relocationSections)
		{
			section.mStartOffset = Align(section.mAlignment);
			WriteRelocations(section.mLinkedToSym.Section);
			section.mEndOffset = (.)mOut.Count;
		}
		if (addrsigSection != null)
		{
			addrsigSection.mStartOffset = (.)mOut.Count;
			for (let symbol in mAddrsigSymbols)
			{
				if (symbol.mIndex != 0)
					LEB128.EncodeULEB128(symbol.mIndex, mOut);
			}
			addrsigSection.mEndOffset = (.)mOut.Count;
		}
		stringSection.mStartOffset = (.)mOut.Count;
		mOut.AddRange(mStrings.Data);
		stringSection.mEndOffset = (.)mOut.Count;

		var headerOffset = Align(WordAlignment);
		WriteSectionHeaders();
		var headerCount = (uint16)((mSectionTable.Count + 1 >= ELF.SHN_LORESERVE) ? ELF.SHN_UNDEF : (uint32)mSectionTable.Count + 1);
		Internal.MemCpy(mOut.Ptr + (mIs64Bit ? 40 : 32), &headerOffset, mIs64Bit ? 8 : 4);
		Internal.MemCpy(mOut.Ptr + HeaderSize - 4, &headerCount, sizeof(uint16));
	}
}
