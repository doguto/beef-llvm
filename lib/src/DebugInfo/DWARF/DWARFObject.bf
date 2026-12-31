// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFContext.cpp (DWARFObjInMemory), llvm/include/llvm/DebugInfo/DWARF/DWARFDataExtractor.h
// and llvm/include/llvm/DebugInfo/DWARF/LowLevel/DWARFDataExtractorSimple.h
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Object;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// The contents of a section with debug information, and the relocations for it.
class DWARFSection
{
	/// What relocations store at one offset: some machines need two of them for a difference.
	public struct Relocated
	{
		public uint64 mSectionIndex;
		public ELFReloc mReloc, mSecond;
		public uint64 mSymbol, mSecondSymbol;
		public bool mHasSecond;
	}

	public Span<uint8> mData;
	public uint64 mAddress;
	public Dictionary<uint64, Relocated> mRelocs ~ delete _;

	public bool IsEmpty => mData.IsEmpty;
	public uint64 Size => (.)mData.Length;
}

/// An address and the section that it is in.
struct SectionedAddress : this(uint64 mAddress, uint64 mSection)
{
	public const uint64 cNoSection = uint64.MaxValue;
}

/// Reads the contents of a section as they are after relocation.
struct DWARFDataExtractor : DataExtractor
{
	public DWARFSection mSection;
	public ELFFile mFile;

	public this(Span<uint8> data, bool isLE, uint8 addressSize) : base(data, isLE, addressSize)
	{
		mSection = null;
		mFile = null;
	}

	public this(DWARFObject object, DWARFSection section, uint8 addressSize) : base(section.mData, object.mIsLE, addressSize)
	{
		mSection = section;
		mFile = object.mFile.mELF;
	}

	/// The same data, cut off after length bytes.
	public this(DWARFDataExtractor other, uint64 length) : base(other.mData.Slice(0, (.)Math.Min(length, other.Size)), other.mIsLE, other.mAddressSize)
	{
		mSection = other.mSection;
		mFile = other.mFile;
	}

	public uint64 Relocated(ref Cursor c, int size, out uint64 section)
	{
		section = SectionedAddress.cNoSection;
		let offset = c.mOffset;
		let local = Unsigned(ref c, size);
		if ((mSection == null) || (mSection.mRelocs == null) || c.HasFailed)
			return local;
		if (!mSection.mRelocs.TryGetValue(offset, let relocated))
			return local;
		section = relocated.mSectionIndex;
		var value = RelocationResolver.Resolve(mFile, relocated.mReloc, relocated.mSymbol, local) ?? local;
		if (relocated.mHasSecond)
			value = RelocationResolver.Resolve(mFile, relocated.mSecond, relocated.mSecondSymbol, value) ?? value;
		return value;
	}

	public uint64 Relocated(ref Cursor c, int size) => Relocated(ref c, size, ?);
	public uint64 RelocatedAddress(ref Cursor c, out uint64 section) => Relocated(ref c, mAddressSize, out section);
	public uint64 RelocatedAddress(ref Cursor c) => Relocated(ref c, mAddressSize, ?);

	public uint64 Relocated(ref uint64 offset, int size, out uint64 section)
	{
		var c = Cursor(offset);
		let value = Relocated(ref c, size, out section);
		offset = c.mOffset;
		return value;
	}

	public uint64 Relocated(ref uint64 offset, int size) => Relocated(ref offset, size, ?);

	/// The length at the start of a unit, which also says whether offsets have 32 or 64 bits.
	public uint64 InitialLength(ref Cursor c, out bool is64)
	{
		is64 = false;
		if (c.HasFailed)
			return 0;
		let start = c.mOffset;
		var length = Relocated(ref c, 4);
		if (length == 0xFFFFFFFF)
		{
			length = Relocated(ref c, 8);
			is64 = true;
		}
		else if (length >= 0xFFFFFFF0)
		{
			c.mOffset = start;
			c.mError.mKind = .ReservedLength;
			c.mError.mOffset = length;
			return 0;
		}
		if (!c.HasFailed)
			return length;
		c.mOffset = start;
		is64 = false;
		return 0;
	}

	/// A pointer of .eh_frame. False if there is none, or if its encoding is not supported.
	public bool EncodedPointer(ref uint64 offset, uint8 encoding, uint64 pcRelOffset, out uint64 value)
	{
		value = 0;
		if (encoding == Dwarf.DW_EH_PE_omit)
			return false;
		let start = offset;
		switch (encoding & 0x0F)
		{
		case Dwarf.DW_EH_PE_absptr:
			if ((mAddressSize != 2) && (mAddressSize != 4) && (mAddressSize != 8))
				return false;
			value = Unsigned(ref offset, mAddressSize);
		case Dwarf.DW_EH_PE_uleb128: value = ULEB128(ref offset);
		case Dwarf.DW_EH_PE_sleb128: value = (.)SLEB128(ref offset);
		case Dwarf.DW_EH_PE_udata2: value = Unsigned(ref offset, 2);
		case Dwarf.DW_EH_PE_udata4: value = Unsigned(ref offset, 4);
		case Dwarf.DW_EH_PE_udata8: value = Unsigned(ref offset, 8);
		case Dwarf.DW_EH_PE_sdata2: value = (.)Signed(ref offset, 2);
		case Dwarf.DW_EH_PE_sdata4: value = (uint64)(int64)(int32)Relocated(ref offset, 4);
		case Dwarf.DW_EH_PE_sdata8: value = Relocated(ref offset, 8);
		default: return false;
		}
		switch (encoding & 0x70)
		{
		case Dwarf.DW_EH_PE_absptr:
		case Dwarf.DW_EH_PE_pcrel: value &+= pcRelOffset;
		default:
			offset = start;
			return false;
		}
		return true;
	}
}

/// The sections with debug information of an object file.
class DWARFObject
{
	public readonly ELFObjectFile mFile;
	public readonly bool mIsLE;
	public readonly uint8 mAddressSize;
	public readonly StringView mName;

	/// By the index of the section.
	public List<(StringView name, bool isUnique)> mSectionNames = new .() ~ delete _;

	/// The sections that there can be several of, in the order of the file.
	public List<DWARFSection> mInfo = new .() ~ DeleteContainerAndItems!(_);
	public List<DWARFSection> mTypes = new .() ~ DeleteContainerAndItems!(_);
	public List<DWARFSection> mInfoDWO = new .() ~ DeleteContainerAndItems!(_);
	public List<DWARFSection> mTypesDWO = new .() ~ DeleteContainerAndItems!(_);

	public DWARFSection mLoc = Own(), mLoclists = Own(), mLoclistsDWO = Own(), mLine = Own(), mRanges = Own(), mRnglists = Own();
	public DWARFSection mStrOffsets = Own(), mLineDWO = Own(), mFrame = Own(), mEHFrame = Own(), mLocDWO = Own(), mStrOffsetsDWO = Own();
	public DWARFSection mRangesDWO = Own(), mRnglistsDWO = Own(), mAddr = Own(), mAppleNames = Own(), mAppleTypes = Own();
	public DWARFSection mAppleNamespaces = Own(), mAppleObjC = Own(), mNames = Own(), mPubNames = Own(), mPubTypes = Own();
	public DWARFSection mGnuPubNames = Own(), mGnuPubTypes = Own(), mMacro = Own();
	// Relocations for these are left out.
	public DWARFSection mAbbrev = Own(), mAranges = Own(), mStr = Own(), mMacinfo = Own(), mMacinfoDWO = Own(), mMacroDWO = Own();
	public DWARFSection mAbbrevDWO = Own(), mStrDWO = Own(), mCUIndex = Own(), mTUIndex = Own(), mGdbIndex = Own(), mLineStr = Own();

	List<DWARFSection> mOwned ~ DeleteContainerAndItems!(_);

	DWARFSection Own()
	{
		if (mOwned == null)
			mOwned = new .();
		return mOwned.Add(.. new DWARFSection());
	}

	/// The section that relocations apply to.
	DWARFSection ByName(StringView name)
	{
		switch (name)
		{
		case "debug_loc": return mLoc;
		case "debug_loclists": return mLoclists;
		case "debug_loclists.dwo": return mLoclistsDWO;
		case "debug_line": return mLine;
		case "debug_frame": return mFrame;
		case "eh_frame": return mEHFrame;
		case "debug_str_offsets": return mStrOffsets;
		case "debug_ranges": return mRanges;
		case "debug_rnglists": return mRnglists;
		case "debug_loc.dwo": return mLocDWO;
		case "debug_line.dwo": return mLineDWO;
		case "debug_names": return mNames;
		case "debug_rnglists.dwo": return mRnglistsDWO;
		case "debug_str_offsets.dwo": return mStrOffsetsDWO;
		case "debug_addr": return mAddr;
		case "apple_names": return mAppleNames;
		case "debug_pubnames": return mPubNames;
		case "debug_pubtypes": return mPubTypes;
		case "debug_gnu_pubnames": return mGnuPubNames;
		case "debug_gnu_pubtypes": return mGnuPubTypes;
		case "apple_types": return mAppleTypes;
		case "apple_namespaces", "apple_namespac": return mAppleNamespaces;
		case "apple_objc": return mAppleObjC;
		case "debug_macro": return mMacro;
		default: return null;
		}
	}

	DWARFSection ByNameWithoutRelocations(StringView name)
	{
		switch (name)
		{
		case "debug_abbrev": return mAbbrev;
		case "debug_aranges": return mAranges;
		case "debug_str": return mStr;
		case "debug_macinfo": return mMacinfo;
		case "debug_macinfo.dwo": return mMacinfoDWO;
		case "debug_macro.dwo": return mMacroDWO;
		case "debug_abbrev.dwo": return mAbbrevDWO;
		case "debug_str.dwo": return mStrDWO;
		case "debug_cu_index": return mCUIndex;
		case "debug_tu_index": return mTUIndex;
		case "gdb_index": return mGdbIndex;
		case "debug_line_str": return mLineStr;
		default: return null;
		}
	}

	static StringView WithoutPrefix(StringView name)
	{
		var rest = name;
		while (rest.StartsWith('.') || rest.StartsWith('_'))
			rest.RemoveFromStart(1);
		return rest;
	}

	/// The file has to outlive the object. Relocations are not needed for split DWARF.
	public this(DWARFContext context, ELFObjectFile file, StringView fileName, bool useRelocations)
	{
		mFile = file;
		mName = fileName;
		mIsLE = file.mELF.mIsLE;
		mAddressSize = (.)file.BytesInAddress;
		if (!(file.mELF.Sections() case .Ok(let sections)))
			return;

		let counts = scope Dictionary<StringView, int>();
		let infoByIndex = scope Dictionary<uint32, DWARFSection>();
		let typesByIndex = scope Dictionary<uint32, DWARFSection>();
		DWARFSection Several(List<DWARFSection> list, Dictionary<uint32, DWARFSection> byIndex, uint32 index)
		{
			if (byIndex.TryGetValue(index, let known))
				return known;
			let section = list.Add(.. new DWARFSection());
			byIndex.Add(index, section);
			return section;
		}

		for (let section in sections)
		{
			StringView name = "";
			if (file.mELF.SectionName(section) case .Ok(let text))
				name = text;
			if (counts.TryAdd(name, let keyPtr, let count))
				*count = 0;
			(*count)++;
			mSectionNames.Add((name, true));
			if (section.mType == ELF.SHT_NOBITS)
				continue;

			ELFSection? target = null;
			switch (file.RelocatedSection(section))
			{
			case .Ok(let found): target = found;
			case .Err(let error):
				context.Error(context.Text("failed to get relocated section: {}", error));
				continue;
			}
			if (!file.IsRelocatable)
				target = null;

			Span<uint8> data = default;
			if (file.SectionContents(section) case .Ok(let contents))
				data = contents;
			if ((section.mFlags & ELF.SHF_COMPRESSED) != 0)
			{
				context.Error(context.Text("failed to decompress '{}', {}", name, CompressedSection.DescribeError(data, file.mELF)));
				continue;
			}

			name = WithoutPrefix(name);
			var known = ByName(name);
			if (known == null)
				known = ByNameWithoutRelocations(name);
			if (known != null)
			{
				known.mData = data;
				if (name == "debug_ranges")
					mRangesDWO.mData = data;
				else if ((name == "debug_frame") || (name == "eh_frame"))
					known.mAddress = section.mAddr;
			}
			else
			{
				switch (name)
				{
				case "debug_info": Several(mInfo, infoByIndex, section.mIndex).mData = data;
				case "debug_types": Several(mTypes, typesByIndex, section.mIndex).mData = data;
				case "debug_info.dwo": mInfoDWO.Add(new .() { mData = data });
				case "debug_types.dwo": mTypesDWO.Add(new .() { mData = data });
				}
			}
			if ((target == null) || !useRelocations)
				continue;

			StringView targetName = "";
			if (file.mELF.SectionName(target.Value) case .Ok(let found))
				targetName = found;
			if (file.HasRelocations(section) && name.EndsWith(".dwo") && targetName.StartsWith(".debug"))
				context.Warn(context.Text("unexpected relocations for dwo section '{}'", targetName));
			targetName = WithoutPrefix(targetName);
			var relocated = ByName(targetName);
			if (relocated == null)
			{
				if (targetName == "debug_info")
					relocated = Several(mInfo, infoByIndex, target.Value.mIndex);
				else if (targetName == "debug_types")
					relocated = Several(mTypes, typesByIndex, target.Value.mIndex);
				else
					continue;
			}
			if (file.HasRelocations(section))
				ReadRelocations(context, section, relocated);
		}
		for (var row in ref mSectionNames)
			row.isUnique = counts[row.name] == 1;
	}

	void ReadRelocations(DWARFContext context, ELFSection section, DWARFSection target)
	{
		let relocs = scope List<ELFReloc>();
		if (mFile.SectionRelocations(section, relocs) case .Err(let error))
		{
			context.Error(error);
			return;
		}
		if (target.mRelocs == null)
			target.mRelocs = new .((.)relocs.Count);
		let symbols = scope Dictionary<uint32, (uint64 address, uint64 section)>();
		for (let reloc in relocs)
		{
			(uint64 address, uint64 section) symbol = (0, SectionedAddress.cNoSection);
			if ((reloc.mSymbol != 0) && !symbols.TryGetValue(reloc.mSymbol, out symbol))
			{
				symbols[reloc.mSymbol] = (0, SectionedAddress.cNoSection);
				switch (ReadSymbol(context, section, reloc.mSymbol))
				{
				case .Ok(let found):
					symbol = found;
					symbols[reloc.mSymbol] = found;
				case .Err(let reason):
					context.Error(reason);
					continue;
				}
			}
			if (RelocationResolver.Resolve(mFile.mELF, reloc.mType, 0, 0, 0, 0) == null)
			{
				let type = scope String();
				mFile.mELF.AppendRelocationTypeName(reloc.mType, type);
				context.Warn(context.Text("failed to compute relocation: {}, {}", type, FileMagic.cParseFailed));
				continue;
			}
			if (target.mRelocs.TryAdd(reloc.mOffset, let keyPtr, let entry))
			{
				*entry = default;
				entry.mSectionIndex = symbol.section;
				entry.mReloc = reloc;
				entry.mSymbol = symbol.address;
				continue;
			}
			if (entry.mHasSecond)
				context.Error("At most two relocations per offset are supported");
			entry.mHasSecond = true;
			entry.mSecond = reloc;
			entry.mSecondSymbol = symbol.address;
		}
	}

	Result<(uint64 address, uint64 section), StringView> ReadSymbol(DWARFContext context, ELFSection relocs, uint32 index)
	{
		ELFSection table = default;
		ELFSymbol symbol = default;
		uint64 address;
		switch (Address())
		{
		case .Ok(let value): address = value;
		case .Err(let error): return .Err(context.Text("failed to compute symbol address: {}", error));
		}
		Result<uint64, StringView> Address()
		{
			table = Try!(mFile.mELF.GetSection(relocs.mLink));
			symbol = Try!(mFile.GetSymbol(table, index));
			return mFile.SymbolAddress(table, symbol);
		}
		switch (mFile.SymbolSection(table, symbol))
		{
		case .Ok(let section): return (address, (section == null) ? SectionedAddress.cNoSection : section.Value.mIndex);
		case .Err(let error): return .Err(context.Text("failed to get symbol section: {}", error));
		}
	}

	/// The name of a section after an address, when the output is verbose.
	public void DumpAddressSection(OutStream stream, DIDumpOptions options, uint64 index)
	{
		if (!options.mVerbose || (index >= (.)mSectionNames.Count))
			return;
		let row = mSectionNames[(int)index];
		stream.Write(" \"").Write(row.name).Write('"');
		if (!row.isUnique)
			stream.Write(" [").Dec(index).Write(']');
	}
}
