// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFUnit.cpp, llvm/lib/DebugInfo/DWARF/DWARFCompileUnit.cpp,
// llvm/lib/DebugInfo/DWARF/DWARFTypeUnit.cpp and llvm/lib/DebugInfo/DWARF/DWARFDebugInfoEntry.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// What is kept of an entry; the attributes are read from the section when they are needed.
struct DWARFEntry
{
	public const uint32 cNone = uint32.MaxValue;

	public uint64 mOffset;
	/// Null for the entry that ends a list of children.
	public DWARFAbbreviation mAbbreviation;
	public uint32 mParent;
	/// Zero if there is none.
	public uint32 mSibling;

	/// False if there is an error, which has been reported. The offset does not move then.
	public bool Extract(DWARFUnit unit, ref uint64 offset, DWARFDataExtractor data, uint64 end, uint32 parent) mut
	{
		let context = unit.mContext;
		mOffset = offset;
		mParent = parent;
		mSibling = 0;
		mAbbreviation = null;
		if (offset >= end)
		{
			context.Warn(context.Text("DWARF unit from offset 0x{0:x8} incl. to offset 0x{1:x8} excl. tries to read DIEs at offset 0x{2:x8}", unit.mOffset, unit.NextOffset, offset));
			return false;
		}
		let code = data.ULEB128(ref offset);
		if (code == 0)
			return true;
		let set = unit.Abbreviations;
		if (set == null)
		{
			context.Warn(context.Text("DWARF unit at offset 0x{0:x8} contains invalid abbreviation set offset 0x{1:x}", unit.mOffset, unit.mAbbrevOffset));
			offset = mOffset;
			return false;
		}
		mAbbreviation = set.Find((.)code);
		if (mAbbreviation == null)
		{
			context.Warn(context.Text("DWARF unit at offset 0x{0:x8} contains invalid abbreviation {1} at offset 0x{2:x8}, valid abbreviations are {3}", unit.mOffset, code, offset,
				set.CodeRange(.. scope String())));
			offset = mOffset;
			return false;
		}
		let fixedSize = mAbbreviation.FixedAttributesSize(unit.mParams);
		if (fixedSize >= 0)
		{
			offset += (.)fixedSize;
			return true;
		}
		for (let attribute in mAbbreviation.mAttributes)
		{
			let size = attribute.ByteSize(unit.mParams);
			if (size >= 0)
				offset += (.)size;
			else if (!DWARFFormValue.Skip(attribute.mForm, data, ref offset, unit.mParams))
			{
				context.Warn(context.Text("DWARF unit at offset 0x{0:x8} contains invalid FORM_* 0x{1:x} at offset 0x{2:x8}", unit.mOffset, attribute.mForm, offset));
				offset = mOffset;
				return false;
			}
		}
		return true;
	}
}

/// A compile unit, a type unit or another kind of unit, with its tree of entries.
class DWARFUnit
{
	/// The part of .debug_str_offsets that a unit uses.
	public struct StringOffsets
	{
		public uint64 mBase, mSize;
		public uint8 mVersion;
		public bool mIs64;

		public this(uint64 start, uint64 size, uint8 version, bool is64)
		{
			mBase = start;
			mSize = size;
			mVersion = version;
			mIs64 = is64;
		}

		public int EntrySize => mIs64 ? 8 : 4;

		public Result<Self, StringView> Validate(DataExtractor data)
		{
			let mask = (uint64)EntrySize - 1;
			let size = (mSize &+ mask) & ~mask;
			return ((size >= mSize) && data.IsValidRange((uint32)mBase, size)) ? .Ok(this) : .Err("length exceeds section size");
		}
	}

	/// A range of addresses, which starts at the key, and the entry that covers it.
	struct AddressRow
	{
		public uint64 mStart, mEnd;
		public uint32 mEntry;
	}

	public readonly DWARFContext mContext;
	public readonly DWARFSection mInfoSection;
	public readonly DWARFUnitVector mVector;
	public readonly bool mIsDWO;

	public uint64 mOffset, mLength, mAbbrevOffset;
	public DwarfFormParams mParams;
	public DWARFUnitIndex.Entry mIndexEntry;
	/// For type units: the signature, and where the type is, from the start of the unit.
	public uint64 mTypeHash, mTypeOffset;
	public uint8 mUnitType;
	uint64? mDWOId;
	uint8 mHeaderSize;

	readonly DWARFDebugAbbrev mAbbrev;
	DWARFAbbreviationSet mAbbreviations;
	DWARFSection mRangeSection;
	uint64 mRangeBase, mLocBase;
	public DWARFLocationTable mLocations;
	public readonly DWARFSection mLineSection, mStringSection, mStringOffsetsSection;
	DWARFSection mAddrSection;
	uint64? mAddrBase;
	StringOffsets? mStringOffsets;
	/// The unit that this one was split from.
	DWARFUnit mSkeleton;
	/// The unit that was split from this one.
	DWARFUnit mDWO;
	SectionedAddress? mBaseAddress;
	List<DWARFEntry> mEntries = new .() ~ delete _;
	List<AddressRow> mSubroutines ~ delete _;
	List<AddressRow> mVariables ~ delete _;

	this(DWARFContext context, DWARFSection infoSection, DWARFUnitVector vector, bool isDWO)
	{
		mContext = context;
		mInfoSection = infoSection;
		mVector = vector;
		mIsDWO = isDWO;
		let object = context.mObject;
		mAbbrev = isDWO ? context.DebugAbbrevDWO : context.DebugAbbrev;
		mRangeSection = isDWO ? object.mRangesDWO : object.mRanges;
		mAddrSection = object.mAddr;
		mLineSection = isDWO ? object.mLineDWO : object.mLine;
		mStringSection = isDWO ? object.mStrDWO : object.mStr;
		mStringOffsetsSection = isDWO ? object.mStrOffsetsDWO : object.mStrOffsets;
		mLocations = .(context, .(Span<uint8>(), object.mIsLE, 0), 0);
	}

	/// Null if there is no unit at the offset, or after an error, which has been reported.
	public static DWARFUnit Create(DWARFContext context, DWARFSection section, DWARFUnitVector vector, bool isDWO, uint64 offset, DWARFSectionKind kind, DWARFUnitIndex.Entry indexEntry)
	{
		let data = DWARFDataExtractor(context.mObject, section, 0);
		if (!data.IsValidOffset(offset))
			return null;
		let unit = new DWARFUnit(context, section, vector, isDWO);
		if (unit.ReadHeader(data, offset, kind, indexEntry) case .Err(let error))
		{
			context.Warn(error);
			delete unit;
			return null;
		}
		return unit;
	}

	Result<void, StringView> ReadHeader(DWARFDataExtractor data, uint64 offset, DWARFSectionKind kind, DWARFUnitIndex.Entry indexEntry)
	{
		mOffset = offset;
		var c = DataExtractor.Cursor(offset);
		mLength = data.InitialLength(ref c, out mParams.mIs64);
		mParams.mVersion = data.U16(ref c);
		if (mParams.mVersion >= 5)
		{
			mUnitType = data.U8(ref c);
			mParams.mAddrSize = data.U8(ref c);
			mAbbrevOffset = data.Relocated(ref c, mParams.OffsetSize);
		}
		else
		{
			mAbbrevOffset = data.Relocated(ref c, mParams.OffsetSize);
			mParams.mAddrSize = data.U8(ref c);
			mUnitType = (.)((kind == .ExtTypes) ? Dwarf.DW_UT_type : Dwarf.DW_UT_compile);
		}
		if (IsTypeUnit)
		{
			mTypeHash = data.U64(ref c);
			mTypeOffset = data.Unsigned(ref c, mParams.OffsetSize);
		}
		else if ((mUnitType == Dwarf.DW_UT_split_compile) || (mUnitType == Dwarf.DW_UT_skeleton))
			mDWOId = data.U64(ref c);
		if (c.HasFailed)
			return .Err(mContext.Text("DWARF unit at 0x{0:x8} cannot be parsed:{1}{2}", mOffset, DWARFContext.cSeparator, c.mError));
		mHeaderSize = (.)(c.mOffset - mOffset);
		if (!data.IsValidOffset(NextOffset &- 1))
			return .Err(mContext.Text("DWARF unit from offset 0x{0:x8} incl. to offset  0x{1:x8} excl. extends past section size 0x{2:x8}", mOffset, NextOffset, data.Size));
		if ((Version < 2) || (Version > 5))
			return .Err(mContext.Text("DWARF unit at offset 0x{0:x8} has unsupported version {1}, supported are 2-5", mOffset, Version));
		if (IsTypeUnit && (mTypeOffset < mHeaderSize))
			return .Err(mContext.Text("DWARF type unit at offset 0x{0:x8} has its relocated type_offset 0x{1:x8} pointing inside the header", mOffset, mOffset &+ mTypeOffset));
		if (IsTypeUnit && (mTypeOffset >= (.)mParams.LengthFieldSize &+ mLength))
			return .Err(mContext.Text("DWARF type unit from offset 0x{0:x8} incl. to offset 0x{1:x8} excl. has its relocated type_offset 0x{2:x8} pointing past the unit end",
				mOffset, NextOffset, mOffset &+ mTypeOffset));
		if (!DWARFContext.IsAddressSizeSupported(AddressSize))
			return .Err(mContext.AddressSizeError(AddressSize, "DWARF unit at offset 0x{0:x8}", mOffset));
		mContext.mMaxVersion = Math.Max(mContext.mMaxVersion, Version);

		mIndexEntry = indexEntry;
		if ((mIndexEntry == null) && mIsDWO)
		{
			let index = IsTypeUnit ? mContext.TUIndex : mContext.CUIndex;
			if (index.IsValid)
			{
				if (IsTypeUnit)
					mIndexEntry = index.FindHash(mTypeHash);
				else if (mDWOId != null)
					mIndexEntry = index.FindHash(mDWOId.Value);
			}
			if (mIndexEntry == null)
				mIndexEntry = index.FindOffset(mOffset);
		}
		return (mIndexEntry == null) ? .Ok : ApplyIndex();
	}

	Result<void, StringView> ApplyIndex()
	{
		if (mAbbrevOffset != 0)
			return .Err(mContext.Text("DWARF package unit at offset 0x{0:x8} has a non-zero abbreviation offset", mOffset));
		let length = mLength + (.)mParams.LengthFieldSize;
		if (mIndexEntry.Unit.mLength != length)
			return .Err(mContext.Text("DWARF package unit at offset 0x{0:x8} has an inconsistent index (expected: {1}, actual: {2})", mOffset, mIndexEntry.Unit.mLength, length));
		if (!mIndexEntry.Find(.Abbrev, let abbrev))
			return .Err(mContext.Text("DWARF package unit at offset 0x{0:x8} missing abbreviation column", mOffset));
		mAbbrevOffset = abbrev.mOffset;
		return .Ok;
	}

	public bool IsTypeUnit => (mUnitType == Dwarf.DW_UT_type) || (mUnitType == Dwarf.DW_UT_split_type);
	public uint16 Version => mParams.mVersion;
	public uint8 AddressSize => mParams.mAddrSize;
	public uint64 NextOffset => mOffset &+ mLength &+ (.)mParams.LengthFieldSize;
	public uint8 HeaderSize => mHeaderSize;
	public DWARFDataExtractor InfoExtractor => .(mContext.mObject, mInfoSection, AddressSize);
	/// The unit with the line table and the compilation directory. May be null.
	public DWARFUnit LinkedUnit => mIsDWO ? mSkeleton : this;

	/// Whether the kind in the header fits to the tag of the first entry.
	public static bool IsMatchingUnitTypeAndTag(uint8 unitType, uint32 tag)
	{
		switch (unitType)
		{
		case Dwarf.DW_UT_compile: return tag == Dwarf.DW_TAG_compile_unit;
		case Dwarf.DW_UT_type: return tag == Dwarf.DW_TAG_type_unit;
		case Dwarf.DW_UT_partial: return tag == Dwarf.DW_TAG_partial_unit;
		case Dwarf.DW_UT_skeleton: return tag == Dwarf.DW_TAG_skeleton_unit;
		case Dwarf.DW_UT_split_compile, Dwarf.DW_UT_split_type: return Dwarf.IsUnitTag(tag);
		default: return false;
		}
	}

	/// Null if the offset is invalid.
	public DWARFAbbreviationSet Abbreviations
	{
		get
		{
			if (mAbbreviations == null)
				mAbbreviations = mAbbrev.Find(mAbbrevOffset);
			return mAbbreviations;
		}
	}

	// Entries.

	void ReadEntries(bool hasRoot, bool rootOnly)
	{
		var offset = mOffset + mHeaderSize;
		let end = NextOffset;
		let data = InfoExtractor;
		let parents = scope List<uint32>();
		let previous = scope List<uint32>();
		bool isRoot = true;
		parents.Add(DWARFEntry.cNone);
		if (hasRoot)
			parents.Add(0);
		previous.Add(0);
		repeat
		{
			DWARFEntry entry = default;
			if (!entry.Extract(this, ref offset, data, end, parents.Back))
				break;
			if (previous.Back > 0)
				mEntries[previous.Back].mSibling = (.)mEntries.Count;
			if (isRoot)
			{
				if (!hasRoot)
					mEntries.Add(entry);
				if (rootOnly)
					break;
				mEntries.Reserve(mEntries.Count + (int)((end - mOffset - mHeaderSize) / 14));
			}
			else
			{
				previous.Back = (.)mEntries.Count;
				mEntries.Add(entry);
			}
			if (entry.mAbbreviation == null)
			{
				parents.PopBack();
				previous.PopBack();
			}
			else if (entry.mAbbreviation.mHasChildren)
			{
				if (!hasRoot || !isRoot)
				{
					parents.Add((.)mEntries.Count - 1);
					previous.Add(0);
				}
			}
			else if (isRoot)
				break;
			isRoot = false;
		}
		while (parents.Count > 1);
	}

	public void Load(bool rootOnly)
	{
		if (TryLoad(rootOnly) case .Err(let error))
			mContext.Error(error);
	}

	/// Reads the entries, or only the first one, unless that has been done.
	public Result<void, StringView> TryLoad(bool rootOnly)
	{
		if ((rootOnly && !mEntries.IsEmpty) || (mEntries.Count > 1))
			return .Ok;
		let hasRoot = !mEntries.IsEmpty;
		ReadEntries(hasRoot, rootOnly);
		if (mEntries.IsEmpty || hasRoot)
			return .Ok;

		let object = mContext.mObject;
		let root = DWARFDie(this, 0);
		let id = DWARFFormValue.ToUnsigned(root.Find(Dwarf.DW_AT_GNU_dwo_id));
		if (id != null)
			mDWOId = id;
		if (!mIsDWO)
		{
			mAddrBase = DWARFFormValue.ToSectionOffset(root.Find(Dwarf.DW_AT_addr_base)) ?? DWARFFormValue.ToSectionOffset(root.Find(Dwarf.DW_AT_GNU_addr_base));
			mRangeBase = DWARFFormValue.ToSectionOffset(root.Find(Dwarf.DW_AT_rnglists_base)) ?? 0;
			mLocBase = DWARFFormValue.ToSectionOffset(root.Find(Dwarf.DW_AT_loclists_base)) ?? 0;
		}
		if (mIsDWO || (Version >= 5))
		{
			switch (mIsDWO ? FindStringOffsetsDWO() : FindStringOffsets())
			{
			case .Ok(let found): mStringOffsets = found;
			case .Err(let error): return .Err(mContext.Text("invalid reference to or invalid content in .debug_str_offsets[.dwo]: {}", error));
			}
		}
		let headerSize = DWARFListTableHeader.HeaderSize(mParams.mIs64);
		if (Version >= 5)
		{
			if (mIsDWO)
			{
				uint64 start = 0;
				if ((mIndexEntry != null) && mIndexEntry.Find(.RngLists, let lists))
					start = lists.mOffset;
				SetRanges(object.mRnglistsDWO, start + headerSize);
			}
			else
				SetRanges(object.mRnglists, DWARFFormValue.ToSectionOffset(root.Find(Dwarf.DW_AT_rnglists_base)) ?? headerSize);
		}
		if (mIsDWO)
		{
			var data = ((Version >= 5) ? object.mLoclistsDWO : object.mLocDWO).mData;
			if ((mIndexEntry != null) && mIndexEntry.Find((Version >= 5) ? .LocLists : .ExtLoc, let lists))
			{
				let start = Math.Min(lists.mOffset, (.)data.Length);
				data = data.Slice((.)start, (.)Math.Min(lists.mLength, (.)data.Length - start));
			}
			mLocations = .(mContext, .(data, object.mIsLE, AddressSize), Version);
			mLocBase = headerSize;
		}
		else if (Version >= 5)
			mLocations = .(mContext, .(object, object.mLoclists, AddressSize), Version);
		else
			mLocations = .(mContext, .(object, object.mLoc, AddressSize), 0);
		return .Ok;
	}

	public void SetRanges(DWARFSection section, uint64 start)
	{
		mRangeSection = section;
		mRangeBase = start;
	}

	public List<DWARFEntry> LoadedEntries => mEntries;

	/// All entries, in the order of the file.
	public List<DWARFEntry> Entries
	{
		get
		{
			Load(false);
			return mEntries;
		}
	}

	public DWARFDie Root(bool rootOnly = true)
	{
		Load(rootOnly);
		return mEntries.IsEmpty ? .() : .(this, 0);
	}

	/// The first entry of the unit that was split from this one, or else that of this unit.
	public DWARFDie NonSkeletonRoot(bool rootOnly = true, StringView alternativeLocation = "")
	{
		LoadDWO(alternativeLocation);
		return (mDWO != null) ? mDWO.Root(rootOnly) : Root(rootOnly);
	}

	public DWARFDie EntryForOffset(uint64 offset)
	{
		Load(false);
		int low = 0;
		int high = mEntries.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (mEntries[middle].mOffset < offset)
				low = middle + 1;
			else
				high = middle;
		}
		return ((low < mEntries.Count) && (mEntries[low].mOffset == offset)) ? .(this, (.)low) : .();
	}

	/// Without a pointer if there is none.
	public StringView CompilationDir => DWARFFormValue.ToString(Root().Find(Dwarf.DW_AT_comp_dir));

	public uint64? DWOId
	{
		get
		{
			Load(true);
			return mDWOId;
		}
	}

	public SectionedAddress? BaseAddress
	{
		get
		{
			if (mBaseAddress == null)
				mBaseAddress = DWARFFormValue.ToSectionedAddress(((mSkeleton != null) ? mSkeleton : this).Root().Find(Dwarf.DW_AT_low_pc, Dwarf.DW_AT_entry_pc));
			return mBaseAddress;
		}
	}

	/// Where the line table starts for a unit in a package.
	public uint32 LineTableOffset
	{
		get
		{
			if ((mIndexEntry != null) && mIndexEntry.Find(.Line, let lines))
				return (.)lines.mOffset;
			return 0;
		}
	}

	bool LoadDWO(StringView alternativeLocation = "")
	{
		if (mIsDWO || (mDWO != null))
			return false;
		let root = Root();
		if (!root.IsValid)
			return false;
		let name = DWARFFormValue.ToString(root.Find((Version >= 5) ? Dwarf.DW_AT_dwo_name : Dwarf.DW_AT_GNU_dwo_name));
		if (name.Ptr == null)
			return false;
		let path = scope String();
		let directory = DWARFFormValue.ToString(root.Find(Dwarf.DW_AT_comp_dir));
		if (!name.StartsWith('/') && !directory.IsEmpty)
			SysPath.Append(path, directory);
		SysPath.Append(path, name);
		let id = DWOId;
		if (id == null)
			return false;
		var context = mContext.DWOContext(path);
		if (context == null)
		{
			if (alternativeLocation.IsEmpty)
				return false;
			context = mContext.DWOContext(alternativeLocation);
			if (context == null)
				return false;
		}
		let unit = context.DWOUnitForHash(id.Value);
		if (unit == null)
			return false;
		mDWO = unit;
		unit.mSkeleton = this;
		if (mAddrBase != null)
		{
			unit.mAddrSection = mAddrSection;
			unit.mAddrBase = mAddrBase;
		}
		if (Version == 4)
			unit.SetRanges(mRangeSection, DWARFFormValue.ToSectionOffset(root.Find(Dwarf.DW_AT_rnglists_base, Dwarf.DW_AT_GNU_ranges_base)) ?? 0);
		return true;
	}

	// Tables of offsets and addresses.

	Result<StringOffsets?, StringView> FindStringOffsets()
	{
		let offset = DWARFFormValue.ToSectionOffset(Root().Find(Dwarf.DW_AT_str_offsets_base));
		if (offset == null)
			return .Ok(null);
		return .Ok(Try!(ReadStringOffsets(.(mContext.mObject, mStringOffsetsSection, 0), mParams.mIs64, offset.Value)));
	}

	Result<StringOffsets?, StringView> FindStringOffsetsDWO()
	{
		let data = DWARFDataExtractor(mContext.mObject, mStringOffsetsSection, 0);
		DWARFUnitIndex.Contribution part = default;
		let hasPart = (mIndexEntry != null) && mIndexEntry.Find(.StrOffsets, out part);
		if (Version >= 5)
		{
			if (mStringOffsetsSection.mData.Ptr == null)
				return .Ok(null);
			var c = DataExtractor.Cursor(part.mOffset);
			data.InitialLength(ref c, let is64);
			return .Ok(Try!(ReadStringOffsets(data, is64, c.mOffset + 4)));
		}
		StringOffsets result;
		if (hasPart)
			result = .(part.mOffset, part.mLength, 4, mParams.mIs64);
		else if ((mIndexEntry == null) && !mStringOffsetsSection.IsEmpty)
			result = .(0, mStringOffsetsSection.Size, 4, mParams.mIs64);
		else
			return .Ok(null);
		return .Ok(Try!(result.Validate(data)));
	}

	/// The header is before the offset.
	static Result<StringOffsets, StringView> ReadStringOffsets(DWARFDataExtractor data, bool is64, uint64 start)
	{
		let headerSize = is64 ? 16UL : 8;
		if (start < headerSize)
			return .Err(is64 ? "insufficient space for 64 bit header prefix" : "insufficient space for 32 bit header prefix");
		var offset = start - headerSize;
		if (!data.IsValidRange(offset, headerSize))
			return .Err("section offset exceeds section size");
		uint64 size = data.U32(ref offset);
		if (is64)
		{
			if (size != 0xFFFFFFFF)
				return .Err("32 bit contribution referenced from a 64 bit unit");
			size = data.U64(ref offset) &- 4;
		}
		else
		{
			if (size >= 0xFFFFFFF0)
				return .Err("invalid length");
			size = (uint32)size &- 4;
		}
		let version = (uint8)data.U16(ref offset);
		return StringOffsets(start, size, version, is64).Validate(data);
	}

	public StringOffsets? StringOffsetsTable
	{
		get
		{
			Load(true);
			return mStringOffsets;
		}
	}

	public Result<uint64, StringView> StringOffsetItem(uint32 index)
	{
		if (mStringOffsets == null)
			return .Err("DW_FORM_strx used without a valid string offsets table");
		let size = mStringOffsets.Value.EntrySize;
		var offset = mStringOffsets.Value.mBase &+ (index &* (uint32)size);
		if (mStringOffsetsSection.Size < offset &+ (.)size)
			return .Err(mContext.Text("DW_FORM_strx uses index {}, which is too large", index));
		return DWARFDataExtractor(mContext.mObject, mStringOffsetsSection, 0).Relocated(ref offset, size);
	}

	public SectionedAddress? AddressItem(uint32 index)
	{
		if (mAddrBase == null)
		{
			let units = mContext.NormalUnits;
			if (mIsDWO && (units.InfoCount == 1))
				return units.mUnits[0].AddressItem(index);
			return null;
		}
		var offset = mAddrBase.Value &+ (index &* (uint32)AddressSize);
		if (mAddrSection.Size < offset &+ AddressSize)
			return null;
		let address = DWARFDataExtractor(mContext.mObject, mAddrSection, AddressSize).Relocated(ref offset, AddressSize, let section);
		return SectionedAddress(address, section);
	}

	public uint64 RangeListOffset(uint32 index)
	{
		return DWARFListTableHeader.OffsetEntry(.(mRangeSection.mData, mContext.mObject.mIsLE, AddressSize), mRangeBase, mParams.mIs64, index) &+ mRangeBase;
	}

	public uint64 LocationListOffset(uint32 index)
	{
		return DWARFListTableHeader.OffsetEntry(mLocations.mData, mLocBase, mParams.mIs64, index) &+ mLocBase;
	}

	public Result<void, StringView> ExtractRangeList(uint64 offset, DWARFDebugRangeList list)
	{
		var place = mRangeBase &+ offset;
		return list.Extract(mContext, .(mContext.mObject, mRangeSection, AddressSize), ref place);
	}

	public Result<void, StringView> RangesAt(uint64 offset, List<DWARFAddressRange> ranges)
	{
		if (Version <= 4)
		{
			let list = scope DWARFDebugRangeList();
			Try!(ExtractRangeList(offset, list));
			list.AbsoluteRanges(BaseAddress, ranges);
			return .Ok;
		}
		let list = scope DWARFRangeList();
		var place = offset;
		Try!(list.Extract(mContext, .(mContext.mObject, mRangeSection, AddressSize), 0, ref place));
		list.AbsoluteRanges(BaseAddress, this, ranges);
		return .Ok;
	}

	/// The addresses of the whole unit.
	public Result<void, StringView> CollectRanges(List<DWARFAddressRange> ranges)
	{
		let root = Root();
		if (!root.IsValid)
			return .Err("No unit DIE");
		if (root.AddressRanges(ranges) case .Err(let error))
			return .Err(mContext.Text("decoding address ranges: {}", mContext.Flat(error)));
		return .Ok;
	}

	// Looking up addresses.

	/// The last row that starts at or before the address, or -1.
	static int RowBefore(List<AddressRow> rows, uint64 address)
	{
		int low = 0;
		int high = rows.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (rows[middle].mStart <= address)
				low = middle + 1;
			else
				high = middle;
		}
		return low - 1;
	}

	static void SetRow(List<AddressRow> rows, AddressRow row)
	{
		let index = RowBefore(rows, row.mStart);
		if ((index >= 0) && (rows[index].mStart == row.mStart))
			rows[index] = row;
		else
			rows.Insert(index + 1, row);
	}

	DWARFDie FindRow(List<AddressRow> rows, uint64 address)
	{
		let index = RowBefore(rows, address);
		return ((index < 0) || (address >= rows[index].mEnd)) ? .() : .(this, rows[index].mEntry);
	}

	/// The innermost function, which may be an inlined one.
	public DWARFDie SubroutineForAddress(uint64 address)
	{
		Load(false);
		if ((mSubroutines == null) || mSubroutines.IsEmpty)
		{
			if (mSubroutines == null)
				mSubroutines = new .();
			let ranges = scope List<DWARFAddressRange>();
			for (int i < mEntries.Count)
			{
				let die = DWARFDie(this, (.)i);
				if (!die.IsSubroutine)
					continue;
				ranges.Clear();
				if (die.AddressRanges(ranges) case .Err)
					continue;
				for (let range in ranges)
				{
					if (range.mLow == range.mHigh)
						continue;
					let outer = RowBefore(mSubroutines, range.mLow);
					if ((outer >= 0) && (range.mLow < mSubroutines[outer].mEnd))
					{
						let rest = mSubroutines[outer];
						if (range.mHigh < rest.mEnd)
							SetRow(mSubroutines, .() { mStart = range.mHigh, mEnd = rest.mEnd, mEntry = rest.mEntry });
						if (range.mLow > rest.mStart)
							mSubroutines[RowBefore(mSubroutines, rest.mStart)].mEnd = range.mLow;
					}
					SetRow(mSubroutines, .() { mStart = range.mLow, mEnd = range.mHigh, mEntry = (.)i });
				}
			}
		}
		return FindRow(mSubroutines, address);
	}

	/// Inner entries come first, and what is in types is left out.
	void CollectVariables()
	{
		if (mEntries.IsEmpty)
			return;
		let stack = scope List<(DWARFDie die, DWARFDie.ChildEnumerator children)>();
		stack.Add((.(this, 0), DWARFDie(this, 0).GetEnumerator()));
		while (!stack.IsEmpty)
		{
			if (stack.Back.children.GetNext() case .Ok(let child))
			{
				if (!Dwarf.IsTypeTag(child.Tag))
					stack.Add((child, child.GetEnumerator()));
				continue;
			}
			let die = stack.PopBack().die;
			if (die.Tag == Dwarf.DW_TAG_variable)
				AddVariable(die);
		}
	}

	void AddVariable(DWARFDie die)
	{
		let locations = scope List<DWARFLocationExpression>();
		if (die.Locations(Dwarf.DW_AT_location, locations) case .Err)
			return;
		var address = uint64.MaxValue;
		for (let location in locations)
		{
			var expression = DWARFExpression(.(location.mExpression, mContext.mObject.mIsLE, AddressSize), AddressSize);
			if (expression.IsAtEnd)
				continue;
			uint64 start = 0;
			if (expression.mOperation.mCode == Dwarf.DW_OP_addr)
				start = expression.mOperation.mOperands[0];
			else if (expression.mOperation.mCode == Dwarf.DW_OP_addrx)
			{
				let item = AddressItem((.)expression.mOperation.mOperands[0]);
				if (item == null)
					continue;
				start = item.Value.mAddress;
			}
			else
				continue;
			expression.Next();
			if (!expression.IsAtEnd)
			{
				if (expression.mOperation.mCode != Dwarf.DW_OP_plus_uconst)
					continue;
				start &+= expression.mOperation.mOperands[0];
				expression.Next();
				if (!expression.IsAtEnd)
					continue;
			}
			address = start;
			break;
		}
		if (address == uint64.MaxValue)
			return;
		uint64 size = 1;
		if (die.Referenced(Dwarf.DW_AT_type).IsValid)
			size = die.TypeSize(AddressSize) ?? 1;
		SetRow(mVariables, .() { mStart = address, mEnd = address &+ size, mEntry = die.mIndex });
	}

	public DWARFDie VariableForAddress(uint64 address)
	{
		Load(false);
		if (mVariables == null)
		{
			mVariables = new .();
			CollectVariables();
		}
		return FindRow(mVariables, address);
	}

	/// The function at an address after those that are inlined there, from the inside.
	public void InlinedChain(uint64 address, List<DWARFDie> chain)
	{
		LoadDWO();
		var die = ((mDWO != null) ? mDWO : this).SubroutineForAddress(address);
		while (die.IsValid)
		{
			if (die.IsSubprogram)
			{
				chain.Add(die);
				return;
			}
			if (die.Tag == Dwarf.DW_TAG_inlined_subroutine)
				chain.Add(die);
			die = die.Parent;
		}
	}

	public void Dump(OutStream stream, DIDumpOptions options)
	{
		let lengthWidth = mParams.OffsetSize * 2 + 2;
		StringView name = "";
		if (IsTypeUnit)
			name = EntryForOffset(mTypeOffset + mOffset).Name(.ShortName);
		if (options.mSummarizeTypes)
		{
			if (IsTypeUnit)
				stream.Write("name = '").Write(name).Write("', type_signature = ").Hex(mTypeHash, 18).Write(", length = ").Hex(mLength, lengthWidth).Write('\n');
			return;
		}
		stream.Hex(mOffset, 10).Write(IsTypeUnit ? ": Type Unit:" : ": Compile Unit:");
		stream.Write(" length = ").Hex(mLength, lengthWidth).Write(", format = ").Write(Dwarf.FormatName(mParams.mIs64)).Write(", version = ").Hex(Version, 6);
		if (Version >= 5)
			stream.Write(", unit_type = ").Write(Dwarf.Name(DwarfNames.cUnitType, mUnitType));
		stream.Write(", abbr_offset = ").Hex(mAbbrevOffset, 6);
		if (Abbreviations == null)
			stream.Write(" (invalid)");
		stream.Write(", addr_size = ").Hex(AddressSize, 4);
		if (IsTypeUnit)
			stream.Write(", name = '").Write(name).Write("', type_signature = ").Hex(mTypeHash, 18).Write(", type_offset = ").Hex(mTypeOffset, 6);
		else if ((Version >= 5) && ((mUnitType == Dwarf.DW_UT_skeleton) || (mUnitType == Dwarf.DW_UT_split_compile)))
			stream.Write(", DWO_id = ").Hex(DWOId ?? 0, 18);
		stream.Write(" (next unit at ").Hex(NextOffset, 10).Write(")\n");

		let root = Root(false);
		if (!root.IsValid)
		{
			stream.Write(IsTypeUnit ? "<type unit can't be parsed!>\n\n" : "<compile unit can't be parsed!>\n\n");
			return;
		}
		root.Dump(stream, 0, options);
		if (IsTypeUnit || !options.mDumpNonSkeleton)
			return;
		let split = NonSkeletonRoot(false);
		if (split.IsValid && (split != root))
			split.Dump(stream, 0, options);
	}
}

/// The units of a file: first those of .debug_info, then those of .debug_types.
class DWARFUnitVector
{
	readonly DWARFContext mContext;
	readonly bool mIsDWO;
	public List<DWARFUnit> mUnits = new .() ~ DeleteContainerAndItems!(_);
	int mNumInfoUnits = -1;
	/// Units that are looked up through an index are in the first section.
	DWARFSection mFirstSection;

	public this(DWARFContext context, bool isDWO)
	{
		mContext = context;
		mIsDWO = isDWO;
	}

	public int Count => mUnits.Count;
	public int InfoCount => (mNumInfoUnits == -1) ? mUnits.Count : mNumInfoUnits;
	public int TypesCount => mUnits.Count - mNumInfoUnits;

	public void FinishedInfoUnits()
	{
		mNumInfoUnits = mUnits.Count;
	}

	/// Without reading them if isLazy.
	public void AddSection(DWARFSection section, DWARFSectionKind kind, bool isLazy = false)
	{
		if (mFirstSection == null)
			mFirstSection = section;
		if (isLazy)
			return;
		int place = 0;
		uint64 offset = 0;
		while (offset < section.Size)
		{
			if ((place < mUnits.Count) && ((mUnits[place].mInfoSection != section) || (mUnits[place].mOffset == offset)))
			{
				place++;
				continue;
			}
			let unit = DWARFUnit.Create(mContext, section, this, mIsDWO, offset, kind, null);
			if (unit == null)
				break;
			offset = unit.NextOffset;
			mUnits.Insert(place++, unit);
		}
	}

	/// The first unit in a range that ends after an offset.
	int FirstEndingAfter(int start, int end, uint64 offset)
	{
		int low = start;
		int high = end;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (offset < mUnits[middle].NextOffset)
				high = middle;
			else
				low = middle + 1;
		}
		return low;
	}

	public DWARFUnit ForOffset(uint64 offset)
	{
		let index = FirstEndingAfter(0, InfoCount, offset);
		return ((index < InfoCount) && (mUnits[index].mOffset <= offset)) ? mUnits[index] : null;
	}

	public DWARFUnit ForIndexEntry(DWARFUnitIndex.Entry entry, DWARFSectionKind kind, DWARFSection section = null)
	{
		if (!entry.Find(kind, let part))
			return null;
		let start = (kind == .ExtTypes) ? InfoCount : 0;
		let end = (kind == .ExtTypes) ? mUnits.Count : InfoCount;
		let index = FirstEndingAfter(start, end, part.mOffset);
		if ((index < end) && (mUnits[index].mOffset <= part.mOffset))
			return mUnits[index];
		if (mFirstSection == null)
			return null;
		let unit = DWARFUnit.Create(mContext, section ?? mFirstSection, this, mIsDWO, part.mOffset, kind, entry);
		if (unit == null)
			return null;
		mUnits.Insert(index, unit);
		if ((kind == .Info) && (mNumInfoUnits >= 0))
			mNumInfoUnits++;
		return unit;
	}
}
