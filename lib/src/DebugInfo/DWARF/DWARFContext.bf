// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFContext.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Object;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// The kinds of sections that can be chosen to be written, by the option of llvm-dwarfdump for each.
enum DWARFDumpKind
{
	case DebugAbbrev, DebugAddr, DebugAranges, DebugInfo, DebugTypes, DebugLine, DebugLineStr, DebugLoc, DebugLoclists, DebugFrame, DebugMacro, DebugNames,
		DebugPubnames, DebugPubtypes, DebugGnuPubnames, DebugGnuPubtypes, DebugRanges, DebugRnglists, DebugStr, DebugStrOffsets, DebugCUIndex, DebugTUIndex,
		AppleNames, AppleTypes, AppleNamespaces, AppleObjC, GdbIndex, UUID;

	public const uint32 cAll = uint32.MaxValue;
	public const int cCount = 28;

	/// The bit for DIDumpOptions.mDumpType.
	public uint32 Bit => (uint32)1 << (int)this;
}

/// The debug information of an object file. Everything is read when it is asked for.
class DWARFContext
{
	/// Takes errors and warnings. Some consist of several, with cSeparator in between.
	public delegate void Handler(StringView text);

	/// What contains an address. The function and the block may be missing.
	public struct EntriesForAddress
	{
		public DWARFUnit mUnit;
		public DWARFDie mFunction, mBlock;
	}

	/// Not found in names from damaged files, most likely.
	public const String cSeparator = "\x01\n\x01";

	public readonly TextArena mText = new .() ~ delete _;
	public readonly Handler mOnError, mOnWarning, mOnSplitError;
	public DWARFObject mObject ~ delete _;
	/// The highest version of the units that were read.
	public uint16 mMaxVersion;

	DWARFUnitVector mNormalUnits ~ delete _;
	DWARFUnitVector mDWOUnits ~ delete _;
	Dictionary<uint64, DWARFUnit> mNormalTypeUnits ~ delete _;
	Dictionary<uint64, DWARFUnit> mDWOTypeUnits ~ delete _;
	DWARFUnitIndex mCUIndex ~ delete _;
	DWARFUnitIndex mTUIndex ~ delete _;
	DWARFDebugAbbrev mAbbrev ~ delete _;
	DWARFDebugAbbrev mAbbrevDWO ~ delete _;
	DWARFDebugAranges mAranges ~ delete _;
	Dictionary<uint64, DWARFLineTable> mLineTables = new .() ~ DeleteDictionaryAndValues!(_);
	DWARFDebugNames mNames ~ delete _;
	AppleAcceleratorTable mAppleNames ~ delete _;
	AppleAcceleratorTable mAppleTypes ~ delete _;
	AppleAcceleratorTable mAppleNamespaces ~ delete _;
	AppleAcceleratorTable mAppleObjC ~ delete _;

	/// Files with split units, by their path. Null for those that can not be read.
	Dictionary<String, DWARFContext> mSplitFiles = new .() ~ DeleteDictionaryAndKeysAndValues!(_);
	DWARFContext mPackage ~ delete _;
	bool mHasNoPackage;
	Binary mOwnedFile ~ delete _;
	TextArena mOwnedText ~ delete _;

	/// The file, the name and the handlers have to outlive the context. onSplitError gets the errors of files with split units.
	public this(ELFObjectFile file, StringView name, Handler onError, Handler onWarning, Handler onSplitError = null, bool useRelocations = true)
	{
		mOnError = onError;
		mOnWarning = onWarning;
		mOnSplitError = onSplitError ?? onError;
		mObject = new .(this, file, name, useRelocations);
	}

	public void Error(StringView error) => mOnError(error);
	public void Warn(StringView warning) => mOnWarning(warning);
	/// Makes a text that lives as long as the context.
	public StringView Text(StringView format, params Span<Object> args) => mText.Format(format, params args);

	/// An error that is part of another one.
	public StringView Flat(StringView error) => mText.Own(scope String(error)..Replace(cSeparator, "\n"));

	public static bool IsAddressSizeSupported(int size) => (size == 2) || (size == 4) || (size == 8);

	public StringView AddressSizeError(int size, StringView format, params Span<Object> args)
	{
		let text = scope String();
		text.AppendF(format, params args);
		text.AppendF(" has unsupported address size: {} (supported are 2, 4, 8)", size);
		return mText.Own(text);
	}

	DWARFDataExtractor Extractor(DWARFSection section, uint8 addressSize = 0) => .(mObject, section, addressSize);

	/// The units of .debug_info and .debug_types.
	public DWARFUnitVector NormalUnits
	{
		get
		{
			if (mNormalUnits == null)
				mNormalUnits = new .(this, false);
			if (mNormalUnits.Count == 0)
				ReadUnits(mNormalUnits, mObject.mInfo, mObject.mTypes);
			return mNormalUnits;
		}
	}

	/// The units that were split from others and are in this file.
	public DWARFUnitVector DWOUnits
	{
		get
		{
			if (mDWOUnits == null)
				mDWOUnits = new .(this, true);
			if (mDWOUnits.Count == 0)
				ReadUnits(mDWOUnits, mObject.mInfoDWO, mObject.mTypesDWO);
			return mDWOUnits;
		}
	}

	static void ReadUnits(DWARFUnitVector units, List<DWARFSection> info, List<DWARFSection> types)
	{
		for (let section in info)
			units.AddSection(section, .Info);
		units.FinishedInfoUnits();
		for (let section in types)
			units.AddSection(section, .ExtTypes);
	}

	static Span<DWARFUnit> InfoPart(DWARFUnitVector units) => Span<DWARFUnit>(units.mUnits.Ptr, units.InfoCount);
	static Span<DWARFUnit> TypesPart(DWARFUnitVector units) => Span<DWARFUnit>(units.mUnits.Ptr + units.InfoCount, units.TypesCount);
	/// The units of .debug_info. From version 5 on there may be type units among them.
	public Span<DWARFUnit> InfoUnits => InfoPart(NormalUnits);
	public Span<DWARFUnit> InfoUnitsDWO => InfoPart(DWOUnits);

	/// The first unit that is no type unit, or null.
	DWARFUnit FirstCompileUnit
	{
		get
		{
			for (let unit in InfoUnits)
			{
				if (!unit.IsTypeUnit)
					return unit;
			}
			return null;
		}
	}

	/// Only known once the units were read.
	uint16 MaxVersion => (NormalUnits != null) ? mMaxVersion : 0;
	uint8 UnitAddressSize => (FirstCompileUnit == null) ? 0 : FirstCompileUnit.AddressSize;

	public DWARFDebugAbbrev DebugAbbrev => mAbbrev ?? (mAbbrev = new .(this, .(mObject.mAbbrev.mData, mObject.mIsLE)));
	public DWARFDebugAbbrev DebugAbbrevDWO => mAbbrevDWO ?? (mAbbrevDWO = new .(this, .(mObject.mAbbrevDWO.mData, mObject.mIsLE)));

	// Upstream has to correct the offsets where .debug_info is larger than 4 GiB, which is not done here.
	public DWARFUnitIndex CUIndex => mCUIndex ?? (mCUIndex = ReadIndex(.Info, mObject.mCUIndex));
	public DWARFUnitIndex TUIndex => mTUIndex ?? (mTUIndex = ReadIndex(.ExtTypes, mObject.mTUIndex));

	DWARFUnitIndex ReadIndex(DWARFSectionKind kind, DWARFSection section)
	{
		let index = new DWARFUnitIndex(kind);
		index.Parse(.(section.mData, mObject.mIsLE));
		return index;
	}

	public DWARFDebugAranges Aranges
	{
		get
		{
			if (mAranges == null)
				mAranges = new .(this);
			return mAranges;
		}
	}

	public DWARFDebugNames DebugNames
	{
		get
		{
			if (mNames == null)
			{
				mNames = new .(this, Extractor(mObject.mNames), mObject.mStr.mData);
				mNames.Extract().IgnoreError();
			}
			return mNames;
		}
	}

	AppleAcceleratorTable AppleTable(ref AppleAcceleratorTable table, DWARFSection section)
	{
		if (table == null)
		{
			table = new .(this, Extractor(section), mObject.mStr.mData);
			table.Extract().IgnoreError();
		}
		return table;
	}

	public AppleAcceleratorTable AppleNames => AppleTable(ref mAppleNames, mObject.mAppleNames);
	public AppleAcceleratorTable AppleTypes => AppleTable(ref mAppleTypes, mObject.mAppleTypes);
	public AppleAcceleratorTable AppleNamespaces => AppleTable(ref mAppleNamespaces, mObject.mAppleNamespaces);
	public AppleAcceleratorTable AppleObjC => AppleTable(ref mAppleObjC, mObject.mAppleObjC);

	/// The section .debug_frame or .eh_frame. The caller owns the result.
	public Result<DWARFDebugFrame, StringView> ReadFrames(bool isEH)
	{
		let section = isEH ? mObject.mEHFrame : mObject.mFrame;
		let frames = new DWARFDebugFrame(this, isEH, section.mAddress);
		if (frames.Parse(Extractor(section, mObject.mAddressSize)) case .Err(let error))
		{
			delete frames;
			return .Err(error);
		}
		return frames;
	}

	/// The line table of a unit, or null if it has none or if there is an error, which is reported as a warning.
	public DWARFLineTable LineTableForUnit(DWARFUnit unit)
	{
		let root = unit.Root();
		let start = root.IsValid ? DWARFFormValue.ToSectionOffset(root.Find(Dwarf.DW_AT_stmt_list)) : null;
		if (start == null)
			return null;
		var offset = start.Value &+ unit.LineTableOffset;
		if (mLineTables.TryGetValue(offset, let known))
			return known;
		if (offset >= unit.mLineSection.Size)
			return null;
		let table = new DWARFLineTable();
		mLineTables.Add(offset, table);
		if (table.Parse(unit.mContext, unit, .(unit.mContext.mObject, unit.mLineSection, unit.AddressSize), ref offset, mOnWarning) case .Err(let error))
		{
			Warn(error);
			return null;
		}
		return table;
	}

	/// Null if the file can not be read.
	DWARFContext OpenSplitFile(StringView path)
	{
		let text = new TextArena();
		let name = text.Own(path);
		Binary file = null;
		if (CommandLine.ReadFile(name, text) case .Ok(let data))
			file = Binary.Create(data, name, scope .());
		if ((file == null) || (file.mObject == null))
		{
			delete file;
			delete text;
			return null;
		}
		return new .(file.mObject, name, mOnSplitError, mOnWarning, mOnSplitError, false) { mOwnedFile = file, mOwnedText = text };
	}

	/// The package of the program if there is one, or else the file with split units. Null if it can not be read.
	public DWARFContext DWOContext(StringView path)
	{
		if (mPackage != null)
			return mPackage;
		if (mSplitFiles.TryGetValueAlt(path, let known))
			return known;
		if (!mHasNoPackage)
		{
			mPackage = OpenSplitFile(scope String()..Append(mObject.mName, ".dwp"));
			if (mPackage != null)
				return mPackage;
			mHasNoPackage = true;
		}
		let context = OpenSplitFile(path);
		mSplitFiles.Add(new String(path), context);
		return context;
	}

	/// The split unit with an id, or null.
	public DWARFUnit DWOUnitForHash(uint64 hash)
	{
		let units = DWOUnits;
		if (CUIndex.IsValid)
		{
			let row = CUIndex.FindHash(hash);
			let unit = (row == null) ? null : units.ForIndexEntry(row, .Info);
			return ((unit == null) || unit.IsTypeUnit) ? null : unit;
		}
		for (let unit in InfoPart(units))
		{
			if (!unit.IsTypeUnit && ((unit.DWOId ?? DWARFFormValue.ToUnsigned(unit.Root().Find(Dwarf.DW_AT_GNU_dwo_id))) == hash))
				return unit;
		}
		return null;
	}

	/// The type unit with a signature, or null.
	public DWARFUnit TypeUnitForHash(uint64 hash, bool isDWO)
	{
		if (TUIndex.IsValid)
		{
			let row = TUIndex.FindHash(hash);
			if (row == null)
				return null;
			DWARFUnit unit = null;
			if (TUIndex.mVersion >= 5)
				unit = DWOUnits.ForIndexEntry(row, .Info);
			else
			{
				for (let section in mObject.mTypesDWO)
				{
					unit = DWOUnits.ForIndexEntry(row, .ExtTypes, section);
					if (unit != null)
						break;
				}
			}
			return ((unit == null) || !unit.IsTypeUnit) ? null : unit;
		}
		var map = isDWO ? mDWOTypeUnits : mNormalTypeUnits;
		if (map == null)
		{
			map = new .();
			if (isDWO)
				mDWOTypeUnits = map;
			else
				mNormalTypeUnits = map;
			for (let unit in (isDWO ? DWOUnits : NormalUnits).mUnits)
			{
				if (unit.IsTypeUnit)
					map[unit.mTypeHash] = unit;
			}
		}
		return map.TryGetValue(hash, let found) ? found : null;
	}

	/// The entry at an offset in .debug_info. It is invalid if there is none.
	public DWARFDie EntryForOffset(uint64 offset)
	{
		let unit = NormalUnits.ForOffset(offset);
		return (unit == null) ? .() : unit.EntryForOffset(offset);
	}

	/// Null for type units too.
	public DWARFUnit CompileUnitForOffset(uint64 offset)
	{
		let unit = NormalUnits.ForOffset(offset);
		return ((unit == null) || unit.IsTypeUnit) ? null : unit;
	}

	public DWARFUnit CompileUnitForCodeAddress(uint64 address) => CompileUnitForOffset(Aranges.Find(address));

	public DWARFUnit CompileUnitForDataAddress(uint64 address)
	{
		let byTable = CompileUnitForCodeAddress(address);
		if (byTable != null)
			return byTable;
		for (let unit in InfoUnits)
		{
			if (!unit.IsTypeUnit && unit.VariableForAddress(address).IsValid)
				return unit;
		}
		return null;
	}

	/// With isSplitChecked the split unit is preferred if it has the function.
	public EntriesForAddress EntriesForAddress(uint64 address, bool isSplitChecked)
	{
		EntriesForAddress result = default;
		let unit = CompileUnitForCodeAddress(address);
		if (unit == null)
			return result;
		if (isSplitChecked)
		{
			let root = unit.Root(false);
			let split = unit.NonSkeletonRoot(false);
			if (split.IsValid && (split != root) && !split.mUnit.IsTypeUnit)
			{
				result.mFunction = split.mUnit.SubroutineForAddress(address);
				if (result.mFunction.IsValid)
					result.mUnit = split.mUnit;
			}
		}
		if (result.mUnit == null)
		{
			result.mUnit = unit;
			result.mFunction = unit.SubroutineForAddress(address);
		}
		let work = scope List<DWARFDie>();
		if (result.mFunction.IsValid)
			work.Add(result.mFunction);
		while (!work.IsEmpty)
		{
			let entry = work.PopBack();
			if ((entry.Tag == Dwarf.DW_TAG_lexical_block) && entry.ContainsAddress(address))
			{
				result.mBlock = entry;
				break;
			}
			for (let child in entry)
				work.Add(child);
		}
		return result;
	}

	/// False if no unit has the address.
	public bool LineInfoForAddress(SectionedAddress address, DINameKind nameKind, FileLineInfoKind fileKind, bool canApproximate, DILineInfo info)
	{
		let unit = CompileUnitForCodeAddress(address.mAddress);
		if (unit == null)
			return false;
		let chain = scope List<DWARFDie>();
		unit.InlinedChain(address.mAddress, chain);
		if (!chain.IsEmpty)
		{
			let entry = chain[0];
			let name = entry.SubroutineName(nameKind);
			if (name.Ptr != null)
				info.mFunctionName.Set(name);
			let file = scope String();
			entry.DeclFile(fileKind, file);
			if (!file.IsEmpty)
				info.mStartFileName.Set(file);
			info.mStartLine = (.)entry.DeclLine;
			let low = DWARFFormValue.ToSectionedAddress(entry.Find(Dwarf.DW_AT_low_pc));
			if (low != null)
				info.mStartAddress = low.Value.mAddress;
		}
		if (fileKind != .None)
		{
			let table = LineTableForUnit(unit);
			if (table != null)
				table.FileLineInfo(address, canApproximate, unit.CompilationDir, fileKind, info);
		}
		return true;
	}

	void DumpStrings(OutStream stream, DWARFSection section)
	{
		let data = DataExtractor(section.mData, mObject.mIsLE);
		var c = DataExtractor.Cursor();
		while (data.IsValidOffset(c.mOffset))
		{
			let start = c.mOffset;
			let text = data.CStr(ref c);
			if (c.HasFailed)
			{
				Warn(Text("{}", c.mError));
				return;
			}
			stream.F("0x{0:x8}: \"", start).Escaped(text).Write("\"\n");
		}
	}

	void DumpStringOffsets(OutStream stream, StringView sectionName, DWARFSection section, DWARFSection strings, DWARFUnitVector units)
	{
		let tables = scope List<DWARFUnit.StringOffsets>();
		for (let unit in units.mUnits)
		{
			let table = unit.StringOffsetsTable;
			if (table != null)
				tables.Add(table.Value);
		}
		StableSort.Sort(tables, scope (a, b) => a.mBase <=> b.mBase);
		let data = Extractor(section);
		let stringData = DataExtractor(strings.mData, mObject.mIsLE);
		uint64 offset = 0;
		for (let table in tables)
		{
			if ((@table.Index > 0) && (tables[@table.Index - 1].mBase == table.mBase) && (tables[@table.Index - 1].mSize == table.mSize))
				continue;
			var header = table.mBase;
			if (table.mVersion >= 5)
				header &-= table.mIs64 ? 16 : 8;
			if (offset > header)
				Error(Text("overlapping contributions to string offsets table in section .{}.", sectionName));
			if (offset < header)
				stream.F("0x{0:x8}: Gap, length = {1}\n", offset, header - offset);
			stream.F("0x{0:x8}: Contribution size = {1}, Format = {2}, Version = {3}\n", header, table.mSize + ((table.mVersion < 5) ? 0 : 4),
				Dwarf.FormatName(table.mIs64), table.mVersion);
			offset = table.mBase;
			while (offset &- table.mBase < table.mSize)
			{
				let start = offset;
				var stringOffset = data.Relocated(ref offset, table.EntrySize);
				if (offset == start)
				{
					// Upstream would try this without an end.
					Error(Text("the entry at offset 0x{0:x} of section .{1} is not complete", start, sectionName));
					return;
				}
				stream.F("0x{0:x8}: ", start).HexDigits(stringOffset, table.EntrySize * 2).Write(' ');
				let text = stringData.CStr(ref stringOffset);
				if (text.Ptr != null)
					stream.Write('"').Write(text).Write('"');
				stream.Write('\n');
			}
		}
		if (offset < section.Size)
			stream.F("0x{0:x8}: Gap, length = {1}\n", offset, section.Size - offset);
	}

	void DumpAddresses(OutStream stream, DIDumpOptions options)
	{
		let data = Extractor(mObject.mAddr);
		let version = MaxVersion;
		let addressSize = UnitAddressSize;
		uint64 offset = 0;
		while (data.IsValidOffset(offset))
		{
			let table = scope DWARFDebugAddrTable();
			let start = offset;
			if (table.Extract(this, data, ref offset, version, addressSize) case .Err(let error))
			{
				Error(error);
				if (table.FullLength == 0)
					break;
				offset = start + table.FullLength;
				continue;
			}
			table.Dump(stream, options);
		}
	}

	void DumpRangeLists(OutStream stream, DWARFSection section, DIDumpOptions options)
	{
		let data = Extractor(section);
		uint64 offset = 0;
		while (data.IsValidOffset(offset))
		{
			let table = scope DWARFRangeListTable();
			let start = offset;
			if (table.Extract(this, data, ref offset) case .Err(let error))
			{
				Error(error);
				if (table.mHeader.FullLength == 0)
					break;
				offset = start &+ table.mHeader.FullLength;
				if (offset <= start)
					break;
			}
			else
				table.Dump(data, stream, options, scope (index) => (FirstCompileUnit == null) ? null : FirstCompileUnit.AddressItem(index));
		}
	}

	void DumpLocationLists(OutStream stream, DWARFSection section, DIDumpOptions options, uint64? only)
	{
		var data = Extractor(section);
		uint64 offset = 0;
		while (data.IsValidOffset(offset))
		{
			var header = DWARFListTableHeader(".debug_loclists", "locations");
			if (header.Extract(this, data, ref offset) case .Err(let error))
			{
				Error(error);
				return;
			}
			header.Dump(data, stream, options);
			let end = header.mOffset + header.FullLength;
			data.mAddressSize = header.mAddrSize;
			let table = DWARFLocationTable(this, data, header.mVersion);
			if (only == null)
				table.DumpRange(offset, end - offset, stream, options);
			else if ((only.Value >= offset) && (only.Value < end))
			{
				offset = only.Value;
				table.DumpList(ref offset, stream, null, null, options, 0);
				stream.Write('\n');
				return;
			}
			offset = end;
		}
	}

	void DumpLines(OutStream stream, DWARFSection section, DWARFUnitVector units, bool isVerbose, uint64? only)
	{
		Span<DWARFUnit> list = units.mUnits;
		let parser = scope DWARFLineSectionParser(this, Extractor(section), list);
		while (!parser.mIsDone)
		{
			if ((only != null) && (parser.mOffset != only.Value))
			{
				parser.Skip(mOnWarning, mOnWarning);
				continue;
			}
			stream.F("debug_line[0x{0:x8}]\n", parser.mOffset);
			delete parser.Next(mOnWarning, mOnWarning, stream, isVerbose);
		}
	}

	void DumpUnits(OutStream stream, Span<DWARFUnit> units, DIDumpOptions options, uint64? only, bool isSplitIncluded)
	{
		for (let unit in units)
		{
			if (only == null)
			{
				unit.Dump(stream, options);
				continue;
			}
			unit.EntryForOffset(only.Value).Dump(stream, 0, options.NoImplicitRecursion);
			if (!isSplitIncluded)
				continue;
			let root = unit.Root(false);
			let split = unit.NonSkeletonRoot(false);
			if (split.IsValid && (split != root))
				split.mUnit.EntryForOffset(only.Value).Dump(stream, 0, options.NoImplicitRecursion);
		}
	}

	/// Writes the sections that the options ask for. offsets has one row for each DWARFDumpKind, which chooses one entry of the section.
	public void Dump(OutStream stream, DIDumpOptions options, Span<uint64?> offsets)
	{
		let suffix = SysPath.Extension(mObject.mName);
		// Sections that are asked for are written even if they are empty, but not in files with split units.
		let isExplicit = (options.mDumpType != DWARFDumpKind.cAll) && (suffix != ".dwo") && (suffix != ".dwp");

		bool Start(DWARFDumpKind kind, StringView name, DWARFSection section, bool isExplicit)
		{
			if (((options.mDumpType & kind.Bit) == 0) || (!isExplicit && section.IsEmpty))
				return false;
			stream.Write('\n').Write(name).Write(" contents:\n");
			return true;
		}

		if (Start(.DebugAbbrev, ".debug_abbrev", mObject.mAbbrev, isExplicit))
			DebugAbbrev.Dump(stream);
		if (Start(.DebugAbbrev, ".debug_abbrev.dwo", mObject.mAbbrevDWO, false))
			DebugAbbrevDWO.Dump(stream);

		let infoOffset = offsets[(int)DWARFDumpKind.DebugInfo];
		if ((options.mDumpType & DWARFDumpKind.DebugInfo.Bit) != 0)
		{
			if (isExplicit || (NormalUnits.InfoCount > 0))
			{
				stream.Write("\n.debug_info contents:\n");
				DumpUnits(stream, InfoUnits, options, infoOffset, true);
			}
			if (DWOUnits.InfoCount > 0)
			{
				stream.Write("\n.debug_info.dwo contents:\n");
				DumpUnits(stream, InfoUnitsDWO, options, infoOffset, true);
			}
		}
		let typesOffset = offsets[(int)DWARFDumpKind.DebugTypes];
		if ((options.mDumpType & DWARFDumpKind.DebugTypes.Bit) != 0)
		{
			if (isExplicit || (NormalUnits.TypesCount > 0))
			{
				stream.Write("\n.debug_types contents:\n");
				DumpUnits(stream, TypesPart(NormalUnits), options, typesOffset, false);
			}
			if (DWOUnits.TypesCount > 0)
			{
				stream.Write("\n.debug_types.dwo contents:\n");
				DumpUnits(stream, TypesPart(DWOUnits), options, typesOffset, false);
			}
		}

		var listOptions = options;
		if (options.mVerbose)
			listOptions.mRawContents = true;
		let locOffset = offsets[(int)DWARFDumpKind.DebugLoc];
		if (Start(.DebugLoc, ".debug_loc", mObject.mLoc, isExplicit))
		{
			let units = InfoUnits;
			let table = DWARFLocationTable(this, units.IsEmpty ? DWARFDataExtractor(default, mObject.mIsLE, 2) : Extractor(mObject.mLoc, units[0].AddressSize), 0);
			if (locOffset != null)
			{
				var offset = locOffset.Value;
				table.DumpList(ref offset, stream, null, null, listOptions, 12);
			}
			else
				table.DumpAll(stream, listOptions);
		}
		let loclistsOffset = offsets[(int)DWARFDumpKind.DebugLoclists];
		if (Start(.DebugLoclists, ".debug_loclists", mObject.mLoclists, isExplicit))
			DumpLocationLists(stream, mObject.mLoclists, listOptions, loclistsOffset);
		if (Start(.DebugLoclists, ".debug_loclists.dwo", mObject.mLoclistsDWO, false))
			DumpLocationLists(stream, mObject.mLoclistsDWO, listOptions, loclistsOffset);
		if (Start(.DebugLoc, ".debug_loc.dwo", mObject.mLocDWO, false))
		{
			let table = DWARFLocationTable(this, Extractor(mObject.mLocDWO, 4), 4);
			if (locOffset != null)
			{
				var offset = locOffset.Value;
				table.DumpList(ref offset, stream, null, null, listOptions, 0);
				stream.Write('\n');
			}
			else
				table.DumpRange(0, mObject.mLocDWO.Size, stream, listOptions);
		}

		for (let isEH in bool[2](false, true))
		{
			if (!Start(.DebugFrame, isEH ? ".eh_frame" : ".debug_frame", isEH ? mObject.mEHFrame : mObject.mFrame, isExplicit))
				continue;
			switch (ReadFrames(isEH))
			{
			case .Ok(let frames):
				frames.Dump(stream, options, offsets[(int)DWARFDumpKind.DebugFrame]);
				delete frames;
			case .Err(let error): Error(error);
			}
		}

		void DumpMacros(StringView name, DWARFSection section, bool isMacro, bool isDWO)
		{
			if (!Start(.DebugMacro, name, section, isExplicit))
				return;
			let macros = scope DWARFDebugMacro(isMacro);
			let units = isMacro ? (isDWO ? InfoUnitsDWO : InfoUnits) : Span<DWARFUnit>();
			if (macros.Parse(this, units, (isDWO ? mObject.mStrDWO : mObject.mStr).mData, Extractor(section)) case .Err(let error))
				Error(error);
			else
				macros.Dump(stream);
		}
		DumpMacros(".debug_macro", mObject.mMacro, true, false);
		DumpMacros(".debug_macro.dwo", mObject.mMacroDWO, true, true);
		DumpMacros(".debug_macinfo", mObject.mMacinfo, false, false);
		DumpMacros(".debug_macinfo.dwo", mObject.mMacinfoDWO, false, true);

		if (Start(.DebugAranges, ".debug_aranges", mObject.mAranges, isExplicit))
		{
			let data = Extractor(mObject.mAranges);
			let set = scope DWARFDebugArangeSet();
			uint64 offset = 0;
			while (data.IsValidOffset(offset))
			{
				if (set.Extract(this, data, ref offset) case .Err(let error))
				{
					Error(error);
					break;
				}
				set.Dump(stream);
			}
		}

		let lineOffset = offsets[(int)DWARFDumpKind.DebugLine];
		if (Start(.DebugLine, ".debug_line", mObject.mLine, isExplicit))
			DumpLines(stream, mObject.mLine, NormalUnits, options.mVerbose, lineOffset);
		if (Start(.DebugLine, ".debug_line.dwo", mObject.mLineDWO, false))
			DumpLines(stream, mObject.mLineDWO, DWOUnits, options.mVerbose, lineOffset);
		if (Start(.DebugCUIndex, ".debug_cu_index", mObject.mCUIndex, isExplicit))
			CUIndex.Dump(stream);
		if (Start(.DebugTUIndex, ".debug_tu_index", mObject.mTUIndex, isExplicit))
			TUIndex.Dump(stream);
		if (Start(.DebugStr, ".debug_str", mObject.mStr, isExplicit))
			DumpStrings(stream, mObject.mStr);
		if (Start(.DebugStr, ".debug_str.dwo", mObject.mStrDWO, false))
			DumpStrings(stream, mObject.mStrDWO);
		if (Start(.DebugLineStr, ".debug_line_str", mObject.mLineStr, isExplicit))
			DumpStrings(stream, mObject.mLineStr);
		if (Start(.DebugAddr, ".debug_addr", mObject.mAddr, isExplicit))
			DumpAddresses(stream, options);
		if (Start(.DebugRanges, ".debug_ranges", mObject.mRanges, isExplicit))
		{
			let data = Extractor(mObject.mRanges, UnitAddressSize);
			let list = scope DWARFDebugRangeList();
			uint64 offset = 0;
			while (data.IsValidOffset(offset))
			{
				if (list.Extract(this, data, ref offset) case .Err(let error))
				{
					Error(error);
					break;
				}
				list.Dump(stream);
			}
		}
		if (Start(.DebugRnglists, ".debug_rnglists", mObject.mRnglists, isExplicit))
			DumpRangeLists(stream, mObject.mRnglists, options);
		if (Start(.DebugRnglists, ".debug_rnglists.dwo", mObject.mRnglistsDWO, false))
			DumpRangeLists(stream, mObject.mRnglistsDWO, options);

		void DumpPublicNames(DWARFDumpKind kind, StringView name, DWARFSection section, bool isGnu)
		{
			if (Start(kind, name, section, isExplicit))
				scope DWARFDebugPubTable(this, Extractor(section), isGnu).Dump(stream);
		}
		DumpPublicNames(.DebugPubnames, ".debug_pubnames", mObject.mPubNames, false);
		DumpPublicNames(.DebugPubtypes, ".debug_pubtypes", mObject.mPubTypes, false);
		DumpPublicNames(.DebugGnuPubnames, ".debug_gnu_pubnames", mObject.mGnuPubNames, true);
		DumpPublicNames(.DebugGnuPubtypes, ".debug_gnu_pubtypes", mObject.mGnuPubTypes, true);

		if (Start(.DebugStrOffsets, ".debug_str_offsets", mObject.mStrOffsets, isExplicit))
			DumpStringOffsets(stream, "debug_str_offsets", mObject.mStrOffsets, mObject.mStr, NormalUnits);
		if (Start(.DebugStrOffsets, ".debug_str_offsets.dwo", mObject.mStrOffsetsDWO, false))
			DumpStringOffsets(stream, "debug_str_offsets.dwo", mObject.mStrOffsetsDWO, mObject.mStrDWO, DWOUnits);
		if (Start(.GdbIndex, ".gdb_index", mObject.mGdbIndex, isExplicit))
			scope DWARFGdbIndex(mObject.mGdbIndex.mData).Dump(stream);
		if (Start(.AppleNames, ".apple_names", mObject.mAppleNames, isExplicit))
			AppleNames.Dump(stream);
		if (Start(.AppleTypes, ".apple_types", mObject.mAppleTypes, isExplicit))
			AppleTypes.Dump(stream);
		if (Start(.AppleNamespaces, ".apple_namespaces", mObject.mAppleNamespaces, isExplicit))
			AppleNamespaces.Dump(stream);
		if (Start(.AppleObjC, ".apple_objc", mObject.mAppleObjC, isExplicit))
			AppleObjC.Dump(stream);
		if (Start(.DebugNames, ".debug_names", mObject.mNames, isExplicit))
			DebugNames.Dump(stream);
	}
}
