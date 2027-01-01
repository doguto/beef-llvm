// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/DwarfDebug.cpp (the sections)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// How entries of .debug_rnglists or .debug_loclists are encoded.
struct ListEncoding
{
	public uint32 mBaseAddressx, mOffsetPair, mStartxLength, mEndOfList;
	public Span<(StringView, uint32)> mNames;

	public static Self Ranges => .() { mBaseAddressx = Dwarf.DW_RLE_base_addressx, mOffsetPair = Dwarf.DW_RLE_offset_pair,
		mStartxLength = Dwarf.DW_RLE_startx_length, mEndOfList = Dwarf.DW_RLE_end_of_list, mNames = DwarfNames.cRangeList };
	public static Self Locations => .() { mBaseAddressx = Dwarf.DW_LLE_base_addressx, mOffsetPair = Dwarf.DW_LLE_offset_pair,
		mStartxLength = Dwarf.DW_LLE_startx_length, mEndOfList = Dwarf.DW_LLE_end_of_list, mNames = DwarfNames.cLocList };
}

extension DwarfDebug
{
	void EmitSections()
	{
		let sections = Sections;
		if (mHasSplitDwarf)
			EmitDebugLocDWO();
		else
			EmitDebugLoc((Version >= 5) ? sections.DwarfLoclistsSection : sections.DwarfLocSection);
		ObjectHolder.EmitAbbrevs(sections.DwarfAbbrevSection);
		ObjectHolder.EmitUnits(false);
		if (mOptions.mGenerateARanges || (mTuning == .SCE))
			EmitDebugARanges();
		EmitDebugRanges(ObjectHolder, (Version >= 5) ? sections.DwarfRnglistsSection : sections.DwarfRangesSection);
		if (mHasSplitDwarf)
			EmitDebugMacros(mUseMacroSection ? sections.DwarfMacroDWOSection : sections.DwarfMacinfoDWOSection);
		else
			EmitDebugMacros(mUseMacroSection ? sections.DwarfMacroSection : sections.DwarfMacinfoSection);

		MCSection stringOffsets = null;
		if (mUseStringOffsetsTable)
		{
			stringOffsets = sections.DwarfStrOffSection;
			ObjectHolder.mStringPool.EmitStringOffsetsTableHeader(mPrinter, stringOffsets, ObjectHolder.mStringOffsetsStart);
		}
		ObjectHolder.EmitStrings(sections.DwarfStrSection, stringOffsets, true);
		if (mHasSplitDwarf)
		{
			if (mUseStringOffsetsTable)
				mInfoHolder.mStringPool.EmitStringOffsetsTableHeader(mPrinter, sections.DwarfStrOffDWOSection, mInfoHolder.mStringOffsetsStart);
			mInfoHolder.EmitStrings(sections.DwarfStrDWOSection, sections.DwarfStrOffDWOSection, false);
			// Don't emit relocations into the dwo file.
			mInfoHolder.EmitUnits(true);
			mInfoHolder.EmitAbbrevs(sections.DwarfAbbrevDWOSection);
			mSplitLineTable.Emit(Streamer, sections.DwarfLineDWOSection);
			EmitDebugRanges(mInfoHolder, sections.DwarfRnglistsDWOSection);
		}
		mAddressPool.Emit(mPrinter, sections.DwarfAddrSection);

		switch (mAccelTableKind)
		{
		case .Apple:
			mAccelNames.EmitApple(mPrinter, "Names", sections.DwarfAccelNamesSection, false);
			mAccelObjC.EmitApple(mPrinter, "ObjC", sections.DwarfAccelObjCSection, false);
			mAccelNamespaces.EmitApple(mPrinter, "namespac", sections.DwarfAccelNamespaceSection, false);
			mAccelTypes.EmitApple(mPrinter, "types", sections.DwarfAccelTypesSection, true);
		case .Dwarf:
			// Don't emit anything if we have no compilation units to index.
			if (!mInfoHolder.mUnits.IsEmpty)
				mAccelDebugNames.EmitDwarf5(mPrinter, mInfoHolder.mUnits, mHasSplitDwarf);
		default:
		}
		EmitDebugPubSections();
	}

	// Public names

	const uint8 cKindNone = 0, cKindType = 1, cKindVariable = 2, cKindFunction = 3;

	/// What .gdb_index says about an entry.
	static (uint8 mKind, bool mIsStatic) ComputeIndexValue(DwarfUnit unit, DIE die)
	{
		// Entities that ended up only in a Type Unit reference the CU instead (since the pub entry has offsets within the CU there's no real offset that
		// can be provided anyway). As it happens all such entities (namespaces and types, types only in C++ at that) are rendered as TYPE+EXTERNAL.
		if (die.mTag == Dwarf.DW_TAG_compile_unit)
			return (cKindType, false);
		// We could have a specification DIE that has our most of our knowledge, look for that now.
		var described = die;
		for (let value in die.mValues)
		{
			if (value.mAttribute == Dwarf.DW_AT_specification)
				described = value.Entry;
		}
		let isStatic = !described.HasAttribute(Dwarf.DW_AT_external);
		switch (die.mTag)
		{
		case Dwarf.DW_TAG_class_type, Dwarf.DW_TAG_structure_type, Dwarf.DW_TAG_union_type, Dwarf.DW_TAG_enumeration_type:
			return (cKindType, !Dwarf.IsCPlusPlus(unit.mSourceLanguage));
		case Dwarf.DW_TAG_typedef, Dwarf.DW_TAG_base_type, Dwarf.DW_TAG_subrange_type, Dwarf.DW_TAG_template_alias: return (cKindType, true);
		case Dwarf.DW_TAG_namespace: return (cKindType, false);
		case Dwarf.DW_TAG_subprogram: return (cKindFunction, isStatic);
		case Dwarf.DW_TAG_variable: return (cKindVariable, isStatic);
		case Dwarf.DW_TAG_enumerator: return (cKindVariable, true);
		default: return (cKindNone, false);
		}
	}

	void EmitDebugPubSections()
	{
		let sections = Sections;
		for (let entry in mUnits)
		{
			let unit = entry.mUnit;
			if (!unit.HasDwarfPubSections)
				continue;
			let isGnu = unit.mNameTableKind == .GNU;
			Streamer.SwitchSection(isGnu ? sections.DwarfGnuPubNamesSection : sections.DwarfPubNamesSection);
			EmitDebugPubSection(isGnu, "Names", unit, unit.mGlobalNames);
			Streamer.SwitchSection(isGnu ? sections.DwarfGnuPubTypesSection : sections.DwarfPubTypesSection);
			EmitDebugPubSection(isGnu, "Types", unit, unit.mGlobalTypes);
		}
	}

	void EmitSectionReference(DwarfCompileUnit unit)
	{
		if (mUseSectionsAsReferences)
			mPrinter.EmitDwarfOffset(unit.mSection.mBegin, unit.mDebugSectionOffset);
		else
			mPrinter.EmitDwarfSymbolReference(unit.mBeginLabel);
	}

	void EmitDebugPubSection(bool isGnu, StringView name, DwarfCompileUnit unit, Dictionary<String, DIE> globals)
	{
		let streamer = Streamer;
		let objectUnit = (unit.mSkeleton != null) ? unit.mSkeleton : unit;
		let end = streamer.EmitDwarfUnitLength(scope $"pub{name}", scope $"Length of Public {name} Info");
		streamer.AddComment("DWARF Version");
		streamer.EmitInt16(2);
		streamer.AddComment("Offset of Compilation Unit Info");
		EmitSectionReference(objectUnit);
		streamer.AddComment("Compilation Unit Length");
		mPrinter.EmitDwarfLengthOrOffset((.)objectUnit.Length);
		let entries = scope List<(StringView mName, DIE mDie)>();
		// Types in type units all have the offset of the unit's entry. Upstream has them in the order of its map then.
		let order = scope StringMapOrder();
		let unordered = scope List<(StringView mName, DIE mDie)>();
		for (let entry in globals)
		{
			order.Add(entry.key);
			unordered.Add((entry.key, entry.value));
		}
		for (let index in order.GetOrder(.. scope .()))
			entries.Add(unordered[index]);
		StableSort.Sort(entries, scope (a, b) => a.mDie.mOffset <=> b.mDie.mOffset);
		for (let entry in entries)
		{
			streamer.AddComment("DIE offset");
			mPrinter.EmitDwarfLengthOrOffset((.)entry.mDie.mOffset);
			if (isGnu)
			{
				let value = ComputeIndexValue(objectUnit, entry.mDie);
				let kind = StringView[?]("NONE", "TYPE", "VARIABLE", "FUNCTION")[value.mKind];
				streamer.AddComment(scope $"Attributes: {kind}, {value.mIsStatic ? "STATIC" : "EXTERNAL"}");
				streamer.EmitInt8((value.mKind << 4) | (value.mIsStatic ? 0x80 : 0));
			}
			streamer.AddComment("External Name");
			streamer.EmitBytes(scope $"{entry.mName}\0");
		}
		streamer.AddComment("End Mark");
		mPrinter.EmitDwarfLengthOrOffset(0);
		streamer.EmitLabel(end);
	}

	// Location and range lists

	/// Goes through the operations of an expression in a location list and tells handler about each byte, or about the base type that stands there.
	static void ForEachByte(DebugLocStream.Entry entry, delegate void(int position, uint64? baseType) handler)
	{
		let bytes = entry.mStreamer.mBytes;
		let references = entry.mStreamer.mBaseTypeRefs;
		for (int i < bytes.Count)
		{
			if (!references.Contains(i))
			{
				handler(i, null);
				continue;
			}
			uint64 index = 0;
			int start = i;
			while (true)
			{
				index |= (uint64)(bytes[i] & 0x7F) << ((i - start) * 7);
				if ((bytes[i] & 0x80) == 0)
					break;
				i++;
			}
			handler(start, index);
		}
	}

	/// For the hash of a unit.
	public void HashDebugLocEntry(DIEHash hash, DebugLocStream.Entry entry, DwarfCompileUnit unit)
	{
		ForEachByte(entry, scope (position, baseType) =>
			{
				if (baseType.HasValue)
					hash.HashRawTypeReference(unit.mExprRefedBaseTypes[(.)baseType.Value].mDie);
				else
					hash.AddByte(entry.mStreamer.mBytes[position]);
			});
	}

	void EmitDebugLocEntryLocation(DebugLocStream.Entry entry, DwarfCompileUnit unit)
	{
		let bytes = entry.mStreamer.mBytes;
		let comments = entry.mStreamer.mComments;
		let streamer = Streamer;
		streamer.AddComment("Loc expr size");
		if (Version >= 5)
			mPrinter.EmitULEB128((.)bytes.Count);
		else if (bytes.Count <= uint16.MaxValue)
			streamer.EmitInt16((.)bytes.Count);
		else
		{
			// The entry is too big to fit into 16 bit, drop it as there is nothing we can do.
			streamer.EmitInt16(0);
			return;
		}
		ForEachByte(entry, scope (position, baseType) =>
			{
				if (baseType.HasValue)
				{
					// Padded, since the size of the entry was fixed before the offset was known.
					let die = unit.mExprRefedBaseTypes[(.)baseType.Value].mDie;
					streamer.AddComment("");
					mPrinter.EmitULEB128((.)die.mOffset, "", 4);
					return;
				}
				if ((comments != null) && (position < comments.Count))
					streamer.AddComment(comments[position]);
				streamer.EmitInt8(bytes[position]);
			});
	}

	/// Emits a list of ranges of which each has something of its own after the addresses.
	void EmitRangeList(MCSymbol label, List<RangeSpan> ranges, DwarfCompileUnit unit, ListEncoding encoding, bool shouldUseBaseAddress,
		delegate void(int index) emitPayload)
	{
		let streamer = Streamer;
		let size = mPrinter.mContext.mAsmInfo.mCodePointerSize;
		let isDwarf5 = Version >= 5;
		void EmitKind(uint32 kind)
		{
			streamer.AddComment(Dwarf.Name(encoding.mNames, kind));
			streamer.EmitInt8((.)kind);
		}
		streamer.EmitLabel(label);
		// Gather all the ranges that apply to the same section so they can share a base address entry.
		let sections = scope List<MCSection>();
		for (let range in ranges)
		{
			if (!sections.Contains(range.mBegin.Section))
				sections.Add(range.mBegin.Section);
		}
		bool isBaseSet = false;
		for (let section in sections)
		{
			var base_ = unit.mBaseAddress;
			int count = 0, first = -1;
			for (int i < ranges.Count)
			{
				if (ranges[i].mBegin.Section != section)
					continue;
				if (first < 0)
					first = i;
				count++;
			}
			if ((base_ == null) && shouldUseBaseAddress)
			{
				let sectionLabel = GetSectionLabel(section);
				if (!isDwarf5)
				{
					base_ = sectionLabel;
					isBaseSet = true;
					streamer.EmitIntValue(uint64.MaxValue, size);
					streamer.AddComment("  base address");
					streamer.EmitSymbolValue(base_, size);
				}
				else if ((sectionLabel != ranges[first].mBegin) || (count > 1))
				{
					// Only use a base address if the existing pool address doesn't match, or there's more than one entry to share the base address.
					base_ = sectionLabel;
					isBaseSet = true;
					EmitKind(encoding.mBaseAddressx);
					streamer.AddComment("  base address index");
					mPrinter.EmitULEB128(mAddressPool.GetIndex(base_));
				}
			}
			else if (isBaseSet && !isDwarf5)
			{
				isBaseSet = false;
				streamer.EmitIntValue(uint64.MaxValue, size);
				streamer.EmitIntValue(0, size);
			}
			for (int i < ranges.Count)
			{
				let range = ranges[i];
				if (range.mBegin.Section != section)
					continue;
				if (!isDwarf5)
				{
					if (base_ != null)
					{
						streamer.EmitAbsoluteSymbolDiff(range.mBegin, base_, size);
						streamer.EmitAbsoluteSymbolDiff(range.mEnd, base_, size);
					}
					else
					{
						streamer.EmitSymbolValue(range.mBegin, size);
						streamer.EmitSymbolValue(range.mEnd, size);
					}
				}
				else if (base_ != null)
				{
					// Emit offset_pair when we have a base.
					EmitKind(encoding.mOffsetPair);
					streamer.AddComment("  starting offset");
					streamer.EmitAbsoluteSymbolDiffAsULEB128(range.mBegin, base_);
					streamer.AddComment("  ending offset");
					streamer.EmitAbsoluteSymbolDiffAsULEB128(range.mEnd, base_);
				}
				else
				{
					EmitKind(encoding.mStartxLength);
					streamer.AddComment("  start index");
					mPrinter.EmitULEB128(mAddressPool.GetIndex(range.mBegin));
					streamer.AddComment("  length");
					streamer.EmitAbsoluteSymbolDiffAsULEB128(range.mEnd, range.mBegin);
				}
				emitPayload?.Invoke(i);
			}
		}
		if (isDwarf5)
			EmitKind(encoding.mEndOfList);
		else
		{
			// Terminate the list with two 0 values.
			streamer.EmitIntValue(0, size);
			streamer.EmitIntValue(0, size);
		}
	}

	void EmitDebugLoc(MCSection section)
	{
		let lists = mDebugLocs.mLists;
		if (lists.IsEmpty)
			return;
		let streamer = Streamer;
		streamer.SwitchSection(section);
		MCSymbol end = null;
		if (Version >= 5)
		{
			end = streamer.EmitListsTableHeaderStart();
			streamer.AddComment("Offset entry count");
			streamer.EmitInt32((.)lists.Count);
			streamer.EmitLabel(mLoclistsBase);
			for (let list in lists)
				streamer.EmitAbsoluteSymbolDiff(list.mLabel, mLoclistsBase, mPrinter.DwarfOffsetSize);
		}
		for (let list in lists)
		{
			let ranges = scope List<RangeSpan>();
			for (let entry in list.mEntries)
				ranges.Add(.(entry.mBegin, entry.mEnd));
			EmitRangeList(list.mLabel, ranges, list.mUnit, .Locations, true, scope (index) => EmitDebugLocEntryLocation(list.mEntries[index], list.mUnit));
		}
		if (end != null)
			streamer.EmitLabel(end);
	}

	void EmitDebugLocDWO()
	{
		if (Version >= 5)
		{
			EmitDebugLoc(Sections.DwarfLoclistsDWOSection);
			return;
		}
		let streamer = Streamer;
		for (let list in mDebugLocs.mLists)
		{
			streamer.SwitchSection(Sections.DwarfLocDWOSection);
			streamer.EmitLabel(list.mLabel);
			for (let entry in list.mEntries)
			{
				// GDB only supports startx_length in pre-standard split-DWARF, with a length that is not a ULEB128.
				streamer.EmitInt8((.)Dwarf.DW_LLE_startx_length);
				mPrinter.EmitULEB128(mAddressPool.GetIndex(entry.mBegin));
				streamer.EmitAbsoluteSymbolDiff(entry.mEnd, entry.mBegin, 4);
				EmitDebugLocEntryLocation(entry, list.mUnit);
			}
			streamer.EmitInt8((.)Dwarf.DW_LLE_end_of_list);
		}
	}

	void EmitDebugRanges(DwarfFile holder, MCSection section)
	{
		let lists = holder.mRangeLists;
		if (lists.IsEmpty)
			return;
		let streamer = Streamer;
		streamer.SwitchSection(section);
		MCSymbol end = null;
		if (Version >= 5)
		{
			end = streamer.EmitListsTableHeaderStart();
			streamer.AddComment("Offset entry count");
			streamer.EmitInt32((.)lists.Count);
			streamer.EmitLabel(holder.mRnglistsTableBase);
			for (let list in lists)
				streamer.EmitAbsoluteSymbolDiff(list.mLabel, holder.mRnglistsTableBase, mPrinter.DwarfOffsetSize);
		}
		for (let list in lists)
			EmitRangeList(list.mLabel, list.mRanges, list.mUnit, .Ranges, list.mUnit.mNode.GetBool("rangesBaseAddress") || (Version >= 5), null);
		if (end != null)
			streamer.EmitLabel(end);
	}

	class ArangeSpans
	{
		public DwarfCompileUnit mUnit;
		public List<RangeSpan> mSpans = new .() ~ delete _;
	}

	/// Emits a section that leads from addresses to units.
	void EmitDebugARanges()
	{
		if (mArangeLabels.IsEmpty)
			return;
		let streamer = Streamer;
		let units = scope List<ArangeSpans>();
		defer { ClearAndDeleteItems!(units); }
		void AddSpan(DwarfCompileUnit unit, MCSymbol begin, MCSymbol end)
		{
			for (let entry in units)
			{
				if (entry.mUnit == unit)
				{
					entry.mSpans.Add(.(begin, end));
					return;
				}
			}
			units.Add(new .() { mUnit = unit });
			units.Back.mSpans.Add(.(begin, end));
		}
		let sections = scope List<MCSection>();
		for (let label in mArangeLabels)
		{
			let section = label.mSymbol.IsInSection ? label.mSymbol.Section : null;
			if (!sections.Contains(section))
				sections.Add(section);
		}
		for (let section in sections)
		{
			// The start of a span that is as long as possible
			MCSymbol start = null;
			DwarfCompileUnit unit = null;
			for (let label in mArangeLabels)
			{
				if ((label.mSymbol.IsInSection ? label.mSymbol.Section : null) != section)
					continue;
				if (section == null)
				{
					// Common symbols
					AddSpan(label.mUnit, label.mSymbol, null);
					continue;
				}
				if (unit == label.mUnit)
					continue;
				if (unit != null)
					AddSpan(unit, start, label.mSymbol);
				start = label.mSymbol;
				unit = label.mUnit;
			}
			if (section != null)
				AddSpan(unit, start, streamer.EndSection(section));
		}
		streamer.SwitchSection(Sections.DwarfARangesSection);
		let pointerSize = mPrinter.mContext.mAsmInfo.mCodePointerSize;
		units.Sort(scope (a, b) => a.mUnit.mUniqueID <=> b.mUnit.mUniqueID);
		for (let entry in units)
		{
			// Describe the skeleton CU's offset and length, not the dwo file's.
			let unit = (entry.mUnit.mSkeleton != null) ? entry.mUnit.mSkeleton : entry.mUnit;
			let lengthSize = mPrinter.mContext.mIsDwarf64 ? 12 : 4;
			int contentSize = 2 + mPrinter.DwarfOffsetSize + 1 + 1;
			let tupleSize = pointerSize * 2;
			// 7.20 in the Dwarf specs requires the table to be aligned to a tuple.
			let padding = (tupleSize - (lengthSize + contentSize) % tupleSize) % tupleSize;
			contentSize += padding + (entry.mSpans.Count + 1) * tupleSize;
			streamer.EmitDwarfUnitLength((uint64)contentSize, "Length of ARange Set");
			streamer.AddComment("DWARF Arange version number");
			streamer.EmitInt16(2);
			streamer.AddComment("Offset Into Debug Info Section");
			EmitSectionReference(unit);
			streamer.AddComment("Address Size (in bytes)");
			streamer.EmitInt8((.)pointerSize);
			streamer.AddComment("Segment Size (in bytes)");
			streamer.EmitInt8(0);
			streamer.EmitFill((.)padding, 0xFF);
			for (let span in entry.mSpans)
			{
				streamer.EmitSymbolValue(span.mBegin, pointerSize);
				// If the size is zero, then round it up to one byte. The DWARF specification requires that entries in this table have nonzero lengths.
				let isSizeKnown = mSymbolSizes.TryGetValue(span.mBegin, let size);
				if ((!isSizeKnown || (size != 0)) && (span.mEnd != null))
					streamer.EmitAbsoluteSymbolDiff(span.mEnd, span.mBegin, pointerSize);
				else
					streamer.EmitIntValue((isSizeKnown && (size != 0)) ? size : 1, pointerSize);
			}
			streamer.AddComment("ARange terminator");
			streamer.EmitIntValue(0, pointerSize);
			streamer.EmitIntValue(0, pointerSize);
		}
	}

	// Macros

	void EmitMacroNodes(Span<Metadata> nodes, DwarfCompileUnit unit)
	{
		for (let node in nodes)
		{
			if (((MDNode)node).Is("DIMacroFile"))
				EmitMacroFile((MDNode)node, unit);
			else
				EmitMacro((MDNode)node);
		}
	}

	StringView MacroName(uint32 kind)
	{
		if (!mUseMacroSection)
			return Dwarf.Name(DwarfNames.cMacinfo, kind);
		return (Version >= 5) ? Dwarf.Name(DwarfNames.cMacro, kind) : Dwarf.Name(DwarfNames.cGnuMacro, kind);
	}

	void EmitMacro(MDNode macro)
	{
		let streamer = Streamer;
		let name = macro.Name;
		let value = macro.GetString("value");
		// There should be one space between the macro name and the macro value in define entries. In undef entries, only the macro name is emitted.
		let text = value.IsEmpty ? scope String(name) : scope:: $"{name} {value}";
		let type = (uint32)macro.GetUInt("type");
		let isDefine = type == Dwarf.DW_MACINFO_define;
		let kind = !mUseMacroSection ? type :
			(Version >= 5) ? (isDefine ? Dwarf.DW_MACRO_define_strx : Dwarf.DW_MACRO_undef_strx) :
			(isDefine ? Dwarf.DW_MACRO_GNU_define_indirect : Dwarf.DW_MACRO_GNU_undef_indirect);
		mPrinter.EmitULEB128(kind, MacroName(kind));
		mPrinter.EmitULEB128(macro.Line, "Line Number");
		streamer.AddComment("Macro String");
		if (!mUseMacroSection)
		{
			streamer.EmitBytes(text);
			streamer.EmitInt8(0);
		}
		else if (Version >= 5)
			mPrinter.EmitULEB128(mInfoHolder.mStringPool.GetIndexedEntry(mPrinter, text).mIndex);
		else
			mPrinter.EmitDwarfSymbolReference(mInfoHolder.mStringPool.GetEntry(mPrinter, text).mSymbol);
	}

	void EmitMacroFile(MDNode node, DwarfCompileUnit unit)
	{
		// All forms have the same numbers for the start and the end of a file.
		mPrinter.EmitULEB128(Dwarf.DW_MACINFO_start_file, MacroName(Dwarf.DW_MACINFO_start_file));
		mPrinter.EmitULEB128(node.Line, "Line Number");
		let file = node.File;
		uint32 number;
		// Upstream has the comment before it asks for the number, and .file may come in between.
		Streamer.AddComment("File Number");
		if (mHasSplitDwarf)
			number = GetDwoLineTable(unit).GetFile(file.GetString("directory"), file.GetString("filename"), GetMD5(file), Version, GetSource(file));
		else
			number = unit.GetOrCreateSourceID(file);
		mPrinter.EmitULEB128(number);
		EmitMacroNodes(node.GetNodes("nodes"), unit);
		mPrinter.EmitULEB128(Dwarf.DW_MACINFO_end_file, MacroName(Dwarf.DW_MACINFO_end_file));
	}

	void EmitDebugMacros(MCSection section)
	{
		let streamer = Streamer;
		for (let entry in mUnits)
		{
			let macros = entry.mNode.GetNodes("macros");
			if (macros.IsEmpty)
				continue;
			let unit = (entry.mUnit.mSkeleton != null) ? entry.mUnit.mSkeleton : entry.mUnit;
			streamer.SwitchSection(section);
			streamer.EmitLabel(unit.mMacroBeginLabel);
			if (mUseMacroSection)
			{
				streamer.AddComment("Macro information version");
				streamer.EmitInt16((Version >= 5) ? (.)Version : 4);
				// We emit the line offset flag unconditionally here, since line offset should be mostly present.
				let is64 = mPrinter.mContext.mIsDwarf64;
				streamer.AddComment(is64 ? "Flags: 64 bit, debug_line_offset present" : "Flags: 32 bit, debug_line_offset present");
				streamer.EmitInt8(is64 ? 3 : 2);
				streamer.AddComment("debug_line_offset");
				if (mHasSplitDwarf)
					mPrinter.EmitDwarfLengthOrOffset(0);
				else
					mPrinter.EmitDwarfSymbolReference(unit.mLineTableStart);
			}
			EmitMacroNodes(macros, unit);
			streamer.AddComment("End Of Macro List Mark");
			streamer.EmitInt8(0);
		}
	}
}
