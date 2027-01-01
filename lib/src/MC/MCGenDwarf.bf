// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of MCGenDwarfInfo and MCGenDwarfLabelEntry in llvm/lib/MC/MCDwarf.cpp, and the parts for them of MCContext.cpp and MCParser/AsmParser.cpp
using System;
using System.Collections;
using System.Security.Cryptography;
using BeefLLVM.BinaryFormat;

namespace BeefLLVM.MC;

/// Debug information that describes assembly as the source itself. (-g)
class MCGenDwarf
{
	/// A label of the source.
	struct LabelEntry
	{
		public String mName;
		public uint32 mFile;
		public int mLine;
		public MCSymbol mLabel;
	}

	readonly MCContext mContext;
	/// The number of the file that the next instructions are in, or 0 before there is one.
	public uint32 mFile;
	/// The sections with code.
	public List<MCSection> mSections = new .() ~ delete _;
	List<LabelEntry> mLabels = new .() ~ { for (let entry in _) delete entry.mName; delete _; };

	public this(MCContext context)
	{
		mContext = context;
	}

	/// Whether the section is a new one.
	public bool AddSection(MCSection section)
	{
		if (mSections.Contains(section))
			return false;
		mSections.Add(section);
		return true;
	}

	/// The file with the source, unless a .file 0 directive names another one.
	public void SetRootFile(StringView inputName, StringView source)
	{
		uint8[16]? checksum = null;
		if (mContext.mDwarfVersion >= 5)
			checksum = MD5.Hash(.((.)source.Ptr, source.Length)).mHash;
		// It should not repeat the compilation directory.
		var fileName = (inputName.IsEmpty || (inputName == "-")) ? "<stdin>" : inputName;
		if (fileName.StartsWith(mContext.mCompilationDir))
		{
			fileName.RemoveFromStart(mContext.mCompilationDir.Length);
			if (fileName.StartsWith('/'))
				fileName.RemoveFromStart(1);
		}
		mContext.GetDwarfLineTable(0).mHeader.SetRootFile(mContext.mCompilationDir, fileName, checksum, null);
	}

	/// If there was no .file directive, which would imply that the source was produced with debug info already, emits one for the source itself.
	public void EnsureFile(MCStreamer streamer)
	{
		if (mFile != 0)
			return;
		let root = mContext.GetDwarfLineTable(0).mHeader.mRootFile;
		mFile = streamer.EmitDwarfFileDirective(0, mContext.mCompilationDir, scope String(root.mName), root.mChecksum,
			(root.mSource != null) ? (StringView?)(StringView)root.mSource : null);
	}

	/// Describes a label that is in a section with code.
	public void AddLabel(MCSymbol symbol, MCStreamer streamer, int line)
	{
		if (symbol.mIsTemporary || !mSections.Contains(streamer.mCurrentSection))
			return;
		// The dwarf label's name does not have the symbol name's leading underbar if any.
		let name = new String(symbol.mName);
		if (name.StartsWith('_'))
			name.Remove(0, 1);
		// A symbol of its own does not have things like an ARM thumb bit from the original symbol.
		let label = mContext.CreateTempSymbol();
		streamer.EmitLabel(label);
		mLabels.Add(.() { mName = name, mFile = mFile, mLine = line, mLabel = label });
	}

	static MCSymbol EndOf(MCSection section, MCContext context)
	{
		if (section.mEnd == null)
			section.mEnd = context.CreateTempSymbol("sec_end");
		return section.mEnd;
	}

	MCExpr Reference(MCSymbol symbol) => MCSymbolRefExpr.Create(symbol, mContext);
	/// The distance without the first bytes.
	MCExpr Distance(MCSymbol start, MCSymbol end, int skipped) =>
		MCBinaryExpr.CreateSub(MCBinaryExpr.CreateSub(Reference(end), Reference(start), mContext), MCConstantExpr.Create(skipped, mContext), mContext);

	int AddressSize => mContext.mAsmInfo.mCodePointerSize;
	int OffsetSize => mContext.mIsDwarf64 ? 8 : 4;

	void EmitOffset(MCStreamer streamer, MCSymbol symbol)
	{
		if (mContext.IsCOFF)
			streamer.EmitCOFFSecRel32(symbol, 0);
		else
			streamer.EmitValue(Reference(symbol), OffsetSize);
	}

	/// The data for .debug_abbrev, which has two kinds of entries.
	void EmitAbbrev(MCStreamer streamer)
	{
		void Attribute(uint32 name, uint32 form)
		{
			streamer.EmitULEB128IntValue(name);
			streamer.EmitULEB128IntValue(form);
		}
		streamer.SwitchSection(mContext.ObjectFileInfo.DwarfAbbrevSection);
		streamer.EmitULEB128IntValue(1);
		streamer.EmitULEB128IntValue(Dwarf.DW_TAG_compile_unit);
		streamer.EmitInt8((.)Dwarf.DW_CHILDREN_yes);
		let offsetForm = (mContext.mDwarfVersion >= 4) ? Dwarf.DW_FORM_sec_offset : (mContext.mIsDwarf64 ? Dwarf.DW_FORM_data8 : Dwarf.DW_FORM_data4);
		Attribute(Dwarf.DW_AT_stmt_list, offsetForm);
		if (UsesRanges)
			Attribute(Dwarf.DW_AT_ranges, offsetForm);
		else
		{
			Attribute(Dwarf.DW_AT_low_pc, Dwarf.DW_FORM_addr);
			Attribute(Dwarf.DW_AT_high_pc, Dwarf.DW_FORM_addr);
		}
		Attribute(Dwarf.DW_AT_name, Dwarf.DW_FORM_string);
		if (!mContext.mCompilationDir.IsEmpty)
			Attribute(Dwarf.DW_AT_comp_dir, Dwarf.DW_FORM_string);
		Attribute(Dwarf.DW_AT_producer, Dwarf.DW_FORM_string);
		Attribute(Dwarf.DW_AT_language, Dwarf.DW_FORM_data2);
		Attribute(0, 0);

		streamer.EmitULEB128IntValue(2);
		streamer.EmitULEB128IntValue(Dwarf.DW_TAG_label);
		streamer.EmitInt8((.)Dwarf.DW_CHILDREN_no);
		Attribute(Dwarf.DW_AT_name, Dwarf.DW_FORM_string);
		Attribute(Dwarf.DW_AT_decl_file, Dwarf.DW_FORM_data4);
		Attribute(Dwarf.DW_AT_decl_line, Dwarf.DW_FORM_data4);
		Attribute(Dwarf.DW_AT_low_pc, Dwarf.DW_FORM_addr);
		Attribute(0, 0);
		// Terminate the abbreviations for this compilation unit.
		streamer.EmitInt8(0);
	}

	/// .debug_aranges has a header and a table of the addresses and sizes of the sections.
	void EmitARanges(MCStreamer streamer, MCSymbol infoStart)
	{
		streamer.SwitchSection(mContext.ObjectFileInfo.DwarfARangesSection);
		let unitLengthBytes = mContext.mIsDwarf64 ? 12 : 4;
		var length = unitLengthBytes + 2 + OffsetSize + 1 + 1;
		// The table is aligned.
		let entrySize = 2 * AddressSize;
		var padding = entrySize - (length & (entrySize - 1));
		if (padding == entrySize)
			padding = 0;
		length += padding + entrySize * (mSections.Count + 1);

		if (mContext.mIsDwarf64)
			streamer.EmitInt32(0xFFFFFFFF);
		streamer.EmitIntValue((.)(length - unitLengthBytes), OffsetSize);
		streamer.EmitInt16(2);
		EmitOffset(streamer, infoStart);
		streamer.EmitInt8((.)AddressSize);
		// The size of a segment descriptor.
		streamer.EmitInt8(0);
		for (int i < padding)
			streamer.EmitInt8(0);
		for (let section in mSections)
		{
			streamer.EmitValue(Reference(section.mBegin), AddressSize);
			streamer.EmitValue(Distance(section.mBegin, EndOf(section, mContext), 0), AddressSize);
		}
		streamer.EmitIntValue(0, AddressSize);
		streamer.EmitIntValue(0, AddressSize);
	}

	/// The compile unit and the labels in .debug_info. ranges is null if there is only one section.
	void EmitInfo(MCStreamer streamer, MCSymbol abbrevStart, MCSymbol lineStart, MCSymbol ranges)
	{
		void Text(StringView text)
		{
			streamer.EmitBytes(text);
			streamer.EmitInt8(0);
		}
		streamer.SwitchSection(mContext.ObjectFileInfo.DwarfInfoSection);
		let start = mContext.CreateTempSymbol();
		streamer.EmitLabel(start);
		let end = mContext.CreateTempSymbol();
		if (mContext.mIsDwarf64)
			streamer.EmitInt32(0xFFFFFFFF);
		streamer.EmitValue(Distance(start, end, mContext.mIsDwarf64 ? 12 : 4), OffsetSize);
		let version = mContext.mDwarfVersion;
		streamer.EmitInt16((.)version);
		// The DWARF v5 header has unit type, address size, abbrev offset. Earlier versions have abbrev offset, address size.
		if (version >= 5)
		{
			streamer.EmitInt8((.)Dwarf.DW_UT_compile);
			streamer.EmitInt8((.)AddressSize);
		}
		EmitOffset(streamer, abbrevStart);
		if (version <= 4)
			streamer.EmitInt8((.)AddressSize);

		// The compile unit
		streamer.EmitULEB128IntValue(1);
		EmitOffset(streamer, lineStart);
		if (ranges != null)
			streamer.EmitValue(Reference(ranges), OffsetSize);
		else
		{
			streamer.EmitValue(Reference(mSections[0].mBegin), AddressSize);
			streamer.EmitValue(Reference(EndOf(mSections[0], mContext)), AddressSize);
		}
		// The name of the source file, from the first directory and file table entries.
		let header = mContext.GetDwarfLineTable(0).mHeader;
		if (!header.mDirs.IsEmpty)
		{
			streamer.EmitBytes(header.mDirs[0]);
			streamer.EmitBytes("/");
		}
		Text(header.mFiles.IsEmpty ? header.mRootFile.mName : header.mFiles[1].mName);
		if (!mContext.mCompilationDir.IsEmpty)
			Text(mContext.mCompilationDir);
		Text("llvm-mc (based on LLVM 22.1.8)");
		// DWARF 2 has no standard code for assembler.
		streamer.EmitInt16((.)Dwarf.DW_LANG_Mips_Assembler);

		for (let entry in mLabels)
		{
			streamer.EmitULEB128IntValue(2);
			Text(entry.mName);
			streamer.EmitInt32(entry.mFile);
			streamer.EmitInt32((.)entry.mLine);
			streamer.EmitValue(Reference(entry.mLabel), AddressSize);
		}
		streamer.EmitInt8(0);
		streamer.EmitLabel(end);
	}

	/// One list with all sections.
	MCSymbol EmitRanges(MCStreamer streamer)
	{
		MCSymbol ranges;
		if (mContext.mDwarfVersion >= 5)
		{
			streamer.SwitchSection(mContext.ObjectFileInfo.DwarfRnglistsSection);
			let end = streamer.EmitListsTableHeaderStart();
			streamer.AddComment("Offset entry count");
			streamer.EmitInt32(0);
			ranges = mContext.CreateTempSymbol("debug_rnglist0_start");
			streamer.EmitLabel(ranges);
			for (let section in mSections)
			{
				let size = Distance(section.mBegin, EndOf(section, mContext), 0);
				streamer.EmitInt8((.)Dwarf.DW_RLE_start_length);
				streamer.EmitValue(Reference(section.mBegin), AddressSize);
				streamer.EmitULEB128Value(size);
			}
			streamer.EmitInt8((.)Dwarf.DW_RLE_end_of_list);
			streamer.EmitLabel(end);
			return ranges;
		}
		streamer.SwitchSection(mContext.ObjectFileInfo.DwarfRangesSection);
		ranges = mContext.CreateTempSymbol("debug_ranges_start");
		streamer.EmitLabel(ranges);
		for (let section in mSections)
		{
			// A base address selection entry for the section start
			streamer.EmitFill((uint64)AddressSize, 0xFF);
			streamer.EmitValue(Reference(section.mBegin), AddressSize);
			streamer.EmitIntValue(0, AddressSize);
			streamer.EmitValue(Distance(section.mBegin, EndOf(section, mContext), 0), AddressSize);
		}
		streamer.EmitIntValue(0, AddressSize);
		streamer.EmitIntValue(0, AddressSize);
		return ranges;
	}

	/// .debug_ranges is only for several sections with code, and there is none in DWARF 2.
	bool UsesRanges => (mSections.Count > 1) && (mContext.mDwarfVersion >= 3);

	/// Emits all sections. In objects, code without instructions is left out.
	public void Emit(MCStreamer streamer)
	{
		let lineStart = streamer.GetDwarfLineTableSymbol(0);
		if (streamer is MCObjectStreamer)
			mSections.RemoveAll(scope (section) => !section.mHasInstructions);
		if (mSections.IsEmpty)
			return;
		let sections = mContext.ObjectFileInfo;
		streamer.SwitchSection(sections.DwarfInfoSection);
		let infoStart = mContext.CreateTempSymbol();
		streamer.EmitLabel(infoStart);
		streamer.SwitchSection(sections.DwarfAbbrevSection);
		let abbrevStart = mContext.CreateTempSymbol();
		streamer.EmitLabel(abbrevStart);
		EmitARanges(streamer, infoStart);
		let ranges = UsesRanges ? EmitRanges(streamer) : null;
		EmitAbbrev(streamer);
		EmitInfo(streamer, abbrevStart, lineStart, ranges);
	}
}
