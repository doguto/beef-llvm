// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCDwarf.cpp (the line tables)
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.MC;

/// What .loc says about the instructions that follow.
struct MCDwarfLoc
{
	public const uint8 cIsStmt = 1;
	public const uint8 cBasicBlock = 2;
	public const uint8 cPrologueEnd = 4;
	public const uint8 cEpilogueBegin = 8;

	public uint32 mFileNum;
	public uint32 mLine;
	public uint16 mColumn;
	public uint8 mFlags;
	public uint8 mIsa;
	public uint32 mDiscriminator;
}

/// A row of a line table.
struct MCDwarfLineEntry
{
	public MCDwarfLoc mLoc;
	/// Null for some of the entries with a stream label.
	public MCSymbol mLabel;
	/// Not a row: a label in the line table, where a new sequence starts. Null for rows.
	public MCSymbol mLineStreamLabel;
	public bool mIsEndEntry;

	/// Adds an entry for the last .loc if there is none yet, before something is emitted.
	public static void Make(MCStreamer streamer, MCSection section)
	{
		let context = streamer.mContext;
		if (!context.mDwarfLocSeen)
			return;
		let label = context.CreateTempSymbol();
		streamer.EmitLabel(label);
		context.mDwarfLocSeen = false;
		context.GetDwarfLineTable(context.mDwarfCompileUnitID).AddLineEntry(.() { mLoc = context.mCurrentDwarfLoc, mLabel = label }, section);
	}
}

/// The strings of .debug_line_str.
class MCDwarfLineStr
{
	Dictionary<String, int> mOffsets = new .() ~ DeleteDictionaryAndKeys!(_);
	List<uint8> mData = new .() ~ delete _;

	int Add(StringView text)
	{
		if (mOffsets.TryGetValue(scope String(text), let known))
			return known;
		let offset = mData.Count;
		mOffsets.Add(new String(text), offset);
		mData.AddRange(Span<uint8>((.)text.Ptr, text.Length));
		mData.Add(0);
		return offset;
	}

	public void EmitReference(MCStreamer streamer, StringView text)
	{
		let context = streamer.mContext;
		let label = context.ObjectFileInfo.DwarfLineStrSection.mBegin;
		if (context.IsCOFF)
		{
			streamer.EmitCOFFSecRel32(label, (.)Add(text));
			return;
		}
		streamer.EmitValue(MCBinaryExpr.CreateAdd(MCSymbolRefExpr.Create(label, context), MCConstantExpr.Create(Add(text), context), context),
			streamer.DwarfOffsetSize);
	}

	public void EmitSection(MCStreamer streamer)
	{
		streamer.SwitchSection(streamer.mContext.ObjectFileInfo.DwarfLineStrSection);
		streamer.EmitBinaryData(mData);
	}
}

/// The directories and files that rows refer to by number.
class MCDwarfLineTableHeader
{
	public const uint8 cOpcodeBase = 13;
	public const int8 cLineBase = -5;
	public const uint8 cLineRange = 14;

	public class File
	{
		/// Empty for numbers that no .file directive has used.
		public String mName = new .() ~ delete _;
		public int mDirIndex;
		public uint8[16]? mChecksum;
		/// Null if there is none.
		public String mSource ~ delete _;

		public void Set(StringView name, int dirIndex, uint8[16]? checksum, StringView? source)
		{
			mName.Set(name);
			mDirIndex = dirIndex;
			mChecksum = checksum;
			delete mSource;
			mSource = source.HasValue ? new String(source.Value) : null;
		}
	}

	/// Set if something refers to the table.
	public MCSymbol mLabel;
	public List<String> mDirs = new .() ~ DeleteContainerAndItems!(_);
	/// The first one is not used.
	public List<File> mFiles = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<String, int> mSourceIDs = new .() ~ DeleteDictionaryAndKeys!(_);
	public String mCompilationDir = new .() ~ delete _;
	public File mRootFile = new .() ~ delete _;
	bool mHasAnySource;
	bool mHasAllMD5 = true;
	bool mHasAnyMD5;

	void TrackMD5Usage(bool isUsed)
	{
		mHasAllMD5 &= isUsed;
		mHasAnyMD5 |= isUsed;
	}

	public bool IsMD5UsageConsistent => mFiles.IsEmpty || (mHasAllMD5 == mHasAnyMD5);

	public void SetRootFile(StringView directory, StringView fileName, uint8[16]? checksum, StringView? source)
	{
		mCompilationDir.Set(directory);
		mRootFile.Set(fileName, 0, checksum, source);
		TrackMD5Usage(checksum.HasValue);
		mHasAnySource |= source.HasValue;
	}

	public void ResetFiles()
	{
		ClearAndDeleteItems!(mDirs);
		ClearAndDeleteItems!(mFiles);
		mRootFile.mName.Clear();
		for (let key in mSourceIDs.Keys)
			delete key;
		mSourceIDs.Clear();
		mHasAllMD5 = true;
		mHasAnyMD5 = false;
		mHasAnySource = false;
	}

	static bool HasSameChecksum(uint8[16]? a, uint8[16]? b)
	{
		if (a.HasValue != b.HasValue)
			return false;
		if (a.HasValue)
		{
			for (int i < 16)
			{
				if (a.Value[i] != b.Value[i])
					return false;
			}
		}
		return true;
	}

	/// The number of a file, which is a new one if number is 0. Fails if number has another file. Directory and name become what the table has.
	public Result<int> TryGetFile(ref StringView directory, ref StringView fileName, uint8[16]? checksum, StringView? source, int dwarfVersion, int number = 0)
	{
		if (directory == mCompilationDir)
			directory = "";
		if (fileName.IsEmpty)
		{
			fileName = "<stdin>";
			directory = "";
		}
		if (mFiles.IsEmpty)
		{
			TrackMD5Usage(checksum.HasValue);
			mHasAnySource |= source.HasValue;
		}
		if ((dwarfVersion >= 5) && !mRootFile.mName.IsEmpty && (mRootFile.mName == fileName) && HasSameChecksum(mRootFile.mChecksum, checksum))
			return 0;
		var fileNumber = number;
		if (fileNumber == 0)
		{
			// Numbers start with 1, or after those of .file directives in inline assembly.
			fileNumber = mFiles.IsEmpty ? 1 : mFiles.Count;
			let key = scope $"{directory}\0{fileName}";
			if (mSourceIDs.TryGetValue(key, let known))
				return known;
			mSourceIDs.Add(new String(key), fileNumber);
		}
		while (fileNumber >= mFiles.Count)
			mFiles.Add(new .());
		let file = mFiles[fileNumber];
		if (!file.mName.IsEmpty)
			return .Err;
		if (directory.IsEmpty)
		{
			let last = SysPath.FileName(fileName);
			if (!last.IsEmpty)
			{
				directory = SysPath.ParentPath(fileName);
				if (!directory.IsEmpty)
					fileName = last;
			}
		}
		int dirIndex = 0;
		if (!directory.IsEmpty)
		{
			dirIndex = mDirs.FindIndex(scope [&] (known) => known == directory);
			if (dirIndex < 0)
			{
				dirIndex = mDirs.Count;
				mDirs.Add(new .(directory));
			}
			// 0 stands for no directory.
			dirIndex++;
		}
		file.Set(fileName, dirIndex, checksum, source);
		TrackMD5Usage(checksum.HasValue);
		mHasAnySource |= source.HasValue;
		return fileNumber;
	}

	static void EmitString(MCStreamer streamer, MCDwarfLineStr lineStr, StringView text)
	{
		if (lineStr != null)
		{
			lineStr.EmitReference(streamer, text);
			return;
		}
		streamer.EmitBytes(text);
		streamer.EmitInt8(0);
	}

	void EmitV2FileDirTables(MCStreamer streamer)
	{
		for (let dir in mDirs)
			EmitString(streamer, null, dir);
		streamer.EmitInt8(0);
		for (int i = 1; i < mFiles.Count; i++)
		{
			EmitString(streamer, null, mFiles[i].mName);
			streamer.EmitULEB128IntValue((.)mFiles[i].mDirIndex);
			// The time of the last change and the size are not known.
			streamer.EmitInt8(0);
			streamer.EmitInt8(0);
		}
		streamer.EmitInt8(0);
	}

	void EmitV5File(MCStreamer streamer, MCDwarfLineStr lineStr, File file)
	{
		EmitString(streamer, lineStr, file.mName);
		streamer.EmitULEB128IntValue((.)file.mDirIndex);
		if (mHasAllMD5)
		{
			var checksum = file.mChecksum.Value;
			streamer.EmitBinaryData(.(&checksum, 16));
		}
		if (mHasAnySource)
		{
			// Without a source the text is empty, and an empty source is a line feed.
			StringView source = "";
			if (file.mSource != null)
				source = file.mSource.IsEmpty ? "\n" : file.mSource;
			EmitString(streamer, lineStr, source);
		}
	}

	void EmitV5FileDirTables(MCStreamer streamer, MCDwarfLineStr lineStr)
	{
		let stringForm = (uint64)((lineStr != null) ? Dwarf.DW_FORM_line_strp : Dwarf.DW_FORM_string);
		streamer.EmitInt8(1);
		streamer.EmitULEB128IntValue(Dwarf.DW_LNCT_path);
		streamer.EmitULEB128IntValue(stringForm);
		streamer.EmitULEB128IntValue((.)mDirs.Count + 1);
		EmitString(streamer, lineStr, mCompilationDir.IsEmpty ? streamer.mContext.mCompilationDir : mCompilationDir);
		for (let dir in mDirs)
			EmitString(streamer, lineStr, dir);

		streamer.EmitInt8(2 + (mHasAllMD5 ? 1 : 0) + (mHasAnySource ? 1 : 0));
		streamer.EmitULEB128IntValue(Dwarf.DW_LNCT_path);
		streamer.EmitULEB128IntValue(stringForm);
		streamer.EmitULEB128IntValue(Dwarf.DW_LNCT_directory_index);
		streamer.EmitULEB128IntValue(Dwarf.DW_FORM_udata);
		if (mHasAllMD5)
		{
			streamer.EmitULEB128IntValue(Dwarf.DW_LNCT_MD5);
			streamer.EmitULEB128IntValue(Dwarf.DW_FORM_data16);
		}
		if (mHasAnySource)
		{
			streamer.EmitULEB128IntValue(Dwarf.DW_LNCT_LLVM_source);
			streamer.EmitULEB128IntValue(stringForm);
		}
		// The root file is number 0. For source that was written for DWARF 4, file 1 takes its place.
		streamer.EmitULEB128IntValue(mFiles.IsEmpty ? 1 : (.)mFiles.Count);
		if (mRootFile.mName.IsEmpty && (mFiles.Count < 2))
			Runtime.FatalError("a line table has neither a root file nor .file directives");
		EmitV5File(streamer, lineStr, mRootFile.mName.IsEmpty ? mFiles[1] : mRootFile);
		for (int i = 1; i < mFiles.Count; i++)
			EmitV5File(streamer, lineStr, mFiles[i]);
	}

	/// lineStr is null if the strings are part of the header. Returns the label of the end of the table, which the caller emits.
	/// Upstream leaves out the numbers of operands of the standard opcodes for split DWARF, and so declares that there are no such opcodes.
	public MCSymbol Emit(MCStreamer streamer, MCDwarfLineStr lineStr, bool hasStandardOpcodes = true)
	{
		let context = streamer.mContext;
		streamer.EmitLabel((mLabel != null) ? mLabel : context.CreateTempSymbol());
		let end = streamer.EmitDwarfUnitLength("debug_line", "unit length");
		let version = context.mDwarfVersion;
		streamer.EmitInt16((.)version);
		if (version >= 5)
		{
			streamer.EmitInt8((.)context.mAsmInfo.mCodePointerSize);
			streamer.EmitInt8(0);
		}
		let prologueStart = context.CreateTempSymbol("prologue_start");
		let prologueEnd = context.CreateTempSymbol("prologue_end");
		streamer.EmitAbsoluteSymbolDiff(prologueEnd, prologueStart, streamer.DwarfOffsetSize);
		streamer.EmitLabel(prologueStart);
		streamer.EmitInt8((.)context.mAsmInfo.mMinInstAlignment);
		// Operations of an instruction, which matters for VLIW only
		if (version >= 4)
			streamer.EmitInt8(1);
		streamer.EmitInt8(1);
		streamer.EmitInt8((.)(int64)cLineBase);
		streamer.EmitInt8(cLineRange);
		streamer.EmitInt8(hasStandardOpcodes ? cOpcodeBase : 1);
		// The numbers of operands of the opcodes from DW_LNS_copy to DW_LNS_set_isa
		if (hasStandardOpcodes)
		{
			for (let length in uint8[cOpcodeBase - 1](0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1))
				streamer.EmitInt8(length);
		}
		if (version >= 5)
			EmitV5FileDirTables(streamer, lineStr);
		else
			EmitV2FileDirTables(streamer);
		streamer.EmitLabel(prologueEnd);
		return end;
	}
}

/// The files that type units in a .dwo file refer to.
class MCDwarfDwoLineTable
{
	MCDwarfLineTableHeader mHeader = new .() ~ delete _;
	bool mHasFiles;

	public void MaybeSetRootFile(StringView directory, StringView fileName, uint8[16]? checksum, StringView? source)
	{
		if (mHeader.mRootFile.mName.IsEmpty)
			mHeader.SetRootFile(directory, fileName, checksum, source);
	}

	public uint32 GetFile(StringView directory, StringView fileName, uint8[16]? checksum, int dwarfVersion, StringView? source)
	{
		var directory, fileName;
		mHasFiles = true;
		return (.)mHeader.TryGetFile(ref directory, ref fileName, checksum, source, dwarfVersion).Value;
	}

	public void Emit(MCStreamer streamer, MCSection section)
	{
		if (!mHasFiles)
			return;
		streamer.SwitchSection(section);
		streamer.EmitLabel(mHeader.Emit(streamer, null, false));
	}
}

/// The line table of a compile unit.
class MCDwarfLineTable
{
	class SectionEntries
	{
		public MCSection mSection;
		public List<MCDwarfLineEntry> mEntries = new .() ~ delete _;
	}

	/// Of the compile unit.
	public readonly int mID;
	public MCDwarfLineTableHeader mHeader = new .() ~ delete _;
	/// In the order in which sections were used.
	List<SectionEntries> mSections = new .() ~ DeleteContainerAndItems!(_);

	public this(int id)
	{
		mID = id;
	}

	List<MCDwarfLineEntry> FindEntries(MCSection section)
	{
		for (let entries in mSections)
		{
			if (entries.mSection == section)
				return entries.mEntries;
		}
		return null;
	}

	public void AddLineEntry(MCDwarfLineEntry entry, MCSection section)
	{
		var entries = FindEntries(section);
		if (entries == null)
		{
			let added = new SectionEntries() { mSection = section };
			mSections.Add(added);
			entries = added.mEntries;
		}
		entries.Add(entry);
	}

	/// Ends a sequence at a label. Without rows in its section, there is nothing to end.
	public void AddEndEntry(MCSymbol label)
	{
		let entries = FindEntries(label.Section);
		if ((entries == null) || entries.IsEmpty)
			return;
		var entry = entries.Back;
		entry.mLineStreamLabel = null;
		entry.mLabel = label;
		entry.mIsEndEntry = true;
		entries.Add(entry);
	}

	/// Puts a label into the line table, where a new sequence starts: .loc_label
	public void EndSequenceAndEmitLineStreamLabel(MCStreamer streamer, StringView name)
	{
		let context = streamer.mContext;
		let streamLabel = context.GetOrCreateSymbol(name);
		let label = context.CreateTempSymbol();
		streamer.EmitLabel(label);
		AddLineEntry(.() { mLoc = context.mCurrentDwarfLoc, mLabel = label, mLineStreamLabel = streamLabel }, streamer.mCurrentSection);
	}

	static void EmitSection(MCObjectStreamer streamer, SectionEntries section)
	{
		MCDwarfLoc InitialState() => .() { mFileNum = 1, mLine = 1, mFlags = MCDwarfLoc.cIsStmt };
		var state = InitialState();
		MCSymbol previous = null;
		bool isAtStart = true;
		bool hasEnd = false;
		let entries = section.mEntries;
		for (int i < entries.Count)
		{
			let entry = entries[i];
			if (entry.mLineStreamLabel != null)
			{
				if (!isAtStart)
				{
					var label = entry.mLabel;
					if ((label == null) && (i + 1 < entries.Count))
						label = entries[i + 1].mLabel;
					streamer.EmitDwarfLineEndEntry(section.mSection, previous, label);
					state = InitialState();
					previous = null;
					isAtStart = true;
				}
				streamer.EmitLabel(entry.mLineStreamLabel);
				continue;
			}
			if (entry.mIsEndEntry)
			{
				streamer.EmitDwarfAdvanceLineAddr(int64.MaxValue, previous, entry.mLabel);
				state = InitialState();
				previous = null;
				isAtStart = true;
				hasEnd = true;
				continue;
			}
			let loc = entry.mLoc;
			if (state.mFileNum != loc.mFileNum)
			{
				streamer.EmitInt8(Dwarf.DW_LNS_set_file);
				streamer.EmitULEB128IntValue(loc.mFileNum);
			}
			if (state.mColumn != loc.mColumn)
			{
				streamer.EmitInt8(Dwarf.DW_LNS_set_column);
				streamer.EmitULEB128IntValue(loc.mColumn);
			}
			if ((loc.mDiscriminator != 0) && (streamer.mContext.mDwarfVersion >= 4))
			{
				streamer.EmitInt8(Dwarf.DW_LNS_extended_op);
				streamer.EmitULEB128IntValue((.)LEB128.GetULEB128Size(loc.mDiscriminator) + 1);
				streamer.EmitInt8(Dwarf.DW_LNE_set_discriminator);
				streamer.EmitULEB128IntValue(loc.mDiscriminator);
			}
			if (state.mIsa != loc.mIsa)
			{
				streamer.EmitInt8(Dwarf.DW_LNS_set_isa);
				streamer.EmitULEB128IntValue(loc.mIsa);
			}
			var flags = state.mFlags;
			if (((loc.mFlags ^ flags) & MCDwarfLoc.cIsStmt) != 0)
			{
				flags = loc.mFlags;
				streamer.EmitInt8(Dwarf.DW_LNS_negate_stmt);
			}
			if ((loc.mFlags & MCDwarfLoc.cBasicBlock) != 0)
				streamer.EmitInt8(Dwarf.DW_LNS_set_basic_block);
			if ((loc.mFlags & MCDwarfLoc.cPrologueEnd) != 0)
				streamer.EmitInt8(Dwarf.DW_LNS_set_prologue_end);
			if ((loc.mFlags & MCDwarfLoc.cEpilogueBegin) != 0)
				streamer.EmitInt8(Dwarf.DW_LNS_set_epilogue_begin);
			streamer.EmitDwarfAdvanceLineAddr((int64)loc.mLine - state.mLine, previous, entry.mLabel);
			state = loc;
			state.mFlags = flags;
			previous = entry.mLabel;
			isAtStart = false;
		}
		// Assembly source does not say where the last sequence ends, so that is the end of the section.
		if (!hasEnd && !isAtStart)
			streamer.EmitDwarfLineEndEntry(section.mSection, previous, null);
	}

	/// Emits the line tables of all compile units.
	public static void Emit(MCObjectStreamer streamer)
	{
		let context = streamer.mContext;
		if (context.mDwarfLineTables.IsEmpty)
			return;
		MCDwarfLineStr lineStr = (context.mDwarfVersion >= 5) ? scope:: .() : null;
		streamer.SwitchSection(context.ObjectFileInfo.DwarfLineSection);
		for (let table in context.mDwarfLineTables)
		{
			let end = table.mHeader.Emit(streamer, lineStr);
			for (let section in table.mSections)
				EmitSection(streamer, section);
			streamer.EmitLabel(end);
		}
		lineStr?.EmitSection(streamer);
	}
}

/// The opcodes that go from one row to the next.
static class MCDwarfLineAddr
{
	/// A lineDelta of int64.MaxValue ends the sequence.
	public static void Encode(MCContext context, int64 lineDelta, uint64 addressDelta, List<uint8> output)
	{
		const uint64 cMaxSpecialDelta = (255 - MCDwarfLineTableHeader.cOpcodeBase) / MCDwarfLineTableHeader.cLineRange;
		let delta = addressDelta / (.)context.mAsmInfo.mMinInstAlignment;
		if (lineDelta == int64.MaxValue)
		{
			if (delta == cMaxSpecialDelta)
				output.Add(Dwarf.DW_LNS_const_add_pc);
			else if (delta != 0)
			{
				output.Add(Dwarf.DW_LNS_advance_pc);
				LEB128.EncodeULEB128(delta, output);
			}
			output.Add(Dwarf.DW_LNS_extended_op);
			output.Add(1);
			output.Add(Dwarf.DW_LNE_end_sequence);
			return;
		}
		var restDelta = lineDelta;
		var opcode = (uint64)(lineDelta - MCDwarfLineTableHeader.cLineBase);
		bool needsCopy = false;
		if ((opcode >= MCDwarfLineTableHeader.cLineRange) || (opcode + MCDwarfLineTableHeader.cOpcodeBase > 255))
		{
			output.Add(Dwarf.DW_LNS_advance_line);
			LEB128.EncodeSLEB128(lineDelta, output);
			restDelta = 0;
			opcode = (uint64)(-(int64)MCDwarfLineTableHeader.cLineBase);
			needsCopy = true;
		}
		if ((restDelta == 0) && (delta == 0))
		{
			output.Add(Dwarf.DW_LNS_copy);
			return;
		}
		opcode += MCDwarfLineTableHeader.cOpcodeBase;
		if (delta < 256 + cMaxSpecialDelta)
		{
			let special = opcode + delta * MCDwarfLineTableHeader.cLineRange;
			if (special <= 255)
			{
				output.Add((.)special);
				return;
			}
			let second = opcode &+ (delta &- cMaxSpecialDelta) &* MCDwarfLineTableHeader.cLineRange;
			if (second <= 255)
			{
				output.Add(Dwarf.DW_LNS_const_add_pc);
				output.Add((.)second);
				return;
			}
		}
		output.Add(Dwarf.DW_LNS_advance_pc);
		LEB128.EncodeULEB128(delta, output);
		output.Add(needsCopy ? (uint8)Dwarf.DW_LNS_copy : (uint8)opcode);
	}
}
