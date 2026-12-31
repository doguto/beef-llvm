// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFDebugLine.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// What is known about the code at an address. The strings belong to the object.
class DILineInfo
{
	public const StringView cBadString = "<invalid>";

	public String mFileName = new .(cBadString) ~ delete _;
	public String mFunctionName = new .(cBadString) ~ delete _;
	public String mStartFileName = new .(cBadString) ~ delete _;
	/// Without a pointer if there is none.
	public StringView mSource;
	public uint32 mLine, mColumn, mStartLine, mDiscriminator;
	public uint64? mStartAddress;
	/// Whether the line is one before the address, since that of the address is not known.
	public bool mIsApproximateLine;

	/// Whether nothing was found out.
	public bool IsEmpty => (mLine == 0) && (mColumn == 0) && (mStartLine == 0) && (mDiscriminator == 0) && (mFileName == cBadString) && (mFunctionName == cBadString) && (mStartFileName == cBadString);

	public void Dump(OutStream stream)
	{
		stream.Write("Line info: ");
		if (mFileName != cBadString)
			stream.Write("file '").Write(mFileName).Write("', ");
		if (mFunctionName != cBadString)
			stream.Write("function '").Write(mFunctionName).Write("', ");
		stream.F("line {0}, column {1}, ", mLine, mColumn);
		if (mStartFileName != cBadString)
			stream.Write("start file '").Write(mStartFileName).Write("', ");
		stream.F("start line {0}\n", mStartLine);
	}
}

/// The table with the line of each instruction, for one unit.
class DWARFLineTable
{
	public struct FileEntry
	{
		public DWARFFormValue mName;
		public uint64 mDirectory, mModTime, mLength;
		public Span<uint8> mChecksum;
		public DWARFFormValue mSource;

		public this()
		{
			this = default;
		}
	}

	public class Prologue
	{
		public uint64 mTotalLength, mPrologueLength;
		public DwarfFormParams mParams;
		public uint8 mSegSelectorSize, mMinInstLength, mMaxOpsPerInst, mDefaultIsStmt, mLineRange, mOpcodeBase;
		public int8 mLineBase;
		public bool mHasModTime, mHasLength, mHasMD5, mHasSource;
		public List<uint8> mOpcodeLengths = new .() ~ delete _;
		public List<DWARFFormValue> mDirectories = new .() ~ delete _;
		public List<FileEntry> mFiles = new .() ~ delete _;

		public uint16 Version => mParams.mVersion;
		public int FirstIndex => (Version >= 5) ? 0 : 1;
		public uint64 Length => mPrologueLength &+ (.)mParams.LengthFieldSize &+ 2 &+ (.)mParams.OffsetSize &+ ((Version >= 5) ? 2 : 0);

		public static bool IsVersionSupported(uint16 version) => (version >= 2) && (version <= 5);

		public bool HasFile(uint64 index) => (index >= (.)FirstIndex) && (index - (.)FirstIndex < (.)mFiles.Count);
		public ref FileEntry File(uint64 index) => ref mFiles[(int)index - FirstIndex];

		public void Dump(OutStream stream, DIDumpOptions options)
		{
			if (mTotalLength == 0)
				return;
			let width = mParams.OffsetSize * 2 + 2;
			stream.Write("Line table prologue:\n    total_length: ").Hex(mTotalLength, width);
			stream.Write("\n          format: ").Write(Dwarf.FormatName(mParams.mIs64)).Write("\n         version: ").Dec(Version).Write('\n');
			if (!IsVersionSupported(Version))
				return;
			if (Version >= 5)
				stream.Write("    address_size: ").Dec(mParams.mAddrSize).Write("\n seg_select_size: ").Dec(mSegSelectorSize).Write('\n');
			stream.Write(" prologue_length: ").Hex(mPrologueLength, width).Write("\n min_inst_length: ").Dec(mMinInstLength).Write('\n');
			if (Version >= 4)
				stream.Write("max_ops_per_inst: ").Dec(mMaxOpsPerInst).Write('\n');
			stream.Write(" default_is_stmt: ").Dec(mDefaultIsStmt).Write("\n       line_base: ").SDec(mLineBase);
			stream.Write("\n      line_range: ").Dec(mLineRange).Write("\n     opcode_base: ").Dec(mOpcodeBase).Write('\n');
			for (int i < mOpcodeLengths.Count)
				stream.Write("standard_opcode_lengths[").Write(Dwarf.LineStandard(.. scope String(), (.)i + 1)).Write("] = ").Dec(mOpcodeLengths[i]).Write('\n');
			for (int i < mDirectories.Count)
			{
				stream.Write("include_directories[").DecRight((.)(i + FirstIndex), 3).Write("] = ");
				mDirectories[i].Dump(stream, options);
				stream.Write('\n');
			}
			for (int i < mFiles.Count)
			{
				let file = mFiles[i];
				stream.Write("file_names[").DecRight((.)(i + FirstIndex), 3).Write("]:\n           name: ");
				file.mName.Dump(stream, options);
				stream.Write("\n      dir_index: ").Dec(file.mDirectory).Write('\n');
				if (mHasMD5)
				{
					stream.Write("   md5_checksum: ");
					for (int at < 16)
						stream.HexDigits((at < file.mChecksum.Length) ? file.mChecksum[at] : 0, 2);
					stream.Write('\n');
				}
				if (mHasModTime)
					stream.Write("       mod_time: ").Hex(file.mModTime, 10).Write('\n');
				if (mHasLength)
					stream.Write("         length: ").Hex(file.mLength, 10).Write('\n');
				if (mHasSource && (file.mSource.AsString case .Ok(let source)))
				{
					if (source.IsEmpty)
						continue;
					stream.Write("         source: ");
					file.mSource.Dump(stream, options);
					stream.Write('\n');
				}
			}
		}

		Result<void, StringView> ReadOldTables(DWARFDataExtractor data, ref uint64 offset)
		{
			var c = DataExtractor.Cursor(offset);
			defer { offset = c.mOffset; }
			while (true)
			{
				let name = data.CStr(ref c);
				if (c.HasFailed)
					return .Err("include directories table was not null terminated before the end of the prologue");
				if (name.IsEmpty)
					break;
				mDirectories.Add(DWARFFormValue(name));
			}
			mHasModTime = true;
			mHasLength = true;
			while (true)
			{
				let name = data.CStr(ref c);
				if (!c.HasFailed && name.IsEmpty)
					return .Ok;
				var file = FileEntry();
				file.mName = DWARFFormValue(name);
				file.mDirectory = data.ULEB128(ref c);
				file.mModTime = data.ULEB128(ref c);
				file.mLength = data.ULEB128(ref c);
				if (c.HasFailed)
					return .Err("file names table was not null terminated before the end of the prologue");
				mFiles.Add(file);
			}
		}

		/// Reads what the entries of a table consist of, as pairs of a type and a form.
		Result<void, StringView> ReadFormat(DWARFContext context, DWARFDataExtractor data, ref uint64 offset, bool isForFiles, List<(uint16 type, uint16 form)> format)
		{
			var c = DataExtractor.Cursor(offset);
			defer { offset = c.mOffset; }
			let count = data.U8(ref c);
			bool hasPath = false;
			for (int i = 0; (i < count) && !c.HasFailed; i++)
			{
				let type = (uint16)data.ULEB128(ref c);
				let form = (uint16)data.ULEB128(ref c);
				hasPath |= type == Dwarf.DW_LNCT_path;
				if (isForFiles)
				{
					mHasModTime |= type == Dwarf.DW_LNCT_timestamp;
					mHasLength |= type == Dwarf.DW_LNCT_size;
					mHasMD5 |= type == Dwarf.DW_LNCT_MD5;
					mHasSource |= type == Dwarf.DW_LNCT_LLVM_source;
				}
				format.Add((type, form));
			}
			if (c.HasFailed)
				return .Err(context.Text("failed to parse entry content descriptors: {}", c.mError));
			if (!hasPath)
				return .Err("failed to parse entry content descriptions because no path was found");
			return .Ok;
		}

		/// Entries of no size could be repeated without an end.
		const uint64 cMaxEmptyEntries = 1 << 20;

		Result<void, StringView> ReadTables(DWARFContext context, DWARFUnit unit, DWARFDataExtractor data, ref uint64 offset)
		{
			let format = scope List<(uint16 type, uint16 form)>();
			Try!(ReadFormat(context, data, ref offset, false, format));
			var count = data.ULEB128(ref offset);
			for (uint64 i < count)
			{
				let start = offset;
				for (let row in format)
				{
					if (row.type == Dwarf.DW_LNCT_path)
					{
						var value = DWARFFormValue(row.form);
						if (!value.Extract(data, ref offset, mParams, context, unit))
							return .Err("failed to parse directory entry because extracting the form value failed");
						mDirectories.Add(value);
					}
					else if (!DWARFFormValue.Skip(row.form, data, ref offset, mParams))
						return .Err("failed to parse directory entry because skipping the form value failed");
				}
				if ((offset == start) && (count > cMaxEmptyEntries))
					return .Err("too many directory entries without a size");
			}

			format.Clear();
			Try!(ReadFormat(context, data, ref offset, true, format));
			count = data.ULEB128(ref offset);
			for (uint64 i < count)
			{
				let start = offset;
				var file = FileEntry();
				for (let row in format)
				{
					var value = DWARFFormValue(row.form);
					if (!value.Extract(data, ref offset, mParams, context, unit))
						return .Err("failed to parse file entry because extracting the form value failed");
					switch (row.type)
					{
					case Dwarf.DW_LNCT_path: file.mName = value;
					case Dwarf.DW_LNCT_LLVM_source: file.mSource = value;
					case Dwarf.DW_LNCT_directory_index: file.mDirectory = value.AsUnsigned ?? 0;
					case Dwarf.DW_LNCT_timestamp: file.mModTime = value.AsUnsigned ?? 0;
					case Dwarf.DW_LNCT_size: file.mLength = value.AsUnsigned ?? 0;
					case Dwarf.DW_LNCT_MD5:
						let block = value.AsBlock;
						if ((block == null) || (block.Value.Length != 16))
							return .Err("failed to parse file entry because the MD5 hash is invalid");
						file.mChecksum = block.Value;
					}
				}
				mFiles.Add(file);
				if ((offset == start) && (count > cMaxEmptyEntries))
					return .Err("too many file entries without a size");
			}
			return .Ok;
		}

		public Result<void, StringView> Parse(DWARFContext context, DWARFUnit unit, DWARFDataExtractor sectionData, ref uint64 offset, DWARFContext.Handler onError)
		{
			let start = offset;
			var c = DataExtractor.Cursor(offset);
			mTotalLength = sectionData.InitialLength(ref c, out mParams.mIs64);
			var data = DWARFDataExtractor(sectionData, c.mOffset &+ mTotalLength);
			mParams.mVersion = data.U16(ref c);
			if (!c.HasFailed && !IsVersionSupported(Version))
			{
				offset = c.mOffset;
				return .Err(context.Text("parsing line table prologue at offset 0x{0:x8}: unsupported version {1}", start, Version));
			}
			if (Version >= 5)
			{
				let size = data.U8(ref c);
				mParams.mAddrSize = size;
				if (!c.HasFailed)
				{
					if (data.mAddressSize == 0)
					{
						if ((size != 4) && (size != 8))
							onError(context.Text("parsing line table prologue at offset 0x{0:x8}: invalid address size {1}", start, size));
					}
					else if (data.mAddressSize != size)
						onError(context.Text("parsing line table prologue at offset 0x{0:x8}: address size {1} doesn't match architecture address size {2}", start, size, data.mAddressSize));
				}
				mSegSelectorSize = data.U8(ref c);
			}
			mPrologueLength = data.Relocated(ref c, mParams.OffsetSize);
			let end = mPrologueLength &+ c.mOffset;
			data = DWARFDataExtractor(data, end);
			mMinInstLength = data.U8(ref c);
			if (Version >= 4)
				mMaxOpsPerInst = data.U8(ref c);
			mDefaultIsStmt = data.U8(ref c);
			mLineBase = (.)data.U8(ref c);
			mLineRange = data.U8(ref c);
			mOpcodeBase = data.U8(ref c);
			if (!c.HasFailed)
			{
				if (mOpcodeBase == 0)
					onError(context.Text("parsing line table prologue at offset 0x{0:x8} found opcode base of 0. Assuming no standard opcodes", start));
				for (int i = 1; i < mOpcodeBase; i++)
					mOpcodeLengths.Add(data.U8(ref c));
			}
			offset = c.mOffset;
			if (c.HasFailed)
				return .Err(context.Text("parsing line table prologue at offset 0x{0:x8}: {1}", start, c.mError));
			let result = (Version >= 5) ? ReadTables(context, unit, data, ref offset) : ReadOldTables(data, ref offset);
			if (result case .Err(let error))
				onError(context.Text("parsing line table prologue at 0x{0:x8} found an invalid directory or file table description at 0x{1:x8}{2}{3}", start, offset, DWARFContext.cSeparator, error));
			else if (offset != end)
				onError(context.Text("unknown data in line table prologue at offset 0x{0:x8}: parsing ended (at offset 0x{1:x8}) before reaching the prologue end at offset 0x{2:x8}",
					start, offset, end));
			return .Ok;
		}

		/// False if the file or its name is not known.
		public bool FileNameByIndex(uint64 index, StringView compilationDir, FileLineInfoKind kind, String path)
		{
			if ((kind == .None) || !HasFile(index))
				return false;
			let file = File(index);
			let name = DWARFFormValue.ToString(file.mName);
			if (name.Ptr == null)
				return false;
			if ((kind == .RawValue) || SysPath.IsAbsoluteAnywhere(name))
			{
				path.Set(name);
				return true;
			}
			if (kind == .BaseNameOnly)
			{
				path.Set(SysPath.FileName(name));
				return true;
			}
			StringView directory = "";
			let hasDirectory = (Version >= 5) ? ((file.mDirectory != 0) || (kind != .RelativeFilePath)) : (file.mDirectory > 0);
			if (hasDirectory && (file.mDirectory - (.)FirstIndex < (.)mDirectories.Count))
				directory = DWARFFormValue.ToString(mDirectories[(int)file.mDirectory - FirstIndex]);
			path.Clear();
			if ((kind == .AbsoluteFilePath) && ((Version < 5) || (file.mDirectory != 0)) && !compilationDir.IsEmpty && !SysPath.IsAbsoluteAnywhere(directory))
				SysPath.Append(path, compilationDir);
			SysPath.Append(path, directory);
			SysPath.Append(path, name);
			return true;
		}
	}

	public struct Row
	{
		public SectionedAddress mAddress;
		public uint32 mLine, mDiscriminator;
		public uint16 mColumn, mFile;
		public uint8 mIsa, mOpIndex;
		public bool mIsStmt, mBasicBlock, mEndSequence, mPrologueEnd, mEpilogueBegin;

		public this(bool isStmt)
		{
			this = default;
			mAddress = .(0, SectionedAddress.cNoSection);
			mLine = 1;
			mFile = 1;
			mIsStmt = isStmt;
		}

		public static void DumpHeader(OutStream stream, int indent)
		{
			stream.Indent(indent).Write("Address            Line   Column File   ISA Discriminator OpIndex Flags\n");
			stream.Indent(indent).Write("------------------ ------ ------ ------ --- ------------- ------- -------------\n");
		}

		public void Dump(OutStream stream)
		{
			stream.Hex(mAddress.mAddress, 18).Write(' ').DecRight(mLine, 6).Write(' ').DecRight(mColumn, 6).Write(' ').DecRight(mFile, 6);
			stream.Write(' ').DecRight(mIsa, 3).Write(' ').DecRight(mDiscriminator, 13).Write(' ').DecRight(mOpIndex, 7).Write(' ');
			if (mIsStmt)
				stream.Write(" is_stmt");
			if (mBasicBlock)
				stream.Write(" basic_block");
			if (mPrologueEnd)
				stream.Write(" prologue_end");
			if (mEpilogueBegin)
				stream.Write(" epilogue_begin");
			if (mEndSequence)
				stream.Write(" end_sequence");
			stream.Write('\n');
		}
	}

	/// Rows whose addresses only grow.
	public struct Sequence
	{
		public uint64 mLow, mHigh, mSection;
		public uint32 mFirstRow, mLastRow;
		public bool mIsEmpty;
		public uint64 mStmtSeqOffset;

		public this(uint64 stmtSeqOffset)
		{
			this = default;
			mSection = SectionedAddress.cNoSection;
			mIsEmpty = true;
			mStmtSeqOffset = stmtSeqOffset;
		}

		public bool Contains(SectionedAddress address) => (mSection == address.mSection) && (mLow <= address.mAddress) && (address.mAddress < mHigh);
	}

	public const uint32 cUnknownRow = uint32.MaxValue;

	public Prologue mPrologue = new .() ~ delete _;
	public List<Row> mRows = new .() ~ delete _;
	public List<Sequence> mSequences = new .() ~ delete _;

	/// The registers of the machine that the program runs on.
	struct State
	{
		readonly DWARFLineTable mTable;
		readonly DWARFContext mContext;
		readonly DWARFContext.Handler mOnError;
		readonly uint64 mTableOffset;
		public Row mRow;
		public Sequence mSequence;
		bool mHasReportedAdvance, mHasReportedRange;

		public this(DWARFLineTable table, DWARFContext context, uint64 tableOffset, DWARFContext.Handler onError)
		{
			mTable = table;
			mContext = context;
			mOnError = onError;
			mTableOffset = tableOffset;
			mRow = .(false);
			mSequence = .(uint64.MaxValue);
			mHasReportedAdvance = false;
			mHasReportedRange = false;
		}

		public void Reset(uint64 offset) mut
		{
			mRow = .(mTable.mPrologue.mDefaultIsStmt != 0);
			mSequence = .(offset);
		}

		public void Append() mut
		{
			let number = (uint32)mTable.mRows.Count;
			if (mSequence.mIsEmpty)
			{
				mSequence.mIsEmpty = false;
				mSequence.mLow = mRow.mAddress.mAddress;
				mSequence.mFirstRow = number;
			}
			mTable.mRows.Add(mRow);
			if (mRow.mEndSequence)
			{
				mSequence.mHigh = mRow.mAddress.mAddress;
				mSequence.mLastRow = number + 1;
				mSequence.mSection = mRow.mAddress.mSection;
				if (mSequence.mLow < mSequence.mHigh)
					mTable.mSequences.Add(mSequence);
				mSequence = .(uint64.MaxValue);
			}
			mRow.mDiscriminator = 0;
			mRow.mBasicBlock = false;
			mRow.mPrologueEnd = false;
			mRow.mEpilogueBegin = false;
		}

		void Report(uint8 opcode, uint64 offset, StringView rest)
		{
			let name = (opcode < mTable.mPrologue.mOpcodeBase) ? Dwarf.Name(DwarfNames.cLineStandard, opcode) : "special";
			mOnError(mContext.Text("line table program at offset 0x{0:x8} contains a {1} opcode at offset 0x{2:x8}, but the prologue {3}", mTableOffset, name, offset, rest));
		}

		public (uint64 address, int16 opIndex) Advance(uint64 count, uint8 opcode, uint64 offset) mut
		{
			let prologue = mTable.mPrologue;
			if (!mHasReportedAdvance)
			{
				if ((prologue.Version >= 4) && (prologue.mMaxOpsPerInst == 0))
					Report(opcode, offset, "maximum_operations_per_instruction value is 0, which is invalid. Assuming a value of 1 instead");
				if (prologue.mMaxOpsPerInst > 1)
					Report(opcode, offset, scope String()..AppendF("maximum_operations_per_instruction value is {}, which is experimentally supported, so line number information may be incorrect",
						(uint32)prologue.mMaxOpsPerInst));
				if (prologue.mMinInstLength == 0)
					Report(opcode, offset, "minimum_instruction_length value is 0, which prevents any address advancing");
				mHasReportedAdvance = true;
			}
			let opsPerInst = (uint64)Math.Max(prologue.mMaxOpsPerInst, 1);
			let operations = mRow.mOpIndex &+ count;
			let advance = (operations / opsPerInst) &* prologue.mMinInstLength;
			mRow.mAddress.mAddress &+= advance;
			let previous = mRow.mOpIndex;
			mRow.mOpIndex = (.)(operations % opsPerInst);
			return (advance, (int16)mRow.mOpIndex - (int16)previous);
		}

		public (uint64 address, int16 opIndex, uint8 adjusted) AdvanceForOpcode(uint8 opcode, uint64 offset) mut
		{
			let prologue = mTable.mPrologue;
			if (!mHasReportedRange && (prologue.mLineRange == 0))
			{
				Report(opcode, offset, "line_range value is 0. The address and line will not be adjusted");
				mHasReportedRange = true;
			}
			let adjusted = ((opcode == Dwarf.DW_LNS_const_add_pc) ? (uint8)255 : opcode) &- prologue.mOpcodeBase;
			let advance = Advance((prologue.mLineRange != 0) ? (uint64)(adjusted / prologue.mLineRange) : 0, opcode, offset);
			return (advance.address, advance.opIndex, adjusted);
		}

		public (uint64 address, int32 line, int16 opIndex) Special(uint8 opcode, uint64 offset) mut
		{
			let advance = AdvanceForOpcode(opcode, offset);
			let prologue = mTable.mPrologue;
			let line = (prologue.mLineRange != 0) ? (int32)prologue.mLineBase + (int32)(advance.adjusted % prologue.mLineRange) : 0;
			mRow.mLine &+= (uint32)line;
			return (advance.address, line, advance.opIndex);
		}
	}

	/// Runs the program of a table. What it does is written to the stream if there is one.
	public Result<void, StringView> Parse(DWARFContext context, DWARFUnit unit, DWARFDataExtractor data, ref uint64 offset, DWARFContext.Handler onError, OutStream stream = null, bool isVerbose = false)
	{
		let start = offset;
		let result = mPrologue.Parse(context, unit, data, ref offset, onError);
		if (stream != null)
		{
			var options = DIDumpOptions();
			options.mVerbose = isVerbose;
			mPrologue.Dump(stream, options);
		}
		if (result case .Err)
		{
			if (stream != null)
				stream.Write('\n');
			return result;
		}
		var length = mPrologue.mTotalLength + (.)mPrologue.mParams.LengthFieldSize;
		if (!data.IsValidRange(start, length))
		{
			let available = data.Size - start;
			onError(context.Text("line table program with offset 0x{0:x8} has length 0x{1:x8} but only 0x{2:x8} bytes are available", start, length, available));
			length = available;
		}
		let end = start + length;
		var table = DWARFDataExtractor(data, end);
		if (table.mAddressSize == 0)
			table.mAddressSize = mPrologue.mParams.mAddrSize;

		var state = State(this, context, start, onError);
		offset = start &+ mPrologue.Length;
		if ((stream != null) && (offset < end))
		{
			stream.Write('\n');
			Row.DumpHeader(stream, isVerbose ? 12 : 0);
		}
		state.Reset(offset);
		bool isDead = false;
		mixin EmitRow()
		{
			if (!isDead)
			{
				if (isVerbose)
					stream.Write('\n').Indent(12);
				if (stream != null)
					state.mRow.Dump(stream);
				state.Append();
			}
		}

		while (offset < end)
		{
			var c = DataExtractor.Cursor(offset);
			let opcodeOffset = offset;
			let rowCount = mRows.Count;
			let opcode = table.U8(ref c);
			if (isVerbose)
				stream.Hex(offset, 10).Write(": ").HexDigits(opcode, 2).Write(' ');
			if (opcode == 0)
			{
				let size = table.ULEB128(ref c);
				let extendedOffset = c.mOffset;
				if (size == 0)
				{
					if (isVerbose)
						stream.Write(c.HasFailed ? "\n" : "Badly formed extended line op (length 0)\n");
					if (c.HasFailed)
						onError(context.Text("{}", c.mError));
					offset = c.mOffset;
					continue;
				}
				let subOpcode = table.U8(ref c);
				let operandOffset = c.mOffset;
				if (isVerbose)
					stream.Write(Dwarf.Name(DwarfNames.cLineExtended, subOpcode));
				switch (subOpcode)
				{
				case Dwarf.DW_LNE_end_sequence:
					state.mRow.mEndSequence = true;
					EmitRow!();
					state.Reset(c.mOffset);
				case Dwarf.DW_LNE_set_address:
					let usualSize = table.mAddressSize;
					let addressSize = size - 1;
					if ((usualSize != addressSize) && (usualSize != 0))
						onError(context.Text("mismatching address size at offset 0x{0:x8} expected 0x{1:x2} found 0x{2:x2}", extendedOffset, usualSize, addressSize));
					if ((addressSize != 1) && (addressSize != 2) && (addressSize != 4) && (addressSize != 8))
					{
						onError(context.Text("address size 0x{0:x2} of DW_LNE_set_address opcode at offset 0x{1:x8} is unsupported", addressSize, extendedOffset));
						table.Skip(ref c, addressSize);
					}
					else
					{
						state.mRow.mAddress.mAddress = table.Relocated(ref c, (.)addressSize, out state.mRow.mAddress.mSection);
						state.mRow.mOpIndex = 0;
						isDead = state.mRow.mAddress.mAddress == Dwarf.Tombstone((.)addressSize);
						if (usualSize == 0)
							table.mAddressSize = (.)addressSize;
					}
					if (isVerbose && !c.HasFailed)
					{
						stream.Write(" (");
						DWARFFormValue.DumpAddress(stream, (.)Math.Min(addressSize, 64), state.mRow.mAddress.mAddress);
						stream.Write(')');
					}
				case Dwarf.DW_LNE_define_file:
					let name = table.CStr(ref c);
					var file = FileEntry();
					file.mName = DWARFFormValue(name);
					file.mDirectory = table.ULEB128(ref c);
					file.mModTime = table.ULEB128(ref c);
					file.mLength = table.ULEB128(ref c);
					mPrologue.mFiles.Add(file);
					if (isVerbose && !c.HasFailed)
						stream.Write(" (").Write(name).Write(", dir=").Dec(file.mDirectory).Write(", mod_time=(").Hex(file.mModTime, 18).Write("), length=").Dec(file.mLength).Write(')');
				case Dwarf.DW_LNE_set_discriminator:
					state.mRow.mDiscriminator = (.)table.ULEB128(ref c);
					if (isVerbose && !c.HasFailed)
						stream.Write(" (").Dec(state.mRow.mDiscriminator).Write(')');
				default:
					if (isVerbose && !c.HasFailed)
						stream.Write("Unrecognized extended op ").Hex(subOpcode, 4).Write(" length ").HexDigits(size);
					table.Skip(ref c, size - 1);
				}
				let next = extendedOffset &+ size;
				if (!c.HasFailed && (c.mOffset != next))
					onError(context.Text("unexpected line op length at offset 0x{0:x8} expected 0x{1:x2} found 0x{2:x2}", extendedOffset, size, c.mOffset - extendedOffset));
				if (isVerbose && c.HasFailed && (operandOffset < table.Size))
				{
					stream.Write(" (<parsing error>");
					for (var at = operandOffset; at < table.Size; at++)
						stream.Write(' ').HexDigits(table.mData[(int)at], 2);
					stream.Write(')');
				}
				// The upstream code can go back here, and then it does not end.
				offset = (next < extendedOffset) ? end : next;
			}
			else if (opcode < mPrologue.mOpcodeBase)
			{
				if (isVerbose)
					stream.Write(Dwarf.Name(DwarfNames.cLineStandard, opcode));
				switch (opcode)
				{
				case Dwarf.DW_LNS_copy: EmitRow!();
				case Dwarf.DW_LNS_advance_pc:
					let count = table.ULEB128(ref c);
					if (c.HasFailed)
						break;
					let advance = state.Advance(count, opcode, opcodeOffset);
					if (isVerbose)
						stream.Write(" (addr += ").Dec(advance.address).Write(", op-index += ").SDec(advance.opIndex).Write(')');
				case Dwarf.DW_LNS_advance_line:
					let delta = table.SLEB128(ref c);
					if (c.HasFailed)
						break;
					state.mRow.mLine &+= (uint32)delta;
					if (isVerbose)
						stream.Write(" (").Dec(state.mRow.mLine).Write(')');
				case Dwarf.DW_LNS_set_file, Dwarf.DW_LNS_set_column, Dwarf.DW_LNS_set_isa:
					var value = table.ULEB128(ref c);
					if (c.HasFailed)
						break;
					if (opcode == Dwarf.DW_LNS_set_file)
						value = state.mRow.mFile = (.)value;
					else if (opcode == Dwarf.DW_LNS_set_column)
						value = state.mRow.mColumn = (.)value;
					else
						value = state.mRow.mIsa = (.)value;
					if (isVerbose)
						stream.Write(" (").Dec(value).Write(')');
				case Dwarf.DW_LNS_negate_stmt: state.mRow.mIsStmt = !state.mRow.mIsStmt;
				case Dwarf.DW_LNS_set_basic_block: state.mRow.mBasicBlock = true;
				case Dwarf.DW_LNS_const_add_pc:
					let advance = state.AdvanceForOpcode(opcode, opcodeOffset);
					if (isVerbose)
						stream.Write(" (addr += ").Hex(advance.address, 18).Write(", op-index += ").Dec((uint32)(int32)advance.opIndex).Write(')');
				case Dwarf.DW_LNS_fixed_advance_pc:
					let advance = (uint16)table.Relocated(ref c, 2);
					if (c.HasFailed)
						break;
					state.mRow.mAddress.mAddress &+= advance;
					state.mRow.mOpIndex = 0;
					if (isVerbose)
						stream.Write(" (addr += ").Hex(advance, 6).Write(", op-index = 0)");
				case Dwarf.DW_LNS_set_prologue_end: state.mRow.mPrologueEnd = true;
				case Dwarf.DW_LNS_set_epilogue_begin: state.mRow.mEpilogueBegin = true;
				default:
					if (isVerbose)
						stream.Write("Unrecognized standard opcode");
					let count = (opcode <= mPrologue.mOpcodeLengths.Count) ? mPrologue.mOpcodeLengths[opcode - 1] : 0;
					bool isFirst = true;
					for (int i < count)
					{
						let value = table.ULEB128(ref c);
						if (c.HasFailed)
							break;
						if (isVerbose)
							stream.Write(isFirst ? " (operands: " : ", ").Hex(value, 18);
						isFirst = false;
					}
					if (isVerbose && !isFirst)
						stream.Write(')');
				}
				offset = c.mOffset;
			}
			else
			{
				let delta = state.Special(opcode, opcodeOffset);
				if (isVerbose)
					stream.Write("address += ").Dec(delta.address).Write(",  line += ").SDec(delta.line).Write(",  op-index += ").SDec(delta.opIndex);
				EmitRow!();
				offset = c.mOffset;
			}
			if (isVerbose && (mRows.Count == rowCount))
				stream.Write('\n');
			if (c.HasFailed)
			{
				if (opcode != 0)
				{
					if (isVerbose)
						stream.Write('\n');
					return .Err(context.Text("{}", c.mError));
				}
				onError(context.Text("{}", c.mError));
			}
		}
		if (!state.mSequence.mIsEmpty)
			onError(context.Text("last sequence in debug line table at offset 0x{0:x8} is not terminated", start));
		StableSort.Sort(mSequences, scope (a, b) => (a.mSection != b.mSection) ? (a.mSection <=> b.mSection) : (a.mHigh <=> b.mHigh));
		if (stream != null)
			stream.Write('\n');
		return .Ok;
	}

	uint32 LookupInSection(SectionedAddress address, bool* isApproximate)
	{
		int low = 0;
		int high = mSequences.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			let sequence = mSequences[middle];
			let isAfter = (sequence.mSection != address.mSection) ? (sequence.mSection > address.mSection) : (sequence.mHigh > address.mAddress);
			if (isAfter)
				high = middle;
			else
				low = middle + 1;
		}
		if ((low == mSequences.Count) || !mSequences[low].Contains(address))
			return cUnknownRow;
		let sequence = mSequences[low];
		// The last row before the address, not counting the one that ends the sequence.
		int first = sequence.mFirstRow + 1;
		int last = sequence.mLastRow - 1;
		while (first < last)
		{
			let middle = (first + last) / 2;
			let row = mRows[middle].mAddress;
			let isAfter = (row.mSection != address.mSection) ? (row.mSection > address.mSection) : (row.mAddress > address.mAddress);
			if (isAfter)
				last = middle;
			else
				first = middle + 1;
		}
		let index = (uint32)(first - 1);
		if (isApproximate == null)
			return index;
		for (int i = index; i >= sequence.mFirstRow; i--)
		{
			if (mRows[i].mLine != 0)
				return (.)i;
			*isApproximate = true;
		}
		*isApproximate = false;
		return index;
	}

	/// The row that an address belongs to. With isApproximate rows without a line are passed over.
	public uint32 LookupAddress(SectionedAddress address, bool* isApproximate = null)
	{
		let result = LookupInSection(address, isApproximate);
		if ((result != cUnknownRow) || (address.mSection == SectionedAddress.cNoSection))
			return result;
		return LookupInSection(.(address.mAddress, SectionedAddress.cNoSection), isApproximate);
	}

	public bool FileLineInfo(SectionedAddress address, bool canApproximate, StringView compilationDir, FileLineInfoKind kind, DILineInfo info)
	{
		let index = LookupAddress(address, canApproximate ? &info.mIsApproximateLine : null);
		if (index == cUnknownRow)
			return false;
		let row = mRows[index];
		if (!mPrologue.FileNameByIndex(row.mFile, compilationDir, kind, info.mFileName))
			return false;
		info.mLine = row.mLine;
		info.mColumn = row.mColumn;
		info.mDiscriminator = row.mDiscriminator;
		info.mSource = DWARFFormValue.ToString(mPrologue.File(row.mFile).mSource);
		return true;
	}
}

/// Goes through all tables of a section.
class DWARFLineSectionParser
{
	readonly DWARFContext mContext;
	DWARFDataExtractor mData;
	Dictionary<uint64, DWARFUnit> mUnits = new .() ~ delete _;
	public uint64 mOffset;
	public bool mIsDone;

	public this(DWARFContext context, DWARFDataExtractor data, Span<DWARFUnit> units)
	{
		mContext = context;
		mData = data;
		for (let unit in units)
		{
			let root = unit.Root();
			let offset = root.IsValid ? DWARFFormValue.ToSectionOffset(root.Find(Dwarf.DW_AT_stmt_list)) : null;
			if (offset != null)
				mUnits.TryAdd(offset.Value, unit);
		}
		mIsDone = data.Size == 0;
	}

	DWARFUnit Prepare()
	{
		let unit = mUnits.TryGetValue(mOffset, let known) ? known : null;
		mData.mAddressSize = (unit != null) ? unit.AddressSize : 0;
		return unit;
	}

	/// The caller owns the table.
	public DWARFLineTable Next(DWARFContext.Handler onError, DWARFContext.Handler onFatal, OutStream stream = null, bool isVerbose = false)
	{
		let unit = Prepare();
		let start = mOffset;
		let table = new DWARFLineTable();
		if (table.Parse(mContext, unit, mData, ref mOffset, onError, stream, isVerbose) case .Err(let error))
			onFatal(error);
		MoveToNext(start, table.mPrologue);
		return table;
	}

	public void Skip(DWARFContext.Handler onError, DWARFContext.Handler onFatal)
	{
		let unit = Prepare();
		let start = mOffset;
		let prologue = scope DWARFLineTable.Prologue();
		if (prologue.Parse(mContext, unit, mData, ref mOffset, onError) case .Err(let error))
			onFatal(error);
		MoveToNext(start, prologue);
	}

	bool HasValidVersion(uint64 offset)
	{
		var c = DataExtractor.Cursor(offset);
		let length = mData.InitialLength(ref c, ?);
		let version = DWARFDataExtractor(mData, c.mOffset &+ length).U16(ref c);
		return !c.HasFailed && DWARFLineTable.Prologue.IsVersionSupported(version);
	}

	void MoveToNext(uint64 start, DWARFLineTable.Prologue prologue)
	{
		mOffset = start &+ prologue.mTotalLength &+ (.)prologue.mParams.LengthFieldSize;
		// Lengths that wrap around would never end.
		mIsDone = (prologue.mTotalLength == 0) || !mData.IsValidOffset(mOffset) || (mOffset <= start);
		if (mIsDone || HasValidVersion(mOffset))
			return;
		// Some tables are aligned.
		for (let align in uint64[2](4, 8))
		{
			let aligned = (mOffset + align - 1) & ~(align - 1);
			if (!mData.IsValidOffset(aligned))
			{
				mIsDone = true;
				return;
			}
			if (HasValidVersion(aligned))
			{
				mOffset = aligned;
				return;
			}
		}
	}
}
