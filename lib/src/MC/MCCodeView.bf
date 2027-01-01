// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCCodeView.cpp
using System;
using System.Collections;

namespace BeefLLVM.MC;

/// A row of the line table of a function.
struct MCCVLoc
{
	public MCSymbol mLabel;
	public uint32 mFunctionID;
	public uint32 mFile;
	public uint32 mLine;
	public uint32 mColumn;
	public bool mPrologueEnd;
	public bool mIsStmt;
}

/// A part of a function.
struct MCCVRange
{
	public MCSymbol mBegin;
	public MCSymbol mEnd;
}

/// A function, or a copy of one that was inlined.
class MCCVFunctionInfo
{
	public struct Place
	{
		public uint32 mFile;
		public uint32 mLine;
		public uint32 mColumn;
	}

	/// Of an inlined copy: the function around it.
	public uint32? mParent;
	public Place mInlinedAt;
	/// The section of all its .cv_loc directives.
	public MCSection mSection;
	/// Where this function has the copies that are inlined in it, directly or not.
	public Dictionary<uint32, Place> mInlinedAtMap = new .() ~ delete _;
}

/// The part of a fragment whose contents depend on the distances of labels.
class MCCVFragment
{
	public MCCVFunctionInfo.Place mStart;
	public uint32 mFunctionID;
	public MCSymbol mFunctionBegin, mFunctionEnd;

	public List<MCCVRange> mRanges ~ delete _;
	public List<uint8> mPrefix ~ delete _;

	public List<uint8> mContents = new .() ~ delete _;
	public List<MCFixup> mFixups = new .() ~ delete _;
}

/// Files, strings and lines for CodeView, the debug information of Microsoft.
class CodeViewContext
{
	class File
	{
		public uint32 mStringOffset;
		/// The offset in the table of checksums, or null if there is no such file.
		public MCSymbol mChecksumOffset;
		public List<uint8> mChecksum = new .() ~ delete _;
		public uint8 mChecksumKind;
	}

	// Kinds of subsections of .debug$S
	public const uint32 cLines = 0xf2;
	public const uint32 cStringTable = 0xf3;
	public const uint32 cFileChecksums = 0xf4;
	public const uint32 cFrameData = 0xf5;

	// Opcodes of the lines of inlined functions
	const uint32 cChangeCodeOffset = 3;
	const uint32 cChangeCodeLength = 4;
	const uint32 cChangeFile = 5;
	const uint32 cChangeLineOffset = 6;
	const uint32 cChangeCodeOffsetAndLineOffset = 11;

	const int cMaxRecordLength = 0xff00;
	const uint32 cMaxDefRange = 0xf000;
	const uint16 cLinesHaveColumns = 1;
	const uint32 cStatementFlag = 0x80000000;

	readonly MCContext mContext;
	List<File> mFiles = new .() ~ DeleteContainerAndItems!(_);
	/// By their numbers; null for those that are not in use.
	List<MCCVFunctionInfo> mFunctions = new .() ~ DeleteContainerAndItems!(_);
	List<MCCVLoc> mLines = new .() ~ delete _;
	/// Where mLines has the first row of each function, and where the last one ends
	Dictionary<uint32, (int begin, int end)> mLineExtents = new .() ~ delete _;
	Dictionary<String, uint32> mStringOffsets = new .() ~ DeleteDictionaryAndKeys!(_);
	/// The strings with their ends. Offset 0 is the empty one.
	List<uint8> mStrings = new .() ~ delete _;
	bool mHasStringTable;
	bool mHasChecksumOffsets;

	public this(MCContext context)
	{
		mContext = context;
		AddString("");
	}

	public bool IsValidFile(int64 number) => (number >= 1) && (number <= mFiles.Count) && (mFiles[(int)number - 1].mChecksumOffset != null);

	/// Returns false if the number is in use.
	public bool AddFile(uint32 number, StringView name, Span<uint8> checksum, uint8 checksumKind)
	{
		AddString(name);
		while (mFiles.Count < number)
			mFiles.Add(new .());
		let file = mFiles[number - 1];
		if (file.mChecksumOffset != null)
			return false;
		file.mStringOffset = AddString(name.IsEmpty ? "<stdin>" : name);
		file.mChecksumOffset = mContext.CreateTempSymbol("checksum_offset", false);
		file.mChecksum.AddRange(checksum);
		file.mChecksumKind = checksumKind;
		return true;
	}

	/// Null if there is no such function.
	public MCCVFunctionInfo GetFunction(uint32 number) => (number < mFunctions.Count) ? mFunctions[number] : null;

	MCCVFunctionInfo AddFunction(uint32 number)
	{
		while (mFunctions.Count <= number)
			mFunctions.Add(null);
		if (mFunctions[number] != null)
			return null;
		return mFunctions[number] = new .();
	}

	/// Returns false if the number is in use.
	public bool RecordFunction(uint32 number) => AddFunction(number) != null;

	public bool RecordInlinedCallSite(uint32 number, uint32 parent, MCCVFunctionInfo.Place inlinedAt)
	{
		var info = AddFunction(number);
		if (info == null)
			return false;
		info.mParent = parent;
		info.mInlinedAt = inlinedAt;
		while (info.mParent != null)
		{
			let place = info.mInlinedAt;
			info = GetFunction(info.mParent.Value);
			info.mInlinedAtMap[number] = place;
		}
		return true;
	}

	public void RecordLoc(MCCVLoc loc)
	{
		let end = mLines.Count + 1;
		if (mLineExtents.TryAdd(loc.mFunctionID, ?, let extent))
			*extent = (end - 1, end);
		else
			extent.end = end;
		mLines.Add(loc);
	}

	/// The offset of text in the table of strings.
	public uint32 AddString(StringView text)
	{
		if (mStringOffsets.TryGetAlt(text, ?, let known))
			return known;
		let offset = (uint32)mStrings.Count;
		mStringOffsets[new .(text)] = offset;
		mStrings.AddRange(Span<uint8>((.)text.Ptr, text.Length));
		mStrings.Add(0);
		return offset;
	}

	public void EmitStringTable(MCObjectStreamer streamer)
	{
		let begin = mContext.CreateTempSymbol("strtab_begin", false);
		let end = mContext.CreateTempSymbol("strtab_end", false);
		streamer.EmitInt32(cStringTable);
		streamer.EmitAbsoluteSymbolDiff(end, begin, 4);
		streamer.EmitLabel(begin);
		// If there are several tables, the others are empty. This one also gets the strings that come later.
		if (!mHasStringTable)
		{
			streamer.NewFragment();
			let fragment = streamer.CurrentFragment;
			fragment.mKind = .CodeViewStrings;
			fragment.mStrings = mStrings;
			streamer.NewFragment();
			mHasStringTable = true;
		}
		streamer.EmitValueToAlignment(4);
		streamer.EmitLabel(end);
	}

	public void EmitFileChecksums(MCObjectStreamer streamer)
	{
		// The linker of Microsoft rejects empty tables.
		if (mFiles.IsEmpty)
			return;
		let begin = mContext.CreateTempSymbol("filechecksums_begin", false);
		let end = mContext.CreateTempSymbol("filechecksums_end", false);
		streamer.EmitInt32(cFileChecksums);
		streamer.EmitAbsoluteSymbolDiff(end, begin, 4);
		streamer.EmitLabel(begin);
		int64 offset = 0;
		for (let file in mFiles)
		{
			if (file.mChecksumOffset == null)
				Runtime.FatalError(scope $"the CodeView file {@file.Index + 1} has no name");
			streamer.EmitAssignment(file.mChecksumOffset, MCConstantExpr.Create(offset, mContext));
			streamer.EmitInt32(file.mStringOffset);
			if (file.mChecksumKind == 0)
			{
				offset += 8;
				streamer.EmitInt32(0);
				continue;
			}
			offset = (offset + 6 + file.mChecksum.Count + 3) & ~3;
			streamer.EmitInt8((.)file.mChecksum.Count);
			streamer.EmitInt8(file.mChecksumKind);
			streamer.EmitBytes((Span<uint8>)file.mChecksum);
			streamer.EmitValueToAlignment(4);
		}
		streamer.EmitLabel(end);
		mHasChecksumOffsets = true;
	}

	/// Emits the offset of a file in the table of checksums, which may not be known yet.
	public void EmitFileChecksumOffset(MCObjectStreamer streamer, uint32 number)
	{
		if (!IsValidFile(number))
			Runtime.FatalError(scope $"there is no CodeView file {number}");
		streamer.EmitSymbolValue(mFiles[number - 1].mChecksumOffset, 4);
	}

	/// The rows between which those of a function and of what is inlined in it are. Empty if there are none.
	(int begin, int end) GetLineExtent(uint32 number)
	{
		var (begin, end) = (int.MaxValue, 0);
		void Add(uint32 id)
		{
			if (!mLineExtents.TryGetValue(id, let extent))
				return;
			begin = Math.Min(begin, extent.begin);
			end = Math.Max(end, extent.end);
		}
		Add(number);
		if (let info = GetFunction(number))
		{
			for (let inlined in info.mInlinedAtMap.Keys)
				Add(inlined);
		}
		return (begin, end);
	}

	/// The rows of a function, with one at the place of the call for what is inlined in it.
	void GetFunctionLines(uint32 number, List<MCCVLoc> lines)
	{
		let (begin, end) = GetLineExtent(number);
		let info = GetFunction(number);
		for (int i = begin; i < end; i++)
		{
			var loc = mLines[i];
			if (loc.mFunctionID == number)
			{
				lines.Add(loc);
				continue;
			}
			if (!info.mInlinedAtMap.TryGetValue(loc.mFunctionID, let place))
				continue;
			// A large function has many rows, but one is enough here.
			if (!lines.IsEmpty && (lines.Back.mFile == place.mFile) && (lines.Back.mLine == place.mLine) && (lines.Back.mColumn == place.mColumn))
				continue;
			lines.Add(.()
				{
					mLabel = loc.mLabel, mFunctionID = number, mFile = place.mFile, mLine = place.mLine, mColumn = place.mColumn
				});
		}
	}

	public void EmitLineTable(MCObjectStreamer streamer, uint32 number, MCSymbol functionBegin, MCSymbol functionEnd)
	{
		let begin = mContext.CreateTempSymbol("linetable_begin", false);
		let end = mContext.CreateTempSymbol("linetable_end", false);
		streamer.EmitInt32(cLines);
		streamer.EmitAbsoluteSymbolDiff(end, begin, 4);
		streamer.EmitLabel(begin);
		streamer.EmitCOFFSecRel32(functionBegin, 0);
		streamer.EmitCOFFSectionIndex(functionBegin);

		let lines = scope List<MCCVLoc>();
		GetFunctionLines(number, lines);
		var hasColumns = false;
		for (let loc in lines)
			hasColumns |= loc.mColumn != 0;
		streamer.EmitInt16(hasColumns ? cLinesHaveColumns : 0);
		streamer.EmitAbsoluteSymbolDiff(functionEnd, functionBegin, 4);

		// Each run of rows with the same file has a header.
		int first = 0;
		while (first < lines.Count)
		{
			let file = lines[first].mFile;
			int last = first;
			while ((last < lines.Count) && (lines[last].mFile == file))
				last++;
			let count = (uint32)(last - first);
			streamer.EmitCVFileChecksumOffsetDirective(file);
			streamer.EmitInt32(count);
			streamer.EmitInt32(12 + (hasColumns ? 12 : 8) * count);
			for (int i = first; i < last; i++)
			{
				streamer.EmitAbsoluteSymbolDiff(lines[i].mLabel, functionBegin, 4);
				streamer.EmitInt32(lines[i].mLine | (lines[i].mIsStmt ? cStatementFlag : 0));
			}
			for (int i = first; hasColumns && (i < last); i++)
			{
				streamer.EmitInt16((.)lines[i].mColumn);
				streamer.EmitInt16(0);
			}
			first = last;
		}
		streamer.EmitLabel(end);
	}

	// What depends on the layout

	MCCVFragment AddFragment(MCObjectStreamer streamer, MCFragment.Kind kind)
	{
		let fragment = streamer.CurrentFragment;
		fragment.mKind = kind;
		fragment.mCodeView = mContext.mCVFragments.Add(.. new .());
		streamer.NewFragment();
		return fragment.mCodeView;
	}

	/// Emits the annotations with the lines of an inlined function.
	public void EmitInlineLineTable(MCObjectStreamer streamer, uint32 number, uint32 file, uint32 line, MCSymbol functionBegin, MCSymbol functionEnd)
	{
		let fragment = AddFragment(streamer, .CodeViewLines);
		fragment.mFunctionID = number;
		fragment.mStart = .() { mFile = file, mLine = line };
		fragment.mFunctionBegin = functionBegin;
		fragment.mFunctionEnd = functionEnd;
	}

	/// Emits records that start with prefix, for the ranges in which a variable is at some place.
	public void EmitDefRange(MCObjectStreamer streamer, Span<MCCVRange> ranges, Span<uint8> prefix)
	{
		let fragment = AddFragment(streamer, .CodeViewRange);
		fragment.mRanges = new .();
		fragment.mRanges.AddRange(ranges);
		fragment.mPrefix = new .();
		fragment.mPrefix.AddRange(prefix);
	}

	static void Compress(uint32 value, List<uint8> bytes)
	{
		if (value < 1 << 7)
			bytes.Add((.)value);
		else if (value < 1 << 14)
		{
			bytes.Add((.)((value >> 8) | 0x80));
			bytes.Add((.)value);
		}
		else if (value < 1 << 29)
		{
			bytes.Add((.)((value >> 24) | 0xc0));
			bytes.Add((.)(value >> 16));
			bytes.Add((.)(value >> 8));
			bytes.Add((.)value);
		}
		// There is no way to write larger ones, and upstream leaves them out.
	}

	static uint32 EncodeSigned(int32 value)
	{
		// The sign goes to the lowest bit.
		if (value >= 0)
			return (uint32)value * 2;
		let magnitude = (uint32)(-(int64)value);
		return magnitude * 2 + 1;
	}

	static uint32 GetDistance(MCAssembler assembler, MCSymbol begin, MCSymbol end)
	{
		if (!MCBinaryExpr.CreateSub(end, begin, assembler.mContext).EvaluateKnownAbsolute(let distance, assembler))
			Runtime.FatalError("the distance of two labels for CodeView is not known");
		if ((distance < 0) || (distance >= uint32.MaxValue))
			Runtime.FatalError(scope $"the distance {distance} of two labels for CodeView is out of range");
		return (.)distance;
	}

	public void EncodeInlineLineTable(MCAssembler assembler, MCCVFragment fragment)
	{
		let (begin, end) = GetLineExtent(fragment.mFunctionID);
		if (begin >= end)
			return;
		let section = mLines[begin].mLabel.Section;
		for (int i = begin; i < end; i++)
		{
			if (mLines[i].mLabel.Section != section)
				Runtime.FatalError(scope $".cv_loc {mLines[i].mFunctionID} {mLines[i].mFile} {mLines[i].mLine} {mLines[i].mColumn} is in the wrong section");
		}

		let bytes = fragment.mContents;
		bytes.Clear();
		var isOpen = false;
		var lastLabel = fragment.mFunctionBegin;
		var last = fragment.mStart;
		let info = GetFunction(fragment.mFunctionID);
		for (int i = begin; i < end; i++)
		{
			// The record with this may not become too large; it starts with 12 bytes and ends with an annotation.
			if (bytes.Count >= cMaxRecordLength - 12 - 8)
				break;
			let loc = mLines[i];
			MCCVFunctionInfo.Place current;
			if (loc.mFunctionID == fragment.mFunctionID)
				current = .() { mFile = loc.mFile, mLine = loc.mLine };
			else if (!info.mInlinedAtMap.TryGetValue(loc.mFunctionID, out current))
			{
				// Code of something else ends the range.
				if (isOpen)
				{
					Compress(cChangeCodeLength, bytes);
					Compress(GetDistance(assembler, lastLabel, loc.mLabel), bytes);
					lastLabel = loc.mLabel;
				}
				isOpen = false;
				continue;
			}
			// The table has no columns.
			if (isOpen && (current.mFile == last.mFile) && (current.mLine == last.mLine))
				continue;
			isOpen = true;
			if (current.mFile != last.mFile)
			{
				Compress(cChangeFile, bytes);
				Compress((.)((MCConstantExpr)mFiles[current.mFile - 1].mChecksumOffset.mValue).mValue, bytes);
			}
			let lineDelta = (int32)(current.mLine &- last.mLine);
			let encodedLine = EncodeSigned(lineDelta);
			let codeDelta = GetDistance(assembler, lastLabel, loc.mLabel);
			if ((encodedLine < 8) && (codeDelta <= 0xf))
			{
				Compress(cChangeCodeOffsetAndLineOffset, bytes);
				Compress((encodedLine << 4) | codeDelta, bytes);
			}
			else
			{
				if (lineDelta != 0)
				{
					Compress(cChangeLineOffset, bytes);
					Compress(encodedLine, bytes);
				}
				Compress(cChangeCodeOffset, bytes);
				Compress(codeDelta, bytes);
			}
			lastLabel = loc.mLabel;
			last = current;
		}

		var length = GetDistance(assembler, lastLabel, fragment.mFunctionEnd);
		if ((end < mLines.Count) && (mLines[end].mLabel.Section == lastLabel.Section))
			length = Math.Min(length, GetDistance(assembler, lastLabel, mLines[end].mLabel));
		Compress(cChangeCodeLength, bytes);
		Compress(length, bytes);
	}

	public void EncodeDefRange(MCAssembler assembler, MCFragment owner)
	{
		let fragment = owner.mCodeView;
		let bytes = fragment.mContents;
		let ranges = fragment.mRanges;
		bytes.Clear();
		fragment.mFixups.Clear();
		void Write16(int value)
		{
			bytes.Add((.)value);
			bytes.Add((.)(value >> 8));
		}
		uint32 GetGap(int i) => (i == 0) ? 0 : GetDistance(assembler, ranges[i - 1].mEnd, ranges[i].mBegin);
		uint32 GetSize(int i) => GetDistance(assembler, ranges[i].mBegin, ranges[i].mEnd);

		int first = 0;
		while (first < ranges.Count)
		{
			// One record for several ranges has gaps.
			var size = GetSize(first);
			int last = first + 1;
			while (last < ranges.Count)
			{
				let more = GetGap(last) + GetSize(last);
				if (size + more > cMaxDefRange)
					break;
				size += more;
				last++;
			}
			let gapCount = last - first - 1;
			// A large range needs several records.
			uint32 bias = 0;
			repeat
			{
				let chunk = Math.Min(cMaxDefRange, size);
				let start = MCBinaryExpr.CreateAdd(MCSymbolRefExpr.Create(ranges[first].mBegin, mContext), MCConstantExpr.Create(bias, mContext), mContext);
				Write16(fragment.mPrefix.Count + 8 + 4 * gapCount);
				bytes.AddRange(fragment.mPrefix);
				fragment.mFixups.Add(.((.)(owner.mFixedSize + bytes.Count), start, FixupKind.FK_SecRel_4));
				Write16(0);
				Write16(0);
				fragment.mFixups.Add(.((.)(owner.mFixedSize + bytes.Count), start, FixupKind.FK_SecRel_2));
				Write16(0);
				Write16(chunk);
				bias += chunk;
				size -= chunk;
			}
			while (size > 0);

			var gapStart = GetSize(first);
			for (int i = first + 1; i < last; i++)
			{
				let gap = GetGap(i);
				Write16(gapStart);
				Write16(gap);
				gapStart += gap + GetSize(i);
			}
			first = last;
		}
	}
}

/// Where a variable is in the ranges of a .cv_def_range directive.
enum MCCVDefRange
{
	case Register(uint16 register);
	case SubfieldRegister(uint16 register, uint32 offsetInParent);
	case FramePointerRel(int32 offset);
	case RegisterRel(uint16 register, uint16 flags, int32 offset);

	/// The start of the record
	public void GetPrefix(List<uint8> bytes)
	{
		void Write(int value, int size)
		{
			for (int i < size)
				bytes.Add((.)(value >> (i * 8)));
		}
		switch (this)
		{
		case .Register(let register):
			Write(0x1141, 2);
			Write(register, 2);
			Write(0, 2); // whether it may have no name
		case .FramePointerRel(let offset):
			Write(0x1142, 2);
			Write(offset, 4);
		case .SubfieldRegister(let register, let offsetInParent):
			Write(0x1143, 2);
			Write(register, 2);
			Write(0, 2);
			Write(offsetInParent, 4);
		case .RegisterRel(let register, let flags, let offset):
			Write(0x1145, 2);
			Write(register, 2);
			Write(flags, 2);
			Write(offset, 4);
		}
	}
}

extension MCStreamer
{
	/// Returns false if the number is in use.
	public virtual bool EmitCVFileDirective(uint32 number, StringView name, Span<uint8> checksum, uint8 checksumKind) =>
		mContext.CodeView.AddFile(number, name, checksum, checksumKind);
	public virtual bool EmitCVFuncIdDirective(uint32 number) => mContext.CodeView.RecordFunction(number);

	public virtual bool EmitCVInlineSiteIdDirective(uint32 number, uint32 parent, MCCVFunctionInfo.Place inlinedAt, char8* location)
	{
		if (mContext.CodeView.GetFunction(parent) == null)
		{
			mContext.ReportError("parent function id not introduced by .cv_func_id or .cv_inline_site_id", location);
			return true;
		}
		return mContext.CodeView.RecordInlinedCallSite(number, parent, inlinedAt);
	}

	/// The label of loc is not set. fileName is for a comment.
	public virtual void EmitCVLocDirective(MCCVLoc loc, StringView fileName, char8* location) {}

	protected bool CheckCVLocSection(uint32 number, char8* location)
	{
		let info = mContext.CodeView.GetFunction(number);
		if (info == null)
		{
			mContext.ReportError("function id not introduced by .cv_func_id or .cv_inline_site_id", location);
			return false;
		}
		if (info.mSection == null)
			info.mSection = mCurrentSection;
		else if (info.mSection != mCurrentSection)
		{
			mContext.ReportError("all .cv_loc directives for a function must be in the same section", location);
			return false;
		}
		return true;
	}

	public virtual void EmitCVLinetableDirective(uint32 number, MCSymbol begin, MCSymbol end) {}
	public virtual void EmitCVInlineLinetableDirective(uint32 number, uint32 file, uint32 line, MCSymbol begin, MCSymbol end) {}
	public virtual void EmitCVDefRangeDirective(Span<MCCVRange> ranges, MCCVDefRange place) {}
	public virtual void EmitCVStringTableDirective() {}
	public virtual void EmitCVFileChecksumsDirective() {}
	public virtual void EmitCVFileChecksumOffsetDirective(uint32 number) {}
}

extension MCAsmStreamer
{
	public override bool EmitCVFileDirective(uint32 number, StringView name, Span<uint8> checksum, uint8 checksumKind)
	{
		if (!base.EmitCVFileDirective(number, name, checksum, checksumKind))
			return false;
		mOutput.AppendF("\t.cv_file\t{} ", number);
		PrintQuotedString(.((.)name.Ptr, name.Length));
		if (checksumKind != 0)
		{
			mOutput.Append(" \"");
			for (let byte in checksum)
				mOutput.AppendF("{:X2}", byte);
			mOutput.AppendF("\" {}", checksumKind);
		}
		EmitEOL();
		return true;
	}

	public override bool EmitCVFuncIdDirective(uint32 number)
	{
		mOutput.AppendF("\t.cv_func_id {}\n", number);
		return base.EmitCVFuncIdDirective(number);
	}

	public override bool EmitCVInlineSiteIdDirective(uint32 number, uint32 parent, MCCVFunctionInfo.Place inlinedAt, char8* location)
	{
		mOutput.AppendF("\t.cv_inline_site_id {} within {} inlined_at {} {} {}\n", number, parent, inlinedAt.mFile, inlinedAt.mLine, inlinedAt.mColumn);
		return base.EmitCVInlineSiteIdDirective(number, parent, inlinedAt, location);
	}

	public override void EmitCVLocDirective(MCCVLoc loc, StringView fileName, char8* location)
	{
		if (!CheckCVLocSection(loc.mFunctionID, location))
			return;
		mOutput.AppendF("\t.cv_loc\t{} {} {} {}", loc.mFunctionID, loc.mFile, loc.mLine, loc.mColumn);
		if (loc.mPrologueEnd)
			mOutput.Append(" prologue_end");
		if (loc.mIsStmt)
			mOutput.Append(" is_stmt 1");
		if (mIsVerbose)
		{
			mOutput.Append(' ', Math.Max(cCommentColumn - Column, 1));
			mOutput.AppendF("# {}:{}:{}", fileName, loc.mLine, loc.mColumn);
		}
		EmitEOL();
	}

	public override void EmitCVLinetableDirective(uint32 number, MCSymbol begin, MCSymbol end)
	{
		mOutput.AppendF("\t.cv_linetable\t{}, ", number);
		PrintSymbol(begin);
		mOutput.Append(", ");
		PrintSymbol(end);
		EmitEOL();
	}

	public override void EmitCVInlineLinetableDirective(uint32 number, uint32 file, uint32 line, MCSymbol begin, MCSymbol end)
	{
		mOutput.AppendF("\t.cv_inline_linetable\t{} {} {} ", number, file, line);
		PrintSymbol(begin);
		mOutput.Append(' ');
		PrintSymbol(end);
		EmitEOL();
	}

	public override void EmitCVDefRangeDirective(Span<MCCVRange> ranges, MCCVDefRange place)
	{
		mOutput.Append("\t.cv_def_range\t");
		for (let range in ranges)
		{
			mOutput.Append(' ');
			PrintSymbol(range.mBegin);
			mOutput.Append(' ');
			PrintSymbol(range.mEnd);
		}
		switch (place)
		{
		case .Register(let register): mOutput.AppendF(", reg, {}", register);
		case .SubfieldRegister(let register, let offset): mOutput.AppendF(", subfield_reg, {}, {}", register, offset);
		case .FramePointerRel(let offset): mOutput.AppendF(", frame_ptr_rel, {}", offset);
		case .RegisterRel(let register, let flags, let offset): mOutput.AppendF(", reg_rel, {}, {}, {}", register, flags, offset);
		}
		EmitEOL();
	}

	public override void EmitCVStringTableDirective() => PrintDirective("\t.cv_stringtable");
	public override void EmitCVFileChecksumsDirective() => PrintDirective("\t.cv_filechecksums");
	public override void EmitCVFileChecksumOffsetDirective(uint32 number) => PrintDirective(scope $"\t.cv_filechecksumoffset\t{number}");
}

extension MCObjectStreamer
{
	public override void EmitCVLocDirective(MCCVLoc loc, StringView fileName, char8* location)
	{
		if (!CheckCVLocSection(loc.mFunctionID, location))
			return;
		var loc;
		loc.mLabel = mContext.CreateTempSymbol();
		EmitLabel(loc.mLabel);
		mContext.CodeView.RecordLoc(loc);
	}

	public override void EmitCVLinetableDirective(uint32 number, MCSymbol begin, MCSymbol end) => mContext.CodeView.EmitLineTable(this, number, begin, end);
	public override void EmitCVInlineLinetableDirective(uint32 number, uint32 file, uint32 line, MCSymbol begin, MCSymbol end) =>
		mContext.CodeView.EmitInlineLineTable(this, number, file, line, begin, end);

	public override void EmitCVDefRangeDirective(Span<MCCVRange> ranges, MCCVDefRange place)
	{
		let prefix = scope List<uint8>();
		place.GetPrefix(prefix);
		mContext.CodeView.EmitDefRange(this, ranges, prefix);
	}

	public override void EmitCVStringTableDirective() => mContext.CodeView.EmitStringTable(this);
	public override void EmitCVFileChecksumsDirective() => mContext.CodeView.EmitFileChecksums(this);
	public override void EmitCVFileChecksumOffsetDirective(uint32 number) => mContext.CodeView.EmitFileChecksumOffset(this, number);
}
