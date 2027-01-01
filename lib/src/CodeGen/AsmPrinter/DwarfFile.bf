// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/DwarfFile.cpp
// Port of llvm/lib/CodeGen/AsmPrinter/DwarfStringPool.cpp
// Port of llvm/lib/CodeGen/AsmPrinter/AddressPool.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// The strings of a string section, each once.
class DwarfStringPool
{
	public class Entry
	{
		public const uint32 cNotIndexed = uint32.MaxValue;

		public String mText ~ delete _;
		public MCSymbol mSymbol;
		public uint64 mOffset;
		public uint32 mIndex = cNotIndexed;
	}

	String mPrefix ~ delete _;
	/// In the order of their offsets.
	List<Entry> mEntries = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<StringView, Entry> mByText = new .() ~ delete _;
	uint64 mNumBytes;
	List<Entry> mIndexed = new .() ~ delete _;

	public this(StringView prefix)
	{
		mPrefix = new .(prefix);
	}

	public bool IsEmpty => mEntries.IsEmpty;
	public int NumIndexedStrings => mIndexed.Count;

	public Entry GetEntry(AsmPrinter printer, StringView text)
	{
		if (mByText.TryGetValue(text, let known))
			return known;
		let entry = new Entry() { mText = new .(text), mOffset = mNumBytes, mSymbol = printer.mContext.CreateTempSymbol(mPrefix) };
		mNumBytes += (.)text.Length + 1;
		mEntries.Add(entry);
		mByText.Add(entry.mText, entry);
		return entry;
	}

	/// An entry that also is in the table of offsets.
	public Entry GetIndexedEntry(AsmPrinter printer, StringView text)
	{
		let entry = GetEntry(printer, text);
		if (entry.mIndex == Entry.cNotIndexed)
		{
			entry.mIndex = (.)mIndexed.Count;
			mIndexed.Add(entry);
		}
		return entry;
	}

	public void EmitStringOffsetsTableHeader(AsmPrinter printer, MCSection section, MCSymbol startSymbol)
	{
		if (mIndexed.IsEmpty)
			return;
		printer.mStreamer.SwitchSection(section);
		printer.mStreamer.EmitDwarfUnitLength((.)(mIndexed.Count * printer.DwarfOffsetSize + 4), "Length of String Offsets Set");
		printer.mStreamer.EmitInt16((.)printer.DwarfVersion);
		printer.mStreamer.EmitInt16(0);
		if (startSymbol != null)
			printer.mStreamer.EmitLabel(startSymbol);
	}

	/// offsetSection is null if there is no table of offsets. With useRelativeOffsets its entries are relocated.
	public void Emit(AsmPrinter printer, MCSection stringSection, MCSection offsetSection, bool useRelativeOffsets)
	{
		if (IsEmpty)
			return;
		let streamer = printer.mStreamer;
		streamer.SwitchSection(stringSection);
		for (let entry in mEntries)
		{
			streamer.EmitLabel(entry.mSymbol);
			streamer.AddComment(scope $"string offset={entry.mOffset}");
			streamer.EmitBytes(StringView(entry.mText.CStr(), entry.mText.Length + 1));
		}
		if (offsetSection == null)
			return;
		streamer.SwitchSection(offsetSection);
		for (let entry in mIndexed)
		{
			if (useRelativeOffsets)
				printer.EmitDwarfSymbolReference(entry.mSymbol);
			else
				streamer.EmitIntValue(entry.mOffset, printer.DwarfOffsetSize);
		}
	}
}

/// The addresses that units refer to by index.
class AddressPool
{
	List<(MCSymbol mSymbol, bool mIsTLS)> mEntries = new .() ~ delete _;
	Dictionary<MCSymbol, int> mNumbers = new .() ~ delete _;
	/// Whether an address was used since this was reset.
	public bool mHasBeenUsed;
	/// The start of the contribution, that units refer to.
	public MCSymbol mBaseSymbol;

	public bool IsEmpty => mEntries.IsEmpty;

	public uint64 GetIndex(MCSymbol symbol, bool isTLS = false)
	{
		mHasBeenUsed = true;
		if (mNumbers.TryGetValue(symbol, let number))
			return (.)number;
		mNumbers.Add(symbol, mEntries.Count);
		mEntries.Add((symbol, isTLS));
		return (.)mEntries.Count - 1;
	}

	public void Emit(AsmPrinter printer, MCSection section)
	{
		if (IsEmpty)
			return;
		let streamer = printer.mStreamer;
		let addressSize = printer.mContext.mAsmInfo.mCodePointerSize;
		streamer.SwitchSection(section);
		MCSymbol endLabel = null;
		if (printer.DwarfVersion >= 5)
		{
			endLabel = streamer.EmitDwarfUnitLength("debug_addr", "Length of contribution");
			streamer.AddComment("DWARF version number");
			streamer.EmitInt16((.)printer.DwarfVersion);
			streamer.AddComment("Address size");
			streamer.EmitInt8((.)addressSize);
			streamer.AddComment("Segment selector size");
			streamer.EmitInt8(0);
		}
		streamer.EmitLabel(mBaseSymbol);
		for (let entry in mEntries)
		{
			if (entry.mIsTLS)
				streamer.EmitValue(printer.mObjectFile.GetDebugThreadLocalSymbol(entry.mSymbol), addressSize);
			else
				streamer.EmitSymbolValue(entry.mSymbol, addressSize);
		}
		if (endLabel != null)
			streamer.EmitLabel(endLabel);
	}
}

struct RangeSpan
{
	public MCSymbol mBegin;
	public MCSymbol mEnd;

	public this(MCSymbol begin, MCSymbol end)
	{
		mBegin = begin;
		mEnd = end;
	}
}

class RangeSpanList
{
	public MCSymbol mLabel;
	public DwarfCompileUnit mUnit;
	public List<RangeSpan> mRanges = new .() ~ delete _;
}

/// The variables of a lexical scope.
class ScopeVars
{
	/// Sorted by their numbers.
	public List<DbgVariable> mArgs = new .() ~ delete _;
	public List<DbgVariable> mLocals = new .() ~ delete _;
}

/// The units and strings of an object, or of a .dwo file.
class DwarfFile
{
	AsmPrinter mPrinter;
	DIEAbbrevSet mAbbrevs = new .() ~ delete _;
	public List<DwarfCompileUnit> mUnits = new .() ~ DeleteContainerAndItems!(_);
	public DwarfStringPool mStringPool ~ delete _;
	/// Without the ranges of the units themselves.
	public List<RangeSpanList> mRangeLists = new .() ~ DeleteContainerAndItems!(_);
	/// The start of the string offsets, which all units share.
	public MCSymbol mStringOffsetsStart;
	/// The base of the table of range lists, which all units share.
	public MCSymbol mRnglistsTableBase;
	public Dictionary<LexicalScope, ScopeVars> mScopeVariables = new .() ~ DeleteDictionaryAndValues!(_);
	public Dictionary<LexicalScope, List<DbgLabel>> mScopeLabels = new .() ~ DeleteDictionaryAndValues!(_);
	public Dictionary<MDNode, DIE> mAbstractScopeDIEs = new .() ~ delete _;
	public Dictionary<MDNode, DbgEntity> mAbstractEntities = new .() ~ DeleteDictionaryAndValues!(_);
	public HashSet<MDNode> mFinalizedAbstractSubprograms = new .() ~ delete _;
	/// The entries of the type system, which units share.
	public Dictionary<MDNode, DIE> mTypeDIEs = new .() ~ delete _;

	public this(AsmPrinter printer, StringView prefix)
	{
		mPrinter = printer;
		mStringPool = new .(prefix);
	}

	/// Without a section or without content, units are not emitted.
	public void EmitUnits(bool useOffsets)
	{
		for (let unit in mUnits)
			EmitUnit(unit, useOffsets);
	}

	public void EmitUnit(DwarfUnit unit, bool useOffsets)
	{
		if (unit.IsDebugDirectivesOnly || (unit.mSection == null) || unit.mUnitDie.mValues.IsEmpty)
			return;
		mPrinter.mStreamer.SwitchSection(unit.mSection);
		unit.EmitHeader(useOffsets);
		mPrinter.EmitDwarfDIE(unit.mUnitDie);
		if (unit.mEndLabel != null)
			mPrinter.mStreamer.EmitLabel(unit.mEndLabel);
	}

	public void ComputeSizeAndOffsets()
	{
		uint64 offset = 0;
		for (let unit in mUnits)
		{
			if (unit.IsDebugDirectivesOnly)
				continue;
			if (unit.mUnitDie.mValues.IsEmpty)
				return;
			unit.mDebugSectionOffset = offset;
			offset += (.)ComputeSizeAndOffsets(unit);
		}
		if ((offset > uint32.MaxValue) && !mPrinter.mContext.mIsDwarf64)
			Runtime.FatalError("The generated debug information is too large for the 32-bit DWARF format.");
	}

	public int ComputeSizeAndOffsets(DwarfUnit unit)
	{
		let formParams = mPrinter.DwarfFormParams;
		return unit.mUnitDie.ComputeOffsetsAndAbbrevs(formParams, mAbbrevs, formParams.LengthFieldSize + unit.HeaderSize);
	}

	public void EmitAbbrevs(MCSection section) => mAbbrevs.Emit(mPrinter, section);

	public void EmitStrings(MCSection stringSection, MCSection offsetSection = null, bool useRelativeOffsets = false) =>
		mStringPool.Emit(mPrinter, stringSection, offsetSection, useRelativeOffsets);

	public void AddScopeVariable(LexicalScope lexicalScope, DbgVariable variable)
	{
		if (mScopeVariables.TryAdd(lexicalScope, ?, var vars))
			*vars = new .();
		let number = variable.mEntity.GetUInt("arg");
		if (number == 0)
		{
			(*vars).mLocals.Add(variable);
			return;
		}
		let args = (*vars).mArgs;
		int index = 0;
		while ((index < args.Count) && (args[index].mEntity.GetUInt("arg") < number))
			index++;
		if ((index < args.Count) && (args[index].mEntity.GetUInt("arg") == number))
			Runtime.FatalError(scope $"two variables of a scope are argument {number}");
		args.Insert(index, variable);
	}

	public void AddScopeLabel(LexicalScope lexicalScope, DbgLabel label)
	{
		if (mScopeLabels.TryAdd(lexicalScope, ?, var labels))
			*labels = new .();
		(*labels).Add(label);
	}

	/// Takes over the contents of ranges. The same list twice in a row is emitted once.
	public int AddRange(DwarfCompileUnit unit, List<RangeSpan> ranges)
	{
		if (!mRangeLists.IsEmpty)
		{
			let last = mRangeLists.Back;
			bool isSame = (last.mUnit == unit) && (last.mRanges.Count == ranges.Count);
			for (int i = 0; isSame && (i < ranges.Count); i++)
				isSame = (last.mRanges[i].mBegin == ranges[i].mBegin) && (last.mRanges[i].mEnd == ranges[i].mEnd);
			if (isSame)
				return mRangeLists.Count - 1;
		}
		let list = new RangeSpanList() { mLabel = mPrinter.mContext.CreateTempSymbol("debug_ranges"), mUnit = unit };
		list.mRanges.AddRange(ranges);
		mRangeLists.Add(list);
		return mRangeLists.Count - 1;
	}
}
