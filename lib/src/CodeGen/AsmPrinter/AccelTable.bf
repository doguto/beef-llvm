// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/AccelTable.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Names of entries with their hashes, which lead a debugger to the entries.
class AccelTable
{
	public class Data
	{
		/// Null once the offset is known for tables of DWARF 5.
		public DIE mDie;
		public uint64 mOffset;
		/// Of the parent, if that is not only a declaration.
		public uint64? mParentOffset;
		public uint32 mTag;
		public int mUnitID;
		public bool mIsTypeUnit;
		public int mAbbrevNumber;
	}

	class NameEntry
	{
		public DwarfStringPool.Entry mName;
		public uint32 mHash;
		public List<Data> mValues = new .() ~ DeleteContainerAndItems!(_);
		public MCSymbol mSymbol;
	}

	struct OffsetKey : IHashable
	{
		public uint64 mOffset;
		public int mUnitID;
		public bool mIsTypeUnit;

		public this(uint64 offset, Data data)
		{
			mOffset = offset;
			mUnitID = data.mUnitID;
			mIsTypeUnit = data.mIsTypeUnit;
		}

		public int GetHashCode() => (int)mOffset &* 31 &+ mUnitID &* 2 &+ (mIsTypeUnit ? 1 : 0);
		public static bool operator==(Self a, Self b) => (a.mOffset == b.mOffset) && (a.mUnitID == b.mUnitID) && (a.mIsTypeUnit == b.mIsTypeUnit);
	}

	class Abbrev
	{
		public uint32 mTag;
		public List<(uint32 mIndex, uint32 mForm)> mAttributes = new .() ~ delete _;

		public bool Equals(Abbrev other)
		{
			if ((mTag != other.mTag) || (mAttributes.Count != other.mAttributes.Count))
				return false;
			for (int i < mAttributes.Count)
			{
				if ((mAttributes[i].mIndex != other.mAttributes[i].mIndex) || (mAttributes[i].mForm != other.mAttributes[i].mForm))
					return false;
			}
			return true;
		}
	}

	/// Whether the format is that of Apple, not of DWARF 5.
	readonly bool mIsApple;
	/// In the order of their first use.
	List<NameEntry> mEntries = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<StringView, NameEntry> mByName = new .() ~ delete _;
	List<List<NameEntry>> mBuckets = new .() ~ DeleteContainerAndItems!(_);
	int mNumUniqueHashes;
	/// The labels, or signatures for split DWARF, of the type units.
	List<(MCSymbol mLabel, uint64 mSignature, int mUniqueID)> mTypeUnits = new .() ~ delete _;

	public this(bool isApple)
	{
		mIsApple = isApple;
	}

	public void Clear()
	{
		mByName.Clear();
		ClearAndDeleteItems!(mEntries);
	}

	void Add(DwarfStringPool.Entry name, Data data)
	{
		if (!mByName.TryGetValue(name.mText, var entry))
		{
			entry = new .() { mName = name, mHash = mIsApple ? DJB.Hash(name.mText) : DJB.FoldedHash(name.mText) };
			mEntries.Add(entry);
			mByName.Add(name.mText, entry);
		}
		entry.mValues.Add(data);
	}

	public void AddName(DwarfStringPool.Entry name, DIE die, int unitID, bool isTypeUnit) =>
		Add(name, new .() { mDie = die, mTag = die.mTag, mUnitID = unitID, mIsTypeUnit = isTypeUnit });

	public void AddTypeUnit(DwarfTypeUnit unit) => mTypeUnits.Add((unit.mBeginLabel, unit.mSignature, unit.mUniqueID));

	/// Has to be called once the offsets are known, and before the entries go away.
	public void ConvertDIEsToOffsets()
	{
		for (let entry in mEntries)
		{
			for (let data in entry.mValues)
			{
				if (data.mDie == null)
					continue;
				let parent = data.mDie.mParent;
				if ((parent != null) && !parent.HasAttribute(Dwarf.DW_AT_declaration))
					data.mParentOffset = (.)parent.mOffset;
				data.mOffset = (.)data.mDie.mOffset;
				data.mDie = null;
			}
		}
	}

	/// Adds copies of the entries of another table, whose offsets have to be known.
	public void AddEntries(AccelTable other)
	{
		for (let entry in other.mEntries)
		{
			for (let data in entry.mValues)
			{
				Add(entry.mName, new .() { mOffset = data.mOffset, mParentOffset = data.mParentOffset, mTag = data.mTag, mUnitID = data.mUnitID,
					mIsTypeUnit = data.mIsTypeUnit });
			}
		}
	}

	void FinalizeEntries(AsmPrinter printer, StringView prefix)
	{
		let hashes = scope HashSet<uint32>();
		for (let entry in mEntries)
		{
			if (mIsApple)
			{
				for (let data in entry.mValues)
					data.mOffset = (.)data.mDie.mOffset;
			}
			StableSort.Sort(entry.mValues, scope (a, b) => a.mOffset <=> b.mOffset);
			hashes.Add(entry.mHash);
		}
		mNumUniqueHashes = hashes.Count;
		int numBuckets = mNumUniqueHashes;
		if (numBuckets > 1024)
			numBuckets /= 4;
		else if (numBuckets > 16)
			numBuckets /= 2;
		else if (numBuckets == 0)
			numBuckets = 1;
		for (int _ < numBuckets)
			mBuckets.Add(new .());
		for (let entry in mEntries)
		{
			mBuckets[entry.mHash % (.)numBuckets].Add(entry);
			entry.mSymbol = printer.mContext.CreateTempSymbol(prefix);
		}
		for (let bucket in mBuckets)
			StableSort.Sort(bucket, scope (a, b) => a.mHash <=> b.mHash);
	}

	// Both formats

	/// Whether an entry has the hash of the one in front, which only counts in the format of Apple.
	bool IsSkipped(NameEntry entry, ref uint64 previous)
	{
		let isSame = mIsApple && (previous == entry.mHash);
		previous = entry.mHash;
		return isSame;
	}

	void EmitHashes(AsmPrinter printer)
	{
		uint64 previous = uint64.MaxValue;
		for (let bucket in mBuckets)
		{
			for (let entry in bucket)
			{
				if (IsSkipped(entry, ref previous))
					continue;
				printer.mStreamer.AddComment(scope $"Hash in Bucket {@bucket.Index}");
				printer.mStreamer.EmitInt32((uint64)(int64)(int32)entry.mHash);
			}
		}
	}

	void EmitOffsets(AsmPrinter printer, MCSymbol start)
	{
		uint64 previous = uint64.MaxValue;
		for (let bucket in mBuckets)
		{
			for (let entry in bucket)
			{
				if (IsSkipped(entry, ref previous))
					continue;
				printer.mStreamer.AddComment(scope $"Offset in Bucket {@bucket.Index}");
				printer.mStreamer.EmitAbsoluteSymbolDiff(entry.mSymbol, start, printer.DwarfOffsetSize);
			}
		}
	}

	// The format of Apple

	/// The entries of a table of types also have a tag.
	public void EmitApple(AsmPrinter printer, StringView prefix, MCSection section, bool hasTypes)
	{
		let streamer = printer.mStreamer;
		streamer.SwitchSection(section);
		FinalizeEntries(printer, prefix);
		let numAtoms = hasTypes ? 3 : 1;
		streamer.AddComment("Header Magic");
		streamer.EmitInt32(0x48415348);
		streamer.AddComment("Header Version");
		streamer.EmitInt16(1);
		streamer.AddComment("Header Hash Function");
		streamer.EmitInt16((.)Dwarf.DW_hash_function_djb);
		streamer.AddComment("Header Bucket Count");
		streamer.EmitInt32((.)mBuckets.Count);
		streamer.AddComment("Header Hash Count");
		streamer.EmitInt32((.)mNumUniqueHashes);
		streamer.AddComment("Header Data Length");
		streamer.EmitInt32((uint32)(8 + numAtoms * 4));
		streamer.AddComment("HeaderData Die Offset Base");
		streamer.EmitInt32(0);
		streamer.AddComment("HeaderData Atom Count");
		streamer.EmitInt32((.)numAtoms);
		let atoms = uint32[?](Dwarf.DW_ATOM_die_offset, Dwarf.DW_ATOM_die_tag, Dwarf.DW_ATOM_type_flags);
		let forms = uint32[?](Dwarf.DW_FORM_data4, Dwarf.DW_FORM_data2, Dwarf.DW_FORM_data1);
		for (int i < numAtoms)
		{
			streamer.AddComment(Dwarf.Name(DwarfNames.cAtom, atoms[i]));
			streamer.EmitInt16((.)atoms[i]);
			streamer.AddComment(Dwarf.FormName(forms[i]));
			streamer.EmitInt16((.)forms[i]);
		}

		uint32 index = 0;
		for (let bucket in mBuckets)
		{
			streamer.AddComment(scope $"Bucket {@bucket.Index}");
			streamer.EmitInt32(bucket.IsEmpty ? uint64.MaxValue : index);
			uint64 previous = uint64.MaxValue;
			for (let entry in bucket)
			{
				if (!IsSkipped(entry, ref previous))
					index++;
			}
		}
		EmitHashes(printer);
		EmitOffsets(printer, section.mBegin);
		for (let bucket in mBuckets)
		{
			uint64 previous = uint64.MaxValue;
			for (let entry in bucket)
			{
				if (!IsSkipped(entry, ref previous) && (@entry.Index != 0))
					streamer.EmitInt32(0);
				streamer.EmitLabel(entry.mSymbol);
				streamer.AddComment(entry.mName.mText);
				printer.EmitDwarfSymbolReference(entry.mName.mSymbol);
				streamer.AddComment("Num DIEs");
				streamer.EmitInt32((.)entry.mValues.Count);
				for (let data in entry.mValues)
				{
					streamer.EmitInt32((.)data.mDie.DebugSectionOffset);
					if (hasTypes)
					{
						streamer.EmitInt16((.)data.mTag);
						streamer.EmitInt8(0);
					}
				}
			}
			if (!bucket.IsEmpty)
				streamer.EmitInt32(0);
		}
	}

	// The format of DWARF 5

	public void EmitDwarf5(AsmPrinter printer, List<DwarfCompileUnit> units, bool isSplit)
	{
		let streamer = printer.mStreamer;
		let unitLabels = scope List<MCSymbol>();
		let unitIndices = scope List<int>();
		for (let unit in units)
		{
			unitIndices.Add(unitLabels.Count);
			if ((unit.mNameTableKind == .Default) || (unit.mNameTableKind == .Apple))
				unitLabels.Add((isSplit ? unit.mSkeleton : unit).mBeginLabel);
		}
		if (unitLabels.IsEmpty)
			return;
		let typeIndices = scope Dictionary<int, int>();
		for (let type in mTypeUnits)
			typeIndices[type.mUniqueID] = @type.Index;
		streamer.SwitchSection(printer.mContext.ObjectFileInfo.DwarfDebugNamesSection);
		FinalizeEntries(printer, "names");
		let unitForm = DIEValue.BestForm(false, (.)unitLabels.Count - 1);
		let typeForm = DIEValue.BestForm(false, (uint64)(mTypeUnits.Count - 1));

		/// The attribute with the unit of an entry; its index is zero if there is only one unit.
		(uint32 mIndex, uint32 mForm) UnitAttribute(Data data)
		{
			if (data.mIsTypeUnit)
				return (Dwarf.DW_IDX_type_unit, typeForm);
			if (unitIndices.Count > 1)
				return (Dwarf.DW_IDX_compile_unit, unitForm);
			return (0, 0);
		}
		// Type units of DWARF 4 are not in the table: upstream uses number 0 for them.
		uint64 UnitIndex(Data data) => (.)(data.mIsTypeUnit ? typeIndices.GetValueOrDefault(data.mUnitID) : unitIndices[data.mUnitID]);

		let abbrevStart = printer.mContext.CreateTempSymbol("names_abbrev_start");
		let abbrevEnd = printer.mContext.CreateTempSymbol("names_abbrev_end");
		let entryPool = printer.mContext.CreateTempSymbol("names_entries");
		let indexed = scope HashSet<OffsetKey>();
		for (let entry in mEntries)
		{
			for (let data in entry.mValues)
				indexed.Add(.(data.mOffset, data));
		}
		let abbrevs = scope List<Abbrev>();
		defer { ClearAndDeleteItems!(abbrevs); }
		for (let bucket in mBuckets)
		{
			for (let entry in bucket)
			{
				for (let data in entry.mValues)
				{
					let abbrev = new Abbrev() { mTag = data.mTag };
					let unitAttribute = UnitAttribute(data);
					if (unitAttribute.mIndex != 0)
						abbrev.mAttributes.Add(unitAttribute);
					abbrev.mAttributes.Add((Dwarf.DW_IDX_die_offset, Dwarf.DW_FORM_ref4));
					if (data.mParentOffset.HasValue)
						abbrev.mAttributes.Add((Dwarf.DW_IDX_parent,
							indexed.Contains(.(data.mParentOffset.Value, data)) ? Dwarf.DW_FORM_ref4 : Dwarf.DW_FORM_flag_present));
					let known = abbrevs.FindIndex(scope (other) => other.Equals(abbrev));
					if (known >= 0)
					{
						delete abbrev;
						data.mAbbrevNumber = known + 1;
						continue;
					}
					abbrevs.Add(abbrev);
					data.mAbbrevNumber = abbrevs.Count;
				}
			}
		}

		let end = streamer.EmitDwarfUnitLength("names", "Header: unit length");
		streamer.AddComment("Header: version");
		streamer.EmitInt16(5);
		streamer.AddComment("Header: padding");
		streamer.EmitInt16(0);
		streamer.AddComment("Header: compilation unit count");
		streamer.EmitInt32((.)unitLabels.Count);
		streamer.AddComment("Header: local type unit count");
		streamer.EmitInt32(isSplit ? 0 : (.)mTypeUnits.Count);
		streamer.AddComment("Header: foreign type unit count");
		streamer.EmitInt32(isSplit ? (.)mTypeUnits.Count : 0);
		streamer.AddComment("Header: bucket count");
		streamer.EmitInt32((.)mBuckets.Count);
		streamer.AddComment("Header: name count");
		streamer.EmitInt32((.)mEntries.Count);
		streamer.AddComment("Header: abbreviation table size");
		streamer.EmitAbsoluteSymbolDiff(abbrevEnd, abbrevStart, 4);
		streamer.AddComment("Header: augmentation string size");
		streamer.EmitInt32(8);
		streamer.AddComment("Header: augmentation string");
		streamer.EmitBytes("LLVM0700");

		for (let label in unitLabels)
		{
			streamer.AddComment(scope $"Compilation unit {@label.Index}");
			printer.EmitDwarfSymbolReference(label);
		}
		for (let type in mTypeUnits)
		{
			streamer.AddComment(scope $"Type unit {@type.Index}");
			if (isSplit)
				streamer.EmitIntValue(type.mSignature, 8);
			else
				printer.EmitDwarfSymbolReference(type.mLabel);
		}
		int bucketStart = 1;
		for (let bucket in mBuckets)
		{
			streamer.AddComment(scope $"Bucket {@bucket.Index}");
			streamer.EmitInt32(bucket.IsEmpty ? 0 : (.)bucketStart);
			bucketStart += bucket.Count;
		}
		EmitHashes(printer);
		for (let bucket in mBuckets)
		{
			for (let entry in bucket)
			{
				streamer.AddComment(scope $"String in Bucket {@bucket.Index}: {entry.mName.mText}");
				printer.EmitDwarfSymbolReference(entry.mName.mSymbol);
			}
		}
		EmitOffsets(printer, entryPool);

		streamer.EmitLabel(abbrevStart);
		for (let abbrev in abbrevs)
		{
			streamer.AddComment("Abbrev code");
			printer.EmitULEB128((.)@abbrev.Index + 1);
			streamer.AddComment(Dwarf.TagName(abbrev.mTag));
			printer.EmitULEB128(abbrev.mTag);
			for (let attribute in abbrev.mAttributes)
			{
				printer.EmitULEB128(attribute.mIndex, Dwarf.Name(DwarfNames.cIndex, attribute.mIndex));
				printer.EmitULEB128(attribute.mForm, Dwarf.FormName(attribute.mForm));
			}
			printer.EmitULEB128(0, "End of abbrev");
			printer.EmitULEB128(0, "End of abbrev");
		}
		printer.EmitULEB128(0, "End of abbrev list");
		streamer.EmitLabel(abbrevEnd);

		// Entries refer to their parents by the position of these.
		let positions = scope Dictionary<OffsetKey, uint64>();
		uint64 position = 0;
		for (let bucket in mBuckets)
		{
			for (let entry in bucket)
			{
				for (let data in entry.mValues)
				{
					positions.TryAdd(.(data.mOffset, data), position);
					position += (.)LEB128.GetULEB128Size((.)data.mAbbrevNumber);
					for (let attribute in abbrevs[data.mAbbrevNumber - 1].mAttributes)
					{
						switch (attribute.mIndex)
						{
						case Dwarf.DW_IDX_compile_unit, Dwarf.DW_IDX_type_unit:
							position += (.)DIEValue.IntegerSize(printer.DwarfFormParams, attribute.mForm, UnitIndex(data));
						default:
							position += (attribute.mForm == Dwarf.DW_FORM_flag_present) ? 0 : 4;
						}
					}
				}
				position++;
			}
		}
		streamer.EmitLabel(entryPool);
		for (let bucket in mBuckets)
		{
			for (let entry in bucket)
			{
				streamer.EmitLabel(entry.mSymbol);
				for (let data in entry.mValues)
				{
					printer.EmitULEB128((.)data.mAbbrevNumber, "Abbreviation code");
					for (let attribute in abbrevs[data.mAbbrevNumber - 1].mAttributes)
					{
						streamer.AddComment(Dwarf.Name(DwarfNames.cIndex, attribute.mIndex));
						switch (attribute.mIndex)
						{
						case Dwarf.DW_IDX_compile_unit, Dwarf.DW_IDX_type_unit:
							DIEValue.EmitInteger(printer, attribute.mForm, UnitIndex(data));
						case Dwarf.DW_IDX_die_offset:
							streamer.EmitInt32((.)data.mOffset);
						default:
							if (attribute.mForm != Dwarf.DW_FORM_flag_present)
								streamer.EmitInt32((.)positions[.(data.mParentOffset.Value, data)]);
						}
					}
				}
				streamer.AddComment(scope $"End of list: {entry.mName.mText}");
				streamer.EmitInt8(0);
			}
		}
		streamer.EmitValueToAlignment(4);
		streamer.EmitLabel(end);
	}
}
