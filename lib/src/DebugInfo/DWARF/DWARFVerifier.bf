// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFVerifier.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// The number of errors for each category.
class DWARFErrorCategories
{
	public class Category
	{
		public uint32 mCount;
		/// The names are constants.
		public Dictionary<StringView, uint32> mDetails = new .() ~ delete _;
	}

	/// The names are constants.
	public Dictionary<StringView, Category> mCategories = new .() ~ DeleteDictionaryAndValues!(_);
	public uint64 mCount;

	public void Add(StringView name, StringView detail)
	{
		mCount++;
		if (!mCategories.TryGetValue(name, var category))
		{
			category = new .();
			mCategories[name] = category;
		}
		category.mCount++;
		if (!detail.IsEmpty)
		{
			category.mDetails.TryGetValue(detail, let count);
			category.mDetails[detail] = count + 1;
		}
	}

	public static void Sorted<T>(Dictionary<StringView, T> items, List<StringView> names)
	{
		names.AddRange(items.Keys);
		names.Sort(scope (a, b) => StringView.Compare(a, b, false));
	}

	public void WriteJson(String strBuffer)
	{
		let names = scope List<StringView>();
		Sorted(mCategories, names);
		strBuffer.Append("{\"error-categories\":{");
		for (let name in names)
		{
			let category = mCategories[name];
			if (@name.Index > 0)
				strBuffer.Append(',');
			strBuffer.AppendF("\"{}\":{{\"count\":{},\"details\":{{", name, category.mCount);
			let details = scope List<StringView>();
			Sorted(category.mDetails, details);
			for (let detail in details)
				strBuffer.AppendF("{}\"{}\":{}", (@detail.Index > 0) ? "," : "", detail, category.mDetails[detail]);
			strBuffer.Append("}}");
		}
		strBuffer.AppendF("}},\"error-count\":{}}}", mCount);
	}
}

/// The sorted address ranges of an entry, and those of its children as far as they do not overlap.
class DWARFRangeInfo
{
	public DWARFDie mDie;
	public List<DWARFAddressRange> mRanges = new .() ~ delete _;
	/// Sorted by their ranges.
	public List<DWARFRangeInfo> mChildren = new .() ~ DeleteContainerAndItems!(_);
	/// All ranges of the children. This saves looking through all of them where nothing overlaps.
	List<DWARFAddressRange> mCovered = new .() ~ delete _;

	static int Compare(DWARFAddressRange a, DWARFAddressRange b)
	{
		if (a.mSection != b.mSection)
			return a.mSection <=> b.mSection;
		return (a.mLow != b.mLow) ? (a.mLow <=> b.mLow) : (a.mHigh <=> b.mHigh);
	}

	static int Compare(Self a, Self b)
	{
		for (int i < Math.Min(a.mRanges.Count, b.mRanges.Count))
		{
			let result = Compare(a.mRanges[i], b.mRanges[i]);
			if (result != 0)
				return result;
		}
		return (a.mRanges.Count != b.mRanges.Count) ? (a.mRanges.Count <=> b.mRanges.Count) : (a.mDie.Offset <=> b.mDie.Offset);
	}

	/// The first place whose range is not less.
	static int LowerBound(List<DWARFAddressRange> ranges, DWARFAddressRange range)
	{
		int low = 0;
		int high = ranges.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (Compare(ranges[middle], range) < 0)
				low = middle + 1;
			else
				high = middle;
		}
		return low;
	}

	static bool Merge(ref DWARFAddressRange range, DWARFAddressRange other)
	{
		if (!range.Intersects(other))
			return false;
		range.mLow = Math.Min(range.mLow, other.mLow);
		range.mHigh = Math.Max(range.mHigh, other.mHigh);
		return true;
	}

	/// Returns the range that overlaps, if there is one. Then the two are merged.
	public DWARFAddressRange? Add(DWARFAddressRange range) => Add(mRanges, range);

	static DWARFAddressRange? Add(List<DWARFAddressRange> ranges, DWARFAddressRange range)
	{
		let place = LowerBound(ranges, range);
		if (place < ranges.Count)
		{
			let next = ranges[place];
			if (Compare(next, range) == 0)
				return null;
			if (Merge(ref ranges[place], range))
				return next;
		}
		if (place > 0)
		{
			let previous = ranges[place - 1];
			if (Merge(ref ranges[place - 1], range))
				return previous;
		}
		ranges.Insert(place, range);
		return null;
	}

	/// Returns a child with other ranges that overlap, or null after it was added.
	public DWARFRangeInfo AddChild(DWARFRangeInfo child)
	{
		if (child.mRanges.IsEmpty)
			return null;
		bool mayOverlap = false;
		for (let range in child.mRanges)
		{
			let place = LowerBound(mCovered, range);
			mayOverlap |= (place < mCovered.Count) && mCovered[place].Intersects(range);
			mayOverlap |= (place > 0) && mCovered[place - 1].Intersects(range);
		}
		if (mayOverlap)
		{
			for (let known in mChildren)
			{
				if (known.Intersects(child))
					return known;
			}
		}
		let copy = new DWARFRangeInfo() { mDie = child.mDie };
		copy.mRanges.AddRange(child.mRanges);
		int low = 0;
		int high = mChildren.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (Compare(mChildren[middle], copy) < 0)
				low = middle + 1;
			else
				high = middle;
		}
		mChildren.Insert(low, copy);
		// Empty ranges overlap nothing.
		for (let range in child.mRanges)
		{
			if (range.mLow != range.mHigh)
				Add(mCovered, range);
		}
		return null;
	}

	public bool Contains(DWARFRangeInfo other)
	{
		if (other.mRanges.IsEmpty)
			return true;
		int next = 0;
		var range = other.mRanges[0];
		for (int i = 0; i < mRanges.Count;)
		{
			let own = mRanges[i];
			let isCovered = own.mLow <= range.mLow;
			if ((range.mLow == range.mHigh) || (isCovered && (range.mHigh <= own.mHigh)))
			{
				if (++next == other.mRanges.Count)
					return true;
				range = other.mRanges[next];
				continue;
			}
			if (!isCovered)
				return false;
			if (range.mLow < own.mHigh)
				range.mLow = own.mHigh;
			i++;
		}
		return false;
	}

	/// Whether there are ranges that overlap without being the same.
	bool Intersects(DWARFRangeInfo other)
	{
		int a = 0;
		int b = 0;
		while ((a < mRanges.Count) && (b < other.mRanges.Count))
		{
			let left = mRanges[a];
			let right = other.mRanges[b];
			if (left.Intersects(right) && (Compare(left, right) != 0))
				return true;
			if (left.mLow < right.mLow)
				a++;
			else
				b++;
		}
		return false;
	}
}

/// Looks for errors in the debug information of a file and writes them to a stream.
class DWARFVerifier
{
	/// An entry with one of its names, by its offset in the unit.
	struct NamedOffset : this(StringView mName, uint64 mOffset), IHashable
	{
		public int GetHashCode() => mName.GetHashCode() * 31 + (int)mOffset;
	}

	/// From one entry to another, by their offsets.
	typealias References = List<(uint64 target, uint64 source)>;

	readonly OutStream mStream;
	readonly DWARFContext mContext;
	readonly DWARFObject mObject;
	readonly DIDumpOptions mOptions;
	readonly DWARFErrorCategories mErrors = new .() ~ delete _;
	readonly bool mShowsDetails, mIsRelocatable;
	/// Where the sequences of line tables start.
	Dictionary<DWARFLineTable, HashSet<uint64>> mSequences = new .() ~ DeleteDictionaryAndValues!(_);

	public this(OutStream stream, DWARFContext context, DIDumpOptions options)
	{
		mStream = stream;
		mContext = context;
		mObject = context.mObject;
		mOptions = options;
		mShowsDetails = options.mVerbose || !options.mShowAggregateErrors;
		mIsRelocatable = mObject.mFile.mELF.mHeader.mType == ELF.ET_REL;
	}

	OutStream Error() => mStream.Write("error: ");
	OutStream Warning() => mStream.Write("warning: ");
	void Dump(DWARFDie die, int indent = 0) => die.Dump(mStream, indent, mOptions);

	void DumpLine(DWARFDie die, int indent = 0)
	{
		Dump(die, indent);
		mStream.Write('\n');
	}

	/// Counts an error. Returns whether it has to be described.
	bool Report(StringView category, StringView detail = "")
	{
		mErrors.Add(category, detail);
		return mShowsDetails;
	}

	static void TagName(OutStream stream, uint32 tag) => stream.Write(Dwarf.TagName(tag));

	/// True if there are no errors.
	public bool Verify()
	{
		bool isGood = VerifyAbbreviations();
		bool Wants(DWARFDumpKind kind) => (mOptions.mDumpType & kind.Bit) != 0;
		if (Wants(.DebugCUIndex))
			isGood &= VerifyIndex(".debug_cu_index", .Info, mObject.mCUIndex);
		if (Wants(.DebugTUIndex))
			isGood &= VerifyIndex(".debug_tu_index", .ExtTypes, mObject.mTUIndex);
		if (Wants(.DebugInfo))
			isGood &= VerifyInfo();
		if (Wants(.DebugLine))
			isGood &= VerifyLines();
		if (Wants(.DebugStrOffsets))
			isGood &= VerifyStringOffsets();
		isGood &= VerifyAccelerators();
		Summarize();
		return isGood;
	}

	void Summarize()
	{
		if (mOptions.mShowAggregateErrors && (mErrors.mCount > 0))
		{
			Error().Write("Aggregated error counts:\n");
			let names = scope List<StringView>();
			DWARFErrorCategories.Sorted(mErrors.mCategories, names);
			for (let name in names)
				Error().Write(name).Write(" occurred ").Dec(mErrors.mCategories[name].mCount).Write(" time(s).\n");
		}
		if (mOptions.mJsonErrorSummaryFile.IsEmpty)
			return;
		let text = scope String();
		mErrors.WriteJson(text);
		if (System.IO.File.WriteAllText(mOptions.mJsonErrorSummaryFile, text) case .Err)
			Error().Write("unable to open json summary file '").Write(mOptions.mJsonErrorSummaryFile).Write("' for writing\n");
	}

	// .debug_abbrev and the indexes of packages.

	bool VerifyAbbreviations()
	{
		mStream.Write("Verifying .debug_abbrev...\n");
		var isGood = true;
		if (!mObject.mAbbrev.IsEmpty)
			isGood &= VerifyAbbreviations(mContext.DebugAbbrev);
		if (!mObject.mAbbrevDWO.IsEmpty)
			isGood &= VerifyAbbreviations(mContext.DebugAbbrevDWO);
		return isGood;
	}

	bool VerifyAbbreviations(DWARFDebugAbbrev sets)
	{
		DWARFAbbreviationSet set;
		switch (sets.TryFind(0))
		{
		case .Ok(out set):
		case .Err(let error):
			if (Report("Abbreviation Declaration error"))
				Error().Write(error).Write('\n');
			return false;
		}
		var isGood = true;
		let attributes = scope HashSet<uint16>();
		for (let abbreviation in set.mItems)
		{
			attributes.Clear();
			for (let row in abbreviation.mAttributes)
			{
				if (attributes.Add(row.mAttribute))
					continue;
				isGood = false;
				if (Report("Abbreviation declartion contains multiple attributes"))
				{
					Error().Write("Abbreviation declaration contains multiple ").Write(Dwarf.AttributeName(row.mAttribute)).Write(" attributes.\n");
					abbreviation.Dump(mStream);
				}
			}
		}
		return isGood;
	}

	bool VerifyIndex(StringView name, DWARFSectionKind kind, DWARFSection section)
	{
		if (section.IsEmpty)
			return true;
		mStream.Write("Verifying ").Write(name).Write("...\n");
		let index = scope DWARFUnitIndex(kind);
		if (!index.Parse(.(section.mData, mObject.mIsLE)))
			return false;
		// For each column, the parts of the section that are taken, by their start.
		let columns = scope List<List<(uint64 start, uint64 end, uint64 signature)>>();
		defer { ClearAndDeleteItems!(columns); }
		for (int i < index.mColumns.Count)
			columns.Add(new .());
		for (let row in index.mRows)
		{
			if (row.mContributions.IsEmpty)
				continue;
			for (int i < (kind == .Info) ? index.mColumns.Count : 1)
			{
				let part = (kind == .Info) ? row.mContributions[i] : row.Unit;
				if (part.mLength == 0)
					continue;
				let column = columns[i];
				let last = part.mOffset &+ part.mLength &- 1;
				int low = 0;
				int high = column.Count;
				while (low < high)
				{
					let middle = (low + high) / 2;
					if (column[middle].end < part.mOffset)
						low = middle + 1;
					else
						high = middle;
				}
				if ((low < column.Count) && (column[low].start < part.mOffset &+ part.mLength))
				{
					if (Report((kind == .Info) ? "Overlapping CU index entries" : "Overlapping TU index entries"))
					{
						Error().F("overlapping index entries for entries 0x{0:x16} and 0x{1:x16} for column ", column[low].signature, row.mSignature);
						let header = index.mColumns[i].Header;
						mStream.Write(header.IsEmpty ? "Unknown DW_SECT value 0" : "DW_SECT_").Write(header).Write('\n');
					}
					return false;
				}
				column.Insert(low, (part.mOffset, last, row.mSignature));
			}
		}
		return true;
	}

	// .debug_info and .debug_types.

	bool VerifyInfo()
	{
		uint32 errors = 0;
		mStream.Write("Verifying .debug_info Unit Header Chain...\n");
		for (let section in mObject.mInfo)
			errors += VerifyHeaders(section) ? 0 : 1;
		mStream.Write("Verifying .debug_types Unit Header Chain...\n");
		for (let section in mObject.mTypes)
			errors += VerifyHeaders(section) ? 0 : 1;
		mStream.Write("Verifying non-dwo Units...\n");
		errors += VerifyUnits(mContext.NormalUnits);
		mStream.Write("Verifying dwo Units...\n");
		errors += VerifyUnits(mContext.DWOUnits);
		return errors == 0;
	}

	bool VerifyHeaders(DWARFSection section)
	{
		let data = DWARFDataExtractor(mObject, section, 0);
		uint64 offset = 0;
		uint32 index = 0;
		var isGood = true;
		while (data.IsValidOffset(offset))
		{
			if (!VerifyHeader(data, ref offset, index, let is64))
			{
				isGood = false;
				if (is64)
					break;
			}
			index++;
		}
		if ((index == 0) && isGood)
			Warning().Write("Section is empty.\n");
		return isGood;
	}

	static uint64 InitialLength(DWARFDataExtractor data, ref uint64 offset, out bool is64)
	{
		var c = DataExtractor.Cursor(offset);
		let length = data.InitialLength(ref c, out is64);
		if (!c.HasFailed)
			offset = c.mOffset;
		return length;
	}

	bool VerifyHeader(DWARFDataExtractor data, ref uint64 offset, uint32 index, out bool is64)
	{
		let start = offset;
		let length = InitialLength(data, ref offset, out is64);
		let version = data.U16(ref offset);
		uint64 abbreviations;
		uint8 addressSize;
		var isTypeValid = true;
		if (version >= 5)
		{
			let type = data.U8(ref offset);
			isTypeValid = (type >= Dwarf.DW_UT_compile) && (type <= Dwarf.DW_UT_split_type);
			addressSize = data.U8(ref offset);
			abbreviations = data.Unsigned(ref offset, is64 ? 8 : 4);
		}
		else
		{
			abbreviations = data.Unsigned(ref offset, is64 ? 8 : 4);
			addressSize = data.U8(ref offset);
		}
		var isShown = false;
		var isGood = true;
		void Check(bool isValid, StringView category, StringView note)
		{
			if (isValid)
				return;
			isGood = false;
			if (!Report(category))
				return;
			if (!isShown)
				Error().F("Units[{}] - start offset: 0x{:x8} \n", (int32)index, start);
			isShown = true;
			mStream.Write("note: ").Write(note).Write('\n');
		}
		Check(data.IsValidOffset(start &+ length &+ 3), "Unit Header Length: Unit too large for .debug_info provided", "The length for this unit is too large for the .debug_info provided.");
		Check((version >= 2) && (version <= 5), "Unit Header Length: 16 bit unit header version is not valid", "The 16 bit unit header version is not valid.");
		Check(isTypeValid, "Unit Header Length: Unit type encoding is not valid", "The unit type encoding is not valid.");
		Check(mContext.DebugAbbrev.Find(abbreviations) != null, "Unit Header Length: Offset into the .debug_abbrev section is not valid", "The offset into the .debug_abbrev section is not valid.");
		Check(DWARFContext.IsAddressSizeSupported(addressSize), "Unit Header Length: Address size is unsupported", "The address size is unsupported.");
		offset = start &+ length &+ (is64 ? 12 : 4);
		return isGood;
	}

	uint32 VerifyUnits(DWARFUnitVector units)
	{
		uint32 errors = 0;
		let crossReferences = scope References();
		let localReferences = scope References();
		for (let unit in units.mUnits)
		{
			mStream.Write("Verifying unit: ").Dec((.)@unit.Index + 1).Write(" / ").Dec((.)units.Count);
			let name = unit.Root().ShortName;
			if (name.Ptr != null)
				mStream.Write(", \"").Write(name).Write('"');
			mStream.Write('\n');
			localReferences.Clear();
			errors += VerifyUnit(unit, localReferences, crossReferences);
			errors += VerifyReferences(localReferences, unit, null);
		}
		return errors + VerifyReferences(crossReferences, null, units);
	}

	/// All targets are in the unit if there is one, and otherwise in the units.
	uint32 VerifyReferences(References references, DWARFUnit unit, DWARFUnitVector units)
	{
		DWARFDie EntryAt(uint64 offset)
		{
			let owner = unit ?? units.ForOffset(offset);
			return (owner == null) ? .() : owner.EntryForOffset(offset);
		}
		uint32 errors = 0;
		references.Sort(scope (a, b) => (a.target != b.target) ? (a.target <=> b.target) : (a.source <=> b.source));
		for (int i = 0; i < references.Count;)
		{
			let target = references[i].target;
			var end = i + 1;
			while ((end < references.Count) && (references[end].target == target))
				end++;
			if (!EntryAt(target).IsValid)
			{
				errors++;
				if (Report("Invalid DIE reference"))
				{
					Error().F("invalid DIE reference 0x{0:x8}. Offset is in between DIEs:\n", target);
					for (int k = i; k < end; k++)
					{
						if ((k == i) || (references[k].source != references[k - 1].source))
							DumpLine(EntryAt(references[k].source));
					}
					mStream.Write('\n');
				}
			}
			i = end;
		}
		return errors;
	}

	uint32 VerifyUnit(DWARFUnit unit, References localReferences, References crossReferences)
	{
		uint32 errors = 0;
		let count = unit.Entries.Count;
		for (int i < count)
		{
			let die = DWARFDie(unit, (.)i);
			let abbreviation = die.Abbreviation;
			if (die.Tag == 0)
				continue;
			let data = unit.InfoExtractor;
			var offset = die.Offset + abbreviation.mCodeSize;
			for (let row in abbreviation.mAttributes)
			{
				var value = DWARFFormValue(row.mForm);
				if (row.IsImplicitConst)
					value.mValue = (.)row.mImplicitConst;
				else
					value.Extract(data, ref offset, unit.mParams, unit.mContext, unit);
				errors += VerifyAttribute(die, row.mAttribute, value);
				errors += VerifyForm(die, value, localReferences, crossReferences);
			}
			errors += VerifyName(die);
			if (die.HasChildren && die.FirstChild.IsValid && (die.FirstChild.Tag == 0))
			{
				TagName(Warning(), die.Tag);
				mStream.Write(" has DW_CHILDREN_yes but DIE has no children: ");
				die.Dump(mStream, 0, .());
			}
			errors += VerifyCallSite(die);
		}

		let root = unit.Root(false);
		if (!root.IsValid)
		{
			if (Report("Compilation unit missing DIE"))
				Error().Write("Compilation unit without DIE.\n");
			return errors + 1;
		}
		if (!Dwarf.IsUnitTag(root.Tag))
		{
			errors++;
			if (Report("Compilation unit root DIE is not a unit DIE"))
			{
				TagName(Error().Write("Compilation unit root DIE is not a unit DIE: "), root.Tag);
				mStream.Write(".\n");
			}
		}
		if (!DWARFUnit.IsMatchingUnitTypeAndTag(unit.mUnitType, root.Tag))
		{
			errors++;
			if (Report("Mismatched unit type"))
			{
				Error().Write("Compilation unit type (").Write(Dwarf.Name(DwarfNames.cUnitType, unit.mUnitType)).Write(") and root DIE (");
				TagName(mStream, root.Tag);
				mStream.Write(") do not match.\n");
			}
		}
		if ((root.Tag == Dwarf.DW_TAG_skeleton_unit) && root.HasChildren)
		{
			errors++;
			if (Report("Skeleton CU has children"))
				Error().Write("Skeleton compilation unit has children.\n");
		}
		return errors + VerifyRanges(unit);
	}

	uint32 VerifyName(DWARFDie die)
	{
		let name = scope String();
		let original = scope String();
		die.FullName(name, original);
		if (original.IsEmpty || (original == name))
			return 0;
		if (Report("Simplified template DW_AT_name could not be reconstituted"))
		{
			Error().Write("Simplified template DW_AT_name could not be reconstituted:\n         original: ").Write(original).Write("\n    reconstituted: ").Write(name).Write('\n');
			DumpLine(die);
			DumpLine(die.mUnit.Root());
		}
		return 1;
	}

	uint32 VerifyCallSite(DWARFDie die)
	{
		if ((die.Tag != Dwarf.DW_TAG_call_site) && (die.Tag != Dwarf.DW_TAG_GNU_call_site))
			return 0;
		// Upstream does not get further than the first parent and hangs if that is a block, for example.
		var parent = die.Parent;
		for (; parent.IsValid && !parent.IsSubprogram; parent = parent.Parent)
		{
			if (parent.Tag == Dwarf.DW_TAG_inlined_subroutine)
			{
				if (Report("Call site nested entry within inlined subroutine"))
				{
					Error().Write("Call site entry nested within inlined subroutine:");
					parent.Dump(mStream, 0, .());
				}
				return 1;
			}
		}
		if (!parent.IsValid)
		{
			if (Report("Call site entry not nested within valid subprogram"))
			{
				Error().Write("Call site entry not nested within a valid subprogram:");
				die.Dump(mStream, 0, .());
			}
			return 1;
		}
		for (let attribute in uint32[?](Dwarf.DW_AT_call_all_calls, Dwarf.DW_AT_call_all_source_calls, Dwarf.DW_AT_call_all_tail_calls,
			Dwarf.DW_AT_GNU_all_call_sites, Dwarf.DW_AT_GNU_all_source_call_sites, Dwarf.DW_AT_GNU_all_tail_call_sites))
		{
			if (parent.Find(attribute) != null)
				return 0;
		}
		if (Report("Subprogram with call site entry has no DW_AT_call attribute"))
		{
			Error().Write("Subprogram with call site entry has no DW_AT_call attribute:");
			parent.Dump(mStream, 0, .());
			die.Dump(mStream, 1, .());
		}
		return 1;
	}

	uint32 VerifyRanges(DWARFUnit unit)
	{
		uint32 errors = 0;
		// The entries that contain the current one, without recursion, since damaged files can be nested very deeply.
		let parents = scope List<(DWARFRangeInfo info, uint32 index)>();
		defer
		{
			for (let parent in parents)
				delete parent.info;
		}
		let none = scope DWARFRangeInfo();
		let ranges = scope List<DWARFAddressRange>();
		let count = unit.LoadedEntries.Count;
		for (int i < count)
		{
			let die = DWARFDie(unit, (.)i);
			let index = unit.LoadedEntries[i].mParent;
			while (!parents.IsEmpty && (parents.Back.index != index))
				delete parents.PopBack().info;
			// Entries after the end of the first one belong to nothing.
			if ((i > 0) && parents.IsEmpty)
				break;
			// Null entries are no children.
			if ((i > 0) && die.IsNull)
				continue;
			let parent = parents.IsEmpty ? none : parents.Back.info;
			// Upstream leaves out what is in an entry whose ranges can not be read.
			if (parent == null)
			{
				if (die.HasChildren)
					parents.Add((null, (.)i));
				continue;
			}
			ranges.Clear();
			if (die.AddressRanges(ranges) case .Err)
			{
				if (!unit.mIsDWO)
					errors++;
				if (die.HasChildren)
					parents.Add((null, (.)i));
				continue;
			}
			let info = new DWARFRangeInfo() { mDie = die };
			errors += VerifyRanges(info, parent, ranges);
			if (die.HasChildren)
				parents.Add((info, (.)i));
			else
				delete info;
		}
		return errors;
	}

	uint32 VerifyRanges(DWARFRangeInfo info, DWARFRangeInfo parent, List<DWARFAddressRange> ranges)
	{
		uint32 errors = 0;
		let die = info.mDie;
		if (!mIsRelocatable || (die.Tag != Dwarf.DW_TAG_compile_unit))
		{
			var isShown = false;
			for (let range in ranges)
			{
				if (!range.IsValid)
				{
					errors++;
					if (Report("Invalid address range"))
					{
						range.Dump(Error().Write("Invalid address range "), 8, .());
						mStream.Write('\n');
						isShown = true;
					}
					continue;
				}
				let previous = info.Add(range);
				if (previous == null)
					continue;
				errors++;
				if (Report("DIE has overlapping DW_AT_ranges"))
				{
					previous.Value.Dump(Error().Write("DIE has overlapping ranges in DW_AT_ranges attribute: "), 8, .());
					range.Dump(mStream.Write(" and "), 8, .());
					mStream.Write('\n');
					isShown = true;
				}
			}
			if (isShown)
				DumpLine(die, 2);
		}
		let overlapping = parent.AddChild(info);
		if (overlapping != null)
		{
			errors++;
			if (Report("DIEs have overlapping address ranges"))
			{
				Error().Write("DIEs have overlapping address ranges:");
				Dump(die);
				DumpLine(overlapping.mDie);
			}
		}
		let isContained = info.mRanges.IsEmpty || parent.mRanges.IsEmpty || (die.IsSubprogram && parent.mDie.IsSubprogram) || parent.Contains(info);
		if (!isContained)
		{
			errors++;
			if (Report("DIE address ranges are not contained by parent ranges"))
			{
				Error().Write("DIE address ranges are not contained in its parent's ranges:");
				Dump(parent.mDie);
				DumpLine(die, 2);
			}
		}
		return errors;
	}

	/// False if an operation can not be read or refers to something that is no base type.
	bool IsExpressionValid(Span<uint8> bytes, DWARFUnit unit)
	{
		let data = DataExtractor(bytes, mObject.mIsLE);
		var isValid = true;
		for (var expression = DWARFExpression(data, unit.AddressSize, unit.mParams.OffsetSize); !expression.IsAtEnd && isValid; expression.Next())
		{
			let operation = expression.mOperation;
			if (operation.mIsError)
				return false;
			for (int i < operation.mCount)
			{
				if ((operation.mEncodings[i] != .BaseType) || ((operation.mCode == Dwarf.DW_OP_convert) && (operation.mOperands[i] == 0)))
					continue;
				let type = unit.EntryForOffset(unit.mOffset &+ operation.mOperands[i]);
				isValid &= type.IsValid && (type.Tag == Dwarf.DW_TAG_base_type);
			}
		}
		return isValid;
	}

	uint32 VerifyAttribute(DWARFDie die, uint32 attribute, DWARFFormValue value)
	{
		let unit = die.mUnit;
		uint32 errors = 0;
		void Fail(StringView category, StringView format, params Span<Object> args)
		{
			errors++;
			if (!Report(category))
				return;
			let text = scope String();
			text.AppendF(format, params args);
			Error().Write(text).Write('\n');
			DumpLine(die);
		}
		let name = Dwarf.AttributeName(attribute);
		switch (attribute)
		{
		case Dwarf.DW_AT_ranges:
			let offset = value.AsSectionOffset;
			if (offset == null)
			{
				Fail("Invalid DW_AT_ranges encoding", "DIE has invalid DW_AT_ranges encoding:");
				break;
			}
			let section = (unit.Version < 5) ? mObject.mRanges : mObject.mRnglists;
			if (unit.mIsDWO && section.IsEmpty)
				break;
			if (offset.Value >= section.Size)
				Fail("DW_AT_ranges offset out of bounds", "DW_AT_ranges offset is beyond {0} bounds: 0x{1:x8}", (unit.Version < 5) ? ".debug_ranges" : ".debug_rnglists", offset.Value);
		case Dwarf.DW_AT_stmt_list:
			let offset = value.AsSectionOffset;
			if (offset == null)
				Fail("Invalid DW_AT_stmt_list encoding", "DIE has invalid DW_AT_stmt_list encoding:");
			else if (offset.Value >= unit.mLineSection.Size)
				Fail("DW_AT_stmt_list offset out of bounds", "DW_AT_stmt_list offset is beyond .debug_line bounds: 0x{0:x8}", offset.Value);
		case Dwarf.DW_AT_location:
			let locations = scope List<DWARFLocationExpression>();
			if (die.Locations(attribute, locations) case .Err(let error))
			{
				// Split units can not resolve addresses without the program.
				if (!unit.mIsDWO || !error.StartsWith(DWARFLocationTable.cUnresolved))
					Fail("Invalid DW_AT_location", "{0}", mContext.Flat(error));
				break;
			}
			for (let entry in locations)
			{
				if (!IsExpressionValid(entry.mExpression, unit))
					Fail("Invalid DWARF expressions", "DIE contains invalid DWARF expression:");
			}
		case Dwarf.DW_AT_specification, Dwarf.DW_AT_abstract_origin:
			let target = die.Referenced(attribute);
			if (!target.IsValid || (target.Tag == die.Tag))
				break;
			switch (die.Tag)
			{
			case Dwarf.DW_TAG_inlined_subroutine, Dwarf.DW_TAG_GNU_call_site:
				if (target.IsSubprogram)
					return errors;
			case Dwarf.DW_TAG_variable:
				if (target.Tag == Dwarf.DW_TAG_member)
					return errors;
			}
			Fail("Incompatible DW_AT_abstract_origin tag reference", "DIE with tag {0} has {1} that points to DIE with incompatible tag {2}", Dwarf.TagName(die.Tag), name, Dwarf.TagName(target.Tag));
		case Dwarf.DW_AT_type:
			let type = die.Referenced(attribute);
			if (type.IsValid && !Dwarf.IsTypeTag(type.Tag))
				Fail("Incompatible DW_AT_type attribute tag", "DIE has {0} with incompatible tag {1}", name, Dwarf.TagName(type.Tag));
		case Dwarf.DW_AT_call_file, Dwarf.DW_AT_decl_file:
			let file = value.AsUnsigned;
			if (file == null)
			{
				Fail("Invalid encoding in DW_AT_decl_file", "DIE has {0} with invalid encoding", name);
				break;
			}
			if (unit.mIsDWO && !unit.IsTypeUnit)
				break;
			let lines = unit.mContext.LineTableForUnit(unit);
			if (lines == null)
			{
				Fail("File index in DW_AT_decl_file reference CU with no line table", "DIE has {0} that references a file with index {1} and the compile unit has no line table", name, file.Value);
				break;
			}
			let prologue = lines.mPrologue;
			if (prologue.HasFile(file.Value))
				break;
			if (prologue.mFiles.IsEmpty)
				Fail("Invalid file index in DW_AT_decl_file", "DIE has {0} with an invalid file index {1} (the file table in the prologue is empty)", name, file.Value);
			else
				Fail("Invalid file index in DW_AT_decl_file", "DIE has {0} with an invalid file index {1} (valid values are [{2}-{3}])", name, file.Value, prologue.FirstIndex, prologue.mFiles.Count - 1 + prologue.FirstIndex);
		case Dwarf.DW_AT_call_line, Dwarf.DW_AT_decl_line:
			// Upstream has the two names the wrong way round.
			if (value.AsUnsigned == null)
				Fail((attribute == Dwarf.DW_AT_call_line) ? "Invalid file index in DW_AT_decl_line" : "Invalid file index in DW_AT_call_line", "DIE has {0} with invalid encoding", name);
		case Dwarf.DW_AT_LLVM_stmt_sequence:
			let found = value.AsSectionOffset;
			if (found == null)
			{
				Fail("Invalid DW_AT_LLVM_stmt_sequence encoding", "DIE has invalid DW_AT_LLVM_stmt_sequence encoding");
				break;
			}
			let offset = found.Value;
			if (offset >= unit.mLineSection.Size)
			{
				Fail("DW_AT_LLVM_stmt_sequence offset out of bounds", "DW_AT_LLVM_stmt_sequence offset is beyond .debug_line bounds: 0x{0:x8}", offset);
				break;
			}
			let lines = mContext.LineTableForUnit(unit);
			if (lines == null)
			{
				Fail("DW_AT_LLVM_stmt_sequence without line table", "DIE has DW_AT_LLVM_stmt_sequence but compile unit has no line table");
				break;
			}
			let list = DWARFFormValue.ToSectionOffset(unit.Root().Find(Dwarf.DW_AT_stmt_list));
			if (list == null)
			{
				Fail("DW_AT_LLVM_stmt_sequence without DW_AT_stmt_list", "DIE has DW_AT_LLVM_stmt_sequence but compile unit has no DW_AT_stmt_list");
				break;
			}
			let offsetSize = (uint64)lines.mPrologue.mParams.OffsetSize;
			let end = list.Value &+ lines.mPrologue.mTotalLength &+ offsetSize;
			let start = list.Value &+ offsetSize * 2 &+ 2 &+ lines.mPrologue.mPrologueLength;
			if ((offset < start) || (offset >= end))
			{
				Fail("DW_AT_LLVM_stmt_sequence offset out of line table bounds", "DW_AT_LLVM_stmt_sequence offset 0x{0:x8} is not within the line table bounds [0x{1:x8}, 0x{2:x8})", offset, start, end);
				break;
			}
			if (!mSequences.TryGetValue(lines, var sequences))
			{
				sequences = new .();
				mSequences[lines] = sequences;
				for (let sequence in lines.mSequences)
					sequences.Add(sequence.mStmtSeqOffset);
			}
			if (!sequences.Contains(offset))
				Fail("Invalid DW_AT_LLVM_stmt_sequence offset", "DW_AT_LLVM_stmt_sequence offset 0x{0:x8} does not point to a valid sequence offset in the line table", offset);
		}
		return errors;
	}

	uint32 VerifyForm(DWARFDie die, DWARFFormValue value, References localReferences, References crossReferences)
	{
		let unit = die.mUnit;
		switch (value.mForm)
		{
		case Dwarf.DW_FORM_ref1, Dwarf.DW_FORM_ref2, Dwarf.DW_FORM_ref4, Dwarf.DW_FORM_ref8, Dwarf.DW_FORM_ref_udata:
			let size = unit.NextOffset &- unit.mOffset;
			if (value.mValue < size)
			{
				localReferences.Add((unit.mOffset &+ value.mValue, die.Offset));
				return 0;
			}
			if (Report("Invalid CU offset"))
			{
				Error().Write(Dwarf.FormName(value.mForm)).F(" CU offset 0x{0:x8} is invalid (must be less than CU size of 0x{1:x8}):\n", value.mValue, size);
				Dump(die);
				DumpLine(die);
			}
			return 1;
		case Dwarf.DW_FORM_ref_addr:
			if (value.mValue < unit.mInfoSection.Size)
			{
				crossReferences.Add((value.mValue, die.Offset));
				return 0;
			}
			if (Report("DW_FORM_ref_addr offset out of bounds"))
			{
				Error().Write("DW_FORM_ref_addr offset beyond .debug_info bounds:\n");
				DumpLine(die);
			}
			return 1;
		case Dwarf.DW_FORM_strp, Dwarf.DW_FORM_strx, Dwarf.DW_FORM_strx1, Dwarf.DW_FORM_strx2, Dwarf.DW_FORM_strx3, Dwarf.DW_FORM_strx4, Dwarf.DW_FORM_line_strp:
			if (!(value.AsString case .Err(let error)))
				return 0;
			if (Report("Invalid DW_FORM attribute"))
			{
				Error().Write(mContext.Flat(error)).Write(":\n");
				DumpLine(die);
			}
			return 1;
		default: return 0;
		}
	}

	// .debug_line

	bool VerifyLines()
	{
		mStream.Write("Verifying .debug_line...\n");
		uint32 errors = 0;
		let known = scope Dictionary<uint64, DWARFDie>();
		for (let unit in mContext.InfoUnits)
		{
			if (unit.IsTypeUnit)
				continue;
			let root = unit.Root();
			let start = DWARFFormValue.ToSectionOffset(root.Find(Dwarf.DW_AT_stmt_list));
			if (start == null)
				continue;
			let table = mContext.LineTableForUnit(unit);
			if (start.Value >= mObject.mLine.Size)
				continue;
			if (table == null)
			{
				errors++;
				if (Report("Unparsable .debug_line entry"))
				{
					Error().F(".debug_line[0x{0:x8}] was not able to be parsed for CU:\n", start.Value);
					DumpLine(root);
				}
				continue;
			}
			if (known.TryAdd(start.Value, root))
				continue;
			errors++;
			if (Report("Identical DW_AT_stmt_list section offset"))
			{
				let other = known[start.Value];
				Error().F("two compile unit DIEs, 0x{0:x8} and 0x{1:x8}, have the same DW_AT_stmt_list section offset:\n", other.Offset, root.Offset);
				Dump(other);
				DumpLine(root);
			}
		}
		for (let unit in mContext.InfoUnits)
		{
			if (!unit.IsTypeUnit)
				errors += VerifyLineTable(unit);
		}
		return errors == 0;
	}

	uint32 VerifyLineTable(DWARFUnit unit)
	{
		// Before the table, since a unit that can not be read gives a warning each time.
		let root = unit.Root();
		let table = mContext.LineTableForUnit(unit);
		if (table == null)
			return 0;
		uint32 errors = 0;
		let start = DWARFFormValue.ToSectionOffset(root.Find(Dwarf.DW_AT_stmt_list)).Value;
		OutStream Place(OutStream stream) => stream.F(".debug_line[0x{0:x8}]", start);
		let prologue = table.mPrologue;
		var index = (uint32)prologue.FirstIndex;
		let known = scope Dictionary<String, uint16>();
		defer
		{
			for (let name in known.Keys)
				delete name;
		}
		let compilationDir = unit.CompilationDir;
		for (let file in prologue.mFiles)
		{
			if (file.mDirectory > (.)prologue.mDirectories.Count)
			{
				errors++;
				if (Report("Invalid index in .debug_line->prologue.file_names->dir_idx"))
					Place(Error()).Write(".prologue.file_names[").Dec(index).Write("].dir_idx contains an invalid index: ").Dec(file.mDirectory).Write('\n');
			}
			// Only for the warning about names that are there twice.
			if (mOptions.mVerbose)
			{
				let path = scope String();
				prologue.FileNameByIndex(index, compilationDir, .AbsoluteFilePath, path);
				if (known.TryGetValue(path, let first))
				{
					if (first != index)
						Place(Warning()).Write(".prologue.file_names[").Dec(index).Write("] is a duplicate of file_names[").Dec(first).Write("]\n");
				}
				else
					known.Add(new String(path), (.)index);
			}
			index++;
		}

		if ((table.mRows.Count == 1) && table.mRows[0].mEndSequence)
			return errors;
		uint64 previous = 0;
		for (int i < table.mRows.Count)
		{
			let row = table.mRows[i];
			if (row.mAddress.mAddress < previous)
			{
				errors++;
				if (Report("decreasing address between debug_line rows"))
				{
					Place(Error()).Write(" row[").Dec((.)i).Write("] decreases in address from previous row:\n");
					DWARFLineTable.Row.DumpHeader(mStream, 0);
					if (i > 0)
						table.mRows[i - 1].Dump(mStream);
					row.Dump(mStream);
					mStream.Write('\n');
				}
			}
			if (!prologue.HasFile(row.mFile))
			{
				errors++;
				if (Report("Invalid file index in debug_line"))
				{
					Place(Error()).Write('[').Dec((.)i).Write("] has invalid file index ").Dec(row.mFile).Write(" (valid values are [").Dec((.)prologue.FirstIndex).Write(',')
						.Dec((.)prologue.mFiles.Count).Write((prologue.Version >= 5) ? ")" : "]").Write("):\n");
					DWARFLineTable.Row.DumpHeader(mStream, 0);
					row.Dump(mStream);
					mStream.Write('\n');
				}
			}
			previous = row.mEndSequence ? 0 : row.mAddress.mAddress;
		}
		return errors;
	}

	// .debug_str_offsets

	bool VerifyStringOffsets()
	{
		mStream.Write("Verifying .debug_str_offsets...\n");
		// Split units before version 5 have a table without a header.
		bool? isLegacy64 = null;
		for (let section in mObject.mInfoDWO)
		{
			let data = DWARFDataExtractor(mObject, section, 0);
			uint64 offset = 0;
			InitialLength(data, ref offset, let is64);
			if (data.U16(ref offset) <= 4)
			{
				isLegacy64 = is64;
				break;
			}
		}
		let isGood = VerifyStringOffsets(isLegacy64, ".debug_str_offsets.dwo", mObject.mStrOffsetsDWO, mObject.mStrDWO.mData);
		return VerifyStringOffsets(null, ".debug_str_offsets", mObject.mStrOffsets, mObject.mStr.mData) && isGood;
	}

	bool VerifyStringOffsets(bool? isLegacy64, StringView name, DWARFSection section, Span<uint8> strings)
	{
		let data = DWARFDataExtractor(mObject, section, 0);
		var c = DataExtractor.Cursor(0);
		uint64 next = 0;
		var isGood = true;
		while (true)
		{
			c.mOffset = next;
			let start = next;
			if (start >= data.Size)
				break;
			bool is64;
			uint64 length;
			OutStream Place() => Error().Write(name).F(": contribution 0x{0:X}", start);
			if (isLegacy64 != null)
			{
				is64 = isLegacy64.Value;
				length = data.Size;
				next = start + length;
			}
			else
			{
				length = data.InitialLength(ref c, out is64);
				if (c.HasFailed)
					break;
				if (c.mOffset &+ length > data.Size)
				{
					if (Report("Section contribution length exceeds available space"))
						Place().F(": length exceeds available space (contribution offset (0x{0:X}) + length field space (0x{1:X}) + length (0x{2:X}) == 0x{3:X} > section size 0x{4:X})\n",
							start, c.mOffset - start, length, c.mOffset &+ length, data.Size);
					isGood = false;
					break;
				}
				next = c.mOffset &+ length;
				let version = (uint8)data.U16(ref c);
				if (!c.HasFailed && (version != 5))
				{
					// As a character, like upstream.
					if (Report("Invalid Section version"))
						Place().Write(": invalid version ").Dec(version).Write('\n');
					isGood = false;
					// Upstream does not get further if the length wraps around.
					if (next <= start)
						break;
					continue;
				}
				data.U16(ref c);
			}
			let size = is64 ? 8 : 4;
			let rest = (length &- 4) % (.)size;
			if (rest != 0)
			{
				if (Report("Invalid section contribution length"))
					Place().F(": invalid length ((length (0x{0:X}) - header (0x4)) % offset size 0x{1:X} == 0x{2:X} != 0)\n", length, size, rest);
				isGood = false;
			}
			for (uint64 index = 0; !c.HasFailed && (c.mOffset + (.)size <= next); index++)
			{
				let place = c.mOffset;
				let offset = data.Unsigned(ref c, size);
				if (offset == 0)
					continue;
				if (offset >= (.)strings.Length)
				{
					if (Report("String offset out of bounds of string section"))
						Place().F(": index 0x{0:X}: invalid string offset *0x{1:X} == 0x{2:X}, is beyond the bounds of the string section of length 0x{3:X}\n", index, place, offset, strings.Length);
					continue;
				}
				if (strings[(int)offset - 1] == 0)
					continue;
				if (Report("Section contribution contains invalid string offset"))
					Place().F(": index 0x{0:X}: invalid string offset *0x{1:X} == 0x{2:X}, is neither zero nor immediately following a null character\n", index, place, offset);
				isGood = false;
			}
			if (next <= start)
				break;
		}
		if (c.HasFailed && Report("String offset error"))
			Error().Write(name).Write(": ").F("{0}", c.mError).Write('\n');
		return isGood;
	}

	// Accelerator tables.

	bool VerifyAccelerators()
	{
		void Verify(DWARFSection section, StringView name)
		{
			if (!section.IsEmpty)
				VerifyAppleTable(section, name);
		}
		Verify(mObject.mAppleNames, ".apple_names");
		Verify(mObject.mAppleTypes, ".apple_types");
		Verify(mObject.mAppleNamespaces, ".apple_namespaces");
		Verify(mObject.mAppleObjC, ".apple_objc");
		if (!mObject.mNames.IsEmpty)
			VerifyNames();
		return mErrors.mCount == 0;
	}

	void VerifyAppleTable(DWARFSection section, StringView sectionName)
	{
		let data = DWARFDataExtractor(mObject, section, 0);
		let table = scope AppleAcceleratorTable(mContext, data, mObject.mStr.mData);
		mStream.Write("Verifying ").Write(sectionName).Write("...\n");
		const StringView cTooSmall = "Section is too small to fit a section header";
		if (!data.IsValidOffset(AppleAcceleratorTable.cHeaderSize))
		{
			if (Report(cTooSmall))
				Error().Write("Section is too small to fit a section header.\n");
			return;
		}
		if (table.Extract() case .Err(let error))
		{
			if (Report(cTooSmall))
				Error().Write(mContext.Flat(error)).Write('\n');
			return;
		}
		var offset = table.BucketsBase;
		for (uint32 bucket < table.mBucketCount)
		{
			let index = data.U32(ref offset);
			if ((index >= table.mHashCount) && (index != uint32.MaxValue) && Report("Invalid hash index"))
				Error().F("Bucket[{0}] has invalid hash index: {1}.\n", (int32)bucket, index);
		}
		if (table.mAtoms.IsEmpty)
		{
			if (Report("No atoms"))
				Error().Write("No atoms: failed to read HashData.\n");
			return;
		}
		if (!table.HasValidForms())
		{
			if (Report("Unsupported form"))
				Error().Write("Unsupported form: failed to read HashData.\n");
			return;
		}
		let strings = DataExtractor(mObject.mStr.mData, mObject.mIsLE);
		for (uint32 index < table.mHashCount)
		{
			var place = table.HashesBase + (uint64)index * 4;
			let hash = data.U32(ref place);
			place = table.OffsetsBase + (uint64)index * 4;
			uint64 entry = data.U32(ref place);
			if (!data.IsValidRange(entry, 8) && Report("Invalid HashData offset"))
				Error().F("Hash[{0}] has invalid HashData offset: 0x{1:x8}.\n", (int32)index, entry);
			while (true)
			{
				let stringOffset = data.U32(ref entry);
				if (stringOffset == 0)
					break;
				let count = data.U32(ref entry);
				for (uint32 i < count)
				{
					// Upstream goes on with zeros after the end.
					if (!data.IsValidOffset(entry))
					{
						if (Report("Invalid HashData offset"))
							Error().F("Hash[{0}] has HashData that goes past the end of the section.\n", (int32)index);
						break;
					}
					let (target, tag) = table.ReadAtoms(ref entry);
					let die = mContext.EntryForOffset(target);
					if (!die.IsValid)
					{
						if (Report("Invalid DIE offset"))
						{
							var nameOffset = (uint64)stringOffset;
							let name = strings.CStr(ref nameOffset);
							let bucket = (table.mBucketCount != 0) ? (hash % table.mBucketCount) : uint32.MaxValue;
							Error().Write(sectionName).F(" Bucket[{0}] Hash[{1}] = 0x{2:x8} Str[0] = 0x{3:x8} DIE[{4}] = 0x{5:x8} is not a valid DIE offset for \"", (int32)bucket, (int32)index, hash, stringOffset, (int32)i, target)
								.Write((name.Ptr == null) ? "<NULL>" : name).Write("\".\n");
						}
						continue;
					}
					if ((tag != 0) && (die.Tag != tag) && Report("Mismatched Tag in accellerator table"))
					{
						TagName(Error().Write("Tag "), tag);
						TagName(mStream.Write(" in accelerator table does not match Tag "), die.Tag);
						mStream.Write(" of DIE[").Dec(i).Write("].\n");
					}
				}
			}
		}
	}

	void VerifyNames()
	{
		let table = scope DWARFDebugNames(mContext, .(mObject, mObject.mNames, 0), mObject.mStr.mData);
		mStream.Write("Verifying .debug_names...\n");
		if (table.Extract() case .Err(let error))
		{
			if (Report("Accelerator Table Error"))
				Error().Write(mContext.Flat(error)).Write('\n');
			return;
		}
		let previous = mErrors.mCount;
		VerifyUnitLists(table);
		for (let index in table.mIndexes)
			VerifyBuckets(index);
		for (let index in table.mIndexes)
			VerifyNameAbbreviations(index);
		if (mErrors.mCount != previous)
			return;

		// The split units, by the offsets of the units they belong to.
		let splitUnits = scope Dictionary<uint64, DWARFUnit>();
		for (let unit in mContext.InfoUnits)
		{
			if (!unit.IsTypeUnit && (unit.Version >= 5) && (unit.DWOId != null))
				splitUnits[unit.mOffset] = unit.NonSkeletonRoot().mUnit;
		}
		LoadUnits();
		for (let index in table.mIndexes)
		{
			for (uint32 name = 1; name <= index.mNameCount; name++)
				VerifyEntries(index, name, splitUnits);
		}
		for (let index in table.mIndexes)
			VerifyCompleteness(index);
	}

	/// Reads all entries, so that errors come in the same order as from upstream.
	void LoadUnits()
	{
		// Asking for units that can not be read gives the same warnings each time.
		void Load(DWARFContext context, bool isDWO)
		{
			for (let unit in (isDWO ? context.DWOUnits : context.NormalUnits).mUnits)
			{
				unit.Root();
				// This can report an error.
				let address = unit.BaseAddress;
			}
			for (let unit in (isDWO ? context.DWOUnits : context.NormalUnits).mUnits)
			{
				if (unit.TryLoad(false) case .Err(let error))
					mContext.Error(error);
			}
		}
		Load(mContext, false);
		for (let unit in mContext.InfoUnits)
		{
			if (unit.IsTypeUnit || (unit.DWOId == null))
				continue;
			let split = unit.NonSkeletonRoot();
			if (!split.IsValid)
				continue;
			Load(split.mUnit.mContext, true);
			if (split.mUnit.mContext.CUIndex.IsValid)
				break;
		}
	}

	OutStream NameIndexError(DWARFDebugNames.NameIndex index) => Error().F("Name Index @ 0x{0:x}", index.mOffset);

	void VerifyUnitLists(DWARFDebugNames table)
	{
		// Upstream counts them first, which gives the warnings for damaged units once more.
		let units = scope HashSet<uint64>((.)mContext.InfoUnits.Length);
		for (let unit in mContext.InfoUnits)
		{
			if (!unit.IsTypeUnit)
				units.Add(unit.mOffset);
		}
		let indexes = scope Dictionary<uint64, uint64>();
		for (let index in table.mIndexes)
		{
			if (index.mUnitCount == 0)
			{
				if (Report("Name Index doesn't index any CU"))
					NameIndexError(index).Write(" does not index any CU\n");
				continue;
			}
			for (uint32 i < index.mUnitCount)
			{
				let offset = index.UnitOffset(i);
				if (!units.Contains(offset))
				{
					if (Report("Name Index references non-existing CU"))
						NameIndexError(index).F(" references a non-existing CU @ 0x{0:x}\n", offset);
				}
				else if (!indexes.TryGetValue(offset, let other))
					indexes[offset] = index.mOffset;
				else if ((other != 0) && Report("Duplicate Name Index"))
					NameIndexError(index).F(" references a CU @ 0x{0:x}, but this CU is already indexed by Name Index @ 0x{1:x}\n", offset, other);
			}
		}
		for (let unit in mContext.InfoUnits)
		{
			if (!unit.IsTypeUnit && !indexes.ContainsKey(unit.mOffset))
				Warning().F("CU @ 0x{0:x} not covered by any Name Index\n", unit.mOffset);
		}
	}

	void VerifyBuckets(DWARFDebugNames.NameIndex index)
	{
		if (index.mBucketCount == 0)
		{
			Warning().F("Name Index @ 0x{0:x} does not contain a hash table.\n", index.mOffset);
			return;
		}
		// Where the names of each bucket start.
		let starts = scope List<(uint32 bucket, uint32 name)>();
		var isGood = true;
		for (uint32 bucket < index.mBucketCount)
		{
			let name = index.BucketEntry(bucket);
			if (name > index.mNameCount)
			{
				isGood = false;
				if (Report("Name Index Bucket contains invalid value"))
					Error().F("Bucket {0} of Name Index @ 0x{1:x} contains invalid value {2}. Valid range is [0, {3}].\n", bucket, index.mOffset, name, index.mNameCount);
			}
			else if (name > 0)
				starts.Add((bucket, name));
		}
		if (!isGood)
			return;
		StableSort.Sort<(uint32 bucket, uint32 name)>(starts, scope (a, b) => a.name <=> b.name);
		starts.Add((index.mBucketCount, index.mNameCount + 1));

		uint32 uncovered = 1;
		for (let (bucket, first) in starts)
		{
			if ((first > uncovered) && Report("Name table entries uncovered by hash table"))
				NameIndexError(index).F(": Name table entries [{0}, {1}] are not covered by the hash table.\n", uncovered, first - 1);
			if (bucket == index.mBucketCount)
				break;
			let firstHash = index.HashOf(first);
			if ((firstHash % index.mBucketCount != bucket) && Report("Name Index point to mismatched hash value"))
				NameIndexError(index).F(": Bucket {0} is not empty but points to a mismatched hash value 0x{1:x} (belonging to bucket {2}).\n", bucket, firstHash, firstHash % index.mBucketCount);
			var name = first;
			for (; name <= index.mNameCount; name++)
			{
				let hash = index.HashOf(name);
				if (hash % index.mBucketCount != bucket)
					break;
				let text = index.NameOf(name);
				let expected = DJB.FoldedHash(text);
				if ((expected != hash) && Report("String hash doesn't match Name Index hash"))
					NameIndexError(index).Write(": String (").Write(text).F(") at index {0} hashes to 0x{1:x}, but the Name Index hash is 0x{2:x}\n", name, expected, hash);
			}
			uncovered = Math.Max(uncovered, name);
		}
	}

	/// The order in which upstream goes through its hash table of abbreviations.
	static void HashOrder(List<DWARFDebugNames.Abbreviation> items, List<DWARFDebugNames.Abbreviation> table)
	{
		void Insert(DWARFDebugNames.Abbreviation item)
		{
			let mask = (uint32)table.Count - 1;
			var place = (item.mCode &* 37) & mask;
			for (uint32 step = 1; table[place] != null; step++)
				place = (place + step) & mask;
			table[place] = item;
		}
		table.Count = 64;
		let previous = scope List<DWARFDebugNames.Abbreviation>();
		for (let item in items)
		{
			if ((@item.Index + 1) * 4 >= table.Count * 3)
			{
				previous.Set(table);
				table.Clear();
				table.Count = previous.Count * 2;
				for (let known in previous)
				{
					if (known != null)
						Insert(known);
				}
			}
			Insert(item);
		}
	}

	void VerifyNameAbbreviations(DWARFDebugNames.NameIndex index)
	{
		let abbreviations = scope List<DWARFDebugNames.Abbreviation>();
		HashOrder(index.mAbbreviations, abbreviations);
		let attributes = scope HashSet<uint32>();
		for (let abbreviation in abbreviations)
		{
			if (abbreviation == null)
				continue;
			OutStream Place(OutStream stream) => stream.F("NameIndex @ 0x{0:x}: Abbreviation 0x{1:x}", index.mOffset, abbreviation.mCode);
			if (Dwarf.TagName(abbreviation.mTag).IsEmpty)
				Place(Warning()).Write(" references an unknown tag: ").Write(Dwarf.Tag(.. scope .(), abbreviation.mTag)).Write(".\n");
			attributes.Clear();
			for (let (attribute, form) in abbreviation.mAttributes)
			{
				if (!attributes.Add(attribute))
				{
					if (Report("NameIndex Abbreviateion contains multiple attributes"))
						Place(Error()).Write(" contains multiple ").Write(Dwarf.Index(.. scope .(), attribute)).Write(" attributes.\n");
					continue;
				}
				let formName = Dwarf.Form(.. scope .(), form);
				let attributeName = Dwarf.Index(.. scope .(), attribute);
				const StringView cUnexpected = "Unexpected NameIndex Abbreviation";
				DWARFFormValue.Class kind = .Constant;
				StringView kindName = "constant";
				if (Dwarf.FormName(form).IsEmpty)
				{
					if (Report("Unknown NameIndex Abbreviation"))
						Place(Error()).Write(": ").Write(attributeName).Write(" uses an unknown form: ").Write(formName).Write(".\n");
					continue;
				}
				switch (attribute)
				{
				case Dwarf.DW_IDX_type_hash:
					if ((form != Dwarf.DW_FORM_data8) && Report(cUnexpected))
						Place(Error()).Write(": DW_IDX_type_hash uses an unexpected form ").Write(formName).Write(" (should be DW_FORM_data8).\n");
					continue;
				case Dwarf.DW_IDX_parent:
					if ((form != Dwarf.DW_FORM_flag_present) && (form != Dwarf.DW_FORM_ref4) && Report(cUnexpected))
						Place(Error()).Write(": DW_IDX_parent uses an unexpected form ").Write(formName).Write(" (should be DW_FORM_ref4 or DW_FORM_flag_present).\n");
					continue;
				case Dwarf.DW_IDX_compile_unit, Dwarf.DW_IDX_type_unit: break;
				case Dwarf.DW_IDX_die_offset:
					kind = .Reference;
					kindName = "reference";
				default:
					Place(Warning()).Write(" contains an unknown index attribute: ").Write(attributeName).Write(".\n");
					continue;
				}
				if (!DWARFFormValue(form).Is(kind) && Report(cUnexpected))
					Place(Error()).Write(": ").Write(attributeName).Write(" uses an unexpected form ").Write(formName).Write(" (expected form class ").Write(kindName).Write(").\n");
			}
			if ((index.mUnitCount > 1) && !attributes.Contains(Dwarf.DW_IDX_compile_unit) && !attributes.Contains(Dwarf.DW_IDX_type_unit)
				&& Report("Abbreviation contains no attribute"))
			{
				Error().F("NameIndex @ 0x{0:x}: Indexing multiple compile units and abbreviation 0x{1:x} has no DW_IDX_compile_unit or DW_IDX_type_unit attribute.\n", index.mOffset, abbreviation.mCode);
			}
			if (!attributes.Contains(Dwarf.DW_IDX_die_offset) && Report("Abbreviate in NameIndex missing attribute"))
				Place(Error()).Write(" has no DW_IDX_die_offset attribute.\n");
		}
	}

	/// The part of a name before its template parameters. Empty if there are none.
	static StringView WithoutTemplateParameters(StringView name)
	{
		if (!name.EndsWith('>') || !name.Contains('<') || name.EndsWith("<=>"))
			return "";
		int toSkip = 1;
		int left = 0;
		int right = 0;
		for (int i < name.Length)
		{
			if (name[i] == '>')
				right++;
			if (name[i] != '<')
				continue;
			left++;
			if (name.Substring(i).StartsWith("<=>"))
				toSkip++;
		}
		toSkip += Math.Max(left - right, 0);
		int end = 0;
		for (int i < toSkip)
		{
			let found = name.IndexOf('<', end);
			// Upstream starts again from the front.
			end = found + 1;
		}
		return (end == 0) ? name : name.Substring(0, end - 1);
	}

	void Names(DWARFDie die, List<StringView> names, bool withStripped, bool withObjC, bool withLinkageName)
	{
		let name = die.ShortName;
		if (name.Ptr != null)
		{
			names.Add(name);
			if (withStripped)
			{
				let stripped = WithoutTemplateParameters(name);
				if (!stripped.IsEmpty)
					names.Add(stripped);
			}
			let space = name.IndexOf(' ');
			if (withObjC && (name.Length > 2) && ((name[0] == '-') || (name[0] == '+')) && (name[1] == '[') && (space >= 2) && (space + 1 < name.Length))
			{
				let className = name.Substring(2, space - 2);
				let selector = name.Substring(space + 1);
				names.Add(className);
				names.Add(selector.Substring(0, selector.Length - 1));
				let category = className.IndexOf('(');
				if (className.EndsWith(')') && (category >= 0))
				{
					names.Add(className.Substring(0, category));
					// Without the space, as upstream has it.
					names.Add(mContext.mText.Own(scope String(name, 0, category + 2)..Append(selector)));
				}
			}
		}
		else if (die.Tag == Dwarf.DW_TAG_namespace)
			names.Add("(anonymous namespace)");
		if (withLinkageName)
		{
			let linkageName = die.LinkageName;
			if (linkageName.Ptr != null)
				names.Add(linkageName);
		}
	}

	void VerifyEntries(DWARFDebugNames.NameIndex index, uint32 number, Dictionary<uint64, DWARFUnit> splitUnits)
	{
		let name = index.NameOf(number);
		if (name.Ptr == null)
		{
			if (Report("Unable to get string associated with name"))
				NameIndexError(index).F(": Unable to get string associated with name {0}.\n", number);
			return;
		}
		uint32 count = 0;
		let entry = scope DWARFDebugNames.Entry();
		var offset = index.EntryOffsetOf(number);
		while (true)
		{
			let start = offset;
			if (index.ReadEntry(ref offset, entry) case .Err(let error))
			{
				EndOfEntries(index, number, name, error, count > 0);
				return;
			}
			count++;
			VerifyEntry(index, name, entry, start, splitUnits);
		}
	}

	void EndOfEntries(DWARFDebugNames.NameIndex index, uint32 number, StringView name, StringView error, bool hasEntries)
	{
		if (error == DWARFDebugNames.NameIndex.cSentinel)
		{
			if (!hasEntries && Report("NameIndex Name is not associated with any entries"))
				NameIndexError(index).F(": Name {0} (", number).Write(name).Write(") is not associated with any entries.\n");
		}
		else if (Report("Uncategorized NameIndex error"))
			NameIndexError(index).F(": Name {0} (", number).Write(name).Write("): ").Write(error).Write('\n');
	}

	static StringView DWOName(DWARFDie die) => DWARFFormValue.ToString(die.Find(Dwarf.DW_AT_dwo_name, Dwarf.DW_AT_GNU_dwo_name));

	void VerifyEntry(DWARFDebugNames.NameIndex index, StringView name, DWARFDebugNames.Entry entry, uint64 start, Dictionary<uint64, DWARFUnit> splitUnits)
	{
		OutStream Place() => NameIndexError(index).F(": Entry @ 0x{0:x}", start);
		let unitIndex = entry.RelatedCUIndex;
		let typeIndex = entry.TUIndex;
		if ((unitIndex != null) && (unitIndex.Value >= index.mUnitCount))
		{
			if (Report("Name Index entry contains invalid CU index"))
				Place().F(" contains an invalid CU index ({0}).\n", unitIndex.Value);
			return;
		}
		let localCount = index.mLocalTypeUnitCount;
		if ((typeIndex != null) && (typeIndex.Value >= localCount &+ index.mForeignTypeUnitCount))
		{
			if (Report("Name Index entry contains invalid TU index"))
				Place().F(" contains an invalid TU index ({0}).\n", typeIndex.Value);
			return;
		}
		let isForeign = (typeIndex != null) && (typeIndex.Value >= localCount);
		uint64 unitOffset;
		if ((typeIndex != null) && !isForeign)
			unitOffset = index.LocalTypeUnitOffset((.)typeIndex.Value);
		else if (unitIndex != null)
			unitOffset = index.UnitOffset((.)unitIndex.Value);
		else
		{
			if (isForeign && Report("Name Index entry contains foreign TU index with invalid CU index"))
				Place().F(" contains an foreign TU index ({0}) with no CU index.\n", typeIndex.Value);
			return;
		}
		// For a unit that was removed.
		if (unitOffset == uint32.MaxValue)
			return;
		let unit = mContext.NormalUnits.ForOffset(unitOffset);
		if ((unit == null) || (unit.mOffset != unitOffset))
		{
			if (Report("Name Index entry contains invalid CU or TU offset"))
				Place().F(" contains an invalid CU or TU offset 0x{0:x}.\n", unitOffset);
			return;
		}
		var full = unit;
		if ((unit.DWOId != null) && splitUnits.TryGetValue(unit.mOffset, let split) && (split != null))
			full = split;
		let root = unit.Root();
		if ((unit.DWOId != null) && !full.mIsDWO)
		{
			if (Report("Unable to get load .dwo file"))
				Place().Write(" unable to load .dwo file \"").Write(DWOName(root)).F("\" for DWARF unit @ 0x{0:x}.\n", unitOffset);
			return;
		}
		if (isForeign)
		{
			let context = full.mContext;
			let signature = index.ForeignTypeUnitSignature((.)typeIndex.Value - localCount);
			full = context.TypeUnitForHash(signature, true);
			// Upstream crashes.
			if (full == null)
			{
				if (Report("Name Index entry contains invalid TU index"))
					Place().F(" refers to a type unit 0x{0:x16} that does not exist.\n", signature);
				return;
			}
			// A package has only one of the type units with this signature.
			if (context.CUIndex.IsValid && (DWOName(root) != DWOName(full.Root())))
				return;
		}
		let offset = full.mOffset &+ (entry.UnitOffsetOfEntry ?? 0);
		if (offset >= full.NextOffset)
		{
			if (Report("NameIndex relative DIE offset too large"))
				Place().F(" references a DIE @ 0x{0:x} when CU or TU ends at 0x{1:x}.\n", offset, full.NextOffset);
			return;
		}
		let die = full.EntryForOffset(offset);
		if (!die.IsValid)
		{
			if (Report("NameIndex references nonexistent DIE"))
				Place().F(" references a non-existing DIE @ 0x{0:x}.\n", offset);
			return;
		}
		if ((die.Tag != entry.Tag) && Report("Name Index contains mismatched Tag of DIE"))
			Place().F(": mismatched Tag of DIE @ 0x{0:x}: index - ", offset).Write(Dwarf.Tag(.. scope .(), entry.Tag)).Write("; debug_info - ").Write(Dwarf.Tag(.. scope .(), die.Tag)).Write(".\n");
		let names = scope List<StringView>();
		Names(die, names, die.IsSubroutine, true, true);
		if (names.Contains(name) || !Report("Name Index contains mismatched name of DIE"))
			return;
		Place().F(": mismatched Name of DIE @ 0x{0:x}: index - ", offset).Write(name).Write("; debug_info - ");
		for (let found in names)
			mStream.Write((@found.Index > 0) ? ", " : "").Write(found);
		mStream.Write(".\n");
	}

	/// Whether all entries that need one have a name.
	void VerifyCompleteness(DWARFDebugNames.NameIndex index)
	{
		let known = scope HashSet<NamedOffset>();
		let entry = scope DWARFDebugNames.Entry();
		for (uint32 number = 1; number <= index.mNameCount; number++)
		{
			let name = index.NameOf(number);
			var offset = index.EntryOffsetOf(number);
			while (true)
			{
				if (index.ReadEntry(ref offset, entry) case .Err(let error))
				{
					EndOfEntries(index, number, name, error, true);
					break;
				}
				let target = entry.UnitOffsetOfEntry;
				if (target != null)
					known.Add(.(name, target.Value));
			}
		}
		for (uint32 i < index.mUnitCount)
		{
			var unit = mContext.NormalUnits.ForOffset(index.UnitOffset(i));
			if ((unit == null) || unit.IsTypeUnit)
				continue;
			if (unit.DWOId != null)
			{
				let split = unit.NonSkeletonRoot(false);
				if (unit.Root() == split)
					continue;
				unit = split.mUnit;
			}
			if (unit == null)
				continue;
			let count = unit.Entries.Count;
			for (int k < count)
				VerifyCompleteness(.(unit, (.)k), index, known);
		}
	}

	void VerifyCompleteness(DWARFDie die, DWARFDebugNames.NameIndex index, HashSet<NamedOffset> known)
	{
		if (die.IsNull || (die.Find(Dwarf.DW_AT_declaration) != null))
			return;
		switch (die.Tag)
		{
		// Unnamed ones and those that belong to others are left out, as the standard says.
		case Dwarf.DW_TAG_compile_unit, Dwarf.DW_TAG_module, Dwarf.DW_TAG_formal_parameter, Dwarf.DW_TAG_template_value_parameter, Dwarf.DW_TAG_template_type_parameter,
			Dwarf.DW_TAG_GNU_template_parameter_pack, Dwarf.DW_TAG_GNU_template_template_param, Dwarf.DW_TAG_member, Dwarf.DW_TAG_enumerator, Dwarf.DW_TAG_imported_declaration:
			return;
		case Dwarf.DW_TAG_subprogram, Dwarf.DW_TAG_inlined_subroutine, Dwarf.DW_TAG_label:
			if (die.FindRecursively(Dwarf.DW_AT_low_pc, Dwarf.DW_AT_high_pc, Dwarf.DW_AT_ranges, Dwarf.DW_AT_entry_pc) == null)
				return;
		case Dwarf.DW_TAG_variable:
			if (!IsIndexableVariable(die))
				return;
		}
		let names = scope List<StringView>();
		Names(die, names, false, false, die.IsSubroutine);
		for (let name in names)
		{
			if (known.Contains(.(name, die.Offset - die.mUnit.mOffset)))
				continue;
			if (Report("Name Index DIE entry missing name", Dwarf.TagName(die.Tag)))
				NameIndexError(index).F(": Entry for DIE @ 0x{0:x} (", die.Offset).Write(Dwarf.Tag(.. scope .(), die.Tag)).Write(") with name ").Write(name).Write(" missing.\n");
		}
	}

	/// Whether the location is an address.
	bool IsIndexableVariable(DWARFDie die)
	{
		let locations = scope List<DWARFLocationExpression>();
		if (die.Locations(Dwarf.DW_AT_location, locations) case .Err)
			return false;
		let unit = die.mUnit;
		for (let entry in locations)
		{
			let data = DataExtractor(entry.mExpression, mObject.mIsLE, unit.AddressSize);
			for (var expression = DWARFExpression(data, unit.AddressSize, unit.mParams.OffsetSize); !expression.IsAtEnd; expression.Next())
			{
				let code = expression.mOperation.mCode;
				if (!expression.mOperation.mIsError && ((code == Dwarf.DW_OP_addr) || (code == Dwarf.DW_OP_form_tls_address) || (code == Dwarf.DW_OP_GNU_push_tls_address)))
					return true;
			}
		}
		return false;
	}
}
