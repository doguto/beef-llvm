// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFAcceleratorTable.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// The hash tables of .apple_names and similar sections.
class AppleAcceleratorTable
{
	public const uint64 cHeaderSize = 20;
	const uint32 cMagic = 0x48415348;

	readonly DWARFContext mContext;
	readonly DWARFDataExtractor mData;
	readonly DataExtractor mStrings;

	public uint32 mMagic, mBucketCount, mHashCount, mHeaderDataLength;
	public uint16 mVersion, mHashFunction;
	public uint64 mEntryOffsetBase;
	/// What each entry consists of.
	public List<(uint16 type, uint32 form)> mAtoms = new .() ~ delete _;
	public uint32 mEntrySize;
	/// Whether the header could be read.
	public bool mIsValid;

	public this(DWARFContext context, DWARFDataExtractor data, Span<uint8> strings)
	{
		mContext = context;
		mData = data;
		mStrings = .(strings, data.mIsLE);
	}

	DwarfFormParams Format => .(mVersion, 0, false);
	public uint64 BucketsBase => cHeaderSize + mHeaderDataLength;
	public uint64 HashesBase => BucketsBase + (uint64)mBucketCount * 4;
	public uint64 OffsetsBase => HashesBase + (uint64)mHashCount * 4;

	public Result<void, StringView> Extract()
	{
		uint64 offset = 0;
		if (!mData.IsValidOffset(cHeaderSize))
			return .Err("Section too small: cannot read header.");
		mMagic = mData.U32(ref offset);
		mVersion = mData.U16(ref offset);
		mHashFunction = mData.U16(ref offset);
		mBucketCount = mData.U32(ref offset);
		mHashCount = mData.U32(ref offset);
		mHeaderDataLength = mData.U32(ref offset);
		// This is stricter than upstream where the size of the buckets does not fit into 32 bits.
		if ((mBucketCount == 0) || !mData.IsValidOffset(BucketsBase + (uint64)(mBucketCount - 1) * 4))
			return .Err("Section too small: cannot read buckets and hashes.");
		mEntryOffsetBase = mData.U32(ref offset);
		let count = mData.U32(ref offset);
		for (uint32 i < count)
		{
			let type = mData.U16(ref offset);
			let form = (uint32)mData.U16(ref offset);
			mAtoms.Add((type, form));
			let size = Format.FixedSize(form);
			if (size < 0)
				return .Err(mContext.Text("Unsupported form:{}", Dwarf.FormName(form)));
			mEntrySize += (.)size;
		}
		mIsValid = true;
		return .Ok;
	}

	/// Whether the values that have a meaning are numbers.
	public bool HasValidForms()
	{
		for (let atom in mAtoms)
		{
			switch (atom.type)
			{
			case Dwarf.DW_ATOM_die_offset, Dwarf.DW_ATOM_die_tag, Dwarf.DW_ATOM_type_flags:
				let value = DWARFFormValue(atom.form);
				if ((!value.Is(.Constant) && !value.Is(.Flag)) || (atom.form == Dwarf.DW_FORM_sdata))
					return false;
			}
		}
		return true;
	}

	/// The offset and the tag of an entry as they are stored. The offset is the highest value if there is none.
	public (uint64 entry, uint32 tag) ReadAtoms(ref uint64 offset)
	{
		var result = (entry: uint64.MaxValue, tag: (uint32)0);
		for (let atom in mAtoms)
		{
			var value = DWARFFormValue(atom.form);
			value.Extract(mData, ref offset, Format, mContext, null);
			if (atom.type == Dwarf.DW_ATOM_die_offset)
				result.entry = value.AsUnsigned ?? uint64.MaxValue;
			else if (atom.type == Dwarf.DW_ATOM_die_tag)
				result.tag = (uint16)(value.AsUnsigned ?? 0);
		}
		return result;
	}

	/// False at the end of a list.
	bool DumpName(ScopedPrinter w, ref uint64 offset)
	{
		let start = offset;
		if (!mData.IsValidRange(offset, 4))
		{
			w.Text("Incorrectly terminated list.");
			return false;
		}
		var stringOffset = mData.Relocated(ref offset, 4);
		if (stringOffset == 0)
			return false;
		w.ObjectBegin(scope String()..AppendF("Name@0x{0:x}", start));
		defer w.ObjectEnd();
		w.StartLine().F("String: 0x{0:x8} \"", stringOffset).Write(mStrings.CStr(ref stringOffset)).Write("\"\n");
		let count = mData.U32(ref offset);
		for (uint32 i < count)
		{
			// Upstream goes on with an error for each of the entries.
			if (offset >= mData.Size)
			{
				mContext.Error(mContext.Text("the entries for the name at offset 0x{0:x} exceed the section", start));
				return false;
			}
			w.ArrayBegin(scope String()..AppendF("Data {}", i));
			for (let atom in mAtoms)
			{
				let stream = w.StartLine().Write("Atom[").Dec((.)@atom.Index).Write("]: ");
				var value = DWARFFormValue(atom.form);
				if (value.Extract(mData, ref offset, Format, null, null))
				{
					value.Dump(stream, .());
					if (value.AsUnsigned != null)
					{
						let name = Dwarf.AtomValue(atom.type, (uint32)value.AsUnsigned.Value);
						if (!name.IsEmpty)
							stream.Write(" (").Write(name).Write(')');
					}
				}
				else
					stream.Write("Error extracting the value");
				stream.Write('\n');
			}
			w.ArrayEnd();
		}
		return true;
	}

	public void Dump(OutStream stream)
	{
		if (!mIsValid)
			return;
		let w = scope ScopedPrinter(stream);
		w.ObjectBegin("Header");
		w.Hex("Magic", mMagic);
		w.Hex("Version", mVersion);
		w.Hex("Hash function", mHashFunction);
		w.Number("Bucket count", mBucketCount);
		w.Number("Hashes count", mHashCount);
		w.Number("HeaderData length", mHeaderDataLength);
		w.ObjectEnd();
		w.Number("DIE offset base", mEntryOffsetBase);
		w.Number("Number of atoms", (.)mAtoms.Count);
		w.Number("Size of each hash data entry", mEntrySize);
		w.ArrayBegin("Atoms");
		let text = scope String();
		for (let atom in mAtoms)
		{
			w.ObjectBegin(scope String()..AppendF("Atom {}", @atom.Index));
			var name = Dwarf.Name(DwarfNames.cAtom, atom.type);
			if (atom.type == Dwarf.DW_ATOM_type_type_flags)
				name = "DW_ATOM_type_flags";
			if (!name.IsEmpty)
				w.Text("Type", name);
			else
				w.StartLine().F("Type: DW_ATOM_unknown_{0:x}\n", atom.type);
			w.Text("Form", text..Clear()..Append(Dwarf.Form(.. scope .(), atom.form)));
			w.ObjectEnd();
		}
		w.ArrayEnd();

		var bucketOffset = BucketsBase;
		for (uint32 bucket < mBucketCount)
		{
			let first = mData.U32(ref bucketOffset);
			w.ArrayBegin(text..Clear()..AppendF("Bucket {}", bucket));
			defer w.ArrayEnd();
			if (first == uint32.MaxValue)
			{
				w.Text("EMPTY");
				continue;
			}
			for (uint32 index = first; index < mHashCount; index++)
			{
				var hashOffset = HashesBase + (uint64)index * 4;
				var offsetsOffset = OffsetsBase + (uint64)index * 4;
				if (!mData.IsValidRange(hashOffset, 4))
				{
					mContext.Error(mContext.Text("the hashes for bucket {} exceed the section", bucket));
					break;
				}
				let hash = mData.U32(ref hashOffset);
				if (hash % mBucketCount != bucket)
					break;
				uint64 offset = mData.U32(ref offsetsOffset);
				w.ArrayBegin(text..Clear()..AppendF("Hash 0x{0:x}", hash));
				if (!mData.IsValidOffset(offset))
					w.Text("Invalid section offset");
				else
					while (DumpName(w, ref offset)) {}
				w.ArrayEnd();
			}
		}
	}

	/// The offset in .debug_info of the entry at an offset in this section.
	uint64? EntryOffset(uint64 offset)
	{
		var place = offset;
		for (let atom in mAtoms)
		{
			var value = DWARFFormValue(atom.form);
			value.Extract(mData, ref place, Format, mContext, null);
			if (atom.type != Dwarf.DW_ATOM_die_offset)
				continue;
			switch (atom.form)
			{
			case Dwarf.DW_FORM_ref1, Dwarf.DW_FORM_ref2, Dwarf.DW_FORM_ref4, Dwarf.DW_FORM_ref8, Dwarf.DW_FORM_ref_udata:
				return value.mValue &+ mEntryOffsetBase;
			default: return value.AsSectionOffset;
			}
		}
		return null;
	}

	bool TryU32(ref uint64 offset, out uint32 value, bool isRelocated = false)
	{
		var c = DataExtractor.Cursor(offset);
		value = isRelocated ? (.)mData.Relocated(ref c, 4) : mData.U32(ref c);
		offset = c.mOffset;
		return !c.HasFailed;
	}

	bool TryString(uint64 offset, out StringView text)
	{
		var c = DataExtractor.Cursor(offset);
		text = mStrings.CStr(ref c);
		return !c.HasFailed;
	}

	/// The offsets in .debug_info of the entries with a name.
	public void Find(StringView name, List<uint64> found)
	{
		if (!mIsValid)
			return;
		let hash = DJB.Hash(name);
		var offset = BucketsBase + (uint64)(hash % mBucketCount) * 4;
		if (!TryU32(ref offset, var index))
			return;
		for (;; index++)
		{
			if (index >= mHashCount)
				return;
			offset = HashesBase + (uint64)index * 4;
			if (!TryU32(ref offset, let other) || (other % mBucketCount != hash % mBucketCount))
				return;
			if (other == hash)
				break;
		}
		offset = OffsetsBase + (uint64)index * 4;
		if (!TryU32(ref offset, let dataOffset))
			return;
		offset = dataOffset;
		while (TryU32(ref offset, let stringOffset, true) && (stringOffset != 0))
		{
			if (!TryString(stringOffset, let text))
				return;
			if (!TryU32(ref offset, let count))
				return;
			if (text == name)
			{
				for (uint32 i = 0; (i < count) && (mEntrySize != 0) && (offset < mData.Size); i++)
				{
					let entry = EntryOffset(offset);
					if (entry != null)
						found.Add(entry.Value);
					offset += mEntrySize;
				}
				return;
			}
			offset += (uint64)(uint32)(count &* mEntrySize);
		}
	}

	/// Goes through all entries.
	public void ForEach(delegate void(StringView name, uint64 entryOffset) visit)
	{
		if (!mIsValid)
			return;
		for (uint32 index < mHashCount)
		{
			var offset = OffsetsBase + (uint64)index * 4;
			if (!TryU32(ref offset, let dataOffset))
				return;
			offset = dataOffset;
			while (true)
			{
				if (!TryU32(ref offset, let stringOffset, true))
					return;
				if (stringOffset == 0)
					break;
				if (!TryU32(ref offset, let count) || (count == 0))
					return;
				let hasName = TryString(stringOffset, let name);
				for (uint32 i = 0; i < count; i++)
				{
					if (offset >= mData.Size)
						return;
					let entry = EntryOffset(offset);
					if (hasName && (entry != null))
						visit(name, entry.Value);
					offset += mEntrySize;
					if (mEntrySize == 0)
						break;
				}
			}
		}
	}
}

/// The section .debug_names.
class DWARFDebugNames
{
	public class Abbreviation
	{
		public uint32 mCode, mTag;
		public uint64 mOffset;
		public List<(uint32 index, uint32 form)> mAttributes = new .() ~ delete _;
	}

	/// An entry for a name.
	public class Entry
	{
		public NameIndex mIndex;
		public Abbreviation mAbbreviation;
		public List<DWARFFormValue> mValues = new .() ~ delete _;

		public uint32 Tag => mAbbreviation.mTag;

		public DWARFFormValue? Find(uint32 index)
		{
			for (let attribute in mAbbreviation.mAttributes)
			{
				if (attribute.index == index)
					return mValues[@attribute.Index];
			}
			return null;
		}

		public bool HasParent => Find(Dwarf.DW_IDX_parent) != null;
		public uint64? UnitOffsetOfEntry
		{
			get
			{
				let value = Find(Dwarf.DW_IDX_die_offset);
				return (value == null) ? null : value.Value.AsReference;
			}
		}

		public uint64? RelatedCUIndex
		{
			get
			{
				let value = Find(Dwarf.DW_IDX_compile_unit);
				if (value != null)
					return value.Value.AsUnsigned;
				return (mIndex.mUnitCount == 1) ? 0 : null;
			}
		}

		public uint64? TUIndex => DWARFFormValue.ToUnsigned(Find(Dwarf.DW_IDX_type_unit));
		public uint64? CUIndex => (Find(Dwarf.DW_IDX_type_unit) != null) ? null : RelatedCUIndex;

		uint64? UnitOffset(uint64? index) => ((index == null) || (index.Value >= mIndex.mUnitCount)) ? null : mIndex.UnitOffset((.)index.Value);
		public uint64? CUOffset => UnitOffset(CUIndex);
		public uint64? RelatedCUOffset => UnitOffset(RelatedCUIndex);

		public uint64? LocalTUOffset
		{
			get
			{
				let index = TUIndex;
				return ((index == null) || (index.Value >= mIndex.mLocalTypeUnitCount)) ? null : mIndex.LocalTypeUnitOffset((.)index.Value);
			}
		}

		public uint64? ForeignTUSignature
		{
			get
			{
				let index = TUIndex;
				if ((index == null) || (index.Value < mIndex.mLocalTypeUnitCount) || (index.Value - mIndex.mLocalTypeUnitCount >= mIndex.mForeignTypeUnitCount))
					return null;
				return mIndex.ForeignTypeUnitSignature((.)(index.Value - mIndex.mLocalTypeUnitCount));
			}
		}

		public void Dump(ScopedPrinter w)
		{
			w.StartLine().Write("Abbrev: ").Hex(mAbbreviation.mCode).Write('\n');
			w.Text("Tag", Dwarf.Tag(.. scope .(), Tag));
			for (let attribute in mAbbreviation.mAttributes)
			{
				let stream = w.StartLine().Write(Dwarf.Index(.. scope .(), attribute.index)).Write(": ");
				let value = mValues[@attribute.Index];
				if (attribute.index != Dwarf.DW_IDX_parent)
					value.Dump(stream, .());
				else if (value.mForm == Dwarf.DW_FORM_flag_present)
					stream.Write("<parent not indexed>");
				else
				{
					var offset = mIndex.mEntriesBase &+ value.mValue;
					let absolute = offset;
					if (mIndex.ReadEntry(ref offset, scope .()) case .Err)
						stream.Write("<invalid offset data>");
					else
						stream.Write("Entry @ ").Hex(absolute);
				}
				stream.Write('\n');
			}
		}
	}

	public class NameIndex
	{
		/// The error for the end of a list of entries.
		public const StringView cSentinel = "Sentinel";

		public readonly DWARFDebugNames mSection;
		/// Where the table starts.
		public readonly uint64 mOffset;
		public uint64 mLength;
		public bool mIs64;
		public uint16 mVersion;
		public uint32 mUnitCount, mLocalTypeUnitCount, mForeignTypeUnitCount, mBucketCount, mNameCount, mAbbreviationsSize;
		public StringView mAugmentation;
		public uint64 mUnitsBase, mBucketsBase, mHashesBase, mStringOffsetsBase, mEntryOffsetsBase, mEntriesBase;
		public List<Abbreviation> mAbbreviations = new .() ~ DeleteContainerAndItems!(_);
		Dictionary<uint32, Abbreviation> mByCode = new .() ~ delete _;

		public this(DWARFDebugNames section, uint64 offset)
		{
			mSection = section;
			mOffset = offset;
		}

		int OffsetSize => mIs64 ? 8 : 4;
		public uint64 NextOffset => mOffset &+ (mIs64 ? 12 : 4) &+ mLength;

		public Result<void, StringView> Extract()
		{
			let data = mSection.mData;
			let context = mSection.mContext;
			var c = DataExtractor.Cursor(mOffset);
			mLength = data.InitialLength(ref c, out mIs64);
			mVersion = data.U16(ref c);
			data.Skip(ref c, 2);
			mUnitCount = data.U32(ref c);
			mLocalTypeUnitCount = data.U32(ref c);
			mForeignTypeUnitCount = data.U32(ref c);
			mBucketCount = data.U32(ref c);
			mNameCount = data.U32(ref c);
			mAbbreviationsSize = data.U32(ref c);
			let augmentationSize = (data.U32(ref c) &+ 3) & ~(uint32)3;
			if (c.HasFailed)
				return .Err(context.Text("parsing .debug_names header at 0x{0:x}: {1}", mOffset, c.mError));
			if (!data.IsValidRange(c.mOffset, augmentationSize))
				return .Err(context.Text("parsing .debug_names header at 0x{0:x}: cannot read header augmentation", mOffset));
			let augmentation = data.Bytes(ref c, augmentationSize);
			mAugmentation = .((char8*)augmentation.Ptr, augmentation.Length);

			mUnitsBase = c.mOffset;
			mBucketsBase = mUnitsBase + ((uint64)mUnitCount + mLocalTypeUnitCount) * (.)OffsetSize + (uint64)mForeignTypeUnitCount * 8;
			mHashesBase = mBucketsBase + (uint64)mBucketCount * 4;
			mStringOffsetsBase = mHashesBase + ((mBucketCount > 0) ? (uint64)mNameCount * 4 : 0);
			mEntryOffsetsBase = mStringOffsetsBase + (uint64)mNameCount * (.)OffsetSize;
			var offset = mEntryOffsetsBase + (uint64)mNameCount * (.)OffsetSize;
			if (!data.IsValidRange(offset, mAbbreviationsSize))
				return .Err("Section too small: cannot read abbreviations.");
			mEntriesBase = offset + mAbbreviationsSize;

			while (true)
			{
				if (offset >= mEntriesBase)
					return .Err("Incorrectly terminated abbreviation table.");
				let start = offset;
				let code = (uint32)data.ULEB128(ref offset);
				if (code == 0)
					return .Ok;
				let abbreviation = mAbbreviations.Add(.. new .());
				abbreviation.mCode = code;
				abbreviation.mOffset = start;
				abbreviation.mTag = (uint16)data.ULEB128(ref offset);
				while (true)
				{
					if (offset >= mEntriesBase)
						return .Err("Incorrectly terminated abbreviation table.");
					let index = (uint16)data.ULEB128(ref offset);
					let form = (uint16)data.ULEB128(ref offset);
					if ((index == 0) && (form == 0))
						break;
					abbreviation.mAttributes.Add((index, form));
				}
				if (!mByCode.TryAdd(code, abbreviation))
					return .Err("Duplicate abbreviation code.");
			}
		}

		public uint64 UnitOffset(uint32 index)
		{
			var offset = mUnitsBase + (uint64)index * (.)OffsetSize;
			return mSection.mData.Relocated(ref offset, OffsetSize);
		}

		public uint64 LocalTypeUnitOffset(uint32 index)
		{
			var offset = mUnitsBase + ((uint64)mUnitCount + index) * (.)OffsetSize;
			return mSection.mData.Relocated(ref offset, OffsetSize);
		}

		public uint64 ForeignTypeUnitSignature(uint32 index)
		{
			var offset = mUnitsBase + ((uint64)mUnitCount + mLocalTypeUnitCount) * (.)OffsetSize + (uint64)index * 8;
			return mSection.mData.U64(ref offset);
		}

		/// The number of the first name in a bucket. Names are counted from one, and zero means none.
		public uint32 BucketEntry(uint32 bucket)
		{
			var offset = mBucketsBase + (uint64)bucket * 4;
			return mSection.mData.U32(ref offset);
		}

		public uint32 HashOf(uint32 name)
		{
			var offset = mHashesBase + (uint64)(name - 1) * 4;
			return mSection.mData.U32(ref offset);
		}

		public uint64 StringOffsetOf(uint32 name)
		{
			var offset = mStringOffsetsBase + (uint64)(name - 1) * (.)OffsetSize;
			return mSection.mData.Relocated(ref offset, OffsetSize);
		}

		/// Where the entries for a name start.
		public uint64 EntryOffsetOf(uint32 name)
		{
			var offset = mEntryOffsetsBase + (uint64)(name - 1) * (.)OffsetSize;
			return mSection.mData.Unsigned(ref offset, OffsetSize) &+ mEntriesBase;
		}

		public StringView NameOf(uint32 name)
		{
			var offset = StringOffsetOf(name);
			return mSection.mStrings.CStr(ref offset);
		}

		/// The error is cSentinel at the end of a list.
		public Result<void, StringView> ReadEntry(ref uint64 offset, Entry entry)
		{
			let data = mSection.mData;
			if (!data.IsValidOffset(offset))
				return .Err("Incorrectly terminated entry list.");
			let code = (uint32)data.ULEB128(ref offset);
			if (code == 0)
				return .Err(cSentinel);
			if (!mByCode.TryGetValue(code, let abbreviation))
				return .Err("Invalid abbreviation.");
			entry.mIndex = this;
			entry.mAbbreviation = abbreviation;
			entry.mValues.Clear();
			for (let attribute in abbreviation.mAttributes)
			{
				var value = DWARFFormValue(attribute.form);
				if (!value.Extract(data, ref offset, .(mVersion, 0, mIs64), null, null))
					return .Err("Error extracting index attribute values.");
				entry.mValues.Add(value);
			}
			return .Ok;
		}

		void DumpName(ScopedPrinter w, uint32 name, Entry entry, uint32? hash)
		{
			w.ObjectBegin(scope String()..AppendF("Name {}", name));
			if (hash != null)
				w.Hex("Hash", hash.Value);
			w.StartLine().F("String: 0x{0:x8} \"", StringOffsetOf(name)).Write(NameOf(name)).Write("\"\n");
			var offset = EntryOffsetOf(name);
			while (true)
			{
				let start = offset;
				if (ReadEntry(ref offset, entry) case .Err(let error))
				{
					if (error != cSentinel)
						w.StartLine().Write(error);
					break;
				}
				w.ObjectBegin(scope String()..AppendF("Entry @ 0x{0:x}", start));
				entry.Dump(w);
				w.ObjectEnd();
			}
			w.ObjectEnd();
		}

		public void Dump(ScopedPrinter w)
		{
			let text = scope String();
			w.ObjectBegin(text..AppendF("Name Index @ 0x{0:x}", mOffset));
			w.ObjectBegin("Header");
			w.Hex("Length", mLength);
			w.Text("Format", Dwarf.FormatName(mIs64));
			w.Number("Version", mVersion);
			w.Number("CU count", mUnitCount);
			w.Number("Local TU count", mLocalTypeUnitCount);
			w.Number("Foreign TU count", mForeignTypeUnitCount);
			w.Number("Bucket count", mBucketCount);
			w.Number("Name count", mNameCount);
			w.Hex("Abbreviations table size", mAbbreviationsSize);
			w.StartLine().Write("Augmentation: '").Write(mAugmentation).Write("'\n");
			w.ObjectEnd();

			w.ArrayBegin("Compilation Unit offsets");
			for (uint32 i < mUnitCount)
				w.StartLine().F("CU[{0}]: 0x{1:x8}\n", i, UnitOffset(i));
			w.ArrayEnd();
			if (mLocalTypeUnitCount != 0)
			{
				w.ArrayBegin("Local Type Unit offsets");
				for (uint32 i < mLocalTypeUnitCount)
					w.StartLine().F("LocalTU[{0}]: 0x{1:x8}\n", i, LocalTypeUnitOffset(i));
				w.ArrayEnd();
			}
			if (mForeignTypeUnitCount != 0)
			{
				w.ArrayBegin("Foreign Type Unit signatures");
				for (uint32 i < mForeignTypeUnitCount)
					w.StartLine().F("ForeignTU[{0}]: 0x{1:x16}\n", i, ForeignTypeUnitSignature(i));
				w.ArrayEnd();
			}

			w.ArrayBegin("Abbreviations");
			for (let abbreviation in mAbbreviations)
			{
				w.ObjectBegin(text..Clear()..AppendF("Abbreviation 0x{0:x}", abbreviation.mCode));
				w.Text("Tag", Dwarf.Tag(.. text..Clear(), abbreviation.mTag));
				for (let attribute in abbreviation.mAttributes)
					w.StartLine().Write(Dwarf.Index(.. text..Clear(), attribute.index)).Write(": ").Write(Dwarf.Form(.. scope .(), attribute.form)).Write('\n');
				w.ObjectEnd();
			}
			w.ArrayEnd();

			let entry = scope Entry();
			for (uint32 bucket < mBucketCount)
			{
				w.ArrayBegin(text..Clear()..AppendF("Bucket {}", bucket));
				var name = BucketEntry(bucket);
				if (name == 0)
					w.Text("EMPTY");
				else if (name > mNameCount)
					w.Text("Name index is invalid");
				else
				{
					for (; name <= mNameCount; name++)
					{
						let hash = HashOf(name);
						if (hash % mBucketCount != bucket)
							break;
						DumpName(w, name, entry, hash);
					}
				}
				w.ArrayEnd();
			}
			if (mBucketCount == 0)
			{
				w.Text("Hash table not present");
				for (uint32 name = 1; name <= mNameCount; name++)
					DumpName(w, name, entry, null);
			}
			w.ObjectEnd();
		}

		bool HasName(uint32 name, StringView wanted)
		{
			let offset = StringOffsetOf(name);
			let strings = mSection.mStrings;
			if (!strings.IsValidRange(offset, (.)wanted.Length + 1) || (strings.mData[(int)offset + wanted.Length] != 0))
				return false;
			return StringView((char8*)strings.mData.Ptr + (int)offset, wanted.Length) == wanted;
		}

		/// Where the entries for a name start.
		uint64? FindEntries(StringView name, uint32 hash)
		{
			if (mBucketCount == 0)
			{
				for (uint32 i = 1; i <= mNameCount; i++)
				{
					if (HasName(i, name))
						return EntryOffsetOf(i);
				}
				return null;
			}
			let bucket = hash % mBucketCount;
			var index = BucketEntry(bucket);
			if (index == 0)
				return null;
			for (; index <= mNameCount; index++)
			{
				let other = HashOf(index);
				if (other % mBucketCount != bucket)
					return null;
				if ((other == hash) && HasName(index, name))
					return EntryOffsetOf(index);
			}
			return null;
		}

		/// Goes through the entries for a name.
		public void Find(StringView name, uint32 hash, delegate void(Entry entry) visit)
		{
			let start = FindEntries(name, hash);
			if (start == null)
				return;
			var offset = start.Value;
			let entry = scope Entry();
			while (ReadEntry(ref offset, entry) case .Ok)
				visit(entry);
		}
	}

	readonly DWARFContext mContext;
	public readonly DWARFDataExtractor mData;
	public readonly DataExtractor mStrings;
	public List<NameIndex> mIndexes = new .() ~ DeleteContainerAndItems!(_);

	public this(DWARFContext context, DWARFDataExtractor data, Span<uint8> strings)
	{
		mContext = context;
		mData = data;
		mStrings = .(strings, data.mIsLE);
	}

	/// The tables before an error stay.
	public Result<void, StringView> Extract()
	{
		uint64 offset = 0;
		while (mData.IsValidOffset(offset))
		{
			let index = new NameIndex(this, offset);
			if (index.Extract() case .Err(let error))
			{
				delete index;
				return .Err(error);
			}
			mIndexes.Add(index);
			if (index.NextOffset <= offset)
				return .Err("The length of a name index is invalid.");
			offset = index.NextOffset;
		}
		return .Ok;
	}

	public void Dump(OutStream stream)
	{
		let w = scope ScopedPrinter(stream);
		for (let index in mIndexes)
			index.Dump(w);
	}

	/// Goes through the entries for a name.
	public void Find(StringView name, delegate void(Entry entry) visit)
	{
		let hash = DJB.FoldedHash(name);
		for (let index in mIndexes)
			index.Find(name, hash, visit);
	}
}
