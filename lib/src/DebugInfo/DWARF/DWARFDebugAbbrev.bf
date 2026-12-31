// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFDebugAbbrev.cpp and llvm/lib/DebugInfo/DWARF/DWARFAbbreviationDeclaration.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// What entries with one abbreviation code look like.
class DWARFAbbreviation
{
	public struct Attribute
	{
		public uint16 mAttribute, mForm;
		/// The size of the value, or -1 if it depends on the unit or on the value.
		public int8 mByteSize;
		public int64 mImplicitConst;

		public bool IsImplicitConst => mForm == Dwarf.DW_FORM_implicit_const;

		public int ByteSize(DwarfFormParams unit) => IsImplicitConst ? 0 : ((mByteSize >= 0) ? mByteSize : unit.FixedSize(mForm));
	}

	public uint32 mCode;
	public uint16 mTag;
	public uint8 mCodeSize;
	public bool mHasChildren;
	public List<Attribute> mAttributes = new .() ~ delete _;

	/// The size of all attributes together, if they have sizes that are the same in each entry of a unit.
	bool mIsFixed = true;
	int mFixedBytes, mAddrs, mRefAddrs, mOffsets;

	/// Null at the end of the set.
	public static Result<DWARFAbbreviation, StringView> Extract(DWARFContext context, DataExtractor data, ref uint64 offset)
	{
		var c = DataExtractor.Cursor(offset);
		defer { offset = c.mOffset; }
		let code = (uint32)data.ULEB128(ref c);
		if (c.HasFailed)
			return .Err(context.Text("{}", c.mError));
		if (code == 0)
			return null;
		let result = new DWARFAbbreviation();
		result.mCode = code;
		result.mCodeSize = (.)(c.mOffset - offset);
		if (result.ReadRest(context, data, ref c) case .Err(let error))
		{
			delete result;
			return .Err(error);
		}
		return result;
	}

	Result<void, StringView> ReadRest(DWARFContext context, DataExtractor data, ref DataExtractor.Cursor c)
	{
		mTag = (.)data.ULEB128(ref c);
		if (!c.HasFailed && (mTag == 0))
			return .Err("abbreviation declaration requires a non-null tag");
		mHasChildren = data.U8(ref c) == Dwarf.DW_CHILDREN_yes;
		while (!c.HasFailed && data.IsValidOffset(c.mOffset))
		{
			let attribute = (uint16)data.ULEB128(ref c);
			let form = (uint16)data.ULEB128(ref c);
			if (c.HasFailed)
				break;
			if ((attribute == 0) && (form == 0))
				return .Ok;
			if ((attribute == 0) || (form == 0))
				return .Err("malformed abbreviation declaration attribute. Either the attribute or the form is zero while the other is not");
			var row = Attribute() { mAttribute = attribute, mForm = form, mByteSize = -1 };
			switch (form)
			{
			case Dwarf.DW_FORM_implicit_const:
				// A constant that cannot be read is zero.
				row.mImplicitConst = data.SLEB128(ref c.mOffset);
			case Dwarf.DW_FORM_addr: mAddrs++;
			case Dwarf.DW_FORM_ref_addr: mRefAddrs++;
			case Dwarf.DW_FORM_strp, Dwarf.DW_FORM_GNU_ref_alt, Dwarf.DW_FORM_GNU_strp_alt, Dwarf.DW_FORM_line_strp, Dwarf.DW_FORM_sec_offset, Dwarf.DW_FORM_strp_sup:
				mOffsets++;
			default:
				row.mByteSize = (.)DwarfFormParams(0, 0, false).FixedSize(form);
				if (row.mByteSize >= 0)
					mFixedBytes += row.mByteSize;
				else
					mIsFixed = false;
			}
			mAttributes.Add(row);
		}
		if (c.HasFailed)
			return .Err(context.Text("{}", c.mError));
		return .Err("abbreviation declaration attribute list was not terminated with a null entry");
	}

	/// The size of all attributes, or -1.
	public int FixedAttributesSize(DwarfFormParams unit) => !mIsFixed ? -1 : (mFixedBytes + mAddrs * unit.mAddrSize + mRefAddrs * unit.RefAddrSize + mOffsets * unit.OffsetSize);

	public int FindAttribute(uint32 attribute)
	{
		for (int i < mAttributes.Count)
		{
			if (mAttributes[i].mAttribute == attribute)
				return i;
		}
		return -1;
	}

	/// Where the value of an attribute is in an entry.
	public uint64 AttributeOffset(int index, uint64 entryOffset, DWARFUnit unit)
	{
		let data = unit.InfoExtractor;
		var offset = entryOffset + mCodeSize;
		for (int i < index)
		{
			let size = mAttributes[i].ByteSize(unit.mParams);
			if (size >= 0)
				offset += (.)size;
			else
				DWARFFormValue.Skip(mAttributes[i].mForm, data, ref offset, unit.mParams);
		}
		return offset;
	}

	public DWARFFormValue? AttributeValue(int index, uint64 offset, DWARFUnit unit)
	{
		let row = mAttributes[index];
		if (row.IsImplicitConst)
			return DWARFFormValue(row.mForm, (.)row.mImplicitConst);
		var value = DWARFFormValue(row.mForm);
		var place = offset;
		if (!value.Extract(unit.InfoExtractor, ref place, unit.mParams, unit.mContext, unit))
			return null;
		return value;
	}

	public DWARFFormValue? FindValue(uint64 entryOffset, uint32 attribute, DWARFUnit unit)
	{
		let index = FindAttribute(attribute);
		if (index < 0)
			return null;
		return AttributeValue(index, AttributeOffset(index, entryOffset, unit), unit);
	}

	public void Dump(OutStream stream)
	{
		let text = scope String();
		text.AppendF("[{}] ", mCode);
		Dwarf.Tag(text, mTag);
		text.Append("\tDW_CHILDREN_", mHasChildren ? "yes" : "no", "\n");
		for (let row in mAttributes)
		{
			text.Append('\t');
			Dwarf.Attribute(text, row.mAttribute);
			text.Append('\t');
			Dwarf.Form(text, row.mForm);
			if (row.IsImplicitConst)
				text.AppendF("\t{}", row.mImplicitConst);
			text.Append('\n');
		}
		stream.Write(text).Write('\n');
	}
}

/// The abbreviations that a unit uses.
class DWARFAbbreviationSet
{
	public uint64 mOffset;
	public List<DWARFAbbreviation> mItems = new .() ~ DeleteContainerAndItems!(_);
	/// Codes usually follow each other. For sets where they do not there is an index.
	Dictionary<uint32, DWARFAbbreviation> mByCode ~ delete _;

	public Result<void, StringView> Extract(DWARFContext context, DataExtractor data, ref uint64 offset)
	{
		mOffset = offset;
		bool isInOrder = true;
		while (true)
		{
			let item = Try!(DWARFAbbreviation.Extract(context, data, ref offset));
			if (item == null)
				break;
			if (!mItems.IsEmpty && (mItems.Back.mCode + 1 != item.mCode))
				isInOrder = false;
			mItems.Add(item);
		}
		if (!isInOrder)
		{
			mByCode = new .();
			for (let item in mItems)
				mByCode.TryAdd(item.mCode, item);
		}
		return .Ok;
	}

	public DWARFAbbreviation Find(uint32 code)
	{
		if (mByCode != null)
			return mByCode.TryGetValue(code, let item) ? item : null;
		if (mItems.IsEmpty || (code < mItems[0].mCode) || (code - mItems[0].mCode >= (.)mItems.Count))
			return null;
		return mItems[(.)(code - mItems[0].mCode)];
	}

	/// The codes of the set, like 1-5, 7.
	public void CodeRange(String strBuffer)
	{
		for (int i = 0; i < mItems.Count;)
		{
			let start = mItems[i].mCode;
			var end = start;
			strBuffer.AppendF("{}", start);
			while ((++i < mItems.Count) && (mItems[i].mCode == end + 1))
				end++;
			if (start != end)
				strBuffer.AppendF("-{}", end);
			if (i < mItems.Count)
				strBuffer.Append(", ");
		}
	}
}

/// The section .debug_abbrev.
class DWARFDebugAbbrev
{
	readonly DWARFContext mContext;
	readonly DataExtractor mData;
	/// Whether sets can still be read: not after all of them have been.
	bool mIsOpen = true;
	Dictionary<uint64, DWARFAbbreviationSet> mSets = new .() ~ DeleteDictionaryAndValues!(_);

	public this(DWARFContext context, DataExtractor data)
	{
		mContext = context;
		mData = data;
	}

	/// Reads all sets.
	public Result<void, StringView> Parse()
	{
		if (!mIsOpen)
			return .Ok;
		mIsOpen = false;
		uint64 offset = 0;
		while (mData.IsValidOffset(offset))
		{
			let start = offset;
			let set = new DWARFAbbreviationSet();
			if (set.Extract(mContext, mData, ref offset) case .Err(let error))
			{
				delete set;
				return .Err(error);
			}
			if (!mSets.TryAdd(start, set))
				delete set;
		}
		return .Ok;
	}

	public void Dump(OutStream stream)
	{
		Parse().IgnoreError();
		if (mSets.IsEmpty)
		{
			stream.Write("< EMPTY >\n");
			return;
		}
		let offsets = scope List<uint64>(mSets.Keys);
		offsets.Sort();
		for (let offset in offsets)
		{
			stream.F("Abbrev table for offset: 0x{0:x8}\n", offset);
			for (let item in mSets[offset].mItems)
				item.Dump(stream);
		}
	}

	/// Goes through the sets that are known, by offset.
	public void ForEachSet(delegate void(DWARFAbbreviationSet) visit)
	{
		let offsets = scope List<uint64>(mSets.Keys);
		offsets.Sort();
		for (let offset in offsets)
			visit(mSets[offset]);
	}

	/// The set at an offset, or null.
	public DWARFAbbreviationSet Find(uint64 offset) => (TryFind(offset) case .Ok(let set)) ? set : null;

	public Result<DWARFAbbreviationSet, StringView> TryFind(uint64 offset)
	{
		if (mSets.TryGetValue(offset, let known))
			return known;
		if (!mIsOpen || (offset >= mData.Size))
			return .Err("the abbreviation offset into the .debug_abbrev section is not valid");
		var place = offset;
		let set = new DWARFAbbreviationSet();
		if (set.Extract(mContext, mData, ref place) case .Err(let error))
		{
			delete set;
			return .Err(error);
		}
		mSets.Add(offset, set);
		return set;
	}
}
