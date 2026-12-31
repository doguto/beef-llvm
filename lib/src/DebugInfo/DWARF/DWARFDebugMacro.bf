// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFDebugMacro.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// The lists of .debug_macro or .debug_macinfo.
class DWARFDebugMacro
{
	const uint32 cInvalid = uint32.MaxValue;
	const uint8 cOffsetSize = 1, cHasLineOffset = 2, cHasOperandsTable = 4;

	public struct Entry
	{
		public uint32 mType;
		/// The line, the offset of an import or the number of an extension.
		public uint64 mValue;
		public uint64 mFile;
		public StringView mText;
	}

	public class MacroList
	{
		public uint64 mOffset, mLineOffset;
		public uint16 mVersion;
		public uint8 mFlags;
		public List<Entry> mEntries = new .() ~ delete _;

		public bool Is64 => (mFlags & cOffsetSize) != 0;
	}

	readonly bool mIsMacro;
	public List<MacroList> mLists = new .() ~ DeleteContainerAndItems!(_);

	public this(bool isMacro)
	{
		mIsMacro = isMacro;
	}

	/// The units and the strings are for .debug_macro only.
	public Result<void, StringView> Parse(DWARFContext context, Span<DWARFUnit> units, Span<uint8> strings, DWARFDataExtractor data)
	{
		uint64 offset = 0;
		let unitsByOffset = scope Dictionary<uint64, DWARFUnit>();
		if (mIsMacro && !data.mData.IsEmpty)
		{
			for (let unit in units)
			{
				if (unit.IsTypeUnit)
					continue;
				let start = DWARFFormValue.ToSectionOffset(unit.Root(false).Find(Dwarf.DW_AT_macros));
				if (start != null)
					unitsByOffset.TryAdd(start.Value, unit);
			}
		}
		let stringData = DataExtractor(strings, data.mIsLE);
		MacroList list = null;
		while (data.IsValidOffset(offset))
		{
			let start = offset;
			if (list == null)
			{
				list = mLists.Add(.. new .());
				list.mOffset = offset;
				if (mIsMacro)
				{
					list.mVersion = data.U16(ref offset);
					let flags = data.U8(ref offset);
					if ((flags & cHasOperandsTable) != 0)
						return .Err("opcode_operands_table is not supported");
					list.mFlags = flags;
					if ((flags & cHasLineOffset) != 0)
						list.mLineOffset = data.Unsigned(ref offset, list.Is64 ? 8 : 4);
				}
			}
			Entry entry = default;
			entry.mType = (uint32)data.ULEB128(ref offset);
			if (entry.mType == 0)
			{
				list.mEntries.Add(entry);
				list = null;
				// Upstream would try the same place again without an end.
				if (offset == start)
					return .Err(context.Text("the type of the entry at offset 0x{0:x} can not be read", start));
				continue;
			}
			let offsetSize = list.Is64 ? 8 : 4;
			var isKnown = true;
			switch (entry.mType)
			{
			case Dwarf.DW_MACRO_define, Dwarf.DW_MACRO_undef:
				entry.mValue = data.ULEB128(ref offset);
				entry.mText = data.CStr(ref offset);
			case Dwarf.DW_MACRO_define_strp, Dwarf.DW_MACRO_undef_strp:
				isKnown = mIsMacro;
				if (!isKnown)
					break;
				entry.mValue = data.ULEB128(ref offset);
				var place = data.Relocated(ref offset, offsetSize);
				entry.mText = stringData.CStr(ref place);
			case Dwarf.DW_MACRO_define_strx, Dwarf.DW_MACRO_undef_strx:
				isKnown = mIsMacro;
				if (!isKnown)
					break;
				entry.mValue = data.ULEB128(ref offset);
				if (!unitsByOffset.TryGetValue(list.mOffset, let unit))
					return .Err("Macro contribution of the unit not found");
				var place = Try!(unit.StringOffsetItem((uint32)data.ULEB128(ref offset)));
				entry.mText = DataExtractor(unit.mStringSection.mData, data.mIsLE).CStr(ref place);
			case Dwarf.DW_MACRO_start_file:
				entry.mValue = data.ULEB128(ref offset);
				entry.mFile = data.ULEB128(ref offset);
			case Dwarf.DW_MACRO_end_file:
			case Dwarf.DW_MACRO_import: entry.mValue = data.Relocated(ref offset, offsetSize);
			case Dwarf.DW_MACINFO_vendor_ext:
				entry.mValue = data.ULEB128(ref offset);
				entry.mText = data.CStr(ref offset);
			default: isKnown = false;
			}
			if (!isKnown)
				entry.mType = cInvalid;
			list.mEntries.Add(entry);
			if (!isKnown)
				return .Ok;
		}
		return .Ok;
	}

	public void Dump(OutStream stream)
	{
		int indent = 0;
		for (let list in mLists)
		{
			stream.F("0x{0:x8}:\n", list.mOffset);
			if (mIsMacro)
			{
				stream.F("macro header: version = 0x{0:x4}, flags = 0x{1:x2}, format = ", list.mVersion, list.mFlags).Write(Dwarf.FormatName(list.Is64));
				if ((list.mFlags & cHasLineOffset) != 0)
					stream.Write(", debug_line_offset = ").Hex(list.mLineOffset, list.Is64 ? 18 : 10);
				stream.Write('\n');
			}
			for (let entry in list.mEntries)
			{
				if ((indent > 0) && (entry.mType == Dwarf.DW_MACINFO_end_file))
					indent--;
				stream.Indent(indent * 2);
				if (entry.mType == Dwarf.DW_MACINFO_start_file)
					indent++;
				if (mIsMacro)
					stream.Write((list.mVersion < 5) ? Dwarf.Name(DwarfNames.cGnuMacro, entry.mType) : Dwarf.Name(DwarfNames.cMacro, entry.mType));
				else
					stream.Write((entry.mType == cInvalid) ? "DW_MACINFO_invalid" : Dwarf.Name(DwarfNames.cMacinfo, entry.mType));
				switch (entry.mType)
				{
				case Dwarf.DW_MACRO_define, Dwarf.DW_MACRO_undef, Dwarf.DW_MACRO_define_strp, Dwarf.DW_MACRO_undef_strp, Dwarf.DW_MACRO_define_strx,
					Dwarf.DW_MACRO_undef_strx:
					stream.Write(" - lineno: ").Dec(entry.mValue).Write(" macro: ").Write(entry.mText);
				case Dwarf.DW_MACRO_start_file: stream.Write(" - lineno: ").Dec(entry.mValue).Write(" filenum: ").Dec(entry.mFile);
				case Dwarf.DW_MACRO_import: stream.Write(" - import offset: ").Hex(entry.mValue, list.Is64 ? 18 : 10);
				case Dwarf.DW_MACINFO_vendor_ext: stream.Write(" - constant: ").Dec(entry.mValue).Write(" string: ").Write(entry.mText);
				}
				stream.Write('\n');
			}
		}
	}
}
