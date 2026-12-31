// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFFormValue.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// The value of an attribute, in the form that it has in the file.
struct DWARFFormValue
{
	public enum Class { case Unknown, Address, Block, Constant, String, Flag, Reference, Indirect, SectionOffset, Exprloc; }

	static class Classes
	{
		/// By the number of the form.
		public static readonly Class[0x2D] cRows = .(
			.Unknown, .Address, .Unknown, .Block, .Block, .Constant, .Constant, .Constant,
			.String, .Block, .Block, .Constant, .Flag, .Constant, .String, .Constant,
			.Reference, .Reference, .Reference, .Reference, .Reference, .Reference, .Indirect, .SectionOffset,
			.Exprloc, .Flag, .String, .Address, .Reference, .String, .Constant, .String,
			.Reference, .Constant, .SectionOffset, .SectionOffset, .Reference, .String, .String, .String,
			.String, .Address, .Address, .Address, .Address);
	}

	public uint32 mForm;
	/// The value, or the size of a block.
	public uint64 mValue;
	public uint64 mSection = 0;
	/// The bytes of a block or of a string that is in place.
	public Span<uint8> mBytes = default;
	public DWARFUnit mUnit = null;
	public DWARFContext mContext = null;
	public bool mIs64 = false;

	public this(uint32 form, uint64 value = 0)
	{
		mForm = form;
		mValue = value;
	}

	public this(StringView text)
	{
		mForm = Dwarf.DW_FORM_string;
		mValue = 0;
		mBytes = .((uint8*)text.Ptr, text.Length);
	}

	public StringView InlineText => .((char8*)mBytes.Ptr, mBytes.Length);

	/// False if the form is unknown.
	public static bool Skip(uint32 form, DataExtractor data, ref uint64 offset, DwarfFormParams format)
	{
		var form;
		while (true)
		{
			switch (form)
			{
			case Dwarf.DW_FORM_exprloc, Dwarf.DW_FORM_block: offset &+= data.ULEB128(ref offset);
			case Dwarf.DW_FORM_block1: offset &+= data.U8(ref offset);
			case Dwarf.DW_FORM_block2: offset &+= data.U16(ref offset);
			case Dwarf.DW_FORM_block4: offset &+= data.U32(ref offset);
			case Dwarf.DW_FORM_string: data.CStr(ref offset);
			case Dwarf.DW_FORM_sdata: data.SLEB128(ref offset);
			case Dwarf.DW_FORM_udata, Dwarf.DW_FORM_ref_udata, Dwarf.DW_FORM_strx, Dwarf.DW_FORM_addrx, Dwarf.DW_FORM_loclistx, Dwarf.DW_FORM_rnglistx,
				Dwarf.DW_FORM_GNU_addr_index, Dwarf.DW_FORM_GNU_str_index:
				data.ULEB128(ref offset);
			case Dwarf.DW_FORM_LLVM_addrx_offset:
				data.ULEB128(ref offset);
				offset += 4;
			case Dwarf.DW_FORM_indirect:
				form = (uint16)data.ULEB128(ref offset);
				continue;
			default:
				let size = format.FixedSize(form);
				if (size < 0)
					return false;
				offset += (.)size;
			}
			return true;
		}
	}

	public bool Extract(DWARFDataExtractor data, ref uint64 offset, DwarfFormParams format, DWARFContext context, DWARFUnit unit) mut
	{
		mContext = context;
		mUnit = unit;
		mIs64 = format.mIs64;
		mBytes = default;
		var c = DataExtractor.Cursor(offset);
		defer { offset = c.mOffset; }
		bool isBlock = false;
		while (true)
		{
			switch (mForm)
			{
			case Dwarf.DW_FORM_addr: mValue = data.Relocated(ref c, format.mAddrSize, out mSection);
			case Dwarf.DW_FORM_ref_addr: mValue = data.Relocated(ref c, format.RefAddrSize, out mSection);
			case Dwarf.DW_FORM_exprloc, Dwarf.DW_FORM_block:
				mValue = data.ULEB128(ref c);
				isBlock = true;
			case Dwarf.DW_FORM_block1:
				mValue = data.U8(ref c);
				isBlock = true;
			case Dwarf.DW_FORM_block2:
				mValue = data.U16(ref c);
				isBlock = true;
			case Dwarf.DW_FORM_block4:
				mValue = data.U32(ref c);
				isBlock = true;
			case Dwarf.DW_FORM_data16:
				mValue = 16;
				isBlock = true;
			case Dwarf.DW_FORM_data1, Dwarf.DW_FORM_ref1, Dwarf.DW_FORM_flag, Dwarf.DW_FORM_strx1, Dwarf.DW_FORM_addrx1: mValue = data.U8(ref c);
			case Dwarf.DW_FORM_data2, Dwarf.DW_FORM_ref2, Dwarf.DW_FORM_strx2, Dwarf.DW_FORM_addrx2: mValue = data.U16(ref c);
			case Dwarf.DW_FORM_strx3, Dwarf.DW_FORM_addrx3: mValue = data.Unsigned(ref c, 3);
			case Dwarf.DW_FORM_data4, Dwarf.DW_FORM_ref4, Dwarf.DW_FORM_ref_sup4, Dwarf.DW_FORM_strx4, Dwarf.DW_FORM_addrx4: mValue = data.Relocated(ref c, 4);
			case Dwarf.DW_FORM_data8, Dwarf.DW_FORM_ref8, Dwarf.DW_FORM_ref_sup8: mValue = data.Relocated(ref c, 8);
			case Dwarf.DW_FORM_sdata: mValue = (.)data.SLEB128(ref c);
			case Dwarf.DW_FORM_udata, Dwarf.DW_FORM_ref_udata, Dwarf.DW_FORM_rnglistx, Dwarf.DW_FORM_loclistx, Dwarf.DW_FORM_GNU_addr_index,
				Dwarf.DW_FORM_GNU_str_index, Dwarf.DW_FORM_addrx, Dwarf.DW_FORM_strx:
				mValue = data.ULEB128(ref c);
			case Dwarf.DW_FORM_LLVM_addrx_offset:
				mValue = data.ULEB128(ref c) << 32;
				mValue |= data.U32(ref c);
			case Dwarf.DW_FORM_string:
				let text = data.CStr(ref c);
				mBytes = .((uint8*)text.Ptr, text.Length);
			case Dwarf.DW_FORM_indirect:
				mForm = (uint16)data.ULEB128(ref c);
				if (!c.HasFailed)
					continue;
			case Dwarf.DW_FORM_strp, Dwarf.DW_FORM_sec_offset, Dwarf.DW_FORM_GNU_ref_alt, Dwarf.DW_FORM_GNU_strp_alt, Dwarf.DW_FORM_line_strp, Dwarf.DW_FORM_strp_sup:
				mValue = data.Relocated(ref c, format.OffsetSize);
			case Dwarf.DW_FORM_flag_present: mValue = 1;
			case Dwarf.DW_FORM_ref_sig8: mValue = data.U64(ref c);
			case Dwarf.DW_FORM_implicit_const:
			// The upstream code expects that nobody asks for other forms.
			default: return false;
			}
			break;
		}
		if (isBlock)
			mBytes = data.Bytes(ref c, mValue);
		return !c.HasFailed;
	}

	public static bool HasClass(uint32 form, Class kind, uint16 version)
	{
		if ((form < (.)Classes.cRows.Count) && (Classes.cRows[(int)form] == kind))
			return true;
		switch (form)
		{
		case Dwarf.DW_FORM_GNU_ref_alt: return kind == .Reference;
		case Dwarf.DW_FORM_GNU_addr_index, Dwarf.DW_FORM_LLVM_addrx_offset: return kind == .Address;
		case Dwarf.DW_FORM_GNU_str_index, Dwarf.DW_FORM_GNU_strp_alt: return kind == .String;
		case Dwarf.DW_FORM_strp, Dwarf.DW_FORM_line_strp: return kind == .SectionOffset;
		// Before version 4 these were used for offsets too.
		case Dwarf.DW_FORM_data4, Dwarf.DW_FORM_data8: return (kind == .SectionOffset) && (version <= 3);
		default: return false;
		}
	}

	public bool Is(Class kind) => HasClass(mForm, kind, (mUnit != null) ? mUnit.Version : 3);

	public static void DumpAddress(OutStream stream, int addressSize, uint64 address) => stream.Hex(address, addressSize * 2 + 2);

	void DumpSectionedAddress(OutStream stream, DIDumpOptions options, SectionedAddress address)
	{
		DumpAddress(stream, mUnit.AddressSize, address.mAddress);
		mUnit.mContext.mObject.DumpAddressSection(stream, options, address.mSection);
	}

	public void Dump(OutStream stream, DIDumpOptions options)
	{
		let showAddress = options.mShowAddresses;
		let offsetWidth = mIs64 ? 18 : 10;
		bool isRelative = false;
		switch (mForm)
		{
		case Dwarf.DW_FORM_addr:
			// Upstream crashes without a unit.
			if (mUnit == null)
				stream.Write("<invalid dwarf unit>");
			else if (showAddress)
				DumpSectionedAddress(stream, options, .(mValue, mSection));
		case Dwarf.DW_FORM_addrx, Dwarf.DW_FORM_addrx1, Dwarf.DW_FORM_addrx2, Dwarf.DW_FORM_addrx3, Dwarf.DW_FORM_addrx4,
			Dwarf.DW_FORM_GNU_addr_index, Dwarf.DW_FORM_LLVM_addrx_offset:
			if (mUnit == null)
			{
				stream.Write("<invalid dwarf unit>");
				break;
			}
			let address = AsSectionedAddress;
			if (((address == null) || options.mVerbose) && showAddress)
			{
				if (mForm == Dwarf.DW_FORM_LLVM_addrx_offset)
					stream.F("indexed ({0:x8}) + 0x{1:x} address = ", mValue >> 32, mValue & 0xFFFFFFFF);
				else
					stream.F("indexed ({0:x8}) address = ", (uint32)mValue);
			}
			if (address == null)
				stream.Write("<unresolved>");
			else if (showAddress)
				DumpSectionedAddress(stream, options, address.Value);
		case Dwarf.DW_FORM_flag_present: stream.Write("true");
		case Dwarf.DW_FORM_flag, Dwarf.DW_FORM_data1: stream.Hex((uint8)mValue, 4);
		case Dwarf.DW_FORM_data2: stream.Hex((uint16)mValue, 6);
		case Dwarf.DW_FORM_data4: stream.Hex((uint32)mValue, 10);
		case Dwarf.DW_FORM_data8: stream.Hex(mValue, 18);
		case Dwarf.DW_FORM_ref_sig8, Dwarf.DW_FORM_ref_addr:
			if (showAddress)
				stream.Hex(mValue, 18);
		case Dwarf.DW_FORM_data16:
			for (let byte in mBytes)
				stream.HexDigits(byte, 2);
		case Dwarf.DW_FORM_string: stream.Write('"').Escaped(InlineText).Write('"');
		case Dwarf.DW_FORM_exprloc, Dwarf.DW_FORM_block, Dwarf.DW_FORM_block1, Dwarf.DW_FORM_block2, Dwarf.DW_FORM_block4:
			if (mValue == 0)
				break;
			if (showAddress)
			{
				switch (mForm)
				{
				case Dwarf.DW_FORM_block1: stream.F("<0x{0:x2}> ", (uint8)mValue);
				case Dwarf.DW_FORM_block2: stream.F("<0x{0:x4}> ", (uint16)mValue);
				case Dwarf.DW_FORM_block4: stream.F("<0x{0:x8}> ", (uint32)mValue);
				default: stream.F("<0x{0:x}> ", mValue);
				}
			}
			if (mBytes.Ptr == null)
				stream.Write("NULL");
			else if (showAddress)
			{
				for (let byte in mBytes)
					stream.HexDigits(byte, 2).Write(' ');
			}
		case Dwarf.DW_FORM_sdata, Dwarf.DW_FORM_implicit_const: stream.SDec((.)mValue);
		case Dwarf.DW_FORM_udata: stream.Dec(mValue);
		case Dwarf.DW_FORM_strp:
			if (options.mVerbose)
				stream.Write(" .debug_str[").Hex(mValue, offsetWidth).Write("] = ");
			DumpString(stream);
		case Dwarf.DW_FORM_line_strp:
			if (options.mVerbose)
				stream.Write(" .debug_line_str[").Hex(mValue, offsetWidth).Write("] = ");
			DumpString(stream);
		case Dwarf.DW_FORM_strx, Dwarf.DW_FORM_strx1, Dwarf.DW_FORM_strx2, Dwarf.DW_FORM_strx3, Dwarf.DW_FORM_strx4, Dwarf.DW_FORM_GNU_str_index:
			if (options.mVerbose)
				stream.F("indexed ({0:x8}) string = ", (uint32)mValue);
			DumpString(stream);
		case Dwarf.DW_FORM_GNU_strp_alt:
			if (options.mVerbose)
				stream.F("alt indirect string, offset: 0x{0:x}", mValue);
			DumpString(stream);
		case Dwarf.DW_FORM_ref1:
			isRelative = true;
			if (options.mVerbose && showAddress)
				stream.Write("cu + ").Hex((uint8)mValue, 4);
		case Dwarf.DW_FORM_ref2:
			isRelative = true;
			if (options.mVerbose && showAddress)
				stream.Write("cu + ").Hex((uint16)mValue, 6);
		case Dwarf.DW_FORM_ref4:
			isRelative = true;
			if (options.mVerbose && showAddress)
				stream.Write("cu + ").Hex((uint32)mValue, 6);
		case Dwarf.DW_FORM_ref8:
			isRelative = true;
			if (options.mVerbose && showAddress)
				stream.Write("cu + ").Hex(mValue, 10);
		case Dwarf.DW_FORM_ref_udata:
			isRelative = true;
			if (options.mVerbose && showAddress)
				stream.Write("cu + ").Hex(mValue);
		case Dwarf.DW_FORM_GNU_ref_alt:
			if (showAddress)
				stream.Write("<alt ").Hex(mValue).Write('>');
		case Dwarf.DW_FORM_indirect: stream.Write("DW_FORM_indirect");
		case Dwarf.DW_FORM_rnglistx: stream.F("indexed (0x{0:x}) rangelist = ", (uint32)mValue);
		case Dwarf.DW_FORM_loclistx: stream.F("indexed (0x{0:x}) loclist = ", (uint32)mValue);
		case Dwarf.DW_FORM_sec_offset:
			if (showAddress)
				stream.Hex(mValue, offsetWidth);
		default: stream.F("DW_FORM(0x{0:x4})", mForm);
		}
		if (!isRelative)
			return;
		if (options.mVerbose)
			stream.Write(" => {");
		if (showAddress)
			stream.Hex(mValue &+ ((mUnit != null) ? mUnit.mOffset : 0), 10);
		if (options.mVerbose)
			stream.Write('}');
	}

	void DumpString(OutStream stream)
	{
		if (AsString case .Ok(let text))
			stream.Write('"').Escaped(text).Write('"');
	}

	public Result<StringView, StringView> AsString
	{
		get
		{
			if (!Is(.String))
				return .Err("Invalid form for string attribute");
			if (mForm == Dwarf.DW_FORM_string)
				return InlineText;
			if ((mForm == Dwarf.DW_FORM_GNU_strp_alt) || (mContext == null))
				return .Err("Unsupported form for string attribute");
			var offset = mValue;
			bool isIndexed = false;
			switch (mForm)
			{
			case Dwarf.DW_FORM_GNU_str_index, Dwarf.DW_FORM_strx, Dwarf.DW_FORM_strx1, Dwarf.DW_FORM_strx2, Dwarf.DW_FORM_strx3, Dwarf.DW_FORM_strx4:
				if (mUnit == null)
					return .Err("API limitation - string extraction not available without a DWARFUnit");
				isIndexed = true;
				offset = Try!(mUnit.StringOffsetItem((.)mValue));
			}
			let isLineString = mForm == Dwarf.DW_FORM_line_strp;
			let section = isLineString ? mContext.mObject.mLineStr : ((mUnit != null) ? mUnit.mStringSection : mContext.mObject.mStr);
			var c = DataExtractor.Cursor(offset);
			let text = DataExtractor(section.mData, false).CStr(ref c);
			if (!c.HasFailed)
				return text;
			let error = scope String(Dwarf.FormName(mForm));
			if (isIndexed)
				error.AppendF(" uses index {}, but the referenced string", (uint32)mValue);
			error.AppendF(" offset {} is beyond {} bounds", offset, isLineString ? ".debug_line_str" : ".debug_str");
			return .Err(mContext.mText.Own(error));
		}
	}

	public uint64? AsAddress
	{
		get
		{
			let address = AsSectionedAddress;
			return (address == null) ? null : address.Value.mAddress;
		}
	}

	public SectionedAddress? AsSectionedAddress
	{
		get
		{
			if (!Is(.Address))
				return null;
			switch (mForm)
			{
			case Dwarf.DW_FORM_GNU_addr_index, Dwarf.DW_FORM_addrx, Dwarf.DW_FORM_addrx1, Dwarf.DW_FORM_addrx2, Dwarf.DW_FORM_addrx3, Dwarf.DW_FORM_addrx4:
				return (mUnit == null) ? null : mUnit.AddressItem((.)mValue);
			case Dwarf.DW_FORM_LLVM_addrx_offset:
				var address = (mUnit == null) ? null : mUnit.AddressItem((.)(mValue >> 32));
				if (address == null)
					return null;
				return SectionedAddress(address.Value.mAddress &+ (mValue & 0xFFFFFFFF), address.Value.mSection);
			default: return SectionedAddress(mValue, mSection);
			}
		}
	}

	/// An offset from the start of the unit.
	public uint64? AsRelativeReference
	{
		get
		{
			switch (mForm)
			{
			case Dwarf.DW_FORM_ref1, Dwarf.DW_FORM_ref2, Dwarf.DW_FORM_ref4, Dwarf.DW_FORM_ref8, Dwarf.DW_FORM_ref_udata: return (mUnit == null) ? null : mValue;
			default: return null;
			}
		}
	}

	public uint64? AsReference => Is(.Reference) ? mValue : null;
	public uint64? AsSectionOffset => Is(.SectionOffset) ? mValue : null;
	public uint64? AsUnsigned => ((!Is(.Constant) && !Is(.Flag)) || (mForm == Dwarf.DW_FORM_sdata)) ? null : mValue;

	public int64? AsSigned
	{
		get
		{
			if ((!Is(.Constant) && !Is(.Flag)) || ((mForm == Dwarf.DW_FORM_udata) && (mValue > (uint64)int64.MaxValue)))
				return null;
			switch (mForm)
			{
			case Dwarf.DW_FORM_data4: return (int32)mValue;
			case Dwarf.DW_FORM_data2: return (int16)mValue;
			case Dwarf.DW_FORM_data1: return (int8)mValue;
			default: return (int64)mValue;
			}
		}
	}

	public Span<uint8>? AsBlock => (!Is(.Block) && !Is(.Exprloc) && (mForm != Dwarf.DW_FORM_data16)) ? null : mBytes;

	/// The path of a file that the attribute has the number of.
	public bool AsFile(FileLineInfoKind kind, String path)
	{
		if ((mUnit == null) || !Is(.Constant))
			return false;
		let unit = mUnit.LinkedUnit;
		if (unit == null)
			return false;
		let table = unit.mContext.LineTableForUnit(unit);
		return (table != null) && table.mPrologue.FileNameByIndex(mValue, unit.CompilationDir, kind, path);
	}
}

/// Conversions of values that may be missing.
extension DWARFFormValue
{
	/// Without a pointer if there is no text.
	public static StringView ToString(DWARFFormValue? value)
	{
		if ((value != null) && (value.Value.AsString case .Ok(let text)))
			return text;
		return default;
	}

	public static uint64? ToUnsigned(DWARFFormValue? value) => (value == null) ? null : value.Value.AsUnsigned;
	public static uint64? ToSectionOffset(DWARFFormValue? value) => (value == null) ? null : value.Value.AsSectionOffset;
	public static SectionedAddress? ToSectionedAddress(DWARFFormValue? value) => (value == null) ? null : value.Value.AsSectionedAddress;
}
