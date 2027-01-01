// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/BinaryFormat/Dwarf.cpp
using System;

namespace BeefLLVM.BinaryFormat;

/// What the sizes of attribute values depend on.
struct DwarfFormParams
{
	public uint16 mVersion;
	public uint8 mAddrSize;
	public bool mIs64;

	public this(uint16 version, uint8 addrSize, bool is64)
	{
		mVersion = version;
		mAddrSize = addrSize;
		mIs64 = is64;
	}

	public int OffsetSize => mIs64 ? 8 : 4;
	/// References had the size of an address in version 2.
	public int RefAddrSize => (mVersion == 2) ? mAddrSize : OffsetSize;
	public int LengthFieldSize => mIs64 ? 12 : 4;
	bool IsKnown => (mVersion != 0) && (mAddrSize != 0);

	/// The size of a value if it does not depend on the value, or -1.
	public int FixedSize(uint32 form)
	{
		switch (form)
		{
		case Dwarf.DW_FORM_addr: return IsKnown ? mAddrSize : -1;
		case Dwarf.DW_FORM_ref_addr: return IsKnown ? RefAddrSize : -1;
		case Dwarf.DW_FORM_strp, Dwarf.DW_FORM_GNU_ref_alt, Dwarf.DW_FORM_GNU_strp_alt, Dwarf.DW_FORM_line_strp, Dwarf.DW_FORM_sec_offset, Dwarf.DW_FORM_strp_sup:
			return IsKnown ? OffsetSize : -1;
		// The value of implicit_const is in the abbreviation.
		case Dwarf.DW_FORM_flag_present, Dwarf.DW_FORM_implicit_const: return 0;
		case Dwarf.DW_FORM_flag, Dwarf.DW_FORM_data1, Dwarf.DW_FORM_ref1, Dwarf.DW_FORM_strx1, Dwarf.DW_FORM_addrx1: return 1;
		case Dwarf.DW_FORM_data2, Dwarf.DW_FORM_ref2, Dwarf.DW_FORM_strx2, Dwarf.DW_FORM_addrx2: return 2;
		case Dwarf.DW_FORM_strx3, Dwarf.DW_FORM_addrx3: return 3;
		case Dwarf.DW_FORM_data4, Dwarf.DW_FORM_ref4, Dwarf.DW_FORM_ref_sup4, Dwarf.DW_FORM_strx4, Dwarf.DW_FORM_addrx4: return 4;
		case Dwarf.DW_FORM_data8, Dwarf.DW_FORM_ref8, Dwarf.DW_FORM_ref_sig8, Dwarf.DW_FORM_ref_sup8: return 8;
		case Dwarf.DW_FORM_data16: return 16;
		default: return -1;
		}
	}
}

extension Dwarf
{
	/// Empty if there is no such value. The tables are sorted by value.
	public static StringView Name(Span<(StringView, uint32)> table, uint64 value)
	{
		int low = 0;
		int high = table.Length;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (table[middle].1 < value)
				low = middle + 1;
			else
				high = middle;
		}
		return ((low < table.Length) && (table[low].1 == value)) ? table[low].0 : "";
	}

	/// The value of a name, or zero.
	public static uint32 Find(Span<(StringView, uint32)> table, StringView name)
	{
		for (let row in table)
		{
			if (row.0 == name)
				return row.1;
		}
		return 0;
	}

	static void AppendName(String strBuffer, StringView name, StringView kind, uint64 value)
	{
		if (!name.IsEmpty)
			strBuffer.Append(name);
		else
			strBuffer.AppendF("DW_{0}_unknown_{1:x}", kind, value);
	}

	public static StringView TagName(uint32 tag) => Name(DwarfNames.cTag, tag);
	public static StringView AttributeName(uint32 attribute) => Name(DwarfNames.cAttribute, attribute);
	public static StringView FormName(uint32 form) => Name(DwarfNames.cForm, form);
	public static StringView OperationName(uint32 operation) => Name(DwarfNames.cOperation, operation);

	// These have a text for unknown values too.
	public static void Tag(String strBuffer, uint32 tag) => AppendName(strBuffer, TagName(tag), "TAG", tag);
	public static void Attribute(String strBuffer, uint32 attribute) => AppendName(strBuffer, AttributeName(attribute), "AT", attribute);
	public static void Form(String strBuffer, uint32 form) => AppendName(strBuffer, FormName(form), "FORM", form);
	public static void Index(String strBuffer, uint32 index) => AppendName(strBuffer, Name(DwarfNames.cIndex, index), "IDX", index);
	public static void LineStandard(String strBuffer, uint32 opcode) => AppendName(strBuffer, Name(DwarfNames.cLineStandard, opcode), "LNS", opcode);

	public static StringView FormatName(bool is64) => is64 ? "DWARF64" : "DWARF32";

	/// The name of the constant that an attribute has as its value.
	public static StringView AttributeValue(uint32 attribute, uint32 value)
	{
		switch (attribute)
		{
		case DW_AT_accessibility: return Name(DwarfNames.cAccessibility, value);
		case DW_AT_virtuality: return Name(DwarfNames.cVirtuality, value);
		case DW_AT_language, DW_AT_APPLE_runtime_class: return Name(DwarfNames.cLanguage, value);
		case DW_AT_encoding: return Name(DwarfNames.cEncoding, value);
		case DW_AT_decimal_sign: return Name(DwarfNames.cDecimalSign, value);
		case DW_AT_endianity: return Name(DwarfNames.cEndianity, value);
		case DW_AT_visibility: return Name(DwarfNames.cVisibility, value);
		case DW_AT_identifier_case: return Name(DwarfNames.cCase, value);
		case DW_AT_calling_convention: return Name(DwarfNames.cCallingConv, value);
		case DW_AT_inline: return Name(DwarfNames.cInline, value);
		case DW_AT_ordering: return Name(DwarfNames.cOrdering, value);
		case DW_AT_defaulted: return Name(DwarfNames.cDefaulted, value);
		case DW_AT_APPLE_enum_kind: return Name(DwarfNames.cEnumKind, value);
		case DW_AT_language_name: return Name(DwarfNames.cLanguageName, value);
		default: return "";
		}
	}

	public static StringView AtomValue(uint32 atom, uint32 value)
	{
		switch (atom)
		{
		case DW_ATOM_null: return "NULL";
		case DW_ATOM_die_tag: return TagName(value);
		default: return "";
		}
	}

	/// Some operations have a meaning on one architecture only, which is given by its name in triples.
	public static StringView CallFrameName(uint32 opcode, StringView arch)
	{
		switch (opcode)
		{
		case DW_CFA_MIPS_advance_loc8:
			if (arch == "mips64")
				return "DW_CFA_MIPS_advance_loc8";
		case DW_CFA_GNU_window_save:
			if ((arch == "sparc") || (arch == "sparcv9"))
				return "DW_CFA_GNU_window_save";
			if ((arch == "aarch64") || (arch == "aarch64_be"))
				return "DW_CFA_AARCH64_negate_ra_state";
		case DW_CFA_AARCH64_negate_ra_state_with_pc:
			if ((arch == "aarch64") || (arch == "aarch64_be"))
				return "DW_CFA_AARCH64_negate_ra_state_with_pc";
		case DW_CFA_GNU_args_size:
			if ((arch == "i386") || (arch == "x86_64"))
				return "DW_CFA_GNU_args_size";
		}
		return Name(DwarfNames.cCallFrame, opcode);
	}

	static class LanguageVersions
	{
		/// The last version that each name stands for.
		public static readonly (uint32 language, uint32 last, StringView name)[?] cRows = .(
			(DW_LNAME_Ada, 1983, "Ada 83"), (DW_LNAME_Ada, 1995, "Ada 95"), (DW_LNAME_Ada, 2005, "Ada 2005"), (DW_LNAME_Ada, 2012, "Ada 2012"),
			(DW_LNAME_Cobol, 1974, "COBOL-74"), (DW_LNAME_Cobol, 1985, "COBOL-85"),
			(DW_LNAME_Fortran, 1977, "FORTRAN 77"), (DW_LNAME_Fortran, 1990, "FORTRAN 90"), (DW_LNAME_Fortran, 1995, "Fortran 95"),
			(DW_LNAME_Fortran, 2003, "Fortran 2003"), (DW_LNAME_Fortran, 2008, "Fortran 2008"), (DW_LNAME_Fortran, 2018, "Fortran 2018"),
			(DW_LNAME_C, 198912, "C89"), (DW_LNAME_C, 199901, "C99"), (DW_LNAME_C, 201112, "C11"), (DW_LNAME_C, 201710, "C17"),
			(DW_LNAME_C_plus_plus, 199711, "C++98"), (DW_LNAME_C_plus_plus, 200310, "C++03"), (DW_LNAME_C_plus_plus, 201103, "C++11"),
			(DW_LNAME_C_plus_plus, 201402, "C++14"), (DW_LNAME_C_plus_plus, 201703, "C++17"), (DW_LNAME_C_plus_plus, 202002, "C++20"));
	}

	public static StringView LanguageDescription(uint32 language, uint32 version)
	{
		if ((version != 0) || ((language != DW_LNAME_C) && (language != DW_LNAME_C_plus_plus)))
		{
			for (let row in LanguageVersions.cRows)
			{
				if ((row.language == language) && (version <= row.last))
					return row.name;
			}
		}
		for (let row in DwarfNames.cLanguageDescription)
		{
			if (row.1 == language)
				return row.0;
		}
		return "Unknown";
	}

	/// The lower bound of arrays where none is given, or -1.
	public static int LanguageLowerBound(uint64 language)
	{
		for (let row in DwarfNames.cLanguageLowerBound)
		{
			if (row.0 == language)
				return row.1;
		}
		return -1;
	}

	/// The version of the standard that introduced an attribute, zero for extensions.
	public static int AttributeVersion(uint32 attribute)
	{
		for (let row in DwarfNames.cAttributeVersion)
		{
			if (row.0 == attribute)
				return row.1;
		}
		return 0;
	}

	/// The language code of a DW_LNAME_ constant with a version.
	public static uint32 LanguageOfName(uint32 name, uint32 version)
	{
		for (let row in DwarfNames.cLanguageOfName)
		{
			if ((row.0 == name) && (version <= row.1))
				return row.2;
		}
		return DW_LANG_hi_user;
	}

	public static bool IsCPlusPlus(uint32 language)
	{
		switch (language)
		{
		case DW_LANG_C_plus_plus, DW_LANG_C_plus_plus_03, DW_LANG_C_plus_plus_11, DW_LANG_C_plus_plus_14, DW_LANG_C_plus_plus_17,
			DW_LANG_C_plus_plus_20: return true;
		default: return false;
		}
	}

	public static bool IsC(uint32 language)
	{
		switch (language)
		{
		case DW_LANG_C, DW_LANG_C89, DW_LANG_C99, DW_LANG_C11, DW_LANG_C17, DW_LANG_ObjC: return true;
		default: return false;
		}
	}

	public static bool IsFortran(uint32 language)
	{
		switch (language)
		{
		case DW_LANG_Fortran77, DW_LANG_Fortran90, DW_LANG_Fortran95, DW_LANG_Fortran03, DW_LANG_Fortran08, DW_LANG_Fortran18: return true;
		default: return false;
		}
	}

	/// Extensions of vendors are valid in all versions.
	public static bool IsValidForm(uint32 form, uint16 version)
	{
		for (let row in DwarfNames.cFormVersion)
		{
			if (row.0 == form)
				return (row.1 > 0) && (row.1 <= version);
		}
		return true;
	}

	/// The address of what the linker has discarded.
	public static uint64 Tombstone(int addressSize) => uint64.MaxValue >> ((8 - addressSize) * 8);

	public static bool IsUnitTag(uint32 tag)
	{
		switch (tag)
		{
		case DW_TAG_compile_unit, DW_TAG_type_unit, DW_TAG_partial_unit, DW_TAG_skeleton_unit: return true;
		default: return false;
		}
	}

	public static bool IsTypeTag(uint32 tag)
	{
		for (let known in DwarfNames.cTypeTags)
		{
			if (known == tag)
				return true;
		}
		return false;
	}
}
