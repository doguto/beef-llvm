// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/DIEHash.cpp
using System;
using System.Collections;
using System.Security.Cryptography;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Identifies a type or a unit by its contents, the way that section 7.27 of the DWARF 4 standard says.
class DIEHash
{
	/// The attributes that count, in the order of the standard.
	static readonly uint32[?] cAttributes = .(
		Dwarf.DW_AT_name, Dwarf.DW_AT_accessibility, Dwarf.DW_AT_address_class, Dwarf.DW_AT_allocated, Dwarf.DW_AT_artificial, Dwarf.DW_AT_associated,
		Dwarf.DW_AT_binary_scale, Dwarf.DW_AT_bit_offset, Dwarf.DW_AT_bit_size, Dwarf.DW_AT_bit_stride, Dwarf.DW_AT_byte_size,
		Dwarf.DW_AT_byte_stride, Dwarf.DW_AT_const_expr, Dwarf.DW_AT_const_value, Dwarf.DW_AT_containing_type, Dwarf.DW_AT_count,
		Dwarf.DW_AT_data_bit_offset, Dwarf.DW_AT_data_location, Dwarf.DW_AT_data_member_location, Dwarf.DW_AT_decimal_scale,
		Dwarf.DW_AT_decimal_sign, Dwarf.DW_AT_default_value, Dwarf.DW_AT_digit_count, Dwarf.DW_AT_discr, Dwarf.DW_AT_discr_list,
		Dwarf.DW_AT_discr_value, Dwarf.DW_AT_encoding, Dwarf.DW_AT_enum_class, Dwarf.DW_AT_endianity, Dwarf.DW_AT_explicit,
		Dwarf.DW_AT_is_optional, Dwarf.DW_AT_location, Dwarf.DW_AT_lower_bound, Dwarf.DW_AT_mutable, Dwarf.DW_AT_ordering,
		Dwarf.DW_AT_picture_string, Dwarf.DW_AT_prototyped, Dwarf.DW_AT_small, Dwarf.DW_AT_segment, Dwarf.DW_AT_string_length,
		Dwarf.DW_AT_threads_scaled, Dwarf.DW_AT_upper_bound, Dwarf.DW_AT_use_location, Dwarf.DW_AT_use_UTF8, Dwarf.DW_AT_variable_parameter,
		Dwarf.DW_AT_virtuality, Dwarf.DW_AT_visibility, Dwarf.DW_AT_vtable_elem_location, Dwarf.DW_AT_type, Dwarf.DW_AT_linkage_name);

	AsmPrinter mPrinter;
	DwarfCompileUnit mUnit;
	List<uint8> mBytes = new .() ~ delete _;
	Dictionary<DIE, int> mNumbers = new .() ~ delete _;

	public this(AsmPrinter printer, DwarfCompileUnit unit)
	{
		mPrinter = printer;
		mUnit = unit;
	}

	/// The upper half of the MD5 hash, that is its last eight bytes.
	public static uint64 HashOf(Span<uint8> bytes)
	{
		let hash = MD5.Hash(bytes);
		uint64 result = 0;
		for (int i < 8)
			result |= (uint64)hash.mHash[i + 8] << (i * 8);
		return result;
	}

	public static uint64 HashOf(StringView text) => HashOf(Span<uint8>((.)text.Ptr, text.Length));

	void AddString(StringView text)
	{
		mBytes.AddRange(Span<uint8>((.)text.Ptr, text.Length));
		mBytes.Add(0);
	}

	public void AddByte(uint8 value) => mBytes.Add(value);
	void AddULEB128(uint64 value) => LEB128.EncodeULEB128(value, mBytes);
	void AddLetter(char8 letter) => AddULEB128((uint8)letter);

	/// Adds what surrounds a type, from the outside in.
	void AddParentContext(DIE parent)
	{
		if (parent.mParent == null)
			return;
		AddParentContext(parent.mParent);
		AddLetter('C');
		AddULEB128(parent.mTag);
		let name = parent.GetString(Dwarf.DW_AT_name);
		if (!name.IsEmpty)
			AddString(name);
	}

	void HashDIEEntry(uint32 attribute, uint32 tag, DIE entry)
	{
		if (((tag == Dwarf.DW_TAG_pointer_type) || (tag == Dwarf.DW_TAG_reference_type) || (tag == Dwarf.DW_TAG_rvalue_reference_type) ||
			(tag == Dwarf.DW_TAG_ptr_to_member_type)) && (attribute == Dwarf.DW_AT_type))
		{
			let name = entry.GetString(Dwarf.DW_AT_name);
			if (!name.IsEmpty)
			{
				// Behind pointers, a name with its context is enough.
				AddLetter('N');
				AddULEB128(attribute);
				if (entry.mParent != null)
					AddParentContext(entry.mParent);
				AddLetter('E');
				AddString(name);
				return;
			}
		}
		if (mNumbers.TryGetValue(entry, let number))
		{
			AddLetter('R');
			AddULEB128(attribute);
			AddULEB128((.)number);
			return;
		}
		AddLetter('T');
		AddULEB128(attribute);
		mNumbers.Add(entry, mNumbers.Count + 1);
		ComputeHash(entry);
	}

	/// For references of expressions in location lists to base types.
	public void HashRawTypeReference(DIE entry)
	{
		if (mNumbers.TryGetValue(entry, let number))
		{
			AddLetter('R');
			AddULEB128((.)number);
			return;
		}
		mNumbers.Add(entry, mNumbers.Count + 1);
		AddLetter('T');
		ComputeHash(entry);
	}

	void HashNestedType(DIE die, StringView name)
	{
		AddLetter('S');
		AddULEB128(die.mTag);
		AddString(name);
	}

	void HashBlock(DIEBlock block)
	{
		AddULEB128((.)block.ComputeSize(mPrinter.DwarfFormParams));
		for (let value in block.mValues)
		{
			if (value.mKind == .BaseTypeRef)
			{
				let type = mUnit.mExprRefedBaseTypes[(.)value.mInteger].mDie;
				HashNestedType(type, type.GetString(Dwarf.DW_AT_name));
			}
			else
				// Upstream takes one byte of any integer.
				mBytes.Add((.)value.mInteger);
		}
	}

	void HashAttribute(DIEValue value, uint32 tag)
	{
		let attribute = value.mAttribute;
		if (value.mKind == .Entry)
		{
			HashDIEEntry(attribute, tag, value.Entry);
			return;
		}
		AddLetter('A');
		AddULEB128(attribute);
		switch (value.mKind)
		{
		case .Integer:
			if ((value.mForm == Dwarf.DW_FORM_flag) || (value.mForm == Dwarf.DW_FORM_flag_present))
			{
				AddULEB128(Dwarf.DW_FORM_flag);
				AddULEB128(value.mInteger);
				break;
			}
			AddULEB128(Dwarf.DW_FORM_sdata);
			LEB128.EncodeSLEB128((.)value.mInteger, mBytes);
		case .String, .InlineString:
			AddULEB128(Dwarf.DW_FORM_string);
			AddString(value.Text);
		case .Block:
			AddULEB128(Dwarf.DW_FORM_block);
			HashBlock(value.Block);
		case .LocList:
			AddULEB128(Dwarf.DW_FORM_block);
			let debug = mPrinter.mDwarfDebug;
			let list = debug.mDebugLocs.mLists[(.)value.mInteger];
			for (let entry in list.mEntries)
				debug.HashDebugLocEntry(this, entry, list.mUnit);
		default:
			Runtime.FatalError(scope $"the hash of a type cannot contain {Dwarf.AttributeName(attribute)}");
		}
	}

	static bool IsType(uint32 tag)
	{
		for (let type in DwarfNames.cTypeTags)
		{
			if (type == tag)
				return true;
		}
		return false;
	}

	void ComputeHash(DIE die)
	{
		AddLetter('D');
		AddULEB128(die.mTag);
		for (let attribute in cAttributes)
		{
			// The last one counts if there are several.
			for (int i = die.mValues.Count - 1; i >= 0; i--)
			{
				if (die.mValues[i].mAttribute != attribute)
					continue;
				HashAttribute(die.mValues[i], die.mTag);
				break;
			}
		}
		for (let child in die.mChildren)
		{
			if (IsType(child.mTag) || ((child.mTag == Dwarf.DW_TAG_subprogram) && IsType(die.mTag)))
			{
				let name = child.GetString(Dwarf.DW_AT_name);
				if (!name.IsEmpty)
				{
					HashNestedType(child, name);
					continue;
				}
			}
			ComputeHash(child);
		}
		mBytes.Add(0);
	}

	public uint64 ComputeUnitSignature(StringView dwoName, DIE die)
	{
		mNumbers.Clear();
		mNumbers.Add(die, 1);
		mBytes.AddRange(Span<uint8>((.)dwoName.Ptr, dwoName.Length));
		ComputeHash(die);
		return HashOf((Span<uint8>)mBytes);
	}
}
