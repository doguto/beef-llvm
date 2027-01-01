// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/DIE.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Owns the entries and what they refer to.
class DIEArena
{
	List<Object> mObjects = new .() ~ DeleteContainerAndItems!(_);

	public T Own<T>(T object) where T : class
	{
		mObjects.Add(object);
		return object;
	}

	public DIE CreateDIE(uint32 tag) => Own(new DIE(tag));
	public DIEBlock CreateBlock() => Own(new DIEBlock(false));
	/// A block that is a location expression.
	public DIEBlock CreateLoc() => Own(new DIEBlock(true));
}

/// An attribute with its form and value. The attribute is zero in blocks.
struct DIEValue
{
	public enum Kind : uint8
	{
		None, Integer, String, Expr, Label, BaseTypeRef, Delta, Entry, Block, LocList, InlineString, AddrOffset
	}

	/// The size of references from expressions to base types.
	const int cULEB128PadSize = 4;

	public uint32 mAttribute;
	public uint32 mForm;
	public Kind mKind;
	/// The integer, or an index.
	public uint64 mInteger;
	/// The other operand: for a difference the upper label.
	public Object mObject;
	public Object mObject2;

	public this(uint32 attribute, uint32 form, Kind kind, uint64 integer, Object object = null, Object object2 = null)
	{
		mAttribute = attribute;
		mForm = form;
		mKind = kind;
		mInteger = integer;
		mObject = object;
		mObject2 = object2;
	}

	public DIE Entry => (DIE)mObject;
	public DIEBlock Block => (DIEBlock)mObject;
	/// The text of either kind of string.
	public StringView Text => (mKind == .InlineString) ? (String)mObject : ((DwarfStringPool.Entry)mObject).mText;

	/// The smallest form of fixed size that holds the integer.
	public static uint32 BestForm(bool isSigned, uint64 value)
	{
		if (isSigned)
		{
			let number = (int64)value;
			if ((int8)number == number)
				return Dwarf.DW_FORM_data1;
			if ((int16)number == number)
				return Dwarf.DW_FORM_data2;
			if ((int32)number == number)
				return Dwarf.DW_FORM_data4;
		}
		else
		{
			if (value <= 0xFF)
				return Dwarf.DW_FORM_data1;
			if (value <= 0xFFFF)
				return Dwarf.DW_FORM_data2;
			if (value <= 0xFFFFFFFF)
				return Dwarf.DW_FORM_data4;
		}
		return Dwarf.DW_FORM_data8;
	}

	static void FailForm(uint32 form) => Runtime.FatalError(scope $"no value of the form {Dwarf.Form(.. scope .(), form)} can be emitted here");

	public static void EmitInteger(AsmPrinter printer, uint32 form, uint64 value)
	{
		switch (form)
		{
		case Dwarf.DW_FORM_implicit_const, Dwarf.DW_FORM_flag_present:
			// Keeps the comments in step with the values.
			printer.mStreamer.AddBlankLine();
		case Dwarf.DW_FORM_GNU_str_index, Dwarf.DW_FORM_GNU_addr_index, Dwarf.DW_FORM_ref_udata, Dwarf.DW_FORM_strx, Dwarf.DW_FORM_addrx,
			Dwarf.DW_FORM_rnglistx, Dwarf.DW_FORM_udata:
			printer.EmitULEB128(value);
		case Dwarf.DW_FORM_sdata:
			printer.EmitSLEB128((.)value);
		default:
			printer.mStreamer.EmitIntValue(value, IntegerSize(printer.DwarfFormParams, form, value));
		}
	}

	public static int IntegerSize(DwarfFormParams formParams, uint32 form, uint64 value)
	{
		let size = formParams.FixedSize(form);
		if (size >= 0)
			return size;
		switch (form)
		{
		case Dwarf.DW_FORM_GNU_str_index, Dwarf.DW_FORM_GNU_addr_index, Dwarf.DW_FORM_ref_udata, Dwarf.DW_FORM_strx, Dwarf.DW_FORM_addrx,
			Dwarf.DW_FORM_rnglistx, Dwarf.DW_FORM_udata, Dwarf.DW_FORM_loclistx:
			return LEB128.GetULEB128Size(value);
		case Dwarf.DW_FORM_sdata:
			return LEB128.GetSLEB128Size((.)value);
		default:
			FailForm(form);
			return 0;
		}
	}

	public int SizeOf(DwarfFormParams formParams)
	{
		switch (mKind)
		{
		case .Integer:
			return IntegerSize(formParams, mForm, mInteger);
		case .String:
			let entry = (DwarfStringPool.Entry)mObject;
			return IntegerSize(formParams, mForm, (mForm == Dwarf.DW_FORM_strp) ? entry.mOffset : entry.mIndex);
		case .InlineString:
			return ((String)mObject).Length + 1;
		case .BaseTypeRef:
			return cULEB128PadSize;
		case .Entry:
			return IntegerSize(formParams, mForm, (mForm == Dwarf.DW_FORM_ref_udata) ? (.)Entry.mOffset : 0);
		case .Block:
			return Block.SizeOf(mForm);
		case .AddrOffset:
			return LEB128.GetULEB128Size(mInteger) + 4;
		case .Expr, .Label, .Delta, .LocList:
			return IntegerSize(formParams, mForm, mInteger);
		case .None:
			Runtime.FatalError("an attribute has no value");
		}
	}

	public void Emit(AsmPrinter printer)
	{
		let streamer = printer.mStreamer;
		let size = (mKind == .Block) ? 0 : SizeOf(printer.DwarfFormParams);
		switch (mKind)
		{
		case .Integer:
			EmitInteger(printer, mForm, mInteger);
		case .String:
			let entry = (DwarfStringPool.Entry)mObject;
			// Objects refer to other sections with relocations on all targets of this port.
			if (mForm == Dwarf.DW_FORM_strp)
				printer.EmitDwarfSymbolReference(entry.mSymbol);
			else
				EmitInteger(printer, mForm, entry.mIndex);
		case .InlineString:
			streamer.EmitBytes((StringView)(String)mObject);
			streamer.EmitInt8(0);
		case .Expr:
			streamer.EmitValue((MCExpr)mObject, size);
		case .Label:
			printer.EmitLabelPlusOffset((MCSymbol)mObject, 0, size, mForm != Dwarf.DW_FORM_addr);
		case .BaseTypeRef:
			let offset = ((DwarfCompileUnit)mObject).mExprRefedBaseTypes[(.)mInteger].mDie.mOffset;
			if (offset >= (1 << (cULEB128PadSize * 7)))
				Runtime.FatalError("the offset of a base type does not fit in the references of expressions");
			printer.EmitULEB128((.)offset, "", cULEB128PadSize);
		case .Delta:
			streamer.EmitAbsoluteSymbolDiff((MCSymbol)mObject, (MCSymbol)mObject2, size);
		case .Entry:
			if (mForm == Dwarf.DW_FORM_ref_udata)
				printer.EmitULEB128((.)Entry.mOffset);
			else if (mForm == Dwarf.DW_FORM_ref_addr)
			{
				// The offset is that in the section.
				let address = Entry.DebugSectionOffset;
				if (let base_ = ((DwarfUnit)Entry.Unit).CrossSectionRelativeBaseAddress)
					printer.EmitLabelPlusOffset(base_, address, size, true);
				else
					streamer.EmitIntValue(address, size);
			}
			else
				streamer.EmitIntValue((.)Entry.mOffset, size);
		case .Block:
			Block.Emit(printer, mForm);
		case .LocList:
			if (mForm == Dwarf.DW_FORM_loclistx)
			{
				printer.EmitULEB128(mInteger);
				return;
			}
			let debug = printer.mDwarfDebug;
			printer.EmitDwarfSymbolReference(debug.mDebugLocs.mLists[(.)mInteger].mLabel, debug.mHasSplitDwarf);
		case .AddrOffset:
			printer.EmitULEB128(mInteger);
			streamer.EmitAbsoluteSymbolDiff((MCSymbol)mObject, (MCSymbol)mObject2, 4);
		case .None:
			Runtime.FatalError("an attribute has no value");
		}
	}
}

class DIEValueList
{
	public List<DIEValue> mValues = new .() ~ delete _;
}

/// Values without attributes that together are the value of an attribute.
class DIEBlock : DIEValueList
{
	/// Known after ComputeSize.
	public int mSize;
	public readonly bool mIsLoc;

	public this(bool isLoc)
	{
		mIsLoc = isLoc;
	}

	public int ComputeSize(DwarfFormParams formParams)
	{
		if (mSize == 0)
		{
			for (let value in mValues)
				mSize += value.SizeOf(formParams);
		}
		return mSize;
	}

	public uint32 BestForm(int version)
	{
		if (mIsLoc && (version > 3))
			return Dwarf.DW_FORM_exprloc;
		if (mSize <= 0xFF)
			return Dwarf.DW_FORM_block1;
		if (mSize <= 0xFFFF)
			return Dwarf.DW_FORM_block2;
		if (mSize <= 0xFFFFFFFF)
			return Dwarf.DW_FORM_block4;
		return Dwarf.DW_FORM_block;
	}

	public int SizeOf(uint32 form)
	{
		switch (form)
		{
		case Dwarf.DW_FORM_block1: return mSize + 1;
		case Dwarf.DW_FORM_block2: return mSize + 2;
		case Dwarf.DW_FORM_block4: return mSize + 4;
		case Dwarf.DW_FORM_block, Dwarf.DW_FORM_exprloc: return mSize + LEB128.GetULEB128Size((.)mSize);
		case Dwarf.DW_FORM_data16: return 16;
		default: Runtime.FatalError("improper form for a block");
		}
	}

	public void Emit(AsmPrinter printer, uint32 form)
	{
		switch (form)
		{
		case Dwarf.DW_FORM_block1: printer.mStreamer.EmitInt8((.)mSize);
		case Dwarf.DW_FORM_block2: printer.mStreamer.EmitInt16((.)mSize);
		case Dwarf.DW_FORM_block4: printer.mStreamer.EmitInt32((.)mSize);
		case Dwarf.DW_FORM_block, Dwarf.DW_FORM_exprloc: printer.EmitULEB128((.)mSize);
		case Dwarf.DW_FORM_data16:
		default: Runtime.FatalError("improper form for a block");
		}
		for (let value in mValues)
			value.Emit(printer);
	}
}

/// A debugging information entry.
class DIE : DIEValueList
{
	public readonly uint32 mTag;
	/// Relative to the start of the unit.
	public int mOffset;
	/// With all children.
	public int mSize;
	public int mAbbrevNumber = -1;
	public DIE mParent;
	/// Only of the entry of a unit.
	public DIEUnit mOwner;
	public List<DIE> mChildren = new .() ~ delete _;

	public this(uint32 tag)
	{
		mTag = tag;
	}

	public bool HasChildren => !mChildren.IsEmpty;

	public DIE AddChild(DIE child)
	{
		child.mParent = this;
		mChildren.Add(child);
		return child;
	}

	public DIE AddChildFront(DIE child)
	{
		child.mParent = this;
		mChildren.Insert(0, child);
		return child;
	}

	/// The entry of the unit this one is in, or null.
	public DIE UnitDie
	{
		get
		{
			for (var current = this; current != null; current = current.mParent)
			{
				if ((current.mTag == Dwarf.DW_TAG_compile_unit) || (current.mTag == Dwarf.DW_TAG_skeleton_unit) || (current.mTag == Dwarf.DW_TAG_type_unit))
					return current;
			}
			return null;
		}
	}

	public DIEUnit Unit => UnitDie?.mOwner;
	public uint64 DebugSectionOffset => Unit.mDebugSectionOffset + (uint64)mOffset;

	/// A value of the kind None if there is no such attribute.
	public DIEValue FindAttribute(uint32 attribute)
	{
		for (let value in mValues)
		{
			if (value.mAttribute == attribute)
				return value;
		}
		return default;
	}

	public bool HasAttribute(uint32 attribute) => FindAttribute(attribute).mKind != .None;

	/// The text of an attribute, empty if there is none.
	public StringView GetString(uint32 attribute)
	{
		let value = FindAttribute(attribute);
		return (value.mKind == .None) ? "" : value.Text;
	}

	public int ComputeOffsetsAndAbbrevs(DwarfFormParams formParams, DIEAbbrevSet abbrevs, int unitOffset)
	{
		abbrevs.Unique(this);
		var offset = unitOffset;
		mOffset = offset;
		offset += LEB128.GetULEB128Size((.)mAbbrevNumber);
		for (let value in mValues)
			offset += value.SizeOf(formParams);
		if (HasChildren)
		{
			for (let child in mChildren)
				offset = child.ComputeOffsetsAndAbbrevs(formParams, abbrevs, offset);
			// The mark at the end of the children
			offset++;
		}
		mSize = offset - mOffset;
		return offset;
	}
}

/// The entry of a unit and where it goes.
abstract class DIEUnit
{
	public DIE mUnitDie ~ delete _;
	/// Null until it is known.
	public MCSection mSection;
	public uint64 mDebugSectionOffset;

	public this(uint32 tag)
	{
		mUnitDie = new .(tag);
		mUnitDie.mOwner = this;
	}
}

class DIEAbbrev
{
	public uint32 mTag;
	public bool mHasChildren;
	/// Attribute, form and the value of implicit constants.
	public List<(uint32 mAttribute, uint32 mForm, int64 mValue)> mData = new .() ~ delete _;

	public void Emit(AsmPrinter printer)
	{
		printer.EmitULEB128(mTag, Dwarf.TagName(mTag));
		printer.EmitULEB128(mHasChildren ? 1 : 0, mHasChildren ? "DW_CHILDREN_yes" : "DW_CHILDREN_no");
		for (let data in mData)
		{
			printer.EmitULEB128(data.mAttribute, Dwarf.AttributeName(data.mAttribute));
			printer.EmitULEB128(data.mForm, Dwarf.FormName(data.mForm));
			if (data.mForm == Dwarf.DW_FORM_implicit_const)
				printer.EmitSLEB128(data.mValue);
		}
		printer.EmitULEB128(0, "EOM(1)");
		printer.EmitULEB128(0, "EOM(2)");
	}
}

/// The abbreviations that the entries of a section use, each once.
class DIEAbbrevSet
{
	List<DIEAbbrev> mAbbrevs = new .() ~ DeleteContainerAndItems!(_);
	/// By a text that identifies the abbreviation.
	Dictionary<String, int> mNumbers = new .() ~ DeleteDictionaryAndKeys!(_);

	/// Gives die the number of its abbreviation.
	public void Unique(DIE die)
	{
		let key = scope String();
		key.AppendF("{} {}", die.mTag, die.HasChildren ? 1 : 0);
		for (let value in die.mValues)
		{
			key.AppendF(" {} {}", value.mAttribute, value.mForm);
			if (value.mForm == Dwarf.DW_FORM_implicit_const)
				key.AppendF(" {}", value.mInteger);
		}
		if (mNumbers.TryGetValue(key, let number))
		{
			die.mAbbrevNumber = number;
			return;
		}
		let abbrev = new DIEAbbrev() { mTag = die.mTag, mHasChildren = die.HasChildren };
		for (let value in die.mValues)
			abbrev.mData.Add((value.mAttribute, value.mForm, (value.mForm == Dwarf.DW_FORM_implicit_const) ? (.)value.mInteger : 0));
		mAbbrevs.Add(abbrev);
		die.mAbbrevNumber = mAbbrevs.Count;
		mNumbers.Add(new String(key), mAbbrevs.Count);
	}

	public void Emit(AsmPrinter printer, MCSection section)
	{
		if (mAbbrevs.IsEmpty)
			return;
		printer.mStreamer.SwitchSection(section);
		for (let abbrev in mAbbrevs)
		{
			printer.EmitULEB128((.)@abbrev.Index + 1, "Abbreviation Code");
			abbrev.Emit(printer);
		}
		printer.EmitULEB128(0, "EOM(3)");
	}
}
