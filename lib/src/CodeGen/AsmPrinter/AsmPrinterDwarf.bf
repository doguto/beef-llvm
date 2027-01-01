// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/AsmPrinterDwarf.cpp
using System;
using BeefLLVM.BinaryFormat;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// What the debug information is made of.
extension AsmPrinter
{
	/// Null if the module has no debug information.
	public DwarfDebug mDwarfDebug ~ delete _;
	/// Only for Windows.
	CodeViewDebug mCodeViewDebug ~ delete _;

	public int DwarfVersion => mContext.mDwarfVersion;
	public DwarfFormParams DwarfFormParams => .((.)mContext.mDwarfVersion, (.)mContext.mAsmInfo.mCodePointerSize, mContext.mIsDwarf64);
	public int DwarfOffsetSize => mStreamer.DwarfOffsetSize;

	public void EmitULEB128(uint64 value, StringView description = "", int padTo = 0)
	{
		if (mIsVerbose && !description.IsEmpty)
			mStreamer.AddComment(description);
		mStreamer.EmitULEB128IntValue(value, padTo);
	}

	public void EmitSLEB128(int64 value, StringView description = "")
	{
		if (mIsVerbose && !description.IsEmpty)
			mStreamer.AddComment(description);
		mStreamer.EmitSLEB128IntValue(value);
	}

	/// isSectionRelative is for the offset of the label in its section.
	public void EmitLabelPlusOffset(MCSymbol label, uint64 offset, int size, bool isSectionRelative = false)
	{
		if (isSectionRelative && IsCOFF)
		{
			mStreamer.EmitCOFFSecRel32(label, offset);
			if (size > 4)
				mStreamer.EmitZeros((.)size - 4);
			return;
		}
		MCExpr value = MCSymbolRefExpr.Create(label, mContext);
		if (offset != 0)
			value = MCBinaryExpr.CreateAdd(value, MCConstantExpr.Create((.)offset, mContext), mContext);
		mStreamer.EmitValue(value, size);
	}

	/// The offset of a label in its section: relocated, or with forceOffset as a difference.
	public void EmitDwarfSymbolReference(MCSymbol label, bool forceOffset = false)
	{
		// On COFF targets, we have to emit the special .secrel32 directive.
		if (!forceOffset && IsCOFF)
			mStreamer.EmitCOFFSecRel32(label, 0);
		else if (!forceOffset)
			mStreamer.EmitSymbolValue(label, DwarfOffsetSize);
		else
			mStreamer.EmitAbsoluteSymbolDiff(label, label.Section.mBegin, DwarfOffsetSize);
	}

	public void EmitDwarfOffset(MCSymbol label, uint64 offset) => EmitLabelPlusOffset(label, offset, DwarfOffsetSize);
	public void EmitDwarfLengthOrOffset(uint64 value) => mStreamer.EmitIntValue(value, DwarfOffsetSize);

	public void EmitDwarfDIE(DIE die)
	{
		if (mIsVerbose)
			mStreamer.AddComment(scope $"Abbrev [{die.mAbbrevNumber}] 0x{die.mOffset:x}:0x{die.mSize:x} {Dwarf.TagName(die.mTag)}");
		EmitULEB128((.)die.mAbbrevNumber);
		for (let value in die.mValues)
		{
			if (mIsVerbose)
			{
				mStreamer.AddComment(Dwarf.AttributeName(value.mAttribute));
				if (value.mAttribute == Dwarf.DW_AT_accessibility)
					mStreamer.AddComment(Dwarf.AttributeValue(value.mAttribute, (.)value.mInteger));
			}
			value.Emit(this);
		}
		if (die.HasChildren)
		{
			for (let child in die.mChildren)
				EmitDwarfDIE(child);
			mStreamer.AddComment("End Of Children Mark");
			mStreamer.EmitInt8(0);
		}
	}
}
