// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/CodeViewDebug.cpp: so far only the description of the compiler
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.TargetParser;

namespace BeefLLVM.CodeGen;

/// The debug information for the tools of Microsoft. Windows objects also name the compiler in it if there is no other debug information.
class CodeViewDebug
{
	const uint32 cSymbolsSubsection = 0xf1;
	const uint16 cObjName = 0x1101, cCompile3 = 0x113c;
	/// Flags of S_COMPILE3.
	const uint32 cPGO = 1 << 18;

	AsmPrinter mPrinter;
	MCStreamer mStreamer;
	MCContext mContext;
	/// The sections that start with the magic number already.
	HashSet<MCSection> mSections = new .() ~ delete _;

	/// The first compile unit.
	MDNode mUnit;
	uint32 mLanguage;

	public this(AsmPrinter printer, MDNode unit)
	{
		mPrinter = printer;
		mStreamer = printer.mStreamer;
		mContext = printer.mContext;
		mUnit = unit;
		mLanguage = GetLanguage(unit.HasField("sourceLanguageName") ? (.)unit.GetUInt("sourceLanguageName") : GetLanguageName((.)unit.GetUInt("language")));
	}

	/// The name without the version, or 0.
	static uint32 GetLanguageName(uint32 language)
	{
		for (let (name, version, code) in DwarfNames.cLanguageOfName)
		{
			if (code == language)
				return name;
		}
		return 0;
	}

	static uint32 GetLanguage(uint32 name)
	{
		switch (name)
		{
		case Dwarf.DW_LNAME_C: return 0;
		case Dwarf.DW_LNAME_C_plus_plus: return 1;
		case Dwarf.DW_LNAME_Fortran: return 2;
		case Dwarf.DW_LNAME_Pascal: return 4;
		case Dwarf.DW_LNAME_Cobol: return 6;
		case Dwarf.DW_LNAME_Java: return 0xd;
		case Dwarf.DW_LNAME_D: return (uint32)'D';
		case Dwarf.DW_LNAME_Swift: return 0x13;
		case Dwarf.DW_LNAME_Rust: return 0x15;
		case Dwarf.DW_LNAME_ObjC: return 0x11;
		case Dwarf.DW_LNAME_ObjC_plus_plus: return 0x12;
		// There's no CodeView representation for this language, and CV doesn't have an "unknown" option for the language field, so we'll use MASM, as it's
		// very low level.
		default: return 3;
		}
	}

	public void EndModule()
	{
		// The COFF .debug$S section consists of several subsections, each starting with a 4-byte control code (e.g. 0xF1, 0xF2, etc) and then a 4-byte length
		// of the payload followed by the payload itself. The subsections are 4-byte aligned.
		SwitchToDebugSection(null);
		let end = BeginSubsection(cSymbolsSubsection);
		EmitObjName();
		EmitCompilerInformation();
		EndSubsection(end);
	}

	/// The section for a symbol, which belongs to that of the symbol if the linker can drop it.
	void SwitchToDebugSection(MCSymbol symbol)
	{
		let section = mContext.GetAssociativeCOFFSection(mContext.ObjectFileInfo.COFFDebugSymbolsSection, symbol?.Section.mGroup, MCSection.cNonUniqueID);
		mStreamer.SwitchSection(section);
		// Emit the magic version number if this is the first time we've switched to this section.
		if (!mSections.Add(section))
			return;
		mStreamer.EmitValueToAlignment(4);
		mStreamer.AddComment("Debug section magic");
		mStreamer.EmitInt32(4);
	}

	MCSymbol BeginSubsection(uint32 kind)
	{
		let begin = mContext.CreateTempSymbol(), end = mContext.CreateTempSymbol();
		mStreamer.EmitInt32(kind);
		mStreamer.AddComment("Subsection size");
		mStreamer.EmitAbsoluteSymbolDiff(end, begin, 4);
		mStreamer.EmitLabel(begin);
		return end;
	}

	void EndSubsection(MCSymbol end)
	{
		mStreamer.EmitLabel(end);
		// Every subsection must be aligned to a 4-byte boundary.
		mStreamer.EmitValueToAlignment(4);
	}

	MCSymbol BeginRecord(uint16 kind, StringView name)
	{
		let begin = mContext.CreateTempSymbol(), end = mContext.CreateTempSymbol();
		mStreamer.AddComment("Record length");
		mStreamer.EmitAbsoluteSymbolDiff(end, begin, 2);
		mStreamer.EmitLabel(begin);
		mStreamer.AddComment(scope $"Record kind: {name}");
		mStreamer.EmitInt16(kind);
		return end;
	}

	void EndRecord(MCSymbol end)
	{
		// MSVC does not pad out symbol records to four bytes, but LLVM does to avoid an extra copy of every symbol record in LLD. This increases object file
		// size by less than 1% in the clang build, and is compatible with the Visual C++ linker.
		mStreamer.EmitValueToAlignment(4);
		mStreamer.EmitLabel(end);
	}

	/// Names are cut so that the record stays below the limit of 64 KB.
	void EmitName(StringView name, int maxFixedRecordLength = 0xf00)
	{
		let text = scope String(name.Substring(0, Math.Min(name.Length, 0xff00 - maxFixedRecordLength - 1)));
		text.Append('\0');
		mStreamer.EmitBytes(text);
	}

	void EmitObjName()
	{
		let end = BeginRecord(cObjName, "S_OBJNAME");
		mStreamer.AddComment("Signature");
		mStreamer.EmitIntValue(0, 4);
		mStreamer.AddComment("Object name");
		EmitName(mPrinter.mMachine.mOptions.mObjectFilenameForDebug);
		EndRecord(end);
	}

	/// Takes up to four numbers between dots from the start of a name.
	static void ParseVersion(StringView name, ref uint16[4] parts)
	{
		int index = 0;
		for (let c in name.RawChars)
		{
			if (c.IsDigit)
				parts[index] = (.)Math.Min((int)parts[index] * 10 + (c - '0'), uint16.MaxValue);
			else if (c == '.')
			{
				if (++index >= 4)
					return;
			}
			else if (index > 0)
				return;
		}
	}

	void EmitCompilerInformation()
	{
		let end = BeginRecord(cCompile3, "S_COMPILE3");
		// The low byte of the flags indicates the source language.
		var flags = mLanguage;
		if (mPrinter.mModule.GetModuleFlagMetadata("ProfileSummary") != null)
			flags |= cPGO;
		mStreamer.AddComment("Flags and language");
		mStreamer.EmitInt32(flags);
		mStreamer.AddComment("CPUType");
		mStreamer.EmitInt16(Triple(mPrinter.mModule.mTargetTriple).IsX86_64 ? 0xd0 : 7);

		let producer = mUnit.GetString("producer");
		uint16[4] version = default;
		ParseVersion(producer, ref version);
		mStreamer.AddComment("Frontend version");
		for (let part in version)
			mStreamer.EmitInt16(part);
		// Some Microsoft tools, like Binscope, expect a backend version number of at least 8.something, so we'll coerce the LLVM version into a form that
		// guarantees it'll be big enough without really lying about the version.
		mStreamer.AddComment("Backend version");
		mStreamer.EmitInt16(1000 * 22 + 10 * 1 + 8);
		for (int i < 3)
			mStreamer.EmitInt16(0);
		mStreamer.AddComment("Null-terminated compiler version string");
		EmitName(producer);
		EndRecord(end);
	}
}
