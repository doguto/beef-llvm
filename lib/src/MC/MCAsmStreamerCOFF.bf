// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the directives for COFF in llvm/lib/MC/{MCAsmStreamer,MCAsmInfoCOFF}.cpp
using System;
using BeefLLVM.BinaryFormat;

namespace BeefLLVM.MC;

extension MCAsmStreamer
{
	void PrintDirective(StringView directive, MCSymbol symbol)
	{
		mOutput.Append(directive);
		PrintSymbol(symbol);
		EmitEOL();
	}
	void PrintDirective(StringView directive)
	{
		mOutput.Append(directive);
		EmitEOL();
	}

	void PrintCOFFSection(MCSection section)
	{
		let flags = section.mFlags;
		// standard sections don't require the '.section'
		if ((section.mGroup == null) && !section.IsUnique && ((section.mName == ".text") || (section.mName == ".data") || (section.mName == ".bss")))
		{
			mOutput.AppendF("\t{}\n", section.mName);
			return;
		}
		mOutput.AppendF("\t.section\t{},\"", section.mName);
		if ((flags & COFF.IMAGE_SCN_CNT_INITIALIZED_DATA) != 0)
			mOutput.Append('d');
		if ((flags & COFF.IMAGE_SCN_CNT_UNINITIALIZED_DATA) != 0)
			mOutput.Append('b');
		if ((flags & COFF.IMAGE_SCN_MEM_EXECUTE) != 0)
			mOutput.Append('x');
		mOutput.Append(((flags & COFF.IMAGE_SCN_MEM_WRITE) != 0) ? 'w' : ((flags & COFF.IMAGE_SCN_MEM_READ) != 0) ? 'r' : 'y');
		if ((flags & COFF.IMAGE_SCN_LNK_REMOVE) != 0)
			mOutput.Append('n');
		if ((flags & COFF.IMAGE_SCN_MEM_SHARED) != 0)
			mOutput.Append('s');
		if (((flags & COFF.IMAGE_SCN_MEM_DISCARDABLE) != 0) && !section.mName.StartsWith(".debug"))
			mOutput.Append('D');
		if ((flags & COFF.IMAGE_SCN_LNK_INFO) != 0)
			mOutput.Append('i');
		mOutput.Append('"');
		// unique should be tail of .section directive.
		if (section.IsUnique && (section.mGroup == null))
			mOutput.AppendF(",unique,{}", section.mUniqueID);
		if ((flags & COFF.IMAGE_SCN_LNK_COMDAT) != 0)
		{
			mOutput.Append((section.mGroup != null) ? "," : "\n\t.linkonce\t");
			switch (section.mSelection)
			{
			case COFF.IMAGE_COMDAT_SELECT_NODUPLICATES: mOutput.Append("one_only");
			case COFF.IMAGE_COMDAT_SELECT_ANY: mOutput.Append("discard");
			case COFF.IMAGE_COMDAT_SELECT_SAME_SIZE: mOutput.Append("same_size");
			case COFF.IMAGE_COMDAT_SELECT_EXACT_MATCH: mOutput.Append("same_contents");
			case COFF.IMAGE_COMDAT_SELECT_ASSOCIATIVE: mOutput.Append("associative");
			case COFF.IMAGE_COMDAT_SELECT_LARGEST: mOutput.Append("largest");
			case COFF.IMAGE_COMDAT_SELECT_NEWEST: mOutput.Append("newest");
			default: Runtime.FatalError(scope $"section {section.mName} has an unsupported COFF selection type");
			}
			if (section.mGroup != null)
			{
				mOutput.Append(',');
				PrintSymbol(section.mGroup);
			}
		}
		if (section.IsUnique && (section.mGroup != null))
			mOutput.AppendF(",unique,{}", section.mUniqueID);
		mOutput.Append('\n');
	}

	public override void BeginCOFFSymbolDef(MCSymbol symbol)
	{
		mOutput.Append("\t.def\t");
		PrintSymbol(symbol);
		PrintDirective(";");
	}
	public override void EmitCOFFSymbolStorageClass(uint32 storageClass) => PrintDirective(scope $"\t.scl\t{storageClass};");
	public override void EmitCOFFSymbolType(uint32 type) => PrintDirective(scope $"\t.type\t{type};");
	public override void EndCOFFSymbolDef() => PrintDirective("\t.endef");
	public override void EmitCOFFSafeSEH(MCSymbol symbol) => PrintDirective("\t.safeseh\t", symbol);
	public override void EmitCOFFSymbolIndex(MCSymbol symbol) => PrintDirective("\t.symidx\t", symbol);
	public override void EmitCOFFSectionIndex(MCSymbol symbol) => PrintDirective("\t.secidx\t", symbol);
	public override void EmitCOFFSecNumber(MCSymbol symbol) => PrintDirective("\t.secnum\t", symbol);
	public override void EmitCOFFSecOffset(MCSymbol symbol) => PrintDirective("\t.secoffset\t", symbol);
	public override void EmitCOFFSecRel32(MCSymbol symbol, uint64 offset)
	{
		mOutput.Append("\t.secrel32\t");
		PrintSymbol(symbol);
		if (offset != 0)
			mOutput.AppendF("+{}", offset);
		EmitEOL();
	}
	public override void EmitCOFFImgRel32(MCSymbol symbol, int64 offset)
	{
		mOutput.Append("\t.rva\t");
		PrintSymbol(symbol);
		if (offset > 0)
			mOutput.AppendF("+{}", offset);
		else if (offset < 0)
			mOutput.AppendF("-{}", -offset);
		EmitEOL();
	}

	// Unwind information

	public override void EmitWinCFIStartProc(MCSymbol symbol, char8* location = null)
	{
		base.EmitWinCFIStartProc(symbol, location);
		PrintDirective(".seh_proc ", symbol);
	}
	public override void EmitWinCFIEndProc(char8* location = null)
	{
		base.EmitWinCFIEndProc(location);
		PrintDirective("\t.seh_endproc");
	}
	public override void EmitWinCFIFuncletOrFuncEnd(char8* location = null)
	{
		base.EmitWinCFIFuncletOrFuncEnd(location);
		PrintDirective("\t.seh_endfunclet");
	}
	public override void EmitWinCFIStartChained(char8* location = null)
	{
		base.EmitWinCFIStartChained(location);
		PrintDirective("\t.seh_startchained");
	}
	public override void EmitWinCFIEndChained(char8* location = null)
	{
		base.EmitWinCFIEndChained(location);
		PrintDirective("\t.seh_endchained");
	}
	public override void EmitWinEHHandler(MCSymbol symbol, bool unwind, bool except, char8* location = null)
	{
		base.EmitWinEHHandler(symbol, unwind, except, location);
		mOutput.Append("\t.seh_handler ");
		PrintSymbol(symbol);
		if (unwind)
			mOutput.Append(", @unwind");
		if (except)
			mOutput.Append(", @except");
		EmitEOL();
	}
	public override void EmitWinEHHandlerData(char8* location = null)
	{
		base.EmitWinEHHandlerData(location);
		// Switch sections. Don't call switchSection directly, because that will cause the section switch to be visible in the emitted assembly. We only
		// do this so the section switch that terminates the handler data block is visible.
		if (mCurrentWinFrame == null)
			return;
		mPreviousSection = mCurrentSection;
		mCurrentSection = GetAssociatedXDataSection(mCurrentWinFrame.mTextSection);
		PrintDirective("\t.seh_handlerdata");
	}

	void PrintRegister(StringView directive, MCRegister register, uint32? offset)
	{
		mOutput.Append(directive);
		mInstPrinter.PrintRegName(mOutput, register);
		if (offset != null)
			mOutput.AppendF(", {}", offset.Value);
		EmitEOL();
	}

	public override void EmitWinCFIPushReg(MCRegister register, char8* location = null)
	{
		base.EmitWinCFIPushReg(register, location);
		PrintRegister("\t.seh_pushreg ", register, null);
	}
	public override void EmitWinCFISetFrame(MCRegister register, uint32 offset, char8* location = null)
	{
		base.EmitWinCFISetFrame(register, offset, location);
		PrintRegister("\t.seh_setframe ", register, offset);
	}
	public override void EmitWinCFIAllocStack(uint32 size, char8* location = null)
	{
		base.EmitWinCFIAllocStack(size, location);
		PrintDirective(scope $"\t.seh_stackalloc {size}");
	}
	public override void EmitWinCFISaveReg(MCRegister register, uint32 offset, char8* location = null)
	{
		base.EmitWinCFISaveReg(register, offset, location);
		PrintRegister("\t.seh_savereg ", register, offset);
	}
	public override void EmitWinCFISaveXMM(MCRegister register, uint32 offset, char8* location = null)
	{
		base.EmitWinCFISaveXMM(register, offset, location);
		PrintRegister("\t.seh_savexmm ", register, offset);
	}
	public override void EmitWinCFIPushFrame(bool hasCode, char8* location = null)
	{
		base.EmitWinCFIPushFrame(hasCode, location);
		PrintDirective(hasCode ? "\t.seh_pushframe @code" : "\t.seh_pushframe");
	}
	public override void EmitWinCFIEndProlog(char8* location = null)
	{
		base.EmitWinCFIEndProlog(location);
		PrintDirective("\t.seh_endprologue");
	}
	public override void EmitWinCFIBeginEpilogue(char8* location = null)
	{
		base.EmitWinCFIBeginEpilogue(location);
		PrintDirective("\t.seh_startepilogue");
	}
	public override void EmitWinCFIEndEpilogue(char8* location = null)
	{
		base.EmitWinCFIEndEpilogue(location);
		PrintDirective("\t.seh_endepilogue");
	}
	public override void EmitWinCFIUnwindV2Start(char8* location = null)
	{
		base.EmitWinCFIUnwindV2Start(location);
		PrintDirective("\t.seh_unwindv2start");
	}
	public override void EmitWinCFIUnwindVersion(uint8 version, char8* location = null)
	{
		base.EmitWinCFIUnwindVersion(version, location);
		PrintDirective(scope $"\t.seh_unwindversion {version}");
	}
}
