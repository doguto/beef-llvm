// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCObjectFileInfo.cpp
using System;
using BeefLLVM.BinaryFormat;

namespace BeefLLVM.MC;

/// The standard ELF sections of a context, created on first use. See MCContext.ObjectFileInfo.
class MCObjectFileInfo
{
	const uint32 cText = ELF.SHF_ALLOC | ELF.SHF_EXECINSTR;
	const uint32 cData = ELF.SHF_ALLOC | ELF.SHF_WRITE;

	MCContext mContext;

	public this(MCContext context)
	{
		mContext = context;
	}

	/// Takes the description of an ELF section, which decides what the section is like in other formats.
	MCSection Get(StringView name, uint32 type, uint32 flags, uint32 entrySize = 0)
	{
		if (!mContext.IsCOFF)
			return mContext.GetELFSection(name, type, flags, entrySize);
		var name;
		uint32 result = COFF.IMAGE_SCN_MEM_READ;
		if ((flags & ELF.SHF_EXECINSTR) != 0)
			result |= COFF.IMAGE_SCN_CNT_CODE | COFF.IMAGE_SCN_MEM_EXECUTE;
		else
			result |= (type == ELF.SHT_NOBITS) ? COFF.IMAGE_SCN_CNT_UNINITIALIZED_DATA : COFF.IMAGE_SCN_CNT_INITIALIZED_DATA;
		if ((flags & ELF.SHF_WRITE) != 0)
			result |= COFF.IMAGE_SCN_MEM_WRITE;
		switch (name)
		{
		case ".rodata": name = ".rdata";
		case ".tdata": name = ".tls$";
		case ".data.rel.ro", ".tbss", ".init_array", ".fini_array", ".note.GNU-stack":
			Runtime.FatalError(scope $"COFF files have no section {name}");
		default:
			if ((flags & ELF.SHF_ALLOC) == 0)
				result |= COFF.IMAGE_SCN_MEM_DISCARDABLE;
		}
		return mContext.GetCOFFSection(name, result);
	}

	const uint32 cReadOnlyCOFF = COFF.IMAGE_SCN_CNT_INITIALIZED_DATA | COFF.IMAGE_SCN_MEM_READ;
	/// Options for the linker.
	public MCSection DrectveSection => mContext.GetCOFFSection(".drectve", COFF.IMAGE_SCN_LNK_INFO | COFF.IMAGE_SCN_LNK_REMOVE);
	public MCSection PDataSection => mContext.GetCOFFSection(".pdata", cReadOnlyCOFF);
	public MCSection XDataSection => mContext.GetCOFFSection(".xdata", cReadOnlyCOFF);
	/// The exception handlers of 32-bit code.
	public MCSection SXDataSection => mContext.GetCOFFSection(".sxdata", COFF.IMAGE_SCN_LNK_INFO);
	public MCSection GEHContSection => mContext.GetCOFFSection(".gehcont$y", cReadOnlyCOFF);
	public MCSection GFIDsSection => mContext.GetCOFFSection(".gfids$y", cReadOnlyCOFF);
	public MCSection GIATsSection => mContext.GetCOFFSection(".giats$y", cReadOnlyCOFF);
	public MCSection GLJMPSection => mContext.GetCOFFSection(".gljmp$y", cReadOnlyCOFF);
	public MCSection ImportCallSection => mContext.GetCOFFSection(".retplne", COFF.IMAGE_SCN_LNK_INFO);
	// CodeView
	public MCSection COFFDebugSymbolsSection => mContext.GetCOFFSection(".debug$S", cReadOnlyCOFF | COFF.IMAGE_SCN_MEM_DISCARDABLE);
	public MCSection COFFDebugTypesSection => mContext.GetCOFFSection(".debug$T", cReadOnlyCOFF | COFF.IMAGE_SCN_MEM_DISCARDABLE);
	public MCSection COFFGlobalTypeHashesSection => mContext.GetCOFFSection(".debug$H", cReadOnlyCOFF | COFF.IMAGE_SCN_MEM_DISCARDABLE);

	/// Makes the sections that keep their kind, whatever flags the source gives to sections with these names.
	public void CreateCOFFSections()
	{
		let data = cReadOnlyCOFF | COFF.IMAGE_SCN_MEM_WRITE;
		mContext.GetCOFFSection(".eh_frame", cReadOnlyCOFF);
		mContext.GetCOFFSection(".bss", COFF.IMAGE_SCN_CNT_UNINITIALIZED_DATA | COFF.IMAGE_SCN_MEM_READ | COFF.IMAGE_SCN_MEM_WRITE);
		mContext.GetCOFFSection(".text", COFF.IMAGE_SCN_CNT_CODE | COFF.IMAGE_SCN_MEM_EXECUTE | COFF.IMAGE_SCN_MEM_READ);
		mContext.GetCOFFSection(".data", data);
		mContext.GetCOFFSection(".rdata", cReadOnlyCOFF);
		let isX86_64 = mContext.mAsmInfo.UsesWindowsCFI;
		if (isX86_64)
			mContext.GetCOFFSection(".retplne", COFF.IMAGE_SCN_LNK_INFO);
		else
			mContext.GetCOFFSection(".gcc_except_table", cReadOnlyCOFF);
		for (let name in (".debug$S .debug$T .debug$H .debug_abbrev .debug_info .debug_line .debug_line_str .debug_frame .debug_pubnames .debug_pubtypes " +
			".debug_gnu_pubnames .debug_gnu_pubtypes .debug_str .debug_str_offsets .debug_loc .debug_loclists .debug_aranges .debug_ranges " +
			".debug_rnglists .debug_macinfo .debug_macro .debug_macinfo.dwo .debug_macro.dwo .debug_info.dwo .debug_types.dwo .debug_abbrev.dwo " +
			".debug_str.dwo .debug_line.dwo .debug_loc.dwo .debug_loclists.dwo .debug_str_offsets.dwo .debug_rnglists.dwo .debug_addr " +
			".debug_cu_index .debug_tu_index .debug_names .apple_names .apple_namespaces .apple_types .apple_objc .pseudo_probe " +
			".pseudo_probe_desc").Split(' '))
			mContext.GetCOFFSection(name, cReadOnlyCOFF | COFF.IMAGE_SCN_MEM_DISCARDABLE);
		mContext.GetCOFFSection(".drectve", COFF.IMAGE_SCN_LNK_INFO | COFF.IMAGE_SCN_LNK_REMOVE);
		for (let name in ".pdata .xdata .gehcont$y .gfids$y .giats$y .gljmp$y .llvm_stackmaps".Split(' '))
			mContext.GetCOFFSection(name, cReadOnlyCOFF);
		mContext.GetCOFFSection(".sxdata", COFF.IMAGE_SCN_LNK_INFO);
		mContext.GetCOFFSection(".tls$", data);
	}

	/// Every object has a .text section with this alignment.
	public const uint64 cTextSectionAlignment = 4;

	public MCSection TextSection => Get(".text", ELF.SHT_PROGBITS, cText);
	public MCSection DataSection => Get(".data", ELF.SHT_PROGBITS, cData);
	public MCSection BSSSection => Get(".bss", ELF.SHT_NOBITS, cData);
	public MCSection ReadOnlySection => Get(".rodata", ELF.SHT_PROGBITS, ELF.SHF_ALLOC);
	public MCSection DataRelROSection => Get(".data.rel.ro", ELF.SHT_PROGBITS, cData);
	public MCSection TLSDataSection => Get(".tdata", ELF.SHT_PROGBITS, cData | ELF.SHF_TLS);
	public MCSection TLSBSSSection => Get(".tbss", ELF.SHT_NOBITS, cData | ELF.SHF_TLS);
	public MCSection InitArraySection => Get(".init_array", ELF.SHT_INIT_ARRAY, cData);
	public MCSection FiniArraySection => Get(".fini_array", ELF.SHT_FINI_ARRAY, cData);
	/// The tables personality functions read.
	public MCSection LSDASection => Get(".gcc_except_table", ELF.SHT_PROGBITS, ELF.SHF_ALLOC);
	public MCSection EHFrameSection => Get(".eh_frame", mContext.mUnwindType, ELF.SHF_ALLOC);
	public MCSection StackMapSection => Get(".llvm_stackmaps", ELF.SHT_PROGBITS, ELF.SHF_ALLOC);
	/// Marks objects that do not need an executable stack.
	public MCSection StackSection => Get(".note.GNU-stack", ELF.SHT_PROGBITS, 0);

	const uint32 cStrings = ELF.SHF_MERGE | ELF.SHF_STRINGS;

	// Debug information
	public MCSection DwarfAbbrevSection => Get(".debug_abbrev", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfInfoSection => Get(".debug_info", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfLineSection => Get(".debug_line", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfFrameSection => Get(".debug_frame", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfPubNamesSection => Get(".debug_pubnames", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfPubTypesSection => Get(".debug_pubtypes", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfGnuPubNamesSection => Get(".debug_gnu_pubnames", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfGnuPubTypesSection => Get(".debug_gnu_pubtypes", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfLocSection => Get(".debug_loc", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfARangesSection => Get(".debug_aranges", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfRangesSection => Get(".debug_ranges", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfMacinfoSection => Get(".debug_macinfo", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfMacroSection => Get(".debug_macro", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfStrOffSection => Get(".debug_str_offsets", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfAddrSection => Get(".debug_addr", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfRnglistsSection => Get(".debug_rnglists", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfLoclistsSection => Get(".debug_loclists", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfStrSection => Get(".debug_str", ELF.SHT_PROGBITS, cStrings, 1);
	public MCSection DwarfLineStrSection => Get(".debug_line_str", ELF.SHT_PROGBITS, cStrings, 1);
	public MCSection DwarfDebugNamesSection => Get(".debug_names", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfAccelNamesSection => Get(".apple_names", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfAccelObjCSection => Get(".apple_objc", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfAccelNamespaceSection => Get(".apple_namespaces", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfAccelTypesSection => Get(".apple_types", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfInfoDWOSection => Get(".debug_info.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfTypesDWOSection => Get(".debug_types.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfAbbrevDWOSection => Get(".debug_abbrev.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfLineDWOSection => Get(".debug_line.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfLocDWOSection => Get(".debug_loc.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfStrOffDWOSection => Get(".debug_str_offsets.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfRnglistsDWOSection => Get(".debug_rnglists.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfMacinfoDWOSection => Get(".debug_macinfo.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfMacroDWOSection => Get(".debug_macro.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfLoclistsDWOSection => Get(".debug_loclists.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfStrDWOSection => Get(".debug_str.dwo", ELF.SHT_PROGBITS, cStrings | ELF.SHF_EXCLUDE, 1);

	/// The section of a type unit, which the linker keeps once for each signature.
	public MCSection GetDwarfComdatSection(StringView name, uint64 signature)
	{
		if (mContext.IsCOFF)
			Runtime.FatalError("type units in COFF files are not supported");
		return mContext.GetELFSection(name, ELF.SHT_PROGBITS, ELF.SHF_GROUP, 0, signature.ToString(.. scope .()), true);
	}

	/// Constants of 4, 8, 16 or 32 bytes the linker may merge.
	public MCSection GetMergeableConstSection(int size)
	{
		switch (size)
		{
		case 4, 8, 16, 32:
			return Get(scope $".rodata.cst{size}", ELF.SHT_PROGBITS, ELF.SHF_ALLOC | ELF.SHF_MERGE, (.)size);
		default:
			Runtime.FatalError(scope $"no section for mergeable constants of {size} bytes");
		}
	}

	/// Zero terminated strings of characters of 1, 2 or 4 bytes the linker may merge.
	public MCSection GetMergeableStringSection(int charSize, uint64 alignment)
	{
		switch (charSize)
		{
		case 1, 2, 4:
			return Get(scope $".rodata.str{charSize}.{alignment}", ELF.SHT_PROGBITS,
				ELF.SHF_ALLOC | ELF.SHF_MERGE | ELF.SHF_STRINGS, (.)charSize);
		default:
			Runtime.FatalError(scope $"no section for strings of {charSize} byte characters");
		}
	}
}
