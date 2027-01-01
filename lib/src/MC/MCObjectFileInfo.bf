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

	/// Every object has a .text section with this alignment.
	public const uint64 cTextSectionAlignment = 4;

	public MCSection TextSection => mContext.GetELFSection(".text", ELF.SHT_PROGBITS, cText);
	public MCSection DataSection => mContext.GetELFSection(".data", ELF.SHT_PROGBITS, cData);
	public MCSection BSSSection => mContext.GetELFSection(".bss", ELF.SHT_NOBITS, cData);
	public MCSection ReadOnlySection => mContext.GetELFSection(".rodata", ELF.SHT_PROGBITS, ELF.SHF_ALLOC);
	public MCSection DataRelROSection => mContext.GetELFSection(".data.rel.ro", ELF.SHT_PROGBITS, cData);
	public MCSection TLSDataSection => mContext.GetELFSection(".tdata", ELF.SHT_PROGBITS, cData | ELF.SHF_TLS);
	public MCSection TLSBSSSection => mContext.GetELFSection(".tbss", ELF.SHT_NOBITS, cData | ELF.SHF_TLS);
	public MCSection InitArraySection => mContext.GetELFSection(".init_array", ELF.SHT_INIT_ARRAY, cData);
	public MCSection FiniArraySection => mContext.GetELFSection(".fini_array", ELF.SHT_FINI_ARRAY, cData);
	/// The tables personality functions read.
	public MCSection LSDASection => mContext.GetELFSection(".gcc_except_table", ELF.SHT_PROGBITS, ELF.SHF_ALLOC);
	public MCSection EHFrameSection => mContext.GetELFSection(".eh_frame", ELF.SHT_X86_64_UNWIND, ELF.SHF_ALLOC);
	public MCSection StackMapSection => mContext.GetELFSection(".llvm_stackmaps", ELF.SHT_PROGBITS, ELF.SHF_ALLOC);
	/// Marks objects that do not need an executable stack.
	public MCSection StackSection => mContext.GetELFSection(".note.GNU-stack", ELF.SHT_PROGBITS, 0);

	const uint32 cStrings = ELF.SHF_MERGE | ELF.SHF_STRINGS;

	// Debug information
	public MCSection DwarfAbbrevSection => mContext.GetELFSection(".debug_abbrev", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfInfoSection => mContext.GetELFSection(".debug_info", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfLineSection => mContext.GetELFSection(".debug_line", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfFrameSection => mContext.GetELFSection(".debug_frame", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfPubNamesSection => mContext.GetELFSection(".debug_pubnames", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfPubTypesSection => mContext.GetELFSection(".debug_pubtypes", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfGnuPubNamesSection => mContext.GetELFSection(".debug_gnu_pubnames", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfGnuPubTypesSection => mContext.GetELFSection(".debug_gnu_pubtypes", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfLocSection => mContext.GetELFSection(".debug_loc", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfARangesSection => mContext.GetELFSection(".debug_aranges", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfRangesSection => mContext.GetELFSection(".debug_ranges", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfMacinfoSection => mContext.GetELFSection(".debug_macinfo", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfMacroSection => mContext.GetELFSection(".debug_macro", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfStrOffSection => mContext.GetELFSection(".debug_str_offsets", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfAddrSection => mContext.GetELFSection(".debug_addr", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfRnglistsSection => mContext.GetELFSection(".debug_rnglists", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfLoclistsSection => mContext.GetELFSection(".debug_loclists", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfStrSection => mContext.GetELFSection(".debug_str", ELF.SHT_PROGBITS, cStrings, 1);
	public MCSection DwarfLineStrSection => mContext.GetELFSection(".debug_line_str", ELF.SHT_PROGBITS, cStrings, 1);
	public MCSection DwarfDebugNamesSection => mContext.GetELFSection(".debug_names", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfAccelNamesSection => mContext.GetELFSection(".apple_names", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfAccelObjCSection => mContext.GetELFSection(".apple_objc", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfAccelNamespaceSection => mContext.GetELFSection(".apple_namespaces", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfAccelTypesSection => mContext.GetELFSection(".apple_types", ELF.SHT_PROGBITS, 0);
	public MCSection DwarfInfoDWOSection => mContext.GetELFSection(".debug_info.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfTypesDWOSection => mContext.GetELFSection(".debug_types.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfAbbrevDWOSection => mContext.GetELFSection(".debug_abbrev.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfLineDWOSection => mContext.GetELFSection(".debug_line.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfLocDWOSection => mContext.GetELFSection(".debug_loc.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfStrOffDWOSection => mContext.GetELFSection(".debug_str_offsets.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfRnglistsDWOSection => mContext.GetELFSection(".debug_rnglists.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfMacinfoDWOSection => mContext.GetELFSection(".debug_macinfo.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfMacroDWOSection => mContext.GetELFSection(".debug_macro.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfLoclistsDWOSection => mContext.GetELFSection(".debug_loclists.dwo", ELF.SHT_PROGBITS, ELF.SHF_EXCLUDE);
	public MCSection DwarfStrDWOSection => mContext.GetELFSection(".debug_str.dwo", ELF.SHT_PROGBITS, cStrings | ELF.SHF_EXCLUDE, 1);

	/// The section of a type unit, which the linker keeps once for each signature.
	public MCSection GetDwarfComdatSection(StringView name, uint64 signature) =>
		mContext.GetELFSection(name, ELF.SHT_PROGBITS, ELF.SHF_GROUP, 0, signature.ToString(.. scope .()), true);

	/// Constants of 4, 8, 16 or 32 bytes the linker may merge.
	public MCSection GetMergeableConstSection(int size)
	{
		switch (size)
		{
		case 4, 8, 16, 32:
			return mContext.GetELFSection(scope $".rodata.cst{size}", ELF.SHT_PROGBITS, ELF.SHF_ALLOC | ELF.SHF_MERGE, (.)size);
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
			return mContext.GetELFSection(scope $".rodata.str{charSize}.{alignment}", ELF.SHT_PROGBITS,
				ELF.SHF_ALLOC | ELF.SHF_MERGE | ELF.SHF_STRINGS, (.)charSize);
		default:
			Runtime.FatalError(scope $"no section for strings of {charSize} byte characters");
		}
	}
}
