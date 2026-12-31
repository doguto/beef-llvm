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
