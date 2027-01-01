// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/MCTargetDesc/X86WinCOFFObjectWriter.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

class X86WinCOFFObjectWriter : WinCOFFObjectWriter
{
	bool Is64Bit => mMachine == COFF.IMAGE_FILE_MACHINE_AMD64;

	public this(MCContext context, List<uint8> output, bool is64Bit) :
		base(context, output, (uint16)(is64Bit ? COFF.IMAGE_FILE_MACHINE_AMD64 : COFF.IMAGE_FILE_MACHINE_I386))
	{
	}

	protected override uint16 GetRelocType(MCValue target, MCFixup fixup, bool isCrossSection)
	{
		var kind = fixup.mKind;
		var isPCRel = fixup.mPCRel;
		if (isCrossSection)
		{
			// There is no relative relocation with 64 bits. a - b in 8 bytes gets one with 32, so that generic instrumentation need not care. Negative values
			// need attention.
			if (!isPCRel && ((kind == FixupKind.FK_Data_4) || (kind == X86.reloc_signed_4byte) || ((kind == FixupKind.FK_Data_8) && Is64Bit)))
			{
				kind = FixupKind.FK_Data_4;
				isPCRel = true;
			}
			else
			{
				mContext.ReportError("Cannot represent this expression", fixup.mValue.mLocation);
				return (.)COFF.IMAGE_REL_AMD64_ADDR32;
			}
		}
		let specifier = target.mSpecifier;
		switch (kind)
		{
		case X86.reloc_riprel_4byte, X86.reloc_riprel_4byte_movq_load:
			return Get(COFF.IMAGE_REL_AMD64_REL32, COFF.IMAGE_REL_I386_REL32);
		case X86.reloc_riprel_4byte_movq_load_rex2, X86.reloc_riprel_4byte_relax, X86.reloc_riprel_4byte_relax_rex, X86.reloc_riprel_4byte_relax_rex2,
			X86.reloc_riprel_4byte_relax_evex, X86.reloc_branch_4byte_pcrel:
			if (Is64Bit)
				return (.)COFF.IMAGE_REL_AMD64_REL32;
		case FixupKind.FK_Data_4, X86.reloc_signed_4byte, X86.reloc_signed_4byte_relax:
			if (isPCRel && (kind == FixupKind.FK_Data_4))
				return Get(COFF.IMAGE_REL_AMD64_REL32, COFF.IMAGE_REL_I386_REL32);
			if (specifier == X86.S_COFF_IMGREL)
				return Get(COFF.IMAGE_REL_AMD64_ADDR32NB, COFF.IMAGE_REL_I386_DIR32NB);
			if (specifier == X86.S_COFF_SECREL)
				return Get(COFF.IMAGE_REL_AMD64_SECREL, COFF.IMAGE_REL_I386_SECREL);
			return Get(COFF.IMAGE_REL_AMD64_ADDR32, COFF.IMAGE_REL_I386_DIR32);
		case FixupKind.FK_Data_8:
			if (Is64Bit)
				return (.)COFF.IMAGE_REL_AMD64_ADDR64;
		case FixupKind.FK_SecRel_2: return Get(COFF.IMAGE_REL_AMD64_SECTION, COFF.IMAGE_REL_I386_SECTION);
		case FixupKind.FK_SecRel_4: return Get(COFF.IMAGE_REL_AMD64_SECREL, COFF.IMAGE_REL_I386_SECREL);
		default:
		}
		mContext.ReportError("unsupported relocation type", fixup.mValue.mLocation);
		return Get(COFF.IMAGE_REL_AMD64_ADDR32, COFF.IMAGE_REL_I386_DIR32);
	}

	uint16 Get(uint32 type64, uint32 type32) => (.)(Is64Bit ? type64 : type32);
}
