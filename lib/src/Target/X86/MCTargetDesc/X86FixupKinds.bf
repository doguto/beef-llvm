// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/MCTargetDesc/{X86FixupKinds.h,X86MCAsmInfo.cpp}
using System;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Fixup kinds of the target.
extension X86
{
	/// A 32-bit offset from the instruction pointer.
	public const MCFixupKind reloc_riprel_4byte = FixupKind.FirstTargetFixupKind;
	/// The same in a load of a 64-bit register, which the linker may relax.
	public const MCFixupKind reloc_riprel_4byte_movq_load = FixupKind.FirstTargetFixupKind + 1;
	public const MCFixupKind reloc_riprel_4byte_movq_load_rex2 = FixupKind.FirstTargetFixupKind + 2;
	/// In other instructions the linker may relax, by their prefix.
	public const MCFixupKind reloc_riprel_4byte_relax = FixupKind.FirstTargetFixupKind + 3;
	public const MCFixupKind reloc_riprel_4byte_relax_rex = FixupKind.FirstTargetFixupKind + 4;
	public const MCFixupKind reloc_riprel_4byte_relax_rex2 = FixupKind.FirstTargetFixupKind + 5;
	public const MCFixupKind reloc_riprel_4byte_relax_evex = FixupKind.FirstTargetFixupKind + 6;
	/// A 32-bit value that is sign extended.
	public const MCFixupKind reloc_signed_4byte = FixupKind.FirstTargetFixupKind + 7;
	public const MCFixupKind reloc_signed_4byte_relax = FixupKind.FirstTargetFixupKind + 8;
	/// A reference to _GLOBAL_OFFSET_TABLE_.
	public const MCFixupKind reloc_global_offset_table = FixupKind.FirstTargetFixupKind + 9;
	/// The operand of a call or branch.
	public const MCFixupKind reloc_branch_4byte_pcrel = FixupKind.FirstTargetFixupKind + 10;

	/// Relocation specifiers for MCSymbolRefExpr.
	public const uint16 S_None = 0;
	public const uint16 S_ABS8 = 1;
	public const uint16 S_DTPOFF = 2;
	public const uint16 S_DTPREL = 3;
	public const uint16 S_GOT = 4;
	public const uint16 S_GOTENT = 5;
	public const uint16 S_GOTNTPOFF = 6;
	public const uint16 S_GOTOFF = 7;
	public const uint16 S_GOTPCREL = 8;
	public const uint16 S_GOTPCREL_NORELAX = 9;
	public const uint16 S_GOTREL = 10;
	public const uint16 S_GOTTPOFF = 11;
	public const uint16 S_INDNTPOFF = 12;
	public const uint16 S_NTPOFF = 13;
	public const uint16 S_PCREL = 14;
	public const uint16 S_PLT = 15;
	public const uint16 S_PLTOFF = 16;
	public const uint16 S_SIZE = 17;
	public const uint16 S_TLSCALL = 18;
	public const uint16 S_TLSDESC = 19;
	public const uint16 S_TLSGD = 20;
	public const uint16 S_TLSLD = 21;
	public const uint16 S_TLSLDM = 22;
	public const uint16 S_TPOFF = 23;
	// Only other object formats have relocations for these.
	public const uint16 S_COFF_IMGREL = 24;
	public const uint16 S_COFF_SECREL = 25;
	public const uint16 S_TLVP = 26;
	public const uint16 S_TLVPPAGE = 27;
	public const uint16 S_TLVPPAGEOFF = 28;
}

/// Assembly syntax of all object formats.
class X86MCAsmInfo : MCAsmInfo
{
	const (uint16, StringView)[?] cSpecifiers = .((X86.S_ABS8, "ABS8"), (X86.S_DTPOFF, "DTPOFF"), (X86.S_DTPREL, "DTPREL"), (X86.S_GOT, "GOT"),
		(X86.S_GOTENT, "GOTENT"), (X86.S_GOTNTPOFF, "GOTNTPOFF"), (X86.S_GOTOFF, "GOTOFF"), (X86.S_GOTPCREL, "GOTPCREL"),
		(X86.S_GOTPCREL_NORELAX, "GOTPCREL_NORELAX"), (X86.S_GOTREL, "GOTREL"), (X86.S_GOTTPOFF, "GOTTPOFF"), (X86.S_INDNTPOFF, "INDNTPOFF"),
		(X86.S_NTPOFF, "NTPOFF"), (X86.S_PCREL, "PCREL"), (X86.S_PLT, "PLT"), (X86.S_PLTOFF, "PLTOFF"), (X86.S_SIZE, "SIZE"),
		(X86.S_TLSCALL, "tlscall"), (X86.S_TLSDESC, "tlsdesc"), (X86.S_TLSGD, "TLSGD"), (X86.S_TLSLD, "TLSLD"), (X86.S_TLSLDM, "TLSLDM"),
		(X86.S_TPOFF, "TPOFF"), (X86.S_COFF_IMGREL, "IMGREL"), (X86.S_COFF_SECREL, "SECREL32"), (X86.S_TLVP, "TLVP"), (X86.S_TLVPPAGE, "TLVPPAGE"),
		(X86.S_TLVPPAGEOFF, "TLVPPAGEOFF"));

	public this(bool isIntel = false, X86Width width = .LP64)
	{
		let slotSize = (int32)(width.Is64Bit ? 8 : 4);
		mCodePointerSize = (width == .LP64) ? 8 : 4;
		mStackGrowth = -slotSize;
		mAssemblerDialect = isIntel ? 1 : 0;
		for (let (specifier, name) in cSpecifiers)
			mSpecifierNames[specifier] = name;
		// The call instruction has pushed the return address.
		mInitialFrameState.Add(new MCCFIInstruction(.DefCfa) { mRegister = width.Is64Bit ? 7 : 4, mOffset = slotSize });
		mInitialFrameState.Add(new MCCFIInstruction(.Offset) { mRegister = width.Is64Bit ? 16 : 8, mOffset = -slotSize });
	}

	/// For COFF files. isGNU is for the tools of MinGW and Cygwin. (X86MCAsmInfoMicrosoft, X86MCAsmInfoGNUCOFF)
	public this(bool isIntel, X86Width width, bool isGNU) : this(isIntel, width)
	{
		mIsCOFF = true;
		// Upstream leaves the size of a stack slot at 4 also for 64 bits.
		mStackGrowth = -4;
		mAllowsAtInName = true;
		mHasCOFFAssociativeComdats = !isGNU;
		mHasCOFFComdatConstants = !isGNU;
		if (width.Is64Bit)
			mWinEHEncoding = .Itanium;
		else
		{
			mPrivateGlobalPrefix.Set("L");
			if (!isGNU)
				mWinEHEncoding = .X86;
		}
	}
}
