// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/MCTargetDesc/X86ELFObjectWriter.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

class X86ELFObjectWriter : ELFObjectWriter
{
	enum RelType
	{
		case None, Size64, Size32, Size32S, Size16, Size8;
	}

	readonly bool mIsI386;

	public this(MCContext context, List<uint8> output, X86Width width) :
		base(context, output, (uint16)(width.Is64Bit ? ELF.EM_X86_64 : ELF.EM_386), width == .LP64, width.Is64Bit)
	{
		mIsI386 = !width.Is64Bit;
	}

	static RelType GetType(MCFixupKind kind, ref uint16 specifier, ref bool isPCRel)
	{
		switch (kind)
		{
		case FixupKind.FK_NONE: return .None;
		case FixupKind.FK_Data_8: return .Size64;
		case X86.reloc_signed_4byte, X86.reloc_signed_4byte_relax:
			return ((specifier == X86.S_None) && !isPCRel) ? .Size32S : .Size32;
		case X86.reloc_global_offset_table:
			specifier = X86.S_GOT;
			isPCRel = true;
			return .Size32;
		case FixupKind.FK_Data_4, X86.reloc_riprel_4byte, X86.reloc_riprel_4byte_relax, X86.reloc_riprel_4byte_relax_rex,
			X86.reloc_riprel_4byte_relax_rex2, X86.reloc_riprel_4byte_movq_load, X86.reloc_riprel_4byte_movq_load_rex2,
			X86.reloc_riprel_4byte_relax_evex:
			return .Size32;
		case X86.reloc_branch_4byte_pcrel:
			specifier = X86.S_PLT;
			return .Size32;
		case FixupKind.FK_Data_2: return .Size16;
		case FixupKind.FK_Data_1: return .Size8;
		default: Runtime.FatalError(scope $"unknown fixup kind {kind}");
		}
	}

	protected override uint32 GetRelocType(MCFixup fixup, MCValue target, bool isPCRel)
	{
		var isPCRel;
		var specifier = target.mSpecifier;
		switch (specifier)
		{
		case X86.S_GOTTPOFF, X86.S_INDNTPOFF, X86.S_NTPOFF, X86.S_GOTNTPOFF, X86.S_TLSCALL, X86.S_TLSDESC, X86.S_TLSGD, X86.S_TLSLD,
			X86.S_TLSLDM, X86.S_TPOFF, X86.S_DTPOFF:
			if (target.mAddSym != null)
				target.mAddSym.mType = .TLS;
		}
		let kind = fixup.mKind;
		let type = GetType(kind, ref specifier, ref isPCRel);

		if (mIsI386)
			return GetRelocType32(fixup, specifier, type, isPCRel);

		mixin Unsupported()
		{
			mContext.ReportError("unsupported relocation type", fixup.mValue);
			return ELF.R_X86_64_NONE;
		}

		mixin Check(RelType expected, int bits)
		{
			if (type != expected)
				mContext.ReportError(scope $"{bits} bit reloc applied to a field with a different size", fixup.mValue);
		}

		/// The variant for 64 or 32 bits.
		mixin BySize(uint32 reloc64, uint32 reloc32)
		{
			if (((type != .Size64) && (type != .Size32)) || isPCRel)
				Unsupported!();
			return (type == .Size64) ? reloc64 : reloc32;
		}

		switch (specifier)
		{
		case X86.S_None, X86.S_ABS8:
			switch (type)
			{
			case .None: return ELF.R_X86_64_NONE;
			case .Size64: return isPCRel ? ELF.R_X86_64_PC64 : ELF.R_X86_64_64;
			case .Size32: return isPCRel ? ELF.R_X86_64_PC32 : ELF.R_X86_64_32;
			case .Size32S: return ELF.R_X86_64_32S;
			case .Size16: return isPCRel ? ELF.R_X86_64_PC16 : ELF.R_X86_64_16;
			case .Size8: return isPCRel ? ELF.R_X86_64_PC8 : ELF.R_X86_64_8;
			}
		case X86.S_GOT:
			if (type == .Size64)
				return isPCRel ? ELF.R_X86_64_GOTPC64 : ELF.R_X86_64_GOT64;
			if (type == .Size32)
				return isPCRel ? ELF.R_X86_64_GOTPC32 : ELF.R_X86_64_GOT32;
			Unsupported!();
		case X86.S_GOTOFF:
			if ((type != .Size64) || isPCRel)
				Unsupported!();
			return ELF.R_X86_64_GOTOFF64;
		case X86.S_TPOFF: BySize!(ELF.R_X86_64_TPOFF64, ELF.R_X86_64_TPOFF32);
		case X86.S_DTPOFF: BySize!(ELF.R_X86_64_DTPOFF64, ELF.R_X86_64_DTPOFF32);
		case X86.S_SIZE: BySize!(ELF.R_X86_64_SIZE64, ELF.R_X86_64_SIZE32);
		case X86.S_TLSCALL: return ELF.R_X86_64_TLSDESC_CALL;
		case X86.S_TLSDESC:
			return (kind == X86.reloc_riprel_4byte_relax_rex2) ? ELF.R_X86_64_CODE_4_GOTPC32_TLSDESC : ELF.R_X86_64_GOTPC32_TLSDESC;
		case X86.S_TLSGD:
			Check!(RelType.Size32, 32);
			return ELF.R_X86_64_TLSGD;
		case X86.S_GOTTPOFF:
			Check!(RelType.Size32, 32);
			switch (kind)
			{
			case X86.reloc_riprel_4byte_movq_load_rex2, X86.reloc_riprel_4byte_relax_rex2: return ELF.R_X86_64_CODE_4_GOTTPOFF;
			case X86.reloc_riprel_4byte_relax_evex: return ELF.R_X86_64_CODE_6_GOTTPOFF;
			default: return ELF.R_X86_64_GOTTPOFF;
			}
		case X86.S_TLSLD:
			Check!(RelType.Size32, 32);
			return ELF.R_X86_64_TLSLD;
		case X86.S_PLT:
			Check!(RelType.Size32, 32);
			return ELF.R_X86_64_PLT32;
		case X86.S_GOTPCREL:
			Check!(RelType.Size32, 32);
			// Older linkers do not know the others.
			if (!mContext.mRelaxesRelocations)
				return ELF.R_X86_64_GOTPCREL;
			switch (kind)
			{
			case X86.reloc_riprel_4byte_relax: return ELF.R_X86_64_GOTPCRELX;
			case X86.reloc_riprel_4byte_relax_rex, X86.reloc_riprel_4byte_movq_load: return ELF.R_X86_64_REX_GOTPCRELX;
			case X86.reloc_riprel_4byte_relax_rex2, X86.reloc_riprel_4byte_movq_load_rex2: return ELF.R_X86_64_CODE_4_GOTPCRELX;
			default: return ELF.R_X86_64_GOTPCREL;
			}
		case X86.S_GOTPCREL_NORELAX:
			Check!(RelType.Size32, 32);
			return ELF.R_X86_64_GOTPCREL;
		case X86.S_PLTOFF:
			Check!(RelType.Size64, 64);
			return ELF.R_X86_64_PLTOFF64;
		default:
			Unsupported!();
		}
	}

	uint32 GetRelocType32(MCFixup fixup, uint16 specifier, RelType type, bool isPCRel)
	{
		let is32 = (type == .Size32) || (type == .Size32S);
		if (type != .Size64)
		{
			switch (specifier)
			{
			case X86.S_None, X86.S_ABS8:
				switch (type)
				{
				case .None: return ELF.R_386_NONE;
				case .Size16: return isPCRel ? ELF.R_386_PC16 : ELF.R_386_16;
				case .Size8: return isPCRel ? ELF.R_386_PC8 : ELF.R_386_8;
				default: return isPCRel ? ELF.R_386_PC32 : ELF.R_386_32;
				}
			case X86.S_TLSCALL: return ELF.R_386_TLS_DESC_CALL;
			case X86.S_TLSDESC: return ELF.R_386_TLS_GOTDESC;
			}
		}
		if (is32)
		{
			switch (specifier)
			{
			case X86.S_GOT:
				if (isPCRel)
					return ELF.R_386_GOTPC;
				// Older linkers do not know the other one.
				return (mContext.mRelaxesRelocations && (fixup.mKind == X86.reloc_signed_4byte_relax)) ? ELF.R_386_GOT32X : ELF.R_386_GOT32;
			case X86.S_PLT: return ELF.R_386_PLT32;
			}
			if (!isPCRel)
			{
				switch (specifier)
				{
				case X86.S_GOTOFF: return ELF.R_386_GOTOFF;
				case X86.S_TPOFF: return ELF.R_386_TLS_LE_32;
				case X86.S_DTPOFF: return ELF.R_386_TLS_LDO_32;
				case X86.S_TLSGD: return ELF.R_386_TLS_GD;
				case X86.S_GOTTPOFF: return ELF.R_386_TLS_IE_32;
				case X86.S_INDNTPOFF: return ELF.R_386_TLS_IE;
				case X86.S_NTPOFF: return ELF.R_386_TLS_LE;
				case X86.S_GOTNTPOFF: return ELF.R_386_TLS_GOTIE;
				case X86.S_TLSLDM: return ELF.R_386_TLS_LDM;
				}
			}
		}
		mContext.ReportError("unsupported relocation type", fixup.mValue);
		return ELF.R_386_NONE;
	}

	protected override bool NeedsRelocateWithSymbol(MCValue target)
	{
		switch (target.mSpecifier)
		{
		case X86.S_GOT, X86.S_PLT, X86.S_GOTPCREL, X86.S_GOTPCREL_NORELAX: return true;
		default: return false;
		}
	}
}
