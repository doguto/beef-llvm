// Port of llvm/include/llvm/BinaryFormat/{ELF.h,ELFRelocs/x86_64.def}
using System;

namespace BeefLLVM.BinaryFormat;

/// The parts of the ELF format relocatable x86-64 objects use.
static class ELF
{
	public enum Binding : uint8
	{
		case Local = 0;
		case Global = 1;
		case Weak = 2;
		case GNUUnique = 10;
	}

	public enum SymbolType : uint8
	{
		case NoType = 0;
		case Object = 1;
		case Func = 2;
		case Section = 3;
		case File = 4;
		case Common = 5;
		case TLS = 6;
		case GNUIFunc = 10;
	}

	public enum Visibility : uint8
	{
		case Default = 0;
		case Internal = 1;
		case Hidden = 2;
		case Protected = 3;
	}

	public const uint8 ELFCLASS64 = 2;
	public const uint8 ELFDATA2LSB = 1;
	public const uint8 EV_CURRENT = 1;
	public const uint8 ELFOSABI_NONE = 0;
	public const uint8 ELFOSABI_GNU = 3;
	public const uint16 ET_REL = 1;
	public const uint16 EM_X86_64 = 62;

	public const uint32 SHN_UNDEF = 0;
	public const uint32 SHN_LORESERVE = 0xff00;
	public const uint32 SHN_ABS = 0xfff1;
	public const uint32 SHN_COMMON = 0xfff2;
	public const uint32 SHN_XINDEX = 0xffff;

	public const uint32 SHT_NULL = 0;
	public const uint32 SHT_PROGBITS = 1;
	public const uint32 SHT_SYMTAB = 2;
	public const uint32 SHT_STRTAB = 3;
	public const uint32 SHT_RELA = 4;
	public const uint32 SHT_NOTE = 7;
	public const uint32 SHT_NOBITS = 8;
	public const uint32 SHT_REL = 9;
	public const uint32 SHT_INIT_ARRAY = 14;
	public const uint32 SHT_FINI_ARRAY = 15;
	public const uint32 SHT_PREINIT_ARRAY = 16;
	public const uint32 SHT_GROUP = 17;
	public const uint32 SHT_SYMTAB_SHNDX = 18;
	public const uint32 SHT_X86_64_UNWIND = 0x70000001;

	public const uint32 SHF_WRITE = 0x1;
	public const uint32 SHF_ALLOC = 0x2;
	public const uint32 SHF_EXECINSTR = 0x4;
	public const uint32 SHF_MERGE = 0x10;
	public const uint32 SHF_STRINGS = 0x20;
	public const uint32 SHF_INFO_LINK = 0x40;
	public const uint32 SHF_LINK_ORDER = 0x80;
	public const uint32 SHF_GROUP = 0x200;
	public const uint32 SHF_TLS = 0x400;
	public const uint32 SHF_GNU_RETAIN = 0x200000;
	public const uint32 SHF_X86_64_LARGE = 0x10000000;
	public const uint32 SHF_EXCLUDE = 0x80000000;

	public const uint32 GRP_COMDAT = 1;

	public const uint32 R_X86_64_NONE = 0;
	public const uint32 R_X86_64_64 = 1;
	public const uint32 R_X86_64_PC32 = 2;
	public const uint32 R_X86_64_GOT32 = 3;
	public const uint32 R_X86_64_PLT32 = 4;
	public const uint32 R_X86_64_COPY = 5;
	public const uint32 R_X86_64_GLOB_DAT = 6;
	public const uint32 R_X86_64_JUMP_SLOT = 7;
	public const uint32 R_X86_64_RELATIVE = 8;
	public const uint32 R_X86_64_GOTPCREL = 9;
	public const uint32 R_X86_64_32 = 10;
	public const uint32 R_X86_64_32S = 11;
	public const uint32 R_X86_64_16 = 12;
	public const uint32 R_X86_64_PC16 = 13;
	public const uint32 R_X86_64_8 = 14;
	public const uint32 R_X86_64_PC8 = 15;
	public const uint32 R_X86_64_DTPMOD64 = 16;
	public const uint32 R_X86_64_DTPOFF64 = 17;
	public const uint32 R_X86_64_TPOFF64 = 18;
	public const uint32 R_X86_64_TLSGD = 19;
	public const uint32 R_X86_64_TLSLD = 20;
	public const uint32 R_X86_64_DTPOFF32 = 21;
	public const uint32 R_X86_64_GOTTPOFF = 22;
	public const uint32 R_X86_64_TPOFF32 = 23;
	public const uint32 R_X86_64_PC64 = 24;
	public const uint32 R_X86_64_GOTOFF64 = 25;
	public const uint32 R_X86_64_GOTPC32 = 26;
	public const uint32 R_X86_64_GOT64 = 27;
	public const uint32 R_X86_64_GOTPCREL64 = 28;
	public const uint32 R_X86_64_GOTPC64 = 29;
	public const uint32 R_X86_64_GOTPLT64 = 30;
	public const uint32 R_X86_64_PLTOFF64 = 31;
	public const uint32 R_X86_64_SIZE32 = 32;
	public const uint32 R_X86_64_SIZE64 = 33;
	public const uint32 R_X86_64_GOTPC32_TLSDESC = 34;
	public const uint32 R_X86_64_TLSDESC_CALL = 35;
	public const uint32 R_X86_64_TLSDESC = 36;
	public const uint32 R_X86_64_IRELATIVE = 37;
	public const uint32 R_X86_64_GOTPCRELX = 41;
	public const uint32 R_X86_64_REX_GOTPCRELX = 42;
	public const uint32 R_X86_64_CODE_4_GOTPCRELX = 43;
	public const uint32 R_X86_64_CODE_4_GOTTPOFF = 44;
	public const uint32 R_X86_64_CODE_4_GOTPC32_TLSDESC = 45;
	public const uint32 R_X86_64_CODE_6_GOTTPOFF = 50;
}
