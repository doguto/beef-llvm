// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/BinaryFormat/COFF.h
namespace BeefLLVM.BinaryFormat;

static class COFF
{
	public const uint32 Header16Size = 20;
	public const uint32 Header32Size = 56;
	public const uint32 NameSize = 8;
	public const uint32 Symbol16Size = 18;
	public const uint32 Symbol32Size = 20;
	public const uint32 SectionSize = 40;
	public const uint32 RelocationSize = 10;

	public const uint32 MinBigObjectVersion = 2;

	// MachineTypes
	public const uint32 MT_Invalid = 0xffff;
	public const uint32 IMAGE_FILE_MACHINE_UNKNOWN = 0x0;
	public const uint32 IMAGE_FILE_MACHINE_AM33 = 0x1D3;
	public const uint32 IMAGE_FILE_MACHINE_AMD64 = 0x8664;
	public const uint32 IMAGE_FILE_MACHINE_ARM = 0x1C0;
	public const uint32 IMAGE_FILE_MACHINE_ARMNT = 0x1C4;
	public const uint32 IMAGE_FILE_MACHINE_ARM64 = 0xAA64;
	public const uint32 IMAGE_FILE_MACHINE_ARM64EC = 0xA641;
	public const uint32 IMAGE_FILE_MACHINE_ARM64X = 0xA64E;
	public const uint32 IMAGE_FILE_MACHINE_EBC = 0xEBC;
	public const uint32 IMAGE_FILE_MACHINE_I386 = 0x14C;
	public const uint32 IMAGE_FILE_MACHINE_IA64 = 0x200;
	public const uint32 IMAGE_FILE_MACHINE_M32R = 0x9041;
	public const uint32 IMAGE_FILE_MACHINE_MIPS16 = 0x266;
	public const uint32 IMAGE_FILE_MACHINE_MIPSFPU = 0x366;
	public const uint32 IMAGE_FILE_MACHINE_MIPSFPU16 = 0x466;
	public const uint32 IMAGE_FILE_MACHINE_POWERPC = 0x1F0;
	public const uint32 IMAGE_FILE_MACHINE_POWERPCFP = 0x1F1;
	public const uint32 IMAGE_FILE_MACHINE_R4000 = 0x166;
	public const uint32 IMAGE_FILE_MACHINE_RISCV32 = 0x5032;
	public const uint32 IMAGE_FILE_MACHINE_RISCV64 = 0x5064;
	public const uint32 IMAGE_FILE_MACHINE_RISCV128 = 0x5128;
	public const uint32 IMAGE_FILE_MACHINE_SH3 = 0x1A2;
	public const uint32 IMAGE_FILE_MACHINE_SH3DSP = 0x1A3;
	public const uint32 IMAGE_FILE_MACHINE_SH4 = 0x1A6;
	public const uint32 IMAGE_FILE_MACHINE_SH5 = 0x1A8;
	public const uint32 IMAGE_FILE_MACHINE_THUMB = 0x1C2;
	public const uint32 IMAGE_FILE_MACHINE_WCEMIPSV2 = 0x169;

	// Characteristics
	public const uint32 C_Invalid = 0;
	public const uint32 IMAGE_FILE_RELOCS_STRIPPED = 0x0001;
	public const uint32 IMAGE_FILE_EXECUTABLE_IMAGE = 0x0002;
	public const uint32 IMAGE_FILE_LINE_NUMS_STRIPPED = 0x0004;
	public const uint32 IMAGE_FILE_LOCAL_SYMS_STRIPPED = 0x0008;
	public const uint32 IMAGE_FILE_AGGRESSIVE_WS_TRIM = 0x0010;
	public const uint32 IMAGE_FILE_LARGE_ADDRESS_AWARE = 0x0020;
	public const uint32 IMAGE_FILE_BYTES_REVERSED_LO = 0x0080;
	public const uint32 IMAGE_FILE_32BIT_MACHINE = 0x0100;
	public const uint32 IMAGE_FILE_DEBUG_STRIPPED = 0x0200;
	public const uint32 IMAGE_FILE_REMOVABLE_RUN_FROM_SWAP = 0x0400;
	public const uint32 IMAGE_FILE_NET_RUN_FROM_SWAP = 0x0800;
	public const uint32 IMAGE_FILE_SYSTEM = 0x1000;
	public const uint32 IMAGE_FILE_DLL = 0x2000;
	public const uint32 IMAGE_FILE_UP_SYSTEM_ONLY = 0x4000;
	public const uint32 IMAGE_FILE_BYTES_REVERSED_HI = 0x8000;

	// ResourceTypeID
	public const uint32 RID_Cursor = 1;
	public const uint32 RID_Bitmap = 2;
	public const uint32 RID_Icon = 3;
	public const uint32 RID_Menu = 4;
	public const uint32 RID_Dialog = 5;
	public const uint32 RID_String = 6;
	public const uint32 RID_FontDir = 7;
	public const uint32 RID_Font = 8;
	public const uint32 RID_Accelerator = 9;
	public const uint32 RID_RCData = 10;
	public const uint32 RID_MessageTable = 11;
	public const uint32 RID_Group_Cursor = 12;
	public const uint32 RID_Group_Icon = 14;
	public const uint32 RID_Version = 16;
	public const uint32 RID_DLGInclude = 17;
	public const uint32 RID_PlugPlay = 19;
	public const uint32 RID_VXD = 20;
	public const uint32 RID_AniCursor = 21;
	public const uint32 RID_AniIcon = 22;
	public const uint32 RID_HTML = 23;
	public const uint32 RID_Manifest = 24;

	// SymbolSectionNumber
	public const int32 IMAGE_SYM_DEBUG = -2;
	public const int32 IMAGE_SYM_ABSOLUTE = -1;
	public const uint32 IMAGE_SYM_UNDEFINED = 0;

	// SymbolStorageClass
	public const uint32 SSC_Invalid = 0xff;
	public const uint32 IMAGE_SYM_CLASS_END_OF_FUNCTION = 0xff;
	public const uint32 IMAGE_SYM_CLASS_NULL = 0;
	public const uint32 IMAGE_SYM_CLASS_AUTOMATIC = 1;
	public const uint32 IMAGE_SYM_CLASS_EXTERNAL = 2;
	public const uint32 IMAGE_SYM_CLASS_STATIC = 3;
	public const uint32 IMAGE_SYM_CLASS_REGISTER = 4;
	public const uint32 IMAGE_SYM_CLASS_EXTERNAL_DEF = 5;
	public const uint32 IMAGE_SYM_CLASS_LABEL = 6;
	public const uint32 IMAGE_SYM_CLASS_UNDEFINED_LABEL = 7;
	public const uint32 IMAGE_SYM_CLASS_MEMBER_OF_STRUCT = 8;
	public const uint32 IMAGE_SYM_CLASS_ARGUMENT = 9;
	public const uint32 IMAGE_SYM_CLASS_STRUCT_TAG = 10;
	public const uint32 IMAGE_SYM_CLASS_MEMBER_OF_UNION = 11;
	public const uint32 IMAGE_SYM_CLASS_UNION_TAG = 12;
	public const uint32 IMAGE_SYM_CLASS_TYPE_DEFINITION = 13;
	public const uint32 IMAGE_SYM_CLASS_UNDEFINED_STATIC = 14;
	public const uint32 IMAGE_SYM_CLASS_ENUM_TAG = 15;
	public const uint32 IMAGE_SYM_CLASS_MEMBER_OF_ENUM = 16;
	public const uint32 IMAGE_SYM_CLASS_REGISTER_PARAM = 17;
	public const uint32 IMAGE_SYM_CLASS_BIT_FIELD = 18;
	public const uint32 IMAGE_SYM_CLASS_BLOCK = 100;
	public const uint32 IMAGE_SYM_CLASS_FUNCTION = 101;
	public const uint32 IMAGE_SYM_CLASS_END_OF_STRUCT = 102;
	public const uint32 IMAGE_SYM_CLASS_FILE = 103;
	public const uint32 IMAGE_SYM_CLASS_SECTION = 104;
	public const uint32 IMAGE_SYM_CLASS_WEAK_EXTERNAL = 105;
	public const uint32 IMAGE_SYM_CLASS_CLR_TOKEN = 107;

	// SymbolBaseType
	public const uint32 IMAGE_SYM_TYPE_NULL = 0;
	public const uint32 IMAGE_SYM_TYPE_VOID = 1;
	public const uint32 IMAGE_SYM_TYPE_CHAR = 2;
	public const uint32 IMAGE_SYM_TYPE_SHORT = 3;
	public const uint32 IMAGE_SYM_TYPE_INT = 4;
	public const uint32 IMAGE_SYM_TYPE_LONG = 5;
	public const uint32 IMAGE_SYM_TYPE_FLOAT = 6;
	public const uint32 IMAGE_SYM_TYPE_DOUBLE = 7;
	public const uint32 IMAGE_SYM_TYPE_STRUCT = 8;
	public const uint32 IMAGE_SYM_TYPE_UNION = 9;
	public const uint32 IMAGE_SYM_TYPE_ENUM = 10;
	public const uint32 IMAGE_SYM_TYPE_MOE = 11;
	public const uint32 IMAGE_SYM_TYPE_BYTE = 12;
	public const uint32 IMAGE_SYM_TYPE_WORD = 13;
	public const uint32 IMAGE_SYM_TYPE_UINT = 14;
	public const uint32 IMAGE_SYM_TYPE_DWORD = 15;

	// SymbolComplexType
	public const uint32 IMAGE_SYM_DTYPE_NULL = 0;
	public const uint32 IMAGE_SYM_DTYPE_POINTER = 1;
	public const uint32 IMAGE_SYM_DTYPE_FUNCTION = 2;
	public const uint32 IMAGE_SYM_DTYPE_ARRAY = 3;
	public const uint32 SCT_COMPLEX_TYPE_SHIFT = 4;

	// AuxSymbolType
	public const uint32 IMAGE_AUX_SYMBOL_TYPE_TOKEN_DEF = 1;

	// SectionCharacteristics
	public const uint32 SC_Invalid = 0xffffffff;
	public const uint32 IMAGE_SCN_TYPE_NOLOAD = 0x00000002;
	public const uint32 IMAGE_SCN_TYPE_NO_PAD = 0x00000008;
	public const uint32 IMAGE_SCN_CNT_CODE = 0x00000020;
	public const uint32 IMAGE_SCN_CNT_INITIALIZED_DATA = 0x00000040;
	public const uint32 IMAGE_SCN_CNT_UNINITIALIZED_DATA = 0x00000080;
	public const uint32 IMAGE_SCN_LNK_OTHER = 0x00000100;
	public const uint32 IMAGE_SCN_LNK_INFO = 0x00000200;
	public const uint32 IMAGE_SCN_LNK_REMOVE = 0x00000800;
	public const uint32 IMAGE_SCN_LNK_COMDAT = 0x00001000;
	public const uint32 IMAGE_SCN_GPREL = 0x00008000;
	public const uint32 IMAGE_SCN_MEM_PURGEABLE = 0x00020000;
	public const uint32 IMAGE_SCN_MEM_16BIT = 0x00020000;
	public const uint32 IMAGE_SCN_MEM_LOCKED = 0x00040000;
	public const uint32 IMAGE_SCN_MEM_PRELOAD = 0x00080000;
	public const uint32 IMAGE_SCN_ALIGN_1BYTES = 0x00100000;
	public const uint32 IMAGE_SCN_ALIGN_2BYTES = 0x00200000;
	public const uint32 IMAGE_SCN_ALIGN_4BYTES = 0x00300000;
	public const uint32 IMAGE_SCN_ALIGN_8BYTES = 0x00400000;
	public const uint32 IMAGE_SCN_ALIGN_16BYTES = 0x00500000;
	public const uint32 IMAGE_SCN_ALIGN_32BYTES = 0x00600000;
	public const uint32 IMAGE_SCN_ALIGN_64BYTES = 0x00700000;
	public const uint32 IMAGE_SCN_ALIGN_128BYTES = 0x00800000;
	public const uint32 IMAGE_SCN_ALIGN_256BYTES = 0x00900000;
	public const uint32 IMAGE_SCN_ALIGN_512BYTES = 0x00A00000;
	public const uint32 IMAGE_SCN_ALIGN_1024BYTES = 0x00B00000;
	public const uint32 IMAGE_SCN_ALIGN_2048BYTES = 0x00C00000;
	public const uint32 IMAGE_SCN_ALIGN_4096BYTES = 0x00D00000;
	public const uint32 IMAGE_SCN_ALIGN_8192BYTES = 0x00E00000;
	public const uint32 IMAGE_SCN_ALIGN_MASK = 0x00F00000;
	public const uint32 IMAGE_SCN_LNK_NRELOC_OVFL = 0x01000000;
	public const uint32 IMAGE_SCN_MEM_DISCARDABLE = 0x02000000;
	public const uint32 IMAGE_SCN_MEM_NOT_CACHED = 0x04000000;
	public const uint32 IMAGE_SCN_MEM_NOT_PAGED = 0x08000000;
	public const uint32 IMAGE_SCN_MEM_SHARED = 0x10000000;
	public const uint32 IMAGE_SCN_MEM_EXECUTE = 0x20000000;
	public const uint32 IMAGE_SCN_MEM_READ = 0x40000000;
	public const uint32 IMAGE_SCN_MEM_WRITE = 0x80000000;

	// RelocationTypeI386
	public const uint32 IMAGE_REL_I386_ABSOLUTE = 0x0000;
	public const uint32 IMAGE_REL_I386_DIR16 = 0x0001;
	public const uint32 IMAGE_REL_I386_REL16 = 0x0002;
	public const uint32 IMAGE_REL_I386_DIR32 = 0x0006;
	public const uint32 IMAGE_REL_I386_DIR32NB = 0x0007;
	public const uint32 IMAGE_REL_I386_SEG12 = 0x0009;
	public const uint32 IMAGE_REL_I386_SECTION = 0x000A;
	public const uint32 IMAGE_REL_I386_SECREL = 0x000B;
	public const uint32 IMAGE_REL_I386_TOKEN = 0x000C;
	public const uint32 IMAGE_REL_I386_SECREL7 = 0x000D;
	public const uint32 IMAGE_REL_I386_REL32 = 0x0014;

	// RelocationTypeAMD64
	public const uint32 IMAGE_REL_AMD64_ABSOLUTE = 0x0000;
	public const uint32 IMAGE_REL_AMD64_ADDR64 = 0x0001;
	public const uint32 IMAGE_REL_AMD64_ADDR32 = 0x0002;
	public const uint32 IMAGE_REL_AMD64_ADDR32NB = 0x0003;
	public const uint32 IMAGE_REL_AMD64_REL32 = 0x0004;
	public const uint32 IMAGE_REL_AMD64_REL32_1 = 0x0005;
	public const uint32 IMAGE_REL_AMD64_REL32_2 = 0x0006;
	public const uint32 IMAGE_REL_AMD64_REL32_3 = 0x0007;
	public const uint32 IMAGE_REL_AMD64_REL32_4 = 0x0008;
	public const uint32 IMAGE_REL_AMD64_REL32_5 = 0x0009;
	public const uint32 IMAGE_REL_AMD64_SECTION = 0x000A;
	public const uint32 IMAGE_REL_AMD64_SECREL = 0x000B;
	public const uint32 IMAGE_REL_AMD64_SECREL7 = 0x000C;
	public const uint32 IMAGE_REL_AMD64_TOKEN = 0x000D;
	public const uint32 IMAGE_REL_AMD64_SREL32 = 0x000E;
	public const uint32 IMAGE_REL_AMD64_PAIR = 0x000F;
	public const uint32 IMAGE_REL_AMD64_SSPAN32 = 0x0010;

	// RelocationTypesARM
	public const uint32 IMAGE_REL_ARM_ABSOLUTE = 0x0000;
	public const uint32 IMAGE_REL_ARM_ADDR32 = 0x0001;
	public const uint32 IMAGE_REL_ARM_ADDR32NB = 0x0002;
	public const uint32 IMAGE_REL_ARM_BRANCH24 = 0x0003;
	public const uint32 IMAGE_REL_ARM_BRANCH11 = 0x0004;
	public const uint32 IMAGE_REL_ARM_TOKEN = 0x0005;
	public const uint32 IMAGE_REL_ARM_BLX24 = 0x0008;
	public const uint32 IMAGE_REL_ARM_BLX11 = 0x0009;
	public const uint32 IMAGE_REL_ARM_REL32 = 0x000A;
	public const uint32 IMAGE_REL_ARM_SECTION = 0x000E;
	public const uint32 IMAGE_REL_ARM_SECREL = 0x000F;
	public const uint32 IMAGE_REL_ARM_MOV32A = 0x0010;
	public const uint32 IMAGE_REL_ARM_MOV32T = 0x0011;
	public const uint32 IMAGE_REL_ARM_BRANCH20T = 0x0012;
	public const uint32 IMAGE_REL_ARM_BRANCH24T = 0x0014;
	public const uint32 IMAGE_REL_ARM_BLX23T = 0x0015;
	public const uint32 IMAGE_REL_ARM_PAIR = 0x0016;

	// RelocationTypesARM64
	public const uint32 IMAGE_REL_ARM64_ABSOLUTE = 0x0000;
	public const uint32 IMAGE_REL_ARM64_ADDR32 = 0x0001;
	public const uint32 IMAGE_REL_ARM64_ADDR32NB = 0x0002;
	public const uint32 IMAGE_REL_ARM64_BRANCH26 = 0x0003;
	public const uint32 IMAGE_REL_ARM64_PAGEBASE_REL21 = 0x0004;
	public const uint32 IMAGE_REL_ARM64_REL21 = 0x0005;
	public const uint32 IMAGE_REL_ARM64_PAGEOFFSET_12A = 0x0006;
	public const uint32 IMAGE_REL_ARM64_PAGEOFFSET_12L = 0x0007;
	public const uint32 IMAGE_REL_ARM64_SECREL = 0x0008;
	public const uint32 IMAGE_REL_ARM64_SECREL_LOW12A = 0x0009;
	public const uint32 IMAGE_REL_ARM64_SECREL_HIGH12A = 0x000A;
	public const uint32 IMAGE_REL_ARM64_SECREL_LOW12L = 0x000B;
	public const uint32 IMAGE_REL_ARM64_TOKEN = 0x000C;
	public const uint32 IMAGE_REL_ARM64_SECTION = 0x000D;
	public const uint32 IMAGE_REL_ARM64_ADDR64 = 0x000E;
	public const uint32 IMAGE_REL_ARM64_BRANCH19 = 0x000F;
	public const uint32 IMAGE_REL_ARM64_BRANCH14 = 0x0010;
	public const uint32 IMAGE_REL_ARM64_REL32 = 0x0011;

	// RelocationTypesMips
	public const uint32 IMAGE_REL_MIPS_ABSOLUTE = 0x0000;
	public const uint32 IMAGE_REL_MIPS_REFHALF = 0x0001;
	public const uint32 IMAGE_REL_MIPS_REFWORD = 0x0002;
	public const uint32 IMAGE_REL_MIPS_JMPADDR = 0x0003;
	public const uint32 IMAGE_REL_MIPS_REFHI = 0x0004;
	public const uint32 IMAGE_REL_MIPS_REFLO = 0x0005;
	public const uint32 IMAGE_REL_MIPS_GPREL = 0x0006;
	public const uint32 IMAGE_REL_MIPS_LITERAL = 0x0007;
	public const uint32 IMAGE_REL_MIPS_SECTION = 0x000A;
	public const uint32 IMAGE_REL_MIPS_SECREL = 0x000B;
	public const uint32 IMAGE_REL_MIPS_SECRELLO = 0x000C;
	public const uint32 IMAGE_REL_MIPS_SECRELHI = 0x000D;
	public const uint32 IMAGE_REL_MIPS_JMPADDR16 = 0x0010;
	public const uint32 IMAGE_REL_MIPS_REFWORDNB = 0x0022;
	public const uint32 IMAGE_REL_MIPS_PAIR = 0x0025;

	// DynamicRelocationType
	public const uint32 IMAGE_DYNAMIC_RELOCATION_GUARD_RF_PROLOGUE = 1;
	public const uint32 IMAGE_DYNAMIC_RELOCATION_GUARD_RF_EPILOGUE = 2;
	public const uint32 IMAGE_DYNAMIC_RELOCATION_GUARD_IMPORT_CONTROL_TRANSFER = 3;
	public const uint32 IMAGE_DYNAMIC_RELOCATION_GUARD_INDIR_CONTROL_TRANSFER = 4;
	public const uint32 IMAGE_DYNAMIC_RELOCATION_GUARD_SWITCHTABLE_BRANCH = 5;
	public const uint32 IMAGE_DYNAMIC_RELOCATION_ARM64X = 6;

	// Arm64XFixupType
	public const uint32 IMAGE_DVRT_ARM64X_FIXUP_TYPE_ZEROFILL = 0;
	public const uint32 IMAGE_DVRT_ARM64X_FIXUP_TYPE_VALUE = 1;
	public const uint32 IMAGE_DVRT_ARM64X_FIXUP_TYPE_DELTA = 2;

	// COMDATType
	public const uint32 IMAGE_COMDAT_SELECT_NODUPLICATES = 1;
	public const uint32 IMAGE_COMDAT_SELECT_ANY = 2;
	public const uint32 IMAGE_COMDAT_SELECT_SAME_SIZE = 3;
	public const uint32 IMAGE_COMDAT_SELECT_EXACT_MATCH = 4;
	public const uint32 IMAGE_COMDAT_SELECT_ASSOCIATIVE = 5;
	public const uint32 IMAGE_COMDAT_SELECT_LARGEST = 6;
	public const uint32 IMAGE_COMDAT_SELECT_NEWEST = 7;

	// WeakExternalCharacteristics
	public const uint32 IMAGE_WEAK_EXTERN_SEARCH_NOLIBRARY = 1;
	public const uint32 IMAGE_WEAK_EXTERN_SEARCH_LIBRARY = 2;
	public const uint32 IMAGE_WEAK_EXTERN_SEARCH_ALIAS = 3;
	public const uint32 IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY = 4;

	public const uint32 PE32 = 0x10b;
	public const uint32 PE32_PLUS = 0x20b;

	// DataDirectoryIndex
	public const uint32 EXPORT_TABLE = 0;
	public const uint32 IMPORT_TABLE = 1;
	public const uint32 RESOURCE_TABLE = 2;
	public const uint32 EXCEPTION_TABLE = 3;
	public const uint32 CERTIFICATE_TABLE = 4;
	public const uint32 BASE_RELOCATION_TABLE = 5;
	public const uint32 DEBUG_DIRECTORY = 6;
	public const uint32 ARCHITECTURE = 7;
	public const uint32 GLOBAL_PTR = 8;
	public const uint32 TLS_TABLE = 9;
	public const uint32 LOAD_CONFIG_TABLE = 10;
	public const uint32 BOUND_IMPORT = 11;
	public const uint32 IAT = 12;
	public const uint32 DELAY_IMPORT_DESCRIPTOR = 13;
	public const uint32 CLR_RUNTIME_HEADER = 14;
	public const uint32 NUM_DATA_DIRECTORIES = 15;

	// WindowsSubsystem
	public const uint32 IMAGE_SUBSYSTEM_UNKNOWN = 0;
	public const uint32 IMAGE_SUBSYSTEM_NATIVE = 1;
	public const uint32 IMAGE_SUBSYSTEM_WINDOWS_GUI = 2;
	public const uint32 IMAGE_SUBSYSTEM_WINDOWS_CUI = 3;
	public const uint32 IMAGE_SUBSYSTEM_OS2_CUI = 5;
	public const uint32 IMAGE_SUBSYSTEM_POSIX_CUI = 7;
	public const uint32 IMAGE_SUBSYSTEM_NATIVE_WINDOWS = 8;
	public const uint32 IMAGE_SUBSYSTEM_WINDOWS_CE_GUI = 9;
	public const uint32 IMAGE_SUBSYSTEM_EFI_APPLICATION = 10;
	public const uint32 IMAGE_SUBSYSTEM_EFI_BOOT_SERVICE_DRIVER = 11;
	public const uint32 IMAGE_SUBSYSTEM_EFI_RUNTIME_DRIVER = 12;
	public const uint32 IMAGE_SUBSYSTEM_EFI_ROM = 13;
	public const uint32 IMAGE_SUBSYSTEM_XBOX = 14;
	public const uint32 IMAGE_SUBSYSTEM_WINDOWS_BOOT_APPLICATION = 16;

	// DLLCharacteristics
	public const uint32 IMAGE_DLL_CHARACTERISTICS_HIGH_ENTROPY_VA = 0x0020;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_DYNAMIC_BASE = 0x0040;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_FORCE_INTEGRITY = 0x0080;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_NX_COMPAT = 0x0100;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_NO_ISOLATION = 0x0200;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_NO_SEH = 0x0400;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_NO_BIND = 0x0800;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_APPCONTAINER = 0x1000;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_WDM_DRIVER = 0x2000;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_GUARD_CF = 0x4000;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_TERMINAL_SERVER_AWARE = 0x8000;

	// ExtendedDLLCharacteristics
	public const uint32 IMAGE_DLL_CHARACTERISTICS_EX_CET_COMPAT = 0x0001;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_EX_CET_COMPAT_STRICT_MODE = 0x0002;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_EX_CET_SET_CONTEXT_IP_VALIDATION_RELAXED_MODE = 0x0004;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_EX_CET_DYNAMIC_APIS_ALLOW_IN_PROC_ONLY = 0x0008;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_EX_CET_RESERVED_1 = 0x0010;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_EX_CET_RESERVED_2 = 0x0020;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_EX_FORWARD_CFI_COMPAT = 0x0040;
	public const uint32 IMAGE_DLL_CHARACTERISTICS_EX_HOTPATCH_COMPATIBLE = 0x0080;

	// DebugType
	public const uint32 IMAGE_DEBUG_TYPE_UNKNOWN = 0;
	public const uint32 IMAGE_DEBUG_TYPE_COFF = 1;
	public const uint32 IMAGE_DEBUG_TYPE_CODEVIEW = 2;
	public const uint32 IMAGE_DEBUG_TYPE_FPO = 3;
	public const uint32 IMAGE_DEBUG_TYPE_MISC = 4;
	public const uint32 IMAGE_DEBUG_TYPE_EXCEPTION = 5;
	public const uint32 IMAGE_DEBUG_TYPE_FIXUP = 6;
	public const uint32 IMAGE_DEBUG_TYPE_OMAP_TO_SRC = 7;
	public const uint32 IMAGE_DEBUG_TYPE_OMAP_FROM_SRC = 8;
	public const uint32 IMAGE_DEBUG_TYPE_BORLAND = 9;
	public const uint32 IMAGE_DEBUG_TYPE_RESERVED10 = 10;
	public const uint32 IMAGE_DEBUG_TYPE_CLSID = 11;
	public const uint32 IMAGE_DEBUG_TYPE_VC_FEATURE = 12;
	public const uint32 IMAGE_DEBUG_TYPE_POGO = 13;
	public const uint32 IMAGE_DEBUG_TYPE_ILTCG = 14;
	public const uint32 IMAGE_DEBUG_TYPE_MPX = 15;
	public const uint32 IMAGE_DEBUG_TYPE_REPRO = 16;
	public const uint32 IMAGE_DEBUG_TYPE_EX_DLLCHARACTERISTICS = 20;

	// BaseRelocationType
	public const uint32 IMAGE_REL_BASED_ABSOLUTE = 0;
	public const uint32 IMAGE_REL_BASED_HIGH = 1;
	public const uint32 IMAGE_REL_BASED_LOW = 2;
	public const uint32 IMAGE_REL_BASED_HIGHLOW = 3;
	public const uint32 IMAGE_REL_BASED_HIGHADJ = 4;
	public const uint32 IMAGE_REL_BASED_MIPS_JMPADDR = 5;
	public const uint32 IMAGE_REL_BASED_ARM_MOV32A = 5;
	public const uint32 IMAGE_REL_BASED_ARM_MOV32T = 7;
	public const uint32 IMAGE_REL_BASED_MIPS_JMPADDR16 = 9;
	public const uint32 IMAGE_REL_BASED_DIR64 = 10;

	// ImportType
	public const uint32 IMPORT_CODE = 0;
	public const uint32 IMPORT_DATA = 1;
	public const uint32 IMPORT_CONST = 2;

	// ImportNameType
	public const uint32 IMPORT_ORDINAL = 0;
	public const uint32 IMPORT_NAME = 1;
	public const uint32 IMPORT_NAME_NOPREFIX = 2;
	public const uint32 IMPORT_NAME_UNDECORATE = 3;
	public const uint32 IMPORT_NAME_EXPORTAS = 4;

	// GuardFlags
	public const uint32 CF_INSTRUMENTED = 0x100;
	public const uint32 CFW_INSTRUMENTED = 0x200;
	public const uint32 CF_FUNCTION_TABLE_PRESENT = 0x400;
	public const uint32 SECURITY_COOKIE_UNUSED = 0x800;
	public const uint32 PROTECT_DELAYLOAD_IAT = 0x1000;
	public const uint32 DELAYLOAD_IAT_IN_ITS_OWN_SECTION = 0x2000;
	public const uint32 CF_EXPORT_SUPPRESSION_INFO_PRESENT = 0x4000;
	public const uint32 CF_ENABLE_EXPORT_SUPPRESSION = 0x8000;
	public const uint32 CF_LONGJUMP_TABLE_PRESENT = 0x10000;
	public const uint32 EH_CONTINUATION_TABLE_PRESENT = 0x400000;
	public const uint32 CF_FUNCTION_TABLE_SIZE_MASK = 0xF0000000;
	public const uint32 CF_FUNCTION_TABLE_SIZE_5BYTES = 0x10000000;
	public const uint32 CF_FUNCTION_TABLE_SIZE_6BYTES = 0x20000000;
	public const uint32 CF_FUNCTION_TABLE_SIZE_7BYTES = 0x30000000;
	public const uint32 CF_FUNCTION_TABLE_SIZE_8BYTES = 0x40000000;
	public const uint32 CF_FUNCTION_TABLE_SIZE_9BYTES = 0x50000000;
	public const uint32 CF_FUNCTION_TABLE_SIZE_10BYTES = 0x60000000;
	public const uint32 CF_FUNCTION_TABLE_SIZE_11BYTES = 0x70000000;
	public const uint32 CF_FUNCTION_TABLE_SIZE_12BYTES = 0x80000000;
	public const uint32 CF_FUNCTION_TABLE_SIZE_13BYTES = 0x90000000;
	public const uint32 CF_FUNCTION_TABLE_SIZE_14BYTES = 0xA0000000;
	public const uint32 CF_FUNCTION_TABLE_SIZE_15BYTES = 0xB0000000;
	public const uint32 CF_FUNCTION_TABLE_SIZE_16BYTES = 0xC0000000;
	public const uint32 CF_FUNCTION_TABLE_SIZE_17BYTES = 0xD0000000;
	public const uint32 CF_FUNCTION_TABLE_SIZE_18BYTES = 0xE0000000;
	public const uint32 CF_FUNCTION_TABLE_SIZE_19BYTES = 0xF0000000;

	// CodeViewIdentifiers
	public const uint32 DEBUG_SECTION_MAGIC = 0x4;
	public const uint32 DEBUG_HASHES_SECTION_MAGIC = 0x133C9C5;

	// Feat00Flags
	public const uint32 SafeSEH = 0x1;
	public const uint32 GuardStack = 0x100;
	public const uint32 SDL = 0x200;
	public const uint32 GuardCF = 0x800;
	public const uint32 GuardEHCont = 0x4000;
	public const uint32 Kernel = 0x40000000;

	// Arm64ECThunkType
	public const uint32 GuestExit = 0;
	public const uint32 Entry = 1;
	public const uint32 Exit = 4;
}
