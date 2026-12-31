// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Object/RelocationResolver.cpp
using System;
using BeefLLVM.BinaryFormat;

namespace BeefLLVM.Object;

/// Computes the values that relocations store in data sections.
static class RelocationResolver
{
	/// The value to store, or nothing for types that are not supported. local is what is in the section already.
	public static uint64? Resolve(ELFFile file, uint32 type, uint64 offset, uint64 symbol, uint64 local, int64 addend)
	{
		let S = symbol;
		let A = (uint64)addend;
		let sum = S &+ A;
		const uint64 cWord = 0xFFFFFFFF;
		let is64 = file.mIs64;
		switch (file.mHeader.mMachine)
		{
		case ELF.EM_X86_64:
			// Files with addresses of four bytes are not supported.
			if (!is64)
				return null;
			switch (type)
			{
			case ELF.R_X86_64_NONE: return local;
			case ELF.R_X86_64_64, ELF.R_X86_64_DTPOFF32, ELF.R_X86_64_DTPOFF64: return sum;
			case ELF.R_X86_64_PC32, ELF.R_X86_64_PC64: return sum &- offset;
			case ELF.R_X86_64_32, ELF.R_X86_64_32S: return sum & cWord;
			}
		case ELF.EM_386, ELF.EM_IAMCU:
			if (is64)
				return null;
			switch (type)
			{
			case ELF.R_386_NONE: return local;
			case ELF.R_386_32: return S &+ local;
			case ELF.R_386_PC32: return S &- offset &+ local;
			}
		case ELF.EM_AARCH64:
			if (!is64)
				return null;
			switch (type)
			{
			case ELF.R_AARCH64_ABS32: return sum & cWord;
			case ELF.R_AARCH64_ABS64: return sum;
			case ELF.R_AARCH64_PREL16: return (sum &- offset) & 0xFFFF;
			case ELF.R_AARCH64_PREL32: return (sum &- offset) & cWord;
			case ELF.R_AARCH64_PREL64: return sum &- offset;
			}
		case ELF.EM_BPF:
			if (!is64)
				return null;
			switch (type)
			{
			case ELF.R_BPF_64_ABS32: return (S &+ local) & cWord;
			case ELF.R_BPF_64_ABS64: return S &+ local;
			}
		case ELF.EM_MIPS:
			if (!is64)
			{
				if ((type == ELF.R_MIPS_32) || (type == ELF.R_MIPS_TLS_DTPREL32))
					return (S &+ local) & cWord;
				return null;
			}
			switch (type)
			{
			case ELF.R_MIPS_32: return sum & cWord;
			case ELF.R_MIPS_64: return sum;
			case ELF.R_MIPS_TLS_DTPREL64: return sum &- 0x8000;
			case ELF.R_MIPS_PC32: return sum &- offset;
			}
		case ELF.EM_MSP430:
			switch (is64 ? uint32.MaxValue : type)
			{
			case ELF.R_MSP430_32: return sum & cWord;
			case ELF.R_MSP430_16_BYTE: return sum & 0xFFFF;
			}
		case ELF.EM_PPC64:
			switch (is64 ? type : uint32.MaxValue)
			{
			case ELF.R_PPC64_ADDR32: return sum & cWord;
			case ELF.R_PPC64_ADDR64: return sum;
			case ELF.R_PPC64_REL32: return (sum &- offset) & cWord;
			case ELF.R_PPC64_REL64: return sum &- offset;
			}
		case ELF.EM_PPC:
			switch (is64 ? uint32.MaxValue : type)
			{
			case ELF.R_PPC_ADDR32: return sum & cWord;
			case ELF.R_PPC_REL32: return (sum &- offset) & cWord;
			}
		case ELF.EM_S390:
			switch (is64 ? type : uint32.MaxValue)
			{
			case ELF.R_390_32: return sum & cWord;
			case ELF.R_390_64: return sum;
			}
		case ELF.EM_SPARCV9:
			switch (is64 ? type : uint32.MaxValue)
			{
			case ELF.R_SPARC_32, ELF.R_SPARC_64, ELF.R_SPARC_UA32, ELF.R_SPARC_UA64: return sum;
			}
		case ELF.EM_SPARC, ELF.EM_SPARC32PLUS:
			switch ((is64 || file.mIsLE) ? uint32.MaxValue : type)
			{
			case ELF.R_SPARC_32, ELF.R_SPARC_UA32: return sum;
			}
		case ELF.EM_AMDGPU:
			switch (type)
			{
			case ELF.R_AMDGPU_ABS32, ELF.R_AMDGPU_ABS64: return sum &+ local;
			}
		case ELF.EM_ARM:
			switch (is64 ? uint32.MaxValue : type)
			{
			case ELF.R_ARM_ABS32: return (sum &+ local) & cWord;
			case ELF.R_ARM_REL32: return (sum &+ local &- offset) & cWord;
			}
		case ELF.EM_AVR:
			switch (is64 ? uint32.MaxValue : type)
			{
			case ELF.R_AVR_16: return sum & 0xFFFF;
			case ELF.R_AVR_32: return sum & cWord;
			}
		case ELF.EM_LANAI:
			if (!is64 && (type == ELF.R_LANAI_32))
				return sum & cWord;
		case ELF.EM_HEXAGON:
			if (!is64 && (type == ELF.R_HEX_32))
				return sum;
		case ELF.EM_CSKY:
			switch (is64 ? uint32.MaxValue : type)
			{
			case ELF.R_CKCORE_NONE: return local;
			case ELF.R_CKCORE_ADDR32: return sum & cWord;
			case ELF.R_CKCORE_PCREL32: return (sum &- offset) & cWord;
			}
		case ELF.EM_RISCV:
			switch (type)
			{
			case ELF.R_RISCV_NONE: return local;
			case ELF.R_RISCV_32, ELF.R_RISCV_SET32: return sum & cWord;
			case ELF.R_RISCV_32_PCREL: return (sum &- offset) & cWord;
			case ELF.R_RISCV_64: return sum;
			case ELF.R_RISCV_SET6: return (local & 0xC0) | (sum & 0x3F);
			case ELF.R_RISCV_SUB6: return (local & 0xC0) | (((local & 0x3F) &- sum) & 0x3F);
			case ELF.R_RISCV_SET8: return sum & 0xFF;
			case ELF.R_RISCV_ADD8: return (local &+ sum) & 0xFF;
			case ELF.R_RISCV_SUB8: return (local &- sum) & 0xFF;
			case ELF.R_RISCV_SET16: return sum & 0xFFFF;
			case ELF.R_RISCV_ADD16: return (local &+ sum) & 0xFFFF;
			case ELF.R_RISCV_SUB16: return (local &- sum) & 0xFFFF;
			case ELF.R_RISCV_ADD32: return (local &+ sum) & cWord;
			case ELF.R_RISCV_SUB32: return (local &- sum) & cWord;
			case ELF.R_RISCV_ADD64: return local &+ sum;
			case ELF.R_RISCV_SUB64: return local &- sum;
			// Upstream claims to support these, since nothing asks for the result.
			case ELF.R_RISCV_SET_ULEB128, ELF.R_RISCV_SUB_ULEB128: return local;
			}
		case ELF.EM_LOONGARCH:
			switch (type)
			{
			case ELF.R_LARCH_NONE: return local;
			case ELF.R_LARCH_32: return sum & cWord;
			case ELF.R_LARCH_32_PCREL: return (sum &- offset) & cWord;
			case ELF.R_LARCH_64: return sum;
			case ELF.R_LARCH_ADD6: return (local & 0xC0) | ((local &+ sum) & 0x3F);
			case ELF.R_LARCH_SUB6: return (local & 0xC0) | ((local &- sum) & 0x3F);
			case ELF.R_LARCH_ADD8: return (local &+ sum) & 0xFF;
			case ELF.R_LARCH_SUB8: return (local &- sum) & 0xFF;
			case ELF.R_LARCH_ADD16: return (local &+ sum) & 0xFFFF;
			case ELF.R_LARCH_SUB16: return (local &- sum) & 0xFFFF;
			case ELF.R_LARCH_ADD32: return (local &+ sum) & cWord;
			case ELF.R_LARCH_SUB32: return (local &- sum) & cWord;
			case ELF.R_LARCH_ADD64: return local &+ sum;
			case ELF.R_LARCH_SUB64: return local &- sum;
			}
		}
		return null;
	}

	/// Resolves what a relocation section says. Relocations with an addend of their own ignore what the section has,
	/// except on machines where several relocations change the same place.
	public static uint64? Resolve(ELFFile file, ELFReloc reloc, uint64 symbol, uint64 local)
	{
		let machine = file.mHeader.mMachine;
		let keepsLocal = !reloc.mHasAddend || (machine == ELF.EM_LOONGARCH) || (machine == ELF.EM_RISCV);
		return Resolve(file, reloc.mType, reloc.mOffset, symbol, keepsLocal ? local : 0, reloc.mAddend);
	}
}
