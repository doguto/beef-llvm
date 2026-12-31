// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/CallingConv.h, with the names used by llvm/lib/{IR/AsmWriter,AsmParser/LLParser}.cpp
using System;

namespace BeefLLVM.IR;

static class CallingConv
{
	public const uint32 cC = 0;
	public const uint32 cFast = 8;
	public const uint32 cCold = 9;
	public const uint32 cGHC = 10;
	public const uint32 cHiPE = 11;
	public const uint32 cAnyReg = 13;
	public const uint32 cPreserveMost = 14;
	public const uint32 cPreserveAll = 15;
	public const uint32 cSwift = 16;
	public const uint32 cCXXFastTLS = 17;
	public const uint32 cTail = 18;
	public const uint32 cCFGuardCheck = 19;
	public const uint32 cSwiftTail = 20;
	public const uint32 cPreserveNone = 21;
	public const uint32 cX86StdCall = 64;
	public const uint32 cX86FastCall = 65;
	public const uint32 cX86ThisCall = 70;
	public const uint32 cSPIRFunc = 75;
	public const uint32 cSPIRKernel = 76;
	public const uint32 cIntelOCLBI = 77;
	public const uint32 cX86_64SysV = 78;
	public const uint32 cWin64 = 79;
	public const uint32 cX86VectorCall = 80;
	public const uint32 cX86Intr = 83;
	public const uint32 cX86RegCall = 92;

	const (uint32, StringView)[?] cNames = .(
		(8, "fastcc"), (9, "coldcc"), (10, "ghccc"), (13, "anyregcc"), (14, "preserve_mostcc"), (15, "preserve_allcc"), (16, "swiftcc"),
		(17, "cxx_fast_tlscc"), (18, "tailcc"), (19, "cfguard_checkcc"), (20, "swifttailcc"), (21, "preserve_nonecc"),
		(64, "x86_stdcallcc"), (65, "x86_fastcallcc"), (66, "arm_apcscc"), (67, "arm_aapcscc"), (68, "arm_aapcs_vfpcc"),
		(69, "msp430_intrcc"), (70, "x86_thiscallcc"), (71, "ptx_kernel"), (72, "ptx_device"), (75, "spir_func"), (76, "spir_kernel"),
		(77, "intel_ocl_bicc"), (78, "x86_64_sysvcc"), (79, "win64cc"), (80, "x86_vectorcallcc"), (81, "hhvmcc"), (82, "hhvm_ccc"),
		(83, "x86_intrcc"), (84, "avr_intrcc"), (85, "avr_signalcc"), (87, "amdgpu_vs"), (88, "amdgpu_gs"), (89, "amdgpu_ps"),
		(90, "amdgpu_cs"), (91, "amdgpu_kernel"), (92, "x86_regcallcc"), (93, "amdgpu_hs"), (95, "amdgpu_ls"), (96, "amdgpu_es"),
		(97, "aarch64_vector_pcs"), (98, "aarch64_sve_vector_pcs"), (100, "amdgpu_gfx"), (102, "aarch64_sme_preservemost_from_x0"),
		(103, "aarch64_sme_preservemost_from_x2"), (104, "amdgpu_cs_chain"), (105, "amdgpu_cs_chain_preserve"), (106, "m68k_rtdcc"),
		(107, "graalcc"), (110, "riscv_vector_cc"), (111, "aarch64_sme_preservemost_from_x1"), (124, "amdgpu_gfx_whole_wave"),
		(125, "cheriot_compartmentcallcc"), (126, "cheriot_compartmentcalleecc"), (127, "cheriot_librarycallcc"));

	/// riscv_vls_cc(32) up to riscv_vls_cc(65536), one number per power of two.
	public const uint32 cFirstRISCVVLS = 112;
	public const uint32 cLastRISCVVLS = 123;

	public static void Print(uint32 convention, String strBuffer)
	{
		if ((convention >= cFirstRISCVVLS) && (convention <= cLastRISCVVLS))
		{
			strBuffer.AppendF($"riscv_vls_cc({32 << (int)(convention - cFirstRISCVVLS)})");
			return;
		}
		for (let (number, name) in cNames)
		{
			if (number == convention)
			{
				strBuffer.Append(name);
				return;
			}
		}
		strBuffer.AppendF($"cc{convention}");
	}

	public static bool FromName(StringView name, out uint32 convention)
	{
		convention = cC;
		if (name == "ccc")
			return true;
		for (let (number, known) in cNames)
		{
			if (known == name)
			{
				convention = number;
				return true;
			}
		}
		return false;
	}
}
