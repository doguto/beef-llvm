// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/TargetParser/Triple.h (the queries in use so far)
using System;
using BeefLLVM.BinaryFormat;

namespace BeefLLVM.TargetParser;

/// The parts of a target triple: architecture-vendor-system-environment. Refers to the text it was made from.
struct Triple
{
	public StringView mArch, mVendor, mOS, mEnvironment;

	public this(StringView text)
	{
		this = default;
		int index = 0;
		for (let part in text.Split('-', 4))
		{
			switch (index++)
			{
			case 0: mArch = part;
			case 1: mVendor = part;
			case 2: mOS = part;
			default: mEnvironment = part;
			}
		}
	}

	/// The operating system as object files in ELF have it.
	public uint8 ELFOSABI
	{
		get
		{
			if (mOS.StartsWith("ps4") || mOS.StartsWith("freebsd"))
				return (.)ELF.ELFOSABI_FREEBSD;
			if (mOS.StartsWith("solaris"))
				return (.)ELF.ELFOSABI_SOLARIS;
			if (mOS.StartsWith("openbsd"))
				return (.)ELF.ELFOSABI_OPENBSD;
			return mOS.StartsWith("hermit") ? (uint8)ELF.ELFOSABI_STANDALONE : ELF.ELFOSABI_NONE;
		}
	}

	public bool IsPS => mOS.StartsWith("ps4") || mOS.StartsWith("ps5");
	public bool IsX86_32 => (mArch.Length == 4) && (mArch[0] == 'i') && (mArch[1] >= '3') && (mArch[1] <= '9') && mArch.EndsWith("86");
	public bool IsX86_64 => (mArch == "x86_64") || (mArch == "amd64") || (mArch == "x86_64h");
	public bool IsX86 => IsX86_32 || IsX86_64;
	public bool IsAArch64 => mArch.StartsWith("aarch64") || mArch.StartsWith("arm64");
	public bool IsARM => (mArch.StartsWith("arm") && !IsAArch64) || mArch.StartsWith("xscale");
	public bool IsThumb => mArch.StartsWith("thumb");
	public bool IsLoongArch64 => mArch == "loongarch64";
	public bool IsRISCV64 => mArch.StartsWith("riscv64");
	public bool IsSPIR => (mArch == "spir") || (mArch == "spir64");
	/// Not for the logical addressing model, whose architecture is plain spirv.
	public bool IsPhysicalSPIRV => mArch.StartsWith("spirv32") || mArch.StartsWith("spirv64");
	public bool IsAMDGCN => mArch == "amdgcn";
	public bool IsAMDGPU => IsAMDGCN || (mArch == "r600");
	public bool IsSPARC => mArch.StartsWith("sparc");
	public bool IsMIPS64 => mArch.StartsWith("mips64") || mArch.StartsWith("mipsn32") || mArch.StartsWith("mipsisa64");
	public bool IsPPC64 => mArch.StartsWith("powerpc64") || mArch.StartsWith("ppc64") || (mArch == "ppu");
	public bool IsPPC => IsPPC64 || mArch.StartsWith("powerpc") || mArch.StartsWith("ppc");
	public bool IsWasm => mArch.StartsWith("wasm");

	/// Apple's systems, and others that use their object file format.
	public bool IsMachO
	{
		get
		{
			for (let name in StringView[?]("darwin", "macos", "ios", "tvos", "watchos", "xros", "visionos", "driverkit", "bridgeos"))
			{
				if (mOS.StartsWith(name))
					return true;
			}
			return mEnvironment.EndsWith("macho") || mOS.EndsWith("macho");
		}
	}

	public bool IsAIX => mOS.StartsWith("aix");
	public bool IsIAMCU => mOS.StartsWith("elfiamcu");
	public bool IsWindows => mOS.StartsWith("windows") || mOS.StartsWith("win32");
	public bool IsDarwin => mOS.StartsWith("darwin") || mOS.StartsWith("macos") || mOS.StartsWith("ios") || mOS.StartsWith("tvos")
		|| mOS.StartsWith("watchos") || mOS.StartsWith("xros") || mOS.StartsWith("visionos") || mOS.StartsWith("driverkit") || mOS.StartsWith("bridgeos")
		|| mOS.StartsWith("firmware");
	public bool IsUEFI => mOS.StartsWith("uefi");
	/// The object format named at the end of the environment, or else the default one of the system.
	public bool IsOSBinFormatELF
	{
		get
		{
			if (mEnvironment.EndsWith("elf"))
				return true;
			for (let other in StringView[?]("coff", "goff", "macho", "wasm", "spirv", "dxcontainer"))
			{
				if (mEnvironment.EndsWith(other))
					return false;
			}
			return !(IsDarwin || IsWindows || IsUEFI || IsAIX || IsWasm || mArch.StartsWith("spirv") || mArch.StartsWith("dxil")
				|| (mOS.StartsWith("zos")));
		}
	}
	public bool IsWindowsMSVC => IsWindows && (mEnvironment.IsEmpty || mEnvironment.StartsWith("msvc"));
}
