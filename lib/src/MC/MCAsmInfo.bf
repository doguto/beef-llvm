// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/{MCAsmInfo,MCAsmInfoELF}.cpp
using System;
using System.Collections;

namespace BeefLLVM.MC;

enum WinEHEncoding
{
	/// Functions are not unwound in the way of Windows.
	Invalid,
	/// 32-bit x86, which has no tables for unwinding.
	X86,
	/// Windows x64.
	Itanium
}

/// Properties of the assembly dialect. The defaults are those of GNU assembler syntax for 64-bit ELF targets.
class MCAsmInfo
{
	public int32 mCodePointerSize = 8;
	/// Minimum instruction length, which scales the unwind tables.
	public int32 mMinInstAlignment = 1;
	/// Growth of the stack per slot, the data alignment factor of the unwind tables.
	public int32 mStackGrowth = -8;
	/// Number of the assembly syntax. For x86 0 is that of AT&T and 1 that of Intel.
	public int32 mAssemblerDialect;
	public String mPrivateGlobalPrefix = new .(".L") ~ delete _;
	/// Which information the unwinder of Windows has.
	public WinEHEncoding mWinEHEncoding;
	public bool UsesWindowsCFI => mWinEHEncoding == .Itanium;
	/// Whether the output is for COFF files instead of ELF files. These have no sizes and visibilities of symbols.
	public bool mIsCOFF;
	/// Whether the linker knows sections that belong to another one.
	public bool mHasCOFFAssociativeComdats;
	/// Whether constants can get sections that the linker merges.
	public bool mHasCOFFComdatConstants;
	/// Whether names without quotes can contain '@'.
	public bool mAllowsAtInName;
	/// The CFI every CIE starts with.
	public List<MCCFIInstruction> mInitialFrameState = new .() ~ DeleteContainerAndItems!(_);
	/// Names of relocation specifiers, printed after '@'.
	public Dictionary<uint16, StringView> mSpecifierNames = new .() ~ delete _;

	public StringView GetSpecifierName(uint16 specifier)
	{
		if (mSpecifierNames.TryGetValue(specifier, let name))
			return name;
		Runtime.FatalError(scope $"unknown relocation specifier {specifier}");
	}

	public bool IsValidUnquotedName(StringView name)
	{
		if (name.IsEmpty)
			return false;
		for (let c in name.RawChars)
		{
			if (!(((c >= '0') && (c <= '9')) || ((c >= 'a') && (c <= 'z')) || ((c >= 'A') && (c <= 'Z')) || (c == '_') || (c == '$') || (c == '.') || ((c == '@') && mAllowsAtInName)))
				return false;
		}
		return true;
	}

	/// Writes a symbol name, quoted if it needs to be.
	public void PrintName(String strBuffer, StringView name)
	{
		if (IsValidUnquotedName(name))
		{
			strBuffer.Append(name);
			return;
		}
		strBuffer.Append('"');
		for (let c in name.RawChars)
		{
			if (c == '\n')
				strBuffer.Append("\\n");
			else if (c == '"')
				strBuffer.Append("\\\"");
			else if (c == '\\')
				strBuffer.Append(@"\\");
			else
				strBuffer.Append(c);
		}
		strBuffer.Append('"');
	}
}
