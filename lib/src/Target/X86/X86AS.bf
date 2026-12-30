// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the address spaces in llvm/lib/Target/X86/X86.h
namespace BeefLLVM.Target;

/// Address spaces that stand for a segment register or for short pointers.
static class X86AS
{
	public const int GS = 256;
	public const int FS = 257;
	public const int SS = 258;
	public const int PTR32_SPTR = 270;
	public const int PTR32_UPTR = 271;
	public const int PTR64 = 272;
}
