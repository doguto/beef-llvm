// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Bitstream/{BitCodes,BitCodeEnums}.h
using System;
using System.Collections;

namespace BeefLLVM.Bitstream;

/// Codes and field widths every bitstream shares.
static class BitCodes
{
	public const int cBlockIdWidth = 8, cCodeLengthWidth = 4, cBlockSizeWidth = 32;

	public const uint32 cEndBlock = 0, cEnterSubblock = 1, cDefineAbbrev = 2, cUnabbrevRecord = 3, cFirstApplicationAbbrev = 4;

	public const uint32 cBlockInfoBlock = 0;
	/// Record in the block info block that names the block the following abbreviations belong to.
	public const uint32 cSetBlockId = 1;

	/// Header in front of the bitcode: magic, version, offset, size and CPU type, 32 bits each.
	public const uint32 cWrapperMagic = 0x0B17C0DE;
	public const int cWrapperSize = 20;

	const String cChar6 = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789._";

	public static bool IsChar6(char8 c) => c.IsLetterOrDigit || (c == '.') || (c == '_');
	public static char8 DecodeChar6(uint32 value) => cChar6[(int)value];

	public static uint32 EncodeChar6(char8 c)
	{
		if (c.IsLower)
			return (uint32)(c - 'a');
		if (c.IsUpper)
			return (uint32)(c - 'A') + 26;
		if (c.IsDigit)
			return (uint32)(c - '0') + 52;
		return (c == '.') ? 62 : 63;
	}
}

/// One operand of an abbreviation: a fixed value that takes no space, or how to encode the operand.
enum AbbrevOp
{
	case Literal(uint64 value);
	case Fixed(uint64 width);
	case VBR(uint64 width);
	/// The next operand gives the encoding of the elements. Must be second to last.
	case Array;
	case Char6;
	/// Bytes aligned to 32 bits. Must be last.
	case Blob;
}

/// The layout of a record. The first operand is the record's code.
class BitCodeAbbrev
{
	public List<AbbrevOp> mOps = new .() ~ delete _;

	public this(params Span<AbbrevOp> ops)
	{
		mOps.AddRange(ops);
	}
}
