// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/MC/MCFixup.h
using System;

namespace BeefLLVM.MC;

/// How to patch bytes once a value is known, one of the constants of FixupKind or of the target.
typealias MCFixupKind = uint16;

static class FixupKind
{
	/// Kinds from here to FK_NONE are relocation types, emitted as they are.
	public const MCFixupKind FirstLiteralRelocationKind = 2000;
	public const MCFixupKind FK_NONE = 4000;
	public const MCFixupKind FK_Data_1 = 4001;
	public const MCFixupKind FK_Data_2 = 4002;
	public const MCFixupKind FK_Data_4 = 4003;
	public const MCFixupKind FK_Data_8 = 4004;
	public const MCFixupKind FK_Data_leb128 = 4005;
	/// The number of the section of a symbol.
	public const MCFixupKind FK_SecRel_2 = 4006;
	/// The offset of a symbol in its section.
	public const MCFixupKind FK_SecRel_4 = 4007;
	/// The first kind a target may define.
	public const MCFixupKind FirstTargetFixupKind = 4010;

	/// Whether kind is a relocation type.
	public static bool IsRelocation(MCFixupKind kind) => kind < FK_NONE;

	/// The kind of a data directive of size bytes.
	public static MCFixupKind GetDataKindForSize(int size)
	{
		switch (size)
		{
		case 1: return FK_Data_1;
		case 2: return FK_Data_2;
		case 4: return FK_Data_4;
		case 8: return FK_Data_8;
		default: Runtime.FatalError(scope $"no fixup for data of {size} bytes");
		}
	}
}

struct MCFixup
{
	public MCExpr mValue;
	/// From the start of the fragment, or of the instruction as long as it is not in one.
	public int32 mOffset;
	public MCFixupKind mKind;
	public bool mPCRel;

	public this(int offset, MCExpr value, MCFixupKind kind, bool pcRel = false)
	{
		mOffset = (.)offset;
		mValue = value;
		mKind = kind;
		mPCRel = pcRel;
	}
}
