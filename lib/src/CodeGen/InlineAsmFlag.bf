// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the operand descriptions in llvm/include/llvm/IR/InlineAsm.h
using System;

namespace BeefLLVM.CodeGen;

/// The immediate in front of each group of operands of an INLINEASM instruction.
struct InlineAsmFlag
{
	public enum Kind : uint8
	{
		case RegUse = 1, RegDef, RegDefEarlyClobber, Clobber, Imm, Mem, Func;
	}

	/// Operands of the instruction in front of the groups: the text and an immediate of cExtra flags.
	public const int cAsmString = 0;
	public const int cExtraInfo = 1;
	public const int cFirstOperand = 2;

	public const int cExtraHasSideEffects = 1;
	public const int cExtraIsAlignStack = 2;
	public const int cExtraIntelDialect = 4;
	public const int cExtraMayLoad = 8;
	public const int cExtraMayStore = 16;
	public const int cExtraIsConvergent = 32;
	public const int cExtraMayUnwind = 64;

	static StringView[29] sConstraints = .("", "es", "i", "k", "m", "o", "v", "A", "Q", "R", "S", "T", "Um", "Un", "Uq", "Us", "Ut", "Uv", "Uy", "X", "Z",
		"ZB", "ZC", "Zy", "p", "ZQ", "ZR", "ZS", "ZT");

	public uint32 mBits;

	public this(int64 bits)
	{
		mBits = (.)bits;
	}

	public this(Kind kind, int count)
	{
		mBits = (uint32)kind | ((uint32)count << 3);
	}

	public Kind mKind => (.)(mBits & 7);
	/// Operands that follow.
	public int mCount => (mBits >> 3) & 0x1FFF;
	public bool IsReg => mKind <= .RegDefEarlyClobber;
	public bool IsMem => mKind == .Mem;
	public bool IsFunc => mKind == .Func;
	public bool IsRegDef => (mKind == .RegDef) || (mKind == .RegDefEarlyClobber);

	public StringView KindName
	{
		get
		{
			switch (mKind)
			{
			case .RegUse: return "reguse";
			case .RegDef: return "regdef";
			case .RegDefEarlyClobber: return "regdef-ec";
			case .Clobber: return "clobber";
			case .Imm: return "imm";
			default: return "mem";
			}
		}
	}

	/// The number of the group with the definitions that these uses must share registers with, or -1.
	public int MatchedGroup
	{
		get => ((mBits >> 31) != 0) ? (int)((mBits >> 16) & 0x7FFF) : -1;
		set mut => mBits |= ((uint32)value << 16) | (1U << 31);
	}
	/// Number of the register class, or -1.
	public int RegClass
	{
		get => ((mBits >> 31) != 0) ? -1 : (int)((mBits >> 16) & 0x3FFF) - 1;
		set mut => mBits |= (uint32)(value + 1) << 16;
	}
	/// Whether the allocator may use memory instead.
	public bool MayBeFolded
	{
		get => ((mBits >> 30) & 1) != 0;
		set mut => mBits = (mBits & ~(1U << 30)) | (value ? (1U << 30) : 0);
	}
	public int MemConstraint
	{
		get => (mBits >> 16) & 0x7FFF;
		set mut => mBits = (mBits & 0x8000FFFF) | ((uint32)value << 16);
	}
	public StringView MemConstraintName => (MemConstraint < sConstraints.Count) ? sConstraints[MemConstraint] : "";
	/// The number of a memory constraint like "m", or 0.
	public static int FindMemConstraint(StringView name)
	{
		for (int i = 1; i < sConstraints.Count; i++)
		{
			if (sConstraints[i] == name)
				return i;
		}
		return 0;
	}
}
