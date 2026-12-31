// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Object/ELFTypes.h
using System;
using BeefLLVM.BinaryFormat;

namespace BeefLLVM.Object;

// The records of ELF files of all classes, widened to 64 bits. mIndex is the place in the table the record comes from.

struct ELFHeader
{
	public uint8[16] mIdent;
	public uint16 mType, mMachine;
	public uint32 mVersion;
	public uint64 mEntry, mPhOff, mShOff;
	public uint32 mFlags;
	public uint16 mEhSize, mPhEntSize, mPhNum, mShEntSize, mShNum, mShStrNdx;
}

struct ELFSection
{
	public uint32 mIndex;
	public uint32 mName, mType;
	public uint64 mFlags, mAddr, mOffset, mSize;
	public uint32 mLink, mInfo;
	public uint64 mAddrAlign, mEntSize;

	public bool IsRelocations => (mType == ELF.SHT_REL) || (mType == ELF.SHT_RELA) || (mType == ELF.SHT_CREL);
}

struct ELFSegment
{
	public uint32 mIndex;
	public uint32 mType, mFlags;
	public uint64 mOffset, mVAddr, mPAddr, mFileSize, mMemSize, mAlign;
}

struct ELFSymbol
{
	public uint32 mIndex;
	/// Where the symbol is in the file.
	public uint64 mPlace;
	public uint32 mName;
	public uint8 mInfo, mOther;
	public uint16 mShndx;
	public uint64 mValue, mSize;

	public uint8 Binding => mInfo >> 4;
	public uint8 Type => mInfo & 15;
	public uint8 Visibility => mOther & 3;
	public bool IsUndefined => mShndx == ELF.SHN_UNDEF;
	public bool IsCommon => (Type == ELF.STT_COMMON) || (mShndx == ELF.SHN_COMMON);
	public bool IsReserved => mShndx >= ELF.SHN_LORESERVE;
	public bool IsProcessorSpecific => (mShndx >= ELF.SHN_LOPROC) && (mShndx <= ELF.SHN_HIPROC);
	public bool IsOSSpecific => (mShndx >= ELF.SHN_LOOS) && (mShndx <= ELF.SHN_HIOS);
	/// Whether other modules can see the symbol.
	public bool IsExported => ((Binding == ELF.STB_GLOBAL) || (Binding == ELF.STB_WEAK) || (Binding == ELF.STB_GNU_UNIQUE))
		&& ((Visibility == ELF.STV_DEFAULT) || (Visibility == ELF.STV_PROTECTED));
}

struct ELFReloc
{
	public uint64 mOffset;
	/// The symbol and type as the file has them.
	public uint64 mInfo;
	public uint32 mSymbol, mType;
	public int64 mAddend;
	public bool mHasAddend;
}

struct ELFDyn : this(int64 mTag, uint64 mValue)
{
}

struct ELFNote
{
	public StringView mName;
	public uint32 mType;
	public Span<uint8> mDesc;
}

struct ELFVersionAux
{
	public uint32 mOffset, mHash, mFlags, mOther;
	public StringView mName;
}

/// An entry of SHT_GNU_verdef, whose name is the one of the first auxiliary entry, or of SHT_GNU_verneed, with the name of the file.
struct ELFVersion
{
	public uint32 mOffset, mVersion, mFlags, mIndex, mCount, mHash;
	public StringView mName;
	/// The place of the auxiliary entries in the list that was filled along with this.
	public int mFirstAux, mAuxCount;
}

/// What a version index stands for.
struct ELFVersionEntry : this(StringView mName, bool mIsVerDef, bool mIsPresent)
{
}
