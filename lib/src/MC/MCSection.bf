// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/MC/{MCSection,MCSectionELF}.h
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;

namespace BeefLLVM.MC;

/// A part of a section: bytes that are final once emitted, followed by a tail whose size the layout decides.
class MCFragment
{
	public enum Kind : uint8
	{
		/// No tail.
		case Data;
		/// An instruction that may have to become longer.
		case Relaxable;
		/// Padding to mAlignment.
		case Align;
		/// Padding that keeps the fragments up to mLastAligned from crossing or ending at a multiple of mAlignment.
		case BoundaryAlign;
		/// mPadding bytes of instructions without effect, none longer than mMaxNopSize.
		case Nops;
		/// mExpr repetitions of the mValueSize bytes of mValue.
		case Fill;
		/// mExpr as LEB128.
		case LEB;
		/// An advance of the location in a CFI program by mExpr bytes.
		case DwarfFrame;
		/// mValue bytes up to offset mExpr.
		case Org;
	}

	const int cMaxTail = 16;

	public Kind mKind;
	public MCSection mParent;
	public MCFragment mNext;
	public uint32 mLayoutOrder;
	/// In the section; valid once there is a layout.
	public uint64 mOffset;

	/// Position in mParent.mContents.
	public int mContentStart;
	public int32 mFixedSize;
	/// Range of mParent.mFixups with offsets into the fixed part.
	public int32 mFixupStart;
	public int32 mFixupCount;

	/// The tail of Relaxable, LEB and DwarfFrame.
	uint8[cMaxTail] mTail;
	public uint8 mTailSize;
	uint8 mTailFixupCount;
	MCFixup[2] mTailFixups;

	/// Of Relaxable.
	public MCInst mInst;
	public MCExpr mExpr;
	public int64 mValue;
	public uint8 mValueSize;
	public bool mIsSigned;
	/// Pads with nops rather than with mValue.
	public bool mEmitNops;
	/// The longest no-op that the processor decodes fast, or 0 for the default of the backend.
	public uint8 mMaxNopSize;
	/// Of Nops, where the source has it.
	public char8* mLocation;
	public uint64 mAlignment;
	public uint64 mMaxBytesToEmit;
	/// Size of the padding of Align and BoundaryAlign.
	public uint64 mPadding;
	/// Of BoundaryAlign, null if there is nothing to align.
	public MCFragment mLastAligned;
	/// Prefixes may precede the instruction.
	public bool mAllowsAutoPadding;

	public Span<uint8> Contents => .(mParent.mContents.Ptr + mContentStart, mFixedSize);
	public Span<MCFixup> Fixups => .(mParent.mFixups.Ptr + mFixupStart, mFixupCount);
	public Span<uint8> Tail => .(&mTail, mTailSize);
	public Span<MCFixup> TailFixups => .(&mTailFixups, mTailFixupCount);

	/// Puts count bytes before the tail.
	public void PadTail(int count, uint8 value)
	{
		Runtime.Assert(mTailSize + count <= cMaxTail);
		for (int i = mTailSize - 1; i >= 0; i--)
			mTail[i + count] = mTail[i];
		for (int i < count)
			mTail[i] = value;
		mTailSize += (.)count;
		for (int i < mTailFixupCount)
			mTailFixups[i].mOffset += (.)count;
	}

	/// bytes and fixups replace the tail; the offsets of the fixups start at the tail.
	public void SetTail(Span<uint8> bytes, Span<MCFixup> fixups = default)
	{
		if ((bytes.Length > cMaxTail) || (fixups.Length > 2))
			Runtime.FatalError("the tail of a fragment is too large");
		for (int i < bytes.Length)
			mTail[i] = bytes[i];
		mTailSize = (.)bytes.Length;
		for (int i < fixups.Length)
		{
			mTailFixups[i] = fixups[i];
			mTailFixups[i].mOffset += mFixedSize;
		}
		mTailFixupCount = (.)fixups.Length;
	}
}

/// An ELF section. Owned by its MCContext.
class MCSection
{
	public const uint32 cNonUniqueID = uint32.MaxValue;

	public StringView mName;
	public uint32 mType;
	public uint32 mFlags;
	public uint32 mEntrySize;
	/// The signature of the section group, or null.
	public MCSymbol mGroup;
	public bool mIsComdat;
	/// Distinguishes sections with equal names.
	public uint32 mUniqueID;
	/// For SHF_LINK_ORDER and relocation sections.
	public MCSymbol mLinkedToSym;
	/// The section symbol.
	public MCSymbol mBegin;
	public uint64 mAlignment = 1;
	public bool mIsRegistered;
	/// Index in the section header table that was written last.
	public uint32 mOrdinal;
	/// In the file.
	public uint64 mStartOffset;
	public uint64 mEndOffset;

	/// The fixed bytes of all fragments, in order.
	public List<uint8> mContents = new .() ~ delete _;
	public List<MCFixup> mFixups = new .() ~ delete _;
	public MCFragment mFirst;
	public MCFragment mLast;

	public bool IsText => (mFlags & ELF.SHF_EXECINSTR) != 0;
	public bool IsBss => mType == ELF.SHT_NOBITS;
	public bool IsUnique => mUniqueID != cNonUniqueID;

	public void EnsureMinAlignment(uint64 alignment)
	{
		mAlignment = Math.Max(mAlignment, alignment);
	}
}
