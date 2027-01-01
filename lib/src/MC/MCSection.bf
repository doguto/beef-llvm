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
		/// The opcodes of a line table that advance the line by mValue and the address by mExpr.
		case DwarfLine;
		/// mValue bytes up to offset mExpr.
		case Org;
		/// The index of mSymbol in the symbol table.
		case SymbolID;
		/// The annotations with the lines of an inlined function, see mCodeView.
		case CodeViewLines;
		/// The records for the ranges of a variable, see mCodeView.
		case CodeViewRange;
		/// mStrings.
		case CodeViewStrings;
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

	/// The tail of Relaxable, LEB, DwarfFrame and DwarfLine.
	uint8[cMaxTail] mTail;
	public uint8 mTailSize;
	uint8 mTailFixupCount;
	MCFixup[2] mTailFixups;

	public MCCVFragment mCodeView;
	public List<uint8> mStrings;
	/// Of Relaxable.
	public MCInst mInst;
	public MCExpr mExpr;
	public MCSymbol mSymbol;
	public int64 mValue;
	public uint8 mValueSize;
	public bool mIsSigned;
	/// Pads with nops rather than with mValue.
	public bool mEmitNops;
	/// The longest no-op that the processor decodes fast, or 0 for the default of the backend.
	public uint8 mMaxNopSize;
	/// The mode of the processor that executes the padding, see MCInst.mMode.
	public uint8 mMode;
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
	public Span<uint8> Tail => (mCodeView != null) ? mCodeView.mContents : (mStrings != null) ? mStrings : Span<uint8>(&mTail, mTailSize);
	public Span<MCFixup> TailFixups => (mCodeView != null) ? mCodeView.mFixups : Span<MCFixup>(&mTailFixups, mTailFixupCount);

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
	public bool mHasInstructions;
	/// See MCStreamer.EndSection.
	public MCSymbol mEnd;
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
	/// Those of the current subsection until the layout joins them.
	public MCFragment mFirst;
	public MCFragment mLast;
	/// All subsections by number if there are several. The entry of the current one is out of date.
	List<(uint32 number, MCFragment first, MCFragment last)> mSubsections ~ delete _;
	uint32 mCurrentSubsection;

	/// Makes a subsection the current one. createFragment makes the first fragment of a new one.
	public void SelectSubsection(uint32 number, delegate MCFragment() createFragment)
	{
		if (number == mCurrentSubsection)
			return;
		if (mSubsections == null)
			mSubsections = new .();
		int i = 0;
		while ((i < mSubsections.Count) && (mSubsections[i].number < mCurrentSubsection))
			i++;
		if ((i < mSubsections.Count) && (mSubsections[i].number == mCurrentSubsection))
			mSubsections[i] = (mCurrentSubsection, mFirst, mLast);
		else
			mSubsections.Insert(i, (mCurrentSubsection, mFirst, mLast));

		mCurrentSubsection = number;
		i = 0;
		while ((i < mSubsections.Count) && (mSubsections[i].number < number))
			i++;
		if ((i == mSubsections.Count) || (mSubsections[i].number != number))
		{
			let fragment = createFragment();
			mSubsections.Insert(i, (number, fragment, fragment));
		}
		mFirst = mSubsections[i].first;
		mLast = mSubsections[i].last;
	}

	/// Puts the subsections behind each other.
	public void JoinSubsections()
	{
		if (mSubsections == null)
			return;
		for (var entry in ref mSubsections)
		{
			if (entry.number == mCurrentSubsection)
				entry = (mCurrentSubsection, mFirst, mLast);
		}
		mFirst = mSubsections[0].first;
		mLast = mSubsections[0].last;
		for (int i = 1; i < mSubsections.Count; i++)
		{
			mLast.mNext = mSubsections[i].first;
			mLast = mSubsections[i].last;
		}
		mCurrentSubsection = 0;
		DeleteAndNullify!(mSubsections);
		uint32 order = 0;
		for (var fragment = mFirst; fragment != null; fragment = fragment.mNext)
			fragment.mLayoutOrder = order++;
	}

	/// Adds a fixup to the fixed part of fragment after the contents are complete.
	public void InsertFixup(MCFragment fragment, MCFixup fixup)
	{
		let index = fragment.mFixupStart + fragment.mFixupCount;
		mFixups.Insert(index, fixup);
		fragment.mFixupCount++;
		for (var other = mFirst; other != null; other = other.mNext)
		{
			if ((other != fragment) && (other.mFixupStart >= index))
				other.mFixupStart++;
		}
	}

	public bool IsText => (mFlags & (mIsCOFF ? COFF.IMAGE_SCN_CNT_CODE : ELF.SHF_EXECINSTR)) != 0;
	public bool IsBss => mIsCOFF ? ((mFlags & COFF.IMAGE_SCN_CNT_UNINITIALIZED_DATA) != 0) : (mType == ELF.SHT_NOBITS);

	// Sections of COFF files: mFlags has the characteristics, and mGroup is the COMDAT symbol.
	public bool mIsCOFF;
	/// What the linker does with several sections that have the same COMDAT symbol.
	public uint32 mSelection;
	/// Tells the unwind information of this section from that of others, if there is any.
	public uint32 mWinCFISectionID = uint32.MaxValue;
	public bool IsUnique => mUniqueID != cNonUniqueID;

	public void EnsureMinAlignment(uint64 alignment)
	{
		mAlignment = Math.Max(mAlignment, alignment);
	}
}
