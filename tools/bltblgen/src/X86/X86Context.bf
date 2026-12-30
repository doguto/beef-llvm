// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Support/X86DisassemblerDecoderCommon.h and of inheritsFrom of
// llvm/utils/TableGen/X86DisassemblerTables.cpp
using System;
using System.Collections;

namespace bltblgen;

/// The context of an x86 instruction: the prefixes that take part in choosing it.
struct X86Context
{
	public enum Prefix
	{
		None,
		XS,
		XD,
		OpSize
	}

	public enum Mask
	{
		None,
		K,
		KZ
	}

	/// A context without VEX or EVEX. The names are those of upstream after "IC".
	public enum Legacy
	{
		None,
		_64BIT,
		_OPSIZE,
		_ADSIZE,
		_OPSIZE_ADSIZE,
		_XD,
		_XS,
		_XD_OPSIZE,
		_XS_OPSIZE,
		_XD_ADSIZE,
		_XS_ADSIZE,
		_64BIT_REXW,
		_64BIT_REXW_ADSIZE,
		_64BIT_OPSIZE,
		_64BIT_ADSIZE,
		_64BIT_OPSIZE_ADSIZE,
		_64BIT_XD,
		_64BIT_XS,
		_64BIT_XD_OPSIZE,
		_64BIT_XS_OPSIZE,
		_64BIT_XD_ADSIZE,
		_64BIT_XS_ADSIZE,
		_64BIT_REXW_XS,
		_64BIT_REXW_XD,
		_64BIT_REXW_OPSIZE,
		_64BIT_REX2,
		_64BIT_REX2_REXW
	}

	const int[?] cLegacyRanks = .(0, 1, 3, 3, 4, 2, 2, 3, 3, 3, 3, 5, 6, 3, 3, 4, 6, 6, 3, 3, 3, 3, 7, 7, 8, 2, 3);

	/// The kind if neither mIsVex nor mIsEvex is set.
	public Legacy mLegacy;
	public bool mIsVex;
	public bool mIsEvex;
	/// The length of vectors: 0, 1 for VEX.L or 2 for EVEX.L2.
	public int mLength;
	public bool mHasW;
	public Prefix mPrefix;
	public Mask mMask;
	public bool mHasB;
	public bool mHasU;
	public bool mHasNF;
	public bool mHasAdSize;

	/// All contexts in upstream's order.
	public static List<X86Context> sAll = CreateAll() ~ delete _;

	static List<X86Context> CreateAll()
	{
		let all = new List<X86Context>();
		for (int i < cLegacyRanks.Count)
			all.Add(.() { mLegacy = (.)i });

		void AddLengths(X86Context family, int maxLength)
		{
			for (int length <= maxLength)
			{
				for (int w < 2)
				{
					for (int prefix < 4)
					{
						var context = family;
						context.mLength = length;
						context.mHasW = w != 0;
						context.mPrefix = (.)prefix;
						all.Add(context);
						if (!context.mIsEvex || (length != 0) || (context.mMask != .None) || context.mHasU)
							continue;
						if ((context.mPrefix == .None) || ((w == 0) && (context.mPrefix == .OpSize)))
						{
							var other = context;
							other.mHasNF = true;
							all.Add(other);
						}
						if (!context.mHasB && (w == 0) && (context.mPrefix != .None))
						{
							var other = context;
							other.mHasAdSize = true;
							all.Add(other);
						}
					}
				}
			}
		}

		AddLengths(.() { mIsVex = true }, 1);
		AddLengths(.() { mIsEvex = true }, 2);
		AddLengths(.() { mIsEvex = true, mMask = .K }, 2);
		AddLengths(.() { mIsEvex = true, mHasB = true }, 2);
		AddLengths(.() { mIsEvex = true, mMask = .K, mHasB = true }, 2);
		AddLengths(.() { mIsEvex = true, mMask = .KZ, mHasB = true }, 2);
		AddLengths(.() { mIsEvex = true, mMask = .KZ }, 2);
		for (int mask < 3)
			AddLengths(.() { mIsEvex = true, mMask = (.)mask, mHasB = true, mHasU = true }, 0);
		return all;
	}

	/// The context to prefer has the higher rank.
	public int Rank
	{
		get
		{
			if (!mIsVex && !mIsEvex)
				return cLegacyRanks[(int)mLegacy];
			int rank = 1;
			if (mHasW || (mLength != 0))
				rank = (mIsVex && mHasW && (mLength != 0)) ? 4 : 3;
			return rank + ((mPrefix != .None) ? 1 : 0) + (mHasU ? 1 : 0) + (mHasNF ? 1 : 0) + (mHasAdSize ? 1 : 0);
		}
	}

	public override void ToString(String strBuffer)
	{
		if (!mIsVex && !mIsEvex)
		{
			strBuffer.Append("IC");
			if (mLegacy != .None)
				mLegacy.ToString(strBuffer);
			return;
		}
		strBuffer.Append(mIsEvex ? "IC_EVEX" : "IC_VEX");
		if (mLength != 0)
			strBuffer.Append((mLength == 1) ? "_L" : "_L2");
		if (mHasW)
			strBuffer.Append("_W");
		switch (mPrefix)
		{
		case .None:
		case .XS: strBuffer.Append("_XS");
		case .XD: strBuffer.Append("_XD");
		case .OpSize: strBuffer.Append("_OPSIZE");
		}
		if (mMask != .None)
			strBuffer.Append((mMask == .K) ? "_K" : "_KZ");
		if (mHasB)
			strBuffer.Append("_B");
		if (mHasU)
			strBuffer.Append("_U");
		if (mHasNF)
			strBuffer.Append("_NF");
		if (mHasAdSize)
			strBuffer.Append("_ADSIZE");
	}

	/// Whether an instruction for a context is also one for this context.
	/// @param noPrefix The instruction has no mandatory prefix.
	/// @param anyLength The instruction ignores the length of vectors.
	/// @param anyW The instruction ignores W.
	/// @param adSize64 The instruction has 64-bit addresses.
	public bool InheritsFrom(X86Context parent, bool noPrefix = true, bool anyLength = false, bool anyW = false, bool adSize64 = false)
	{
		if (this == parent)
			return true;
		if ((mIsVex != parent.mIsVex) || (mIsEvex != parent.mIsEvex))
			return false;
		if (!mIsVex && !mIsEvex)
			return Inherits(mLegacy, parent.mLegacy, noPrefix, adSize64);
		if (mHasU || mHasAdSize)
			return false;
		var other = parent;
		if (anyW)
			other.mHasW |= mHasW;
		// Instructions without a prefix also take the one for the size of operands if they have W.
		if (mIsEvex && other.mHasW && !mHasNF && (mMask == .None) && (mPrefix == .OpSize) && (mLength == 0) && (other.mPrefix == .None))
			other.mPrefix = .OpSize;
		if (anyLength && (other.mLength == 0))
			other.mLength = mLength;
		return this == other;
	}

	static bool Inherits(Legacy child, Legacy parent, bool noPrefix = true, bool adSize64 = false)
	{
		if (child == parent)
			return true;
		switch (parent)
		{
		case .None:
			// Upstream passes the size of addresses in place of noPrefix.
			return Inherits(child, ._64BIT, adSize64) || (noPrefix && Inherits(child, ._OPSIZE, noPrefix)) ||
				Inherits(child, ._ADSIZE) || (noPrefix && Inherits(child, ._XD, noPrefix)) ||
				(noPrefix && Inherits(child, ._XS, noPrefix));
		case ._64BIT:
			return Inherits(child, ._64BIT_REXW) || Inherits(child, ._64BIT_REX2) ||
				(noPrefix && Inherits(child, ._64BIT_OPSIZE, noPrefix)) || (!adSize64 && Inherits(child, ._64BIT_ADSIZE)) ||
				(noPrefix && Inherits(child, ._64BIT_XD, noPrefix)) || (noPrefix && Inherits(child, ._64BIT_XS, noPrefix));
		case ._OPSIZE:
			return Inherits(child, ._64BIT_OPSIZE) || Inherits(child, ._OPSIZE_ADSIZE);
		case ._ADSIZE:
			return noPrefix && Inherits(child, ._OPSIZE_ADSIZE, noPrefix);
		case ._64BIT_ADSIZE:
			return noPrefix && Inherits(child, ._64BIT_OPSIZE_ADSIZE, noPrefix);
		case ._XD:
			return Inherits(child, ._64BIT_XD);
		case ._XS:
			return Inherits(child, ._64BIT_XS);
		case ._XD_OPSIZE:
			return Inherits(child, ._64BIT_XD_OPSIZE);
		case ._XS_OPSIZE:
			return Inherits(child, ._64BIT_XS_OPSIZE);
		case ._XD_ADSIZE:
			return Inherits(child, ._64BIT_XD_ADSIZE);
		case ._XS_ADSIZE:
			return Inherits(child, ._64BIT_XS_ADSIZE);
		case ._64BIT_REXW:
			return (noPrefix && Inherits(child, ._64BIT_REXW_XS, noPrefix)) ||
				(noPrefix && Inherits(child, ._64BIT_REXW_XD, noPrefix)) ||
				(noPrefix && Inherits(child, ._64BIT_REXW_OPSIZE, noPrefix)) ||
				(!adSize64 && Inherits(child, ._64BIT_REXW_ADSIZE));
		case ._64BIT_OPSIZE:
			return Inherits(child, ._64BIT_REXW_OPSIZE) || (!adSize64 && Inherits(child, ._64BIT_OPSIZE_ADSIZE)) ||
				(!adSize64 && Inherits(child, ._64BIT_REXW_ADSIZE));
		case ._64BIT_XD:
			return Inherits(child, ._64BIT_REXW_XD) || (!adSize64 && Inherits(child, ._64BIT_XD_ADSIZE));
		case ._64BIT_XS:
			return Inherits(child, ._64BIT_REXW_XS) || (!adSize64 && Inherits(child, ._64BIT_XS_ADSIZE));
		case ._64BIT_REX2:
			return Inherits(child, ._64BIT_REX2_REXW);
		default:
			return false;
		}
	}
}
