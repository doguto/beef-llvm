// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCPseudoProbe.cpp (the writing side)
using System;
using System.Collections;
using System.Security.Cryptography;
using BeefLLVM.BinaryFormat;

namespace BeefLLVM.MC;

/// A place in the code that a profile counts, and what .pseudoprobe says about it.
struct MCPseudoProbe
{
	public const uint32 cSentinel = 2, cHasDiscriminator = 4;

	public MCSymbol mLabel;
	/// The function that the probe comes from.
	public uint64 mGuid;
	public uint64 mIndex;
	/// 0 for blocks, 1 for indirect and 2 for direct calls.
	public uint8 mType;
	public uint32 mAttributes;
	public uint32 mDiscriminator;

	public bool IsSentinel => (mAttributes & cSentinel) != 0;

	/// The first eight bytes of the hash. (MD5Hash)
	public static uint64 GetGUID(StringView name)
	{
		var hash = MD5.Hash(.((uint8*)name.Ptr, name.Length));
		uint64 result = 0;
		for (int i < 8)
			result |= (uint64)hash.mHash[i] << (i * 8);
		return result;
	}

	/// Sentinel probes hold an identifier in place of the distance from the last one.
	public void Emit(MCObjectStreamer streamer, MCSymbol last)
	{
		streamer.EmitULEB128IntValue(mIndex);
		var attributes = mAttributes;
		if (mDiscriminator != 0)
			attributes |= cHasDiscriminator;
		if ((mType > 15) || (attributes > 7))
			Runtime.FatalError(scope $"pseudo probe {mIndex}: the type {mType} or the attributes {attributes} are too big to encode");
		streamer.EmitInt8((.)((IsSentinel ? 0 : 0x80) | mType | (attributes << 4)));
		if (IsSentinel)
			streamer.EmitInt64(mGuid);
		else
			streamer.EmitSLEB128Value(MCBinaryExpr.CreateSub(mLabel, last, streamer.mContext));
		if (mDiscriminator != 0)
			streamer.EmitULEB128IntValue(mDiscriminator);
	}
}

/// A function and the probe of the call that it was inlined at.
struct MCInlineSite : this(uint64 mGuid, uint64 mProbe)
{
}

/// The probes of a function at a place where it was inlined.
class MCPseudoProbeInlineTree
{
	public MCInlineSite mSite;
	/// In the order of their sites.
	List<MCPseudoProbeInlineTree> mChildren = new .() ~ DeleteContainerAndItems!(_);
	List<MCPseudoProbe> mProbes = new .() ~ delete _;

	MCPseudoProbeInlineTree GetOrAdd(MCInlineSite site)
	{
		int index = 0;
		for (; index < mChildren.Count; index++)
		{
			let other = mChildren[index].mSite;
			if ((other.mGuid == site.mGuid) && (other.mProbe == site.mProbe))
				return mChildren[index];
			if ((other.mGuid > site.mGuid) || ((other.mGuid == site.mGuid) && (other.mProbe > site.mProbe)))
				break;
		}
		let result = new MCPseudoProbeInlineTree() { mSite = site };
		mChildren.Insert(index, result);
		return result;
	}

	/// For the root. The stack starts with the outermost function.
	public void Add(MCPseudoProbe probe, Span<MCInlineSite> inlineStack)
	{
		var node = this;
		uint64 index = 0;
		for (let site in inlineStack)
		{
			node = node.GetOrAdd(.(site.mGuid, index));
			index = site.mProbe;
		}
		node.GetOrAdd(.(probe.mGuid, index)).mProbes.Add(probe);
	}

	/// Last is the label of the probe before, and sentinel that of the function if none of its probes was written yet.
	void Emit(MCObjectStreamer streamer, MCPseudoProbe? sentinel, ref MCSymbol last)
	{
		streamer.EmitInt64(mSite.mGuid);
		// The main body of a split function doesn't need a sentinel probe.
		let needsSentinel = sentinel.HasValue && (sentinel.Value.mGuid != mSite.mGuid);
		streamer.EmitULEB128IntValue((.)(mProbes.Count + (needsSentinel ? 1 : 0)));
		streamer.EmitULEB128IntValue((.)mChildren.Count);
		if (needsSentinel)
			sentinel.Value.Emit(streamer, null);
		for (let probe in mProbes)
		{
			probe.Emit(streamer, last);
			last = probe.mLabel;
		}
		for (let child in mChildren)
		{
			streamer.EmitULEB128IntValue(child.mSite.mProbe);
			child.Emit(streamer, null, ref last);
		}
	}

	/// For the root.
	public void EmitAll(MCObjectStreamer streamer, MCSymbol func)
	{
		let sentinel = MCPseudoProbe() { mLabel = func, mGuid = MCPseudoProbe.GetGUID(func.mName), mAttributes = MCPseudoProbe.cSentinel };
		for (let child in mChildren)
		{
			var last = func;
			child.Emit(streamer, sentinel, ref last);
		}
	}
}

/// The probes of the module, by function.
class MCPseudoProbeTable
{
	List<(MCSymbol mFunc, MCPseudoProbeInlineTree mRoot)> mFunctions = new .() ~
		{
			for (let entry in _)
				delete entry.mRoot;
			delete _;
		};

	public void Add(MCSymbol func, MCPseudoProbe probe, Span<MCInlineSite> inlineStack)
	{
		int index = mFunctions.Count - 1;
		while ((index >= 0) && (mFunctions[index].mFunc != func))
			index--;
		if (index < 0)
		{
			index = mFunctions.Count;
			mFunctions.Add((func, new .()));
		}
		mFunctions[index].mRoot.Add(probe, inlineStack);
	}

	/// The section for the probes of the code in text. (getPseudoProbeSection)
	static MCSection GetSection(MCContext context, MCSection text) =>
		context.GetELFSection(".pseudo_probe", ELF.SHT_PROGBITS, ELF.SHF_LINK_ORDER | ((text.mGroup != null) ? ELF.SHF_GROUP : 0), 0,
			(text.mGroup != null) ? text.mGroup.mName : "", true, text.mUniqueID, text.mBegin);

	public void Emit(MCObjectStreamer streamer)
	{
		if (mFunctions.IsEmpty)
			return;
		let sections = scope List<MCSection>()..AddRange(streamer.Assembler.mSections);
		for (let section in sections)
		{
			// Upstream takes them from a hash table, which for the usual two functions gives this order.
			for (int i = mFunctions.Count - 1; i >= 0; i--)
			{
				let entry = mFunctions[i];
				if (!entry.mFunc.IsInSection || (entry.mFunc.Section != section))
					continue;
				streamer.SwitchSection(GetSection(streamer.mContext, section));
				entry.mRoot.EmitAll(streamer, entry.mFunc);
			}
		}
	}
}
