// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the discriminators of DILocation in llvm/include/llvm/IR/DebugInfoMetadata.h and llvm/lib/IR/DebugInfoMetadata.cpp, and of
// llvm/include/llvm/Support/Discriminator.h
using System;
using System.Collections;

namespace BeefLLVM.IR;

/// The discriminator of a location has three components for the profiler: which code of the line it is, how often the optimizer copied it and which copy it is.
extension DebugInfo
{
	static uint32 FromPrefixEncoding(uint32 number)
	{
		if ((number & 1) != 0)
			return 0;
		let value = number >> 1;
		return ((value & 0x20) != 0) ? (((value >> 1) & 0xfe0) | (value & 0x1f)) : (value & 0x1f);
	}

	static uint32 NextComponent(uint32 discriminator)
	{
		if ((discriminator & 1) != 0)
			return discriminator >> 1;
		return discriminator >> (((discriminator & 0x40) != 0) ? 14 : 7);
	}

	/// Null if the components are too large.
	static uint32? EncodeDiscriminator(uint32 baseNumber, uint32 factor, uint32 copy)
	{
		let components = scope uint32[](baseNumber, factor, copy);
		uint64 rest = (uint64)baseNumber + factor + copy;
		uint32 result = 0;
		int position = 0;
		for (let component in components)
		{
			if (rest == 0)
				break;
			rest -= component;
			let low = component & 0xfff;
			let prefix = (low > 0x1f) ? (((low & 0xfe0) << 1) | (low & 0x1f) | 0x20) : low;
			let encoded = (component == 0) ? 1 : (prefix << 1);
			// Nothing but zeros could follow behind the last bit.
			if (position < 32)
				result |= (uint32)((uint64)encoded << position);
			position += (component == 0) ? 1 : (component > 0x1f) ? 14 : 7;
		}
		let second = NextComponent(result);
		if ((FromPrefixEncoding(result) != baseNumber) || (FromPrefixEncoding(second) != factor) || (FromPrefixEncoding(NextComponent(second)) != copy))
			return null;
		return result;
	}

	static MDNode WithDiscriminator(MDNode location, uint32 discriminator)
	{
		let context = location.mContext;
		var outer = GetNode(location, "scope");
		let file = outer.GetField("file")?.mNode;
		// Only the innermost block with a discriminator counts.
		while (IsKind(outer, "DILexicalBlockFile") && (GetNumber(outer, "discriminator") != 0))
			outer = GetNode(outer, "scope");
		let block = context.CreateNode();
		block.mKind = DINodeKind.Find("DILexicalBlockFile");
		block.mFields = new .();
		block.mFields.Add(new DIField() { mName = "scope", mNode = outer });
		if (file != null)
			block.mFields.Add(new DIField() { mName = "file", mNode = file });
		block.mFields.Add(new DIField() { mName = "discriminator", mText = discriminator.ToString(.. new .()) });
		return GetLocation(context, GetNumber(location, "line"), GetNumber(location, "column"), context.UniqueNode(block), GetNode(location, "inlinedAt"),
			location.GetField("isImplicitCode") != null, GetNumber(location, "atomGroup"), GetNumber(location, "atomRank"));
	}

	/// The location for code of which there are factor times as many copies as before, or null if that cannot be expressed. (cloneByMultiplyingDuplicationFactor)
	public static MDNode MultiplyDuplicationFactor(MDNode location, uint32 factor)
	{
		let block = GetNode(location, "scope");
		let discriminator = IsKind(block, "DILexicalBlockFile") ? (uint32)GetNumber(block, "discriminator") : 0;
		// Of a pseudo probe
		if (((discriminator & 7) == 7) && (discriminator > 7))
			return location;
		let second = NextComponent(discriminator);
		let known = FromPrefixEncoding(second);
		let product = factor * ((known == 0) ? 1 : known);
		if (product <= 1)
			return location;
		let encoded = EncodeDiscriminator(FromPrefixEncoding(discriminator), product, FromPrefixEncoding(NextComponent(second)));
		return (encoded == null) ? null : WithDiscriminator(location, encoded.Value);
	}

	/// (shouldEmitDebugInfoForProfiling)
	public static bool IsForProfiling(IRFunction func)
	{
		let field = GetNode(func.Subprogram, "unit")?.GetField("debugInfoForProfiling");
		return (field?.mText != null) && (field.mText == "true");
	}
}
