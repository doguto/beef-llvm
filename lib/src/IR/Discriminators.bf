// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Support/Discriminator.h and of the discriminators in llvm/lib/IR/DebugInfoMetadata.cpp
using System;
using System.Collections;

namespace BeefLLVM.IR;

/// Discriminators tell instructions of one source line apart, for profiles that are made from samples. One number encodes the base discriminator,
/// how many copies of the code there are (duplication factor), and a copy index.
static class Discriminators
{
	/// Passes of code generation add bits to discriminators that depend on the block instead. This holds for the whole process, as in upstream.
	public static bool sIsFlowSensitive;

	/// The bits that belong to the base discriminator if they are flow-sensitive.
	public const int cBaseBits = 8;
	/// The bits for each of the passes of code generation that add some.
	public const int cPassBits = 6;

	/// The shorter form is for numbers below 32.
	static uint32 GetPrefixEncoding(uint32 value)
	{
		let low = value & 0xFFF;
		return (low > 0x1F) ? (((low & 0xFE0) << 1) | (low & 0x1F) | 0x20) : low;
	}

	static uint32 Decode(uint32 value)
	{
		if ((value & 1) != 0)
			return 0;
		let rest = value >> 1;
		return ((rest & 0x20) != 0) ? (((rest >> 1) & 0xFE0) | (rest & 0x1F)) : (rest & 0x1F);
	}

	static uint32 GetNextComponent(uint32 value) => ((value & 1) == 0) ? value >> (((value & 0x40) != 0) ? 14 : 7) : value >> 1;

	/// Whether the number is that of a probe at a call.
	public static bool IsPseudoProbe(uint32 value) => ((value & 7) == 7) && ((value & 0xFFFFFFF8) != 0);

	/// Null if the components do not fit.
	public static uint32? Encode(uint32 baseValue, uint32 factor, uint32 copy)
	{
		let components = uint32[3](baseValue, factor, copy);
		uint64 rest = (uint64)baseValue + factor + copy;
		uint32 result = 0;
		int position = 0;
		for (int i = 0; rest > 0; i++)
		{
			let component = components[i];
			rest -= component;
			let encoded = (uint32)((component == 0) ? 1 : GetPrefixEncoding(component) << 1);
			if (position < 32)
				result |= encoded << position;
			position += (component == 0) ? 1 : (component > 0x1F) ? 14 : 7;
		}
		let next = GetNextComponent(result);
		if ((Decode(result) != baseValue) || (Decode(next) != factor) || (Decode(GetNextComponent(next)) != copy))
			return null;
		return result;
	}

	/// The same location with another discriminator.
	public static MDNode CloneWithDiscriminator(MDNode location, uint32 discriminator)
	{
		// Skip all parent scopes that have discriminators already.
		var scopeNode = location.ScopeNode;
		while ((scopeNode != null) && scopeNode.Is("DILexicalBlockFile") && (scopeNode.GetUInt("discriminator") != 0))
			scopeNode = scopeNode.ScopeNode;
		let context = location.mContext;
		let newScope = context.CreateNode();
		newScope.mKind = DINodeKind.Find("DILexicalBlockFile");
		newScope.mFields = new .();
		newScope.mFields.Add(new DIField() { mName = "scope", mNode = scopeNode });
		if (let file = location.ScopeNode?.File)
			newScope.mFields.Add(new DIField() { mName = "file", mNode = file });
		newScope.mFields.Add(new DIField() { mName = "discriminator", mText = discriminator.ToString(.. new .()) });
		return DebugInfo.GetLocation(context, DebugInfo.GetNumber(location, "line"), DebugInfo.GetNumber(location, "column"), context.UniqueNode(newScope),
			location.GetNode("inlinedAt"), location.GetBool("isImplicitCode"), DebugInfo.GetNumber(location, "atomGroup"), DebugInfo.GetNumber(location, "atomRank"));
	}

	static uint32 GetBase(uint32 value)
	{
		if (IsPseudoProbe(value))
			// Probes may keep the original one in bits of their own. Otherwise the number of the probe tells calls apart.
			return ((value & 0x10000000) != 0) ? (value >> 16) & 7 : (value >> 3) & 0xFFFF;
		return sIsFlowSensitive ? value & ((1 << cBaseBits) - 1) : Decode(value);
	}

	/// Changes only the base discriminator. Returns the location itself if that cannot be encoded.
	public static MDNode CloneWithBase(MDNode location, uint32 baseValue)
	{
		let current = location.Discriminator;
		if (sIsFlowSensitive)
			return (GetBase(current) == baseValue) ? location : CloneWithDiscriminator(location, baseValue);
		if (Decode(current) == baseValue)
			return location;
		let next = GetNextComponent(current);
		if (let encoded = Encode(baseValue, Decode(next), Decode(GetNextComponent(next))))
			return CloneWithDiscriminator(location, encoded);
		return location;
	}

	/// Tells tools that the discriminators are flow-sensitive. Linkers must not remove the variable.
	public static void AddVariable(Module module)
	{
		const String cName = "__llvm_fs_discriminator__";
		if (module.GetGlobalVariable(cName) == null)
			BeefLLVM.Transforms.Utils.ModuleUtils.AppendToUsed(module, module.AddGlobal(cName, module.mContext.GetInt(1), true, .WeakODR, module.mContext.GetBool(true)));
	}

	/// For code of which there are factor copies now. Returns the location itself if that cannot be encoded.
	public static MDNode MultiplyDuplicationFactor(MDNode location, uint32 factor) => TryMultiplyDuplicationFactor(location, factor) ?? location;

	/// The same, but null if that cannot be encoded.
	public static MDNode TryMultiplyDuplicationFactor(MDNode location, uint32 factor)
	{
		let current = location.Discriminator;
		if (IsPseudoProbe(current))
			return location;
		let next = GetNextComponent(current);
		let known = Decode(next);
		let product = factor * ((known == 0) ? 1 : known);
		if (product <= 1)
			return location;
		if (let encoded = Encode(Decode(current), product, Decode(GetNextComponent(next))))
			return CloneWithDiscriminator(location, encoded);
		return null;
	}

	public static bool IsForProfiling(IRFunction func) =>
		func.Subprogram?.GetNode("unit")?.GetBool("debugInfoForProfiling") ?? false;
}
