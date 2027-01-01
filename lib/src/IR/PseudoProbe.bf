// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/PseudoProbe.cpp and llvm/include/llvm/IR/PseudoProbe.h
using System;
using BeefLLVM.MC;

namespace BeefLLVM.IR;

/// A place that a profile counts: a block, which a call of llvm.pseudoprobe marks, or a call with the probe as its discriminator.
struct PseudoProbe
{
	public const String cDescriptors = "llvm.pseudo_probe_desc";
	/// All of the samples are for this copy of the probe.
	public const uint64 cFullFactor = uint64.MaxValue;
	public const uint32 cFullCallFactor = 100;

	public enum Kind : uint32 { Block, IndirectCall, DirectCall }

	public uint32 mIndex;
	public Kind mKind;
	public uint32 mAttributes;
	public uint32 mDiscriminator;
	/// The share of the samples that belongs to this copy, from 0 to 1.
	public float mFactor;

	/// Puts a probe into a discriminator. The base discriminator is kept if there is space, which helps with profiles without probes.
	public static uint32 Pack(uint32 index, Kind kind, uint32 flags, uint32 factor, uint32? baseDiscriminator)
	{
		Runtime.Assert(index <= 0xFFFF);
		var result = (index << 3) | (factor << 19) | (kind.Underlying << 26) | 7;
		if ((index <= 0x1FFF) && (baseDiscriminator != null) && (baseDiscriminator.Value <= 7))
			result |= (1 << 28) | (baseDiscriminator.Value << 16);
		// Upstream drops the flags as well.
		return result;
	}

	/// The base discriminator for DWARF that a discriminator with a probe has room for
	public static uint32? GetBase(uint32 discriminator) => HasBase(discriminator) ? (discriminator >> 16) & 7 : (uint32?)null;
	static bool HasBase(uint32 discriminator) => (discriminator & (1 << 28)) != 0;

	public static uint32 GetIndex(uint32 discriminator) => (discriminator >> 3) & (HasBase(discriminator) ? 0x1FFF : 0xFFFF);

	/// The probe of a call that an optimization may have inlined.
	public static PseudoProbe? GetFromLocation(MDNode location)
	{
		let discriminator = location?.Discriminator ?? 0;
		if (!Discriminators.IsPseudoProbe(discriminator))
			return null;
		return PseudoProbe() { mIndex = GetIndex(discriminator), mKind = (.)((discriminator >> 26) & 3), mAttributes = (discriminator >> 29) & 7,
			mFactor = ((discriminator >> 19) & 0x7F) / (float)cFullCallFactor };
	}

	public static bool IsMarker(Instruction inst) => (inst.mOpcode == .Call) && (((CallBase)inst).IntrinsicName == "llvm.pseudoprobe");

	static uint64 GetInt(Instruction inst, int index) => ((ConstantInt)inst.GetOperand(index)).mValue.ZExtValue;

	public static PseudoProbe? Get(Instruction inst)
	{
		if (let call = inst as CallBase)
		{
			if (!call.IntrinsicName.IsEmpty)
			{
				if (!IsMarker(inst))
					return null;
				return PseudoProbe() { mIndex = (.)GetInt(inst, 1), mAttributes = (.)GetInt(inst, 2), mFactor = GetInt(inst, 3) / (float)cFullFactor,
					mDiscriminator = inst.DebugLoc?.Discriminator ?? 0 };
			}
			return GetFromLocation(inst.DebugLoc);
		}
		return null;
	}

	/// For an instruction that has a probe
	public static void SetFactor(Instruction inst, float factor)
	{
		if (IsMarker(inst))
		{
			var value = cFullFactor;
			if (factor < 1)
				value = (.)(value * factor);
			if (value != GetInt(inst, 3))
				inst.SetOperand(3, inst.Context.GetInt(inst.Context.GetInt(64), value));
			return;
		}
		let discriminator = inst.DebugLoc.Discriminator;
		// Small ones become 0 so that nothing is counted too often.
		var value = cFullCallFactor;
		if (factor < 1)
			value = (.)(value * factor);
		inst.DebugLoc = Discriminators.CloneWithDiscriminator(inst.DebugLoc, Pack(GetIndex(discriminator), (.)((discriminator >> 26) & 3),
			(discriminator >> 29) & 7, value, GetBase(discriminator)));
	}

	/// The name of the function that a location is in, as the linker sees it if that is known.
	public static StringView GetFunctionName(MDNode location)
	{
		let subprogram = location?.ScopeNode?.Subprogram;
		if (subprogram == null)
			return "";
		let name = subprogram.GetString("linkageName");
		return name.IsEmpty ? subprogram.GetString("name") : name;
	}

	/// Tells copies of a probe apart that were inlined at different places.
	public static uint64 GetCallStackHash(MDNode location)
	{
		uint64 hash = 0;
		let text = scope String();
		for (var site = location?.GetNode("inlinedAt"); site != null; site = site.GetNode("inlinedAt"))
		{
			for (let field in StringView[?]("line", "column"))
				hash ^= MCPseudoProbe.GetGUID(DebugInfo.GetNumber(site, field).ToString(.. text..Clear()));
			hash ^= MCPseudoProbe.GetGUID(GetFunctionName(site));
		}
		return hash;
	}
}
