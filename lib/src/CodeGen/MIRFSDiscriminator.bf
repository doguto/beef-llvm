// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MIRFSDiscriminator.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Gives instructions with the same line and discriminator in different blocks different discriminators. Each of these passes has bits of its own in
/// the discriminators.
static class MIRFSDiscriminator
{
	/// Another way to compute them, which profiles of the original one do not match.
	public static bool sIsImproved;

	/// Line numbers and functions of the inline stack
	static uint64 GetCallStackHashV0(MachineBasicBlock block, MDNode location)
	{
		uint64 Hash(StringView text) => text.IsEmpty ? 0 : MCPseudoProbe.GetGUID(text);
		uint64 HashLine(MDNode node) => Hash(node.GetUInt("line").ToString(.. scope .()));
		StringView GetLinkageName(MDNode node) => node.ScopeNode?.Subprogram?.LinkageName ?? "";
		var hash = HashLine(location) ^ Hash(block.mSource?.Name ?? "") ^ Hash(GetLinkageName(location));
		for (var site = location.GetNode("inlinedAt"); site != null; site = site.GetNode("inlinedAt"))
			hash ^= HashLine(site) ^ Hash(GetLinkageName(site));
		return hash;
	}

	static uint64 GetCallStackHash(MDNode location)
	{
		uint64 hash = 0;
		void Combine(uint64 value) => hash ^= value &+ 0x9E3779B9 &+ (hash << 6) &+ (hash >> 2);
		for (var site = location.GetNode("inlinedAt"); site != null; site = site.GetNode("inlinedAt"))
		{
			// Only the lowest byte of the line counts.
			var line = (char8)(uint8)site.GetUInt("line");
			Combine(XXHash.XXH3(.(&line, 1)));
			let subprogram = site.ScopeNode?.Subprogram;
			StringView name = subprogram?.LinkageName ?? "";
			if (name.IsEmpty)
				name = subprogram?.GetString("name") ?? "";
			Combine(XXHash.XXH3(name));
		}
		return hash;
	}

	static uint32 GetLowBits(int count) => (count >= 32) ? uint32.MaxValue : (1U << count) - 1;

	class LineInfo
	{
		public HashSet<MachineBasicBlock> mBlocks = new .() ~ delete _;
		public uint32 mCount;
	}

	/// pass counts from one.
	public static void Run(MachineFunction func, int pass)
	{
		if (!Discriminators.sIsFlowSensitive)
			return;
		let module = func.mSource.mModule;
		let hasProbes = PseudoProbeInserter.HasDescriptors(module);
		if (!hasProbes && !Discriminators.IsForProfiling(func.mSource))
			return;
		let lowBit = Discriminators.cBaseBits + (pass - 1) * Discriminators.cPassBits;
		// Upstream's original encoding treats the lowest bit as one of the pass before.
		let mask = GetLowBits(lowBit + Discriminators.cPassBits) ^ GetLowBits(sIsImproved ? lowBit : lowBit + 1);
		let lines = scope Dictionary<String, LineInfo>();
		defer { for (let entry in lines) { delete entry.key; delete entry.value; } }
		bool hasChanged = false;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				// With probes, the discriminators of calls hold their numbers.
				if (hasProbes ? !inst.IsPseudoProbe : (sIsImproved && inst.IsMetaInstruction))
					continue;
				let location = inst.mDebugLoc;
				if (location == null)
					continue;
				let line = inst.IsPseudoProbe ? (uint32)inst.mOperands[1].Imm : (uint32)location.GetUInt("line");
				if (line == 0)
					continue;
				var discriminator = location.Discriminator;
				if ((pass == 1) && inst.IsPseudoProbe)
				{
					discriminator = 0;
					inst.mDebugLoc = Discriminators.CloneWithDiscriminator(location, 0);
				}
				let stackHash = sIsImproved ? GetCallStackHash(location) : 0;
				let file = location.ScopeNode?.File?.GetString("filename") ?? "";
				let key = scope $"{line} {discriminator} {stackHash} {file}";
				LineInfo info;
				if (!lines.TryGetValue(key, out info))
				{
					info = new .();
					lines[new String(key)] = info;
				}
				let isNew = info.mBlocks.Add(block);
				if (info.mBlocks.Count == 1)
					continue;
				if (isNew)
					info.mCount++;
				var added = info.mCount << lowBit;
				if (!sIsImproved)
					added = added &+ (uint32)GetCallStackHashV0(block, location);
				inst.mDebugLoc = Discriminators.CloneWithDiscriminator(location, discriminator | (added & mask));
				hasChanged = true;
			}
		}
		if (hasChanged)
			Discriminators.AddVariable(module);
	}
}
