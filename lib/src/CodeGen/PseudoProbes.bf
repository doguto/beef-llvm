// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/PseudoProbeInserter.cpp and llvm/lib/CodeGen/AsmPrinter/PseudoProbePrinter.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Turns the discriminators of calls into pseudo probes, and moves probes to where samples can hit them.
static class PseudoProbeInserter
{
	public const String cDescriptors = "llvm.pseudo_probe_desc";

	// A 32-bit discriminator with a probe has seven in its lowest bits and an index.
	static bool IsProbe(uint32 discriminator) => ((discriminator & 7) == 7) && (discriminator > 7);
	// Bit 28 says that the index shares its bits with a base discriminator.
	static uint32 GetIndex(uint32 discriminator) => (discriminator >> 3) & (((discriminator & 0x10000000) != 0) ? 0x1FFF : 0xFFFF);

	/// Without the suffixes that the parts of a split coroutine have. (getCanonicalCoroFnName)
	static StringView GetCanonicalName(StringView name)
	{
		var name;
		for (let suffix in StringView[?](".cleanup", ".destroy", ".resume"))
		{
			let index = name.LastIndexOf('.');
			if ((index >= 0) && name.Substring(index).StartsWith(suffix))
				name = name.Substring(0, index);
		}
		return name;
	}

	static uint64 GetFunctionGUID(MDNode location)
	{
		let subprogram = location.ScopeNode?.Subprogram;
		var name = StringView();
		if (subprogram != null)
		{
			name = subprogram.GetString("linkageName");
			if (name.IsEmpty)
				name = subprogram.GetString("name");
		}
		name = GetCanonicalName(name);
		if (name.StartsWith('\x01'))
			name = name.Substring(1);
		return MCPseudoProbe.GetGUID(name);
	}

	public static bool HasDescriptors(Module module)
	{
		for (let named in module.mNamedMetadata)
		{
			if (named.mName == cDescriptors)
				return true;
		}
		return false;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (!HasDescriptors(func.mSource.mModule))
			return;
		for (let block in func.Blocks)
		{
			// Upstream's name for the last one that is not a pseudo instruction.
			MachineInstr firstInst = null;
			for (let inst in block.Instructions)
			{
				if (!inst.IsPseudo)
					firstInst = inst;
				if (!inst.IsCall || (inst.mDebugLoc == null))
					continue;
				let discriminator = inst.mDebugLoc.Discriminator;
				if (IsProbe(discriminator))
				{
					func.Build(block, inst, TargetOpcode.PSEUDO_PROBE, inst.mDebugLoc).Imm((.)GetFunctionGUID(inst.mDebugLoc))
						.Imm(GetIndex(discriminator)).Imm((discriminator >> 26) & 3).Imm((discriminator >> 29) & 7);
				}
			}
			if (firstInst != null)
			{
				// Probes behind the last real instruction go before it, so that samples of it count for them.
				var inst = block.mLast;
				while ((inst != null) && inst.IsPseudo)
				{
					let current = inst;
					inst = inst.mPrev;
					if (!current.IsPseudoProbe)
						continue;
					block.Remove(current);
					block.Insert(current, firstInst);
				}
			}
			else
			{
				// No sample can hit these. Their counts have to be inferred.
				for (var inst = block.mFirst; inst != null;)
				{
					let current = inst;
					inst = inst.mNext;
					if (current.IsPseudoProbe)
						current.Erase();
				}
			}
		}
	}

	/// The functions a location was inlined into, starting with the outermost one, and the probes of the calls.
	public static void GetInlineStack(MDNode location, List<MCInlineSite> stack)
	{
		for (var site = location?.GetNode("inlinedAt"); site != null; site = site.GetNode("inlinedAt"))
			stack.Insert(0, MCInlineSite(GetFunctionGUID(site), GetIndex(site.Discriminator)));
	}
}

extension AsmPrinter
{
	void EmitPseudoProbe(MachineInstr inst)
	{
		// Upstream has nothing that prints them then.
		if (GetNamedMetadata(PseudoProbeInserter.cDescriptors) == null)
			return;
		let stack = scope List<MCInlineSite>();
		PseudoProbeInserter.GetInlineStack(inst.mDebugLoc, stack);
		// Only probes of blocks have flow-sensitive discriminators.
		let discriminator = (Discriminators.sIsFlowSensitive && (inst.mOperands[2].Imm == 0)) ? (inst.mDebugLoc?.Discriminator ?? 0) : 0;
		mStreamer.EmitPseudoProbe((.)inst.mOperands[0].Imm, (.)inst.mOperands[1].Imm, (.)inst.mOperands[2].Imm, (.)inst.mOperands[3].Imm, discriminator, stack,
			mFunctionSymbol);
	}

	/// Emits what is known of every function with probes. (emitPseudoProbeDescMetadata)
	void EmitPseudoProbeDescriptors()
	{
		let descriptors = GetNamedMetadata(PseudoProbeInserter.cDescriptors);
		if (descriptors == null)
			return;
		for (let node in descriptors.mOperands)
		{
			uint64 Number(int index) => ((ConstantInt)((ValueAsMetadata)node.mOperands[index]).Value).ZExtValue;
			let name = (MDString)node.mOperands[2];
			// Sections of their own let the linker drop duplicates.
			let section = mMachine.mOptions.mFunctionSections && !name.mString.IsEmpty ?
				mContext.GetELFSection(".pseudo_probe_desc", ELF.SHT_PROGBITS, ELF.SHF_GROUP, 0, scope $".pseudo_probe_desc_{name.mString}", true) :
				mContext.GetELFSection(".pseudo_probe_desc", ELF.SHT_PROGBITS, 0);
			mStreamer.SwitchSection(section);
			mStreamer.EmitInt64(Number(0));
			mStreamer.EmitInt64(Number(1));
			mStreamer.EmitULEB128IntValue((.)name.mString.Length);
			mStreamer.EmitBytes(name.mString);
		}
	}
}
