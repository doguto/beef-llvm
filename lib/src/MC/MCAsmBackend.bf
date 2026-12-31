// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/MC/MCAsmBackend.h
using System;
using System.Collections;

namespace BeefLLVM.MC;

/// The target specific part of the assembler.
abstract class MCAsmBackend
{
	/// Adjusts target for what the instruction counts offsets from. May change the kind of fixup.
	public abstract void EvaluateFixup(ref MCFixup fixup, ref MCValue target);

	/// The kind of the relocation with that name. Returns false if there is none.
	public abstract bool GetFixupKind(StringView name, out MCFixupKind kind);

	/// How many bytes such a fixup changes.
	public abstract int GetFixupSize(MCFixupKind kind);
	/// What comments on encodings call the kind of fixup.
	public abstract StringView GetFixupName(MCFixup fixup);

	/// Writes value to data, and records a relocation if the value is not final.
	public abstract void ApplyFixup(MCAssembler assembler, MCFragment fragment, MCFixup fixup, MCValue target, uint8* data, uint64 value, bool isResolved);

	/// Whether instruction has a longer form that its operands may require.
	public abstract bool MayNeedRelaxation(MCInst instruction);
	/// Whether the value does not fit the short form.
	public abstract bool FixupNeedsRelaxation(MCFixup fixup, MCValue target, uint64 value, bool isResolved);
	/// Changes instruction to the longer form.
	public abstract void RelaxInstruction(MCInst instruction);

	/// Whether the object has padding that keeps branches from crossing a boundary.
	public virtual bool AllowsAutoPadding => false;
	/// Whether every instruction may get longer.
	public virtual bool AllowsEnhancedRelaxation => false;
	/// Whether EmitInstructionBegin and EmitInstructionEnd are needed without automatic padding.
	public virtual bool WatchesInstructions => false;
	public virtual void EmitInstructionBegin(MCObjectStreamer streamer, MCInst inst)
	{
	}
	public virtual void EmitInstructionEnd(MCObjectStreamer streamer, MCInst inst)
	{
	}
	/// Changes sizes when all instructions fit. Returns whether it changed any.
	public virtual bool FinishLayout(MCAssembler assembler) => false;

	/// The longest instruction without effect that processors decode fast.
	public abstract int GetMaxNopSize(uint8 mode);
	/// Appends count bytes of instructions without effect.
	public abstract void WriteNopData(List<uint8> bytes, uint64 count, int maxNopSize, uint8 mode);
}
