// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/MCTargetDesc/X86AsmBackend.cpp
using System;
using BeefLLVM.BinaryFormat;
using System.Collections;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

class X86AsmBackend : MCAsmBackend
{
	/// What processors decode fast unless they are known to be slower, for example the baseline "x86-64" with 10.
	public const int cDefaultMaxNopSize = 15;
	const int cMaxNopSize = 10;
	/// Instructions without effect of 1 to 10 bytes.
	const uint8[cMaxNopSize][cMaxNopSize] cNops = .(
		.(0x90, 0, 0, 0, 0, 0, 0, 0, 0, 0),
		.(0x66, 0x90, 0, 0, 0, 0, 0, 0, 0, 0),
		.(0x0F, 0x1F, 0x00, 0, 0, 0, 0, 0, 0, 0),
		.(0x0F, 0x1F, 0x40, 0x00, 0, 0, 0, 0, 0, 0),
		.(0x0F, 0x1F, 0x44, 0x00, 0x00, 0, 0, 0, 0, 0),
		.(0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00, 0, 0, 0, 0),
		.(0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00, 0, 0, 0),
		.(0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0, 0),
		.(0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0),
		.(0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00));

	const uint8[4][cMaxNopSize] cNops16 = .(
		.(0x90, 0, 0, 0, 0, 0, 0, 0, 0, 0),
		.(0x66, 0x90, 0, 0, 0, 0, 0, 0, 0, 0),
		// lea 0(%si), %si with a displacement of one or two bytes
		.(0x8D, 0x74, 0x00, 0, 0, 0, 0, 0, 0, 0),
		.(0x8D, 0xB4, 0x00, 0x00, 0, 0, 0, 0, 0, 0));

	/// By opcode the longer form, or 0.
	static uint16[] sRelaxedOpcodes ~ delete _;

	/// Classes of branches that padding keeps from crossing or ending at a boundary.
	public enum BranchKinds : uint8
	{
		case None = 0;
		case Fused = 1;
		case Jcc = 2;
		case Jmp = 4;
		case Call = 8;
		case Ret = 16;
		case Indirect = 32;
	}

	// What pads branches; null where nothing was asked for.
	public static bool sAlignsWithin32Bytes;
	public static uint64? sBranchBoundary;
	public static BranchKinds? sBranchKinds;
	public static int sMaxPrefixSize;
	public static bool sPadsForAlign;
	public static bool sPadsForBranchAlign = true;

	MCContext mContext;
	readonly int mMaxNopSize;
	public override int GetMaxNopSize(uint8 mode)
	{
		if (mode == X86Mode.Is16Bit)
			return cNops16.Count;
		return ((mode == X86Mode.Is32Bit) && !mContext.mHasLongNops32) ? 1 : mMaxNopSize;
	}

	uint64 mBoundary = 1;
	BranchKinds mBranchKinds;
	/// Only up to date where branches are padded.
	MCInst mPrevInst = new .() ~ delete _;
	int mPrevOpcode;
	MCFragment mPrevFragment;
	int mPrevEnd;
	/// Padding whose instructions are not complete yet.
	MCFragment mPending;

	/// Pads code with instructions of up to maxNopSize bytes.
	public this(MCContext context, int maxNopSize = cDefaultMaxNopSize)
	{
		Runtime.Assert((maxNopSize >= 1) && (maxNopSize <= 15));
		mMaxNopSize = maxNopSize;
		mContext = context;
		if (sAlignsWithin32Bytes)
		{
			mBoundary = 32;
			mBranchKinds = .Fused | .Jcc | .Jmp;
		}
		if (sBranchBoundary.HasValue)
			mBoundary = Math.Max(sBranchBoundary.Value, 1);
		if (sBranchKinds.HasValue)
			mBranchKinds = sBranchKinds.Value;
		if (sRelaxedOpcodes == null)
		{
			sRelaxedOpcodes = new uint16[X86MCTargetDesc.InstrInfo.NumOpcodes];
			for (let (shortForm, longForm) in X86.cLongImmediateForms)
				sRelaxedOpcodes[shortForm] = longForm;
			sRelaxedOpcodes[X86.JCC_1] = X86.JCC_4;
			sRelaxedOpcodes[X86.JMP_1] = X86.JMP_4;
		}
	}

	public override void EvaluateFixup(ref MCFixup fixup, ref MCValue target)
	{
		if (!fixup.mPCRel)
			return;
		switch (fixup.mKind)
		{
		case FixupKind.FK_Data_1: target.mConstant &-= 1;
		case FixupKind.FK_Data_2: target.mConstant &-= 2;
		default:
			target.mConstant &-= 4;
			// leaq _GLOBAL_OFFSET_TABLE_(%rip), %r15 has a relocation of its own.
			if ((target.mAddSym != null) && (target.mAddSym.mName == "_GLOBAL_OFFSET_TABLE_"))
				fixup = .(fixup.mOffset, fixup.mValue, X86.reloc_global_offset_table);
		}
	}

	public override StringView GetFixupName(MCFixup fixup)
	{
		switch (fixup.mKind)
		{
		case FixupKind.FK_Data_1: return fixup.mPCRel ? "FK_PCRel_1" : "FK_Data_1";
		case FixupKind.FK_Data_2: return fixup.mPCRel ? "FK_PCRel_2" : "FK_Data_2";
		case FixupKind.FK_Data_4: return fixup.mPCRel ? "FK_PCRel_4" : "FK_Data_4";
		case FixupKind.FK_Data_8: return "FK_Data_8";
		case X86.reloc_riprel_4byte: return "reloc_riprel_4byte";
		case X86.reloc_riprel_4byte_movq_load: return "reloc_riprel_4byte_movq_load";
		case X86.reloc_riprel_4byte_movq_load_rex2: return "reloc_riprel_4byte_movq_load_rex2";
		case X86.reloc_riprel_4byte_relax: return "reloc_riprel_4byte_relax";
		case X86.reloc_riprel_4byte_relax_rex: return "reloc_riprel_4byte_relax_rex";
		case X86.reloc_riprel_4byte_relax_rex2: return "reloc_riprel_4byte_relax_rex2";
		case X86.reloc_riprel_4byte_relax_evex: return "reloc_riprel_4byte_relax_evex";
		case X86.reloc_signed_4byte: return "reloc_signed_4byte";
		case X86.reloc_signed_4byte_relax: return "reloc_signed_4byte_relax";
		case X86.reloc_global_offset_table: return "reloc_global_offset_table";
		case X86.reloc_branch_4byte_pcrel: return "reloc_branch_4byte_pcrel";
		case FixupKind.FK_NONE: return "FK_NONE";
		case FixupKind.FK_SecRel_2: return "FK_SecRel_2";
		case FixupKind.FK_SecRel_4: return "FK_SecRel_4";
		default: Runtime.FatalError(scope $"unknown fixup kind {fixup.mKind}");
		}
	}

	public override int GetFixupSize(MCFixupKind kind)
	{
		switch (kind)
		{
		case FixupKind.FK_NONE: return 0;
		case FixupKind.FK_Data_1: return 1;
		case FixupKind.FK_Data_2, FixupKind.FK_SecRel_2: return 2;
		case FixupKind.FK_Data_8: return 8;
		case FixupKind.FK_Data_4, X86.reloc_riprel_4byte, X86.reloc_riprel_4byte_movq_load, X86.reloc_riprel_4byte_movq_load_rex2,
			X86.reloc_riprel_4byte_relax, X86.reloc_riprel_4byte_relax_rex, X86.reloc_riprel_4byte_relax_rex2,
			X86.reloc_riprel_4byte_relax_evex, X86.reloc_signed_4byte, X86.reloc_signed_4byte_relax, X86.reloc_global_offset_table,
			X86.reloc_branch_4byte_pcrel, FixupKind.FK_SecRel_4:
			return 4;
		default: Runtime.FatalError(scope $"unknown fixup kind {kind}");
		}
	}

	public override bool GetFixupKind(StringView name, out MCFixupKind kind)
	{
		var name;
		kind = 0;
		if (mContext.IsCOFF)
		{
			switch (name)
			{
			case "dir32": kind = FixupKind.FK_Data_4;
			case "secrel32": kind = FixupKind.FK_SecRel_4;
			case "secidx": kind = FixupKind.FK_SecRel_2;
			default:
			}
			return kind != 0;
		}
		switch (name)
		{
		case "BFD_RELOC_NONE": name = "R_X86_64_NONE";
		case "BFD_RELOC_8": name = "R_X86_64_8";
		case "BFD_RELOC_16": name = "R_X86_64_16";
		case "BFD_RELOC_32": name = "R_X86_64_32";
		case "BFD_RELOC_64": name = "R_X86_64_64";
		}
		for (let (relocation, type) in ELFNames.cRelocsx86_64)
		{
			if (relocation != name)
				continue;
			kind = FixupKind.FirstLiteralRelocationKind + (.)type;
			return true;
		}
		return false;
	}

	public override void ApplyFixup(MCAssembler assembler, MCFragment fragment, MCFixup fixup, MCValue target, uint8* data, uint64 value, bool isResolved)
	{
		var value;
		// A specifier needs a relocation, even where the GNU assembler does without.
		let isFinal = isResolved && (target.mSpecifier == 0);
		if (!isFinal)
			assembler.mWriter.RecordRelocation(fragment, fixup, target, ref value);
		if (FixupKind.IsRelocation(fixup.mKind))
			return;
		let size = GetFixupSize(fixup.mKind);
		if (size == 0)
			return;
		if (isFinal && fixup.mPCRel)
		{
			if (!MathExtras.IsIntN(size * 8, (.)value))
				mContext.ReportError(scope $"value of {(int64)value} is too large for field of {size} {(size == 1) ? "byte." : "bytes."}", fixup.mValue.mLocation);
		}
		else if ((size < 8) && !MathExtras.IsIntN(size * 8 + 1, (.)value))
			mContext.ReportError(scope $"value of {(int64)value} is too large for field of {size} {(size == 1) ? "byte." : "bytes."}", fixup.mValue.mLocation);
		for (int i < size)
			data[i] = (uint8)(value >> (i * 8));
	}

	public static bool IsCCMP(uint16 opcode)
	{
		switch (opcode)
		{
		case X86.CCMP16mi8, X86.CCMP16ri8, X86.CCMP32mi8, X86.CCMP32ri8, X86.CCMP64mi8, X86.CCMP64ri8: return true;
		default: return false;
		}
	}

	public override bool MayNeedRelaxation(MCInst instruction)
	{
		let opcode = (uint16)instruction.mOpcode;
		if ((opcode == X86.JCC_1) || (opcode == X86.JMP_1))
			return true;
		return (sRelaxedOpcodes[opcode] != 0) && instruction[instruction.NumOperands - 1 - (IsCCMP(opcode) ? 2 : 0)].IsExpr;
	}

	public override bool FixupNeedsRelaxation(MCFixup fixup, MCValue target, uint64 value, bool isResolved)
	{
		if (isResolved)
			return !MathExtras.IsIntN(8, (.)value) || (target.mSpecifier != 0);
		return !((fixup.mKind == FixupKind.FK_Data_1) && (target.mAddSym != null) && (target.mSpecifier == X86.S_ABS8));
	}

	public override void RelaxInstruction(MCInst instruction)
	{
		if ((instruction.mMode == X86Mode.Is16Bit) && ((instruction.mOpcode == X86.JCC_1) || (instruction.mOpcode == X86.JMP_1)))
			instruction.mOpcode = (instruction.mOpcode == X86.JCC_1) ? X86.JCC_2 : X86.JMP_2;
		else
			instruction.mOpcode = sRelaxedOpcodes[instruction.mOpcode];
	}

	public override void WriteNopData(List<uint8> bytes, uint64 count, int maxNopSize, uint8 mode)
	{
		var nops = cNops;
		var nops16 = cNops16;
		let limit = GetMaxNopSize(mode);
		var rest = (int)count;
		while (rest > 0)
		{
			let size = Math.Min(rest, (maxNopSize != 0) ? maxNopSize : limit);
			rest -= size;
			// The longest ones have additional operand size prefixes.
			let prefixes = Math.Max(size - cMaxNopSize, 0);
			for (int i < prefixes)
				bytes.Add(0x66);
			bytes.AddRange(Span<uint8>((mode == X86Mode.Is16Bit) ? &nops16[size - 1] : &nops[size - prefixes - 1], size - prefixes));
		}
	}

	// Padding of branches

	public static bool ParseBranchKinds(StringView text, out BranchKinds kinds)
	{
		kinds = .None;
		for (let kind in text.Split('+'))
		{
			switch (kind)
			{
			case "":
			case "fused": kinds |= .Fused;
			case "jcc": kinds |= .Jcc;
			case "jmp": kinds |= .Jmp;
			case "call": kinds |= .Call;
			case "ret": kinds |= .Ret;
			case "indirect": kinds |= .Indirect;
			default: return false;
			}
		}
		return true;
	}

	public override bool AllowsAutoPadding => (mBoundary != 1) && (mBranchKinds != .None);
	public override bool AllowsEnhancedRelaxation => AllowsAutoPadding && (sMaxPrefixSize != 0) && sPadsForBranchAlign;
	public override bool WatchesInstructions => sPadsForAlign;

	bool Pads(BranchKinds kind) => (mBranchKinds & kind) != .None;

	static bool IsPrefix(int opcode) => X86II.IsPrefix(X86MCTargetDesc.InstrInfo.Get(opcode).mTSFlags);

	static bool IsRIPRelative(MCInst inst)
	{
		let desc = X86MCTargetDesc.InstrInfo.Get(inst.mOpcode);
		let memOperand = X86II.GetMemoryOperandNo(desc.mTSFlags);
		return (memOperand >= 0) && (inst[memOperand + X86II.GetOperandBias(desc) + X86.AddrBaseReg].Reg == X86.RIP);
	}

	/// Instructions with addresses relative to RIP do not fuse.
	static bool CanStartFusion(MCInst inst) => (X86MacroFusion.Classify(inst.mOpcode) != .Invalid) && !IsRIPRelative(inst);

	static bool AreFused(MCInst first, MCInst branch)
	{
		if (!X86MCTargetDesc.InstrInfo.Get(branch.mOpcode).IsConditionalBranch || !CanStartFusion(first))
			return false;
		let condition = (branch.mOpcode == X86.JCC_1) ? (int)branch[branch.NumOperands - 1].Imm : X86.COND_INVALID;
		return X86MacroFusion.AreFused(X86MacroFusion.Classify(first.mOpcode), condition);
	}

	/// The prefix without effect that padding puts before inst: the segment override it has, or that for CS.
	static uint8 GetPaddingPrefix(MCInst inst)
	{
		let desc = X86MCTargetDesc.InstrInfo.Get(inst.mOpcode);
		let memOperand = X86II.GetMemoryOperandNo(desc.mTSFlags);
		MCRegister segment = 0;
		if (memOperand >= 0)
			segment = inst[memOperand + X86II.GetOperandBias(desc) + X86.AddrSegmentReg].Reg;
		switch (desc.mTSFlags & X86II.FormMask)
		{
		case X86II.RawFrmDstSrc:
			if (inst[2].Reg != X86.DS)
				segment = inst[2].Reg;
		case X86II.RawFrmSrc:
			if (inst[1].Reg != X86.DS)
				segment = inst[1].Reg;
		case X86II.RawFrmMemOffs:
			segment = inst[1].Reg;
		}
		if (segment != 0)
			return X86.GetSegmentOverridePrefixForReg(segment);
		if (inst.mMode == X86Mode.Is64Bit)
			return X86.GetSegmentOverridePrefixForReg(X86.CS);
		if (memOperand >= 0)
		{
			let baseReg = inst[memOperand + X86II.GetOperandBias(desc) + X86.AddrBaseReg].Reg;
			if ((baseReg == X86.ESP) || (baseReg == X86.EBP))
				return X86.GetSegmentOverridePrefixForReg(X86.SS);
		}
		return X86.GetSegmentOverridePrefixForReg(X86.DS);
	}

	/// The linker may rewrite such instructions.
	static bool HasSpecifier(MCInst inst)
	{
		for (int i < inst.NumOperands)
		{
			if (!inst[i].IsExpr)
				continue;
			if (let symbol = inst[i].Expr as MCSymbolRefExpr)
			{
				if (symbol.mSpecifier != 0)
					return true;
			}
		}
		return false;
	}

	/// Whether interrupts stay off for one more instruction behind it, at least for some operands.
	static bool MayDelayInterrupts(int opcode)
	{
		switch (opcode)
		{
		case X86.POPSS16, X86.POPSS32, X86.STI, X86.MOV16sr, X86.MOV32sr, X86.MOV64sr, X86.MOV16sm: return true;
		default: return false;
		}
	}

	/// Whether prefixes and no-ops before inst change nothing.
	bool CanPad(MCInst inst, MCObjectStreamer streamer)
	{
		if (HasSpecifier(inst) || MayDelayInterrupts(mPrevOpcode) || IsPrefix(mPrevOpcode) || IsPrefix(inst.mOpcode))
			return false;
		// Behind data it is not clear where an instruction starts.
		let fragment = streamer.CurrentFragment;
		return (fragment.mFixedSize == 0) || ((fragment == mPrevFragment) && (fragment.mFixedSize == mPrevEnd));
	}

	/// Branches only need to be aligned in 32-bit or 64-bit mode.
	bool CanPadBranches(MCObjectStreamer streamer) => (streamer.mMode != X86Mode.Is16Bit) && streamer.mAllowsAutoPadding && streamer.mCurrentSection.IsText;

	bool NeedsAlignment(MCInst inst)
	{
		let desc = X86MCTargetDesc.InstrInfo.Get(inst.mOpcode);
		return (desc.IsConditionalBranch && Pads(.Jcc)) || (desc.IsUnconditionalBranch && Pads(.Jmp)) ||
			(desc.IsCall && Pads(.Call)) || (desc.IsReturn && Pads(.Ret)) ||
			(desc.IsIndirectBranch && Pads(.Indirect));
	}

	public override void EmitInstructionBegin(MCObjectStreamer streamer, MCInst inst)
	{
		let canPad = CanPad(inst, streamer);
		if (canPad)
			streamer.CurrentFragment.mAllowsAutoPadding = true;
		if (!CanPadBranches(streamer))
			return;
		if (!AreFused(mPrevInst, inst))
			mPending = null;
		// The padding before the first of two fused instructions is for both.
		if (!canPad || (mPending != null))
			return;
		if (NeedsAlignment(inst) || (Pads(.Fused) && CanStartFusion(inst)))
			mPending = streamer.AddBoundaryAlign(mBoundary);
	}

	public override void EmitInstructionEnd(MCObjectStreamer streamer, MCInst inst)
	{
		let fragment = streamer.CurrentFragment;
		mPrevOpcode = inst.mOpcode;
		mPrevFragment = fragment;
		mPrevEnd = fragment.mFixedSize;
		if (!CanPadBranches(streamer))
			return;
		mPrevInst.CopyFrom(inst);
		if (!NeedsAlignment(inst) || (mPending == null))
			return;
		mPending.mLastAligned = fragment;
		mPending = null;
		// The size of the instructions must stay known.
		streamer.NewFragment();
		streamer.mCurrentSection.EnsureMinAlignment(mBoundary);
	}

	bool PadWithPrefixes(MCFragment fragment, X86MCCodeEmitter emitter, ref int rest)
	{
		// Moving an instruction that is not in its longest form could require a longer form.
		if (!fragment.mAllowsAutoPadding || MayNeedRelaxation(fragment.mInst))
			return false;
		let prefixes = scope List<uint8>();
		emitter.GetPrefixes(fragment.mInst, prefixes);
		let count = Math.Min(Math.Min(15 - (int)fragment.mTailSize, rest), sMaxPrefixSize - prefixes.Count);
		if (count <= 0)
			return false;
		fragment.PadTail(count, GetPaddingPrefix(fragment.mInst));
		rest -= count;
		return true;
	}

	bool PadWithRelaxation(MCFragment fragment, X86MCCodeEmitter emitter, ref int rest)
	{
		if (!MayNeedRelaxation(fragment.mInst))
			return false;
		let relaxed = scope MCInst()..CopyFrom(fragment.mInst);
		RelaxInstruction(relaxed);
		let bytes = scope List<uint8>();
		let fixups = scope List<MCFixup>();
		emitter.EncodeInstruction(relaxed, bytes, fixups);
		let growth = bytes.Count - fragment.mTailSize;
		if (growth > rest)
			return false;
		fragment.mInst.CopyFrom(relaxed);
		fragment.SetTail(bytes, fixups);
		rest -= growth;
		return true;
	}

	/// Replaces no-ops by longer forms of the instructions before them.
	public override bool FinishLayout(MCAssembler assembler)
	{
		if (!sPadsForAlign && (!sPadsForBranchAlign || !AllowsAutoPadding))
			return false;
		let emitter = (X86MCCodeEmitter)assembler.mEmitter;
		// Code between two labels keeps its size if there is no padding in it.
		let labelled = scope HashSet<MCFragment>();
		for (let symbol in assembler.mSymbols)
		{
			if (symbol.Fragment != null)
				labelled.Add(symbol.Fragment);
		}
		var changed = false;
		let candidates = scope List<MCFragment>();
		for (let section in assembler.mSections)
		{
			if (!section.IsText)
				continue;
			candidates.Clear();
			for (var fragment = section.mFirst; fragment != null; fragment = fragment.mNext)
			{
				if (labelled.Contains(fragment))
					candidates.Clear();
				if (fragment.mKind == .Data)
					continue;
				if (fragment.mKind == .Relaxable)
				{
					candidates.Add(fragment);
					continue;
				}
				if (!((fragment.mKind == .Align) && sPadsForAlign) && !((fragment.mKind == .BoundaryAlign) && sPadsForBranchAlign))
				{
					candidates.Clear();
					continue;
				}
				var rest = (int)fragment.mPadding;
				while (!candidates.IsEmpty && (rest != 0))
				{
					let candidate = candidates.PopBack();
					if (PadWithRelaxation(candidate, emitter, ref rest))
						changed = true;
					if ((rest != 0) && PadWithPrefixes(candidate, emitter, ref rest))
						changed = true;
					// Its distance to what is before it must not grow.
					if (MayNeedRelaxation(candidate.mInst))
						break;
				}
				candidates.Clear();
				if (fragment.mKind != .BoundaryAlign)
					continue;
				fragment.mPadding = (.)rest;
				changed = true;
				// Keep what is aligned now as it is.
				if (fragment.mLastAligned != null)
				{
					let last = fragment.mLastAligned;
					while (fragment != last)
						fragment = fragment.mNext;
				}
			}
		}
		return changed;
	}
}
