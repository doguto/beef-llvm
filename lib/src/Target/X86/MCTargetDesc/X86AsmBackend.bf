// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/MCTargetDesc/X86AsmBackend.cpp
using System;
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

	/// By opcode the longer form, or 0.
	static uint16[] sRelaxedOpcodes ~ delete _;

	MCContext mContext;
	int mMaxNopSize;

	/// Pads code with instructions of up to maxNopSize bytes.
	public this(MCContext context, int maxNopSize = cDefaultMaxNopSize)
	{
		Runtime.Assert((maxNopSize >= 1) && (maxNopSize <= 15));
		mMaxNopSize = maxNopSize;
		mContext = context;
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
		default: Runtime.FatalError(scope $"unknown fixup kind {fixup.mKind}");
		}
	}

	public override int GetFixupSize(MCFixupKind kind)
	{
		switch (kind)
		{
		case FixupKind.FK_NONE: return 0;
		case FixupKind.FK_Data_1: return 1;
		case FixupKind.FK_Data_2: return 2;
		case FixupKind.FK_Data_8: return 8;
		case FixupKind.FK_Data_4, X86.reloc_riprel_4byte, X86.reloc_riprel_4byte_movq_load, X86.reloc_riprel_4byte_movq_load_rex2,
			X86.reloc_riprel_4byte_relax, X86.reloc_riprel_4byte_relax_rex, X86.reloc_riprel_4byte_relax_rex2,
			X86.reloc_riprel_4byte_relax_evex, X86.reloc_signed_4byte, X86.reloc_signed_4byte_relax, X86.reloc_global_offset_table,
			X86.reloc_branch_4byte_pcrel:
			return 4;
		default: Runtime.FatalError(scope $"unknown fixup kind {kind}");
		}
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
				mContext.ReportError(scope $"value of {(int64)value} is too large for field of {size} {(size == 1) ? "byte." : "bytes."}");
		}
		else if ((size < 8) && !MathExtras.IsIntN(size * 8 + 1, (.)value))
			mContext.ReportError(scope $"value of {(int64)value} is too large for field of {size} {(size == 1) ? "byte." : "bytes."}");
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
		instruction.mOpcode = sRelaxedOpcodes[instruction.mOpcode];
	}

	public override void WriteNopData(List<uint8> bytes, uint64 count, int maxNopSize)
	{
		var nops = cNops;
		var rest = (int)count;
		while (rest > 0)
		{
			let size = Math.Min(rest, (maxNopSize != 0) ? maxNopSize : mMaxNopSize);
			rest -= size;
			// The longest ones have additional operand size prefixes.
			let prefixes = Math.Max(size - cMaxNopSize, 0);
			for (int i < prefixes)
				bytes.Add(0x66);
			bytes.AddRange(Span<uint8>(&nops[size - prefixes - 1], size - prefixes));
		}
	}
}
