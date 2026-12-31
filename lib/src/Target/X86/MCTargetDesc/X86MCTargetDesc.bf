// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/MCTargetDesc/X86MCTargetDesc.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// The entry points of the machine code layer for x86-64 ELF targets.
static class X86MCTargetDesc
{
	const String cRegisters = Compiler.ReadText("data/x86-registers.txt");
	const String cTargetRegisters = Compiler.ReadText("data/x86-target-registers.txt");
	const String cInstructions = Compiler.ReadText("data/x86-instructions.txt");
	const String cOperands = Compiler.ReadText("data/x86-operands.txt");
	const String cAsm = Compiler.ReadText("data/x86-asm.txt");
	const String cNames = Compiler.ReadText("data/x86-instruction-names.txt");

	static X86RegisterInfo sRegisterInfo ~ delete _;
	static MCInstrInfo sInstrInfo ~ delete _;
	static X86ELFMCAsmInfo sAsmInfo ~ delete _;
	static X86ELFMCAsmInfo sIntelAsmInfo ~ delete _;

	/// Registers and register classes, numbered by X86.RAX and X86RegClass.GR64. Created on first use, like the other tables.
	public static X86RegisterInfo RegisterInfo => sRegisterInfo ?? (sRegisterInfo = new .(cRegisters, cTargetRegisters));
	/// Instructions, numbered by X86.ADD64rr.
	public static MCInstrInfo InstrInfo => sInstrInfo ?? (sInstrInfo = new .(cInstructions, cOperands, cAsm, cNames));
	public static MCAsmInfo AsmInfo => sAsmInfo ?? (sAsmInfo = new .());

	/// For source and output in Intel syntax.
	public static MCAsmInfo IntelAsmInfo => sIntelAsmInfo ?? (sIntelAsmInfo = new .(true));

	/// isIntel chooses the syntax of assembly, unless a directive changes it.
	public static MCContext CreateContext(bool isIntel = false) => new .(isIntel ? IntelAsmInfo : AsmInfo, RegisterInfo);
	/// asmInfo is for expressions in the operands, null for the usual one.
	public static MCInstPrinter CreateInstPrinter(bool isIntel = false, MCAsmInfo asmInfo = null) => isIntel ?
		new X86IntelInstPrinter(asmInfo ?? IntelAsmInfo, InstrInfo, RegisterInfo) : new X86ATTInstPrinter(asmInfo ?? AsmInfo, InstrInfo, RegisterInfo);
	public static MCCodeEmitter CreateCodeEmitter(MCContext context) => new X86MCCodeEmitter(InstrInfo, context);

	public static MCAsmBackend CreateAsmBackend(MCContext context, int maxNopSize = X86AsmBackend.cDefaultMaxNopSize) => new X86AsmBackend(context, maxNopSize);

	/// A streamer that appends assembly text to output. isVerbose adds comments that explain it, and showsEncoding the bytes of instructions.
	/// variant is the syntax of instructions, 0 for that of AT&T, 1 for that of Intel, or -1 for that of the context.
	public static MCStreamer CreateAsmStreamer(MCContext context, String output, bool isVerbose = false, bool showsEncoding = false, int variant = -1)
	{
		let printer = CreateInstPrinter(((variant < 0) ? context.mAsmInfo.mAssemblerDialect : variant) == 1, context.mAsmInfo);
		let streamer = new MCAsmStreamer(context, printer, output, isVerbose);
		streamer.mAllowsAutoPadding = scope X86AsmBackend(context).AllowsAutoPadding;
		if (showsEncoding)
			streamer.ShowEncoding(CreateCodeEmitter(context), CreateAsmBackend(context));
		return streamer;
	}

	/// A streamer that appends an ELF object to output in Finish. Padding in code consists of instructions of up to maxNopSize bytes.
	public static MCStreamer CreateObjectStreamer(MCContext context, List<uint8> output, int maxNopSize = X86AsmBackend.cDefaultMaxNopSize) =>
		new MCObjectStreamer(new MCAssembler(context, CreateAsmBackend(context, maxNopSize), CreateCodeEmitter(context), new X86ELFObjectWriter(context, output)));

	/// Assembles source in the syntax of the context. Errors go to the context of streamer; returns true if there were any.
	public static bool ParseAssembly(StringView sourceName, StringView source, MCStreamer streamer)
	{
		let parser = scope AsmParser(sourceName, source, streamer, scope X86AsmParser(streamer.mContext.mAsmInfo.mAssemblerDialect == 1));
		parser.mLexer.mLexMasmIntegers = streamer.mContext.mHasMasmIntegers;
		return parser.Run();
	}

	/// Assembles source that is a part of a larger output.
	public static bool ParseInlineAssembly(StringView source, MCStreamer streamer, bool isIntel)
	{
		let parser = scope AsmParser("<inline asm>", source, streamer, scope X86AsmParser(isIntel));
		// Numbers such as 10h and 101b.
		parser.mLexer.mLexMasmIntegers = isIntel;
		let mode = streamer.mMode;
		defer { streamer.mMode = mode; }
		return parser.Run(true);
	}

	static bool HasAddressRegIn(MCInst inst, int memOperand, int regClass)
	{
		let registers = RegisterInfo.GetRegClass(regClass);
		let baseReg = inst[memOperand + X86.AddrBaseReg].Reg;
		let indexReg = inst[memOperand + X86.AddrIndexReg].Reg;
		return ((baseReg != 0) && registers.Contains(baseReg)) || ((indexReg != 0) && registers.Contains(indexReg));
	}

	public static bool Is16BitMemOperand(MCInst inst, int memOperand) =>
		((inst.mMode == X86Mode.Is16Bit) && (inst[memOperand + X86.AddrBaseReg].Reg == 0) && (inst[memOperand + X86.AddrIndexReg].Reg == 0)) ||
		HasAddressRegIn(inst, memOperand, X86RegClass.GR16);

	/// Whether the instruction uses addresses of another size than the usual one of its mode.
	public static bool NeedsAddressSizeOverride(MCInst inst, int memOperand, uint64 tsFlags)
	{
		let is32Bit = inst.mMode == X86Mode.Is32Bit;
		if ((tsFlags & X86II.AdSizeMask) == (is32Bit ? X86II.AdSize16 : X86II.AdSize32))
			return true;
		if (!is32Bit && (inst.mMode == X86Mode.Is64Bit) && ((tsFlags & X86II.AdSizeMask) == X86II.AdSize16))
			Runtime.FatalError(scope $"{InstrInfo.GetName(inst.mOpcode)}: 16-bit addresses are not available in 64-bit mode");
		switch (tsFlags & X86II.FormMask)
		{
		case X86II.RawFrmDstSrc: return inst[1].Reg == (is32Bit ? X86.SI : X86.ESI);
		case X86II.RawFrmSrc: return inst[0].Reg == (is32Bit ? X86.SI : X86.ESI);
		case X86II.RawFrmDst: return inst[0].Reg == (is32Bit ? X86.DI : X86.EDI);
		}
		if (memOperand < 0)
			return false;
		if (is32Bit)
			return Is16BitMemOperand(inst, memOperand);
		if (inst.mMode == X86Mode.Is16Bit)
			return !Is16BitMemOperand(inst, memOperand);
		if ((inst[memOperand + X86.AddrBaseReg].Reg == X86.EIP) || (inst[memOperand + X86.AddrIndexReg].Reg == X86.EIZ))
			return true;
		if (Is16BitMemOperand(inst, memOperand))
			Runtime.FatalError(scope $"{InstrInfo.GetName(inst.mOpcode)}: 16-bit addresses are not available in 64-bit mode");
		return HasAddressRegIn(inst, memOperand, X86RegClass.GR32);
	}
}
