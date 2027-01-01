// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/MCTargetDesc/X86MCTargetDesc.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.MC;
using BeefLLVM.TargetParser;

namespace BeefLLVM.Target;

/// The entry points of the machine code layer for ELF targets.
static class X86MCTargetDesc
{
	const String cRegisters = Compiler.ReadText("data/x86-registers.txt");
	const String cTargetRegisters = Compiler.ReadText("data/x86-target-registers.txt");
	const String cInstructions = Compiler.ReadText("data/x86-instructions.txt");
	const String cOperands = Compiler.ReadText("data/x86-operands.txt");
	const String cAsm = Compiler.ReadText("data/x86-asm.txt");
	const String cNames = Compiler.ReadText("data/x86-instruction-names.txt");

	static X86RegisterInfo[3] sRegisterInfos ~ { for (let info in _) delete info; };
	static MCInstrInfo sInstrInfo ~ delete _;
	static X86MCAsmInfo[3] sAsmInfos ~ { for (let info in _) delete info; };
	static X86MCAsmInfo[3] sIntelAsmInfos ~ { for (let info in _) delete info; };

	/// Registers and register classes, numbered by X86.RAX and X86RegClass.GR64. Created on first use, like the other tables.
	public static X86RegisterInfo GetRegisterInfo(X86Width width) => sRegisterInfos[(.)width] ??
		(sRegisterInfos[(.)width] = new .(cRegisters, cTargetRegisters, width));
	/// For questions about classes and names, which do not depend on the target.
	public static X86RegisterInfo RegisterInfo => GetRegisterInfo(.LP64);

	public static X86Width GetWidth(StringView triple)
	{
		if (triple.IsEmpty || triple.StartsWith("x86_64") || triple.StartsWith("amd64"))
			return triple.EndsWith("x32") ? .ILP32 : .LP64;
		return .I386;
	}
	/// Instructions, numbered by X86.ADD64rr.
	public static MCInstrInfo InstrInfo => sInstrInfo ?? (sInstrInfo = new .(cInstructions, cOperands, cAsm, cNames));
	/// isIntel is for source and output in Intel syntax.
	public static MCAsmInfo GetAsmInfo(X86Width width, bool isIntel)
	{
		if (isIntel)
			return sIntelAsmInfos[(.)width] ?? (sIntelAsmInfos[(.)width] = new .(true, width));
		return sAsmInfos[(.)width] ?? (sAsmInfos[(.)width] = new .(false, width));
	}

	/// For COFF files: first the widths, then whether the tools are those of MinGW, then whether the syntax is that of Intel.
	static X86MCAsmInfo[12] sCOFFAsmInfos ~ { for (let info in _) delete info; };
	/// The one for the system of a triple.
	public static MCAsmInfo GetAsmInfo(StringView triple, bool isIntel)
	{
		let parsed = Triple(triple);
		let width = GetWidth(triple);
		if (!parsed.IsOSBinFormatCOFF)
			return GetAsmInfo(width, isIntel);
		let isGNU = parsed.IsCygMing || parsed.IsWindowsItanium;
		var info = ref sCOFFAsmInfos[(int)width * 4 + (isGNU ? 2 : 0) + (isIntel ? 1 : 0)];
		if (info == null)
			info = new .(isIntel, width, isGNU);
		return info;
	}

	/// The context for the files of a target.
	public static MCContext CreateContext(bool isIntel, StringView triple)
	{
		let width = GetWidth(triple);
		return new .(GetAsmInfo(triple, isIntel), GetRegisterInfo(width))
			{ mDefaultMode = width.Is64Bit ? X86Mode.Is64Bit : X86Mode.Is32Bit, mUnwindType = width.Is64Bit ? ELF.SHT_X86_64_UNWIND : ELF.SHT_PROGBITS };
	}

	/// isIntel chooses the syntax of assembly, unless a directive changes it.
	public static MCContext CreateContext(bool isIntel = false, X86Width width = .LP64) => new .(GetAsmInfo(width, isIntel), GetRegisterInfo(width))
		{ mDefaultMode = width.Is64Bit ? X86Mode.Is64Bit : X86Mode.Is32Bit, mUnwindType = width.Is64Bit ? ELF.SHT_X86_64_UNWIND : ELF.SHT_PROGBITS };
	/// asmInfo is for expressions in the operands, null for the usual one.
	public static MCInstPrinter CreateInstPrinter(bool isIntel = false, MCAsmInfo asmInfo = null) => isIntel ?
		new X86IntelInstPrinter(asmInfo ?? GetAsmInfo(.LP64, true), InstrInfo, RegisterInfo) : new X86ATTInstPrinter(asmInfo ?? GetAsmInfo(.LP64, false), InstrInfo, RegisterInfo);
	public static MCCodeEmitter CreateCodeEmitter(MCContext context) => new X86MCCodeEmitter(InstrInfo, context);

	public static MCAsmBackend CreateAsmBackend(MCContext context, int maxNopSize = X86AsmBackend.cDefaultMaxNopSize) => new X86AsmBackend(context, maxNopSize);

	/// A streamer that appends assembly text to output. isVerbose adds comments that explain it, and showsEncoding the bytes of instructions.
	/// variant is the syntax of instructions, 0 for that of AT&T, 1 for that of Intel, or -1 for that of the context.
	public static MCStreamer CreateAsmStreamer(MCContext context, String output, bool isVerbose = false, bool showsEncoding = false, int variant = -1)
	{
		let printer = CreateInstPrinter(((variant < 0) ? context.mAsmInfo.mAssemblerDialect : variant) == 1, context.mAsmInfo);
		let streamer = new MCAsmStreamer(context, printer, output, isVerbose);
		streamer.mTargetStreamer = new X86WinCOFFAsmTargetStreamer(streamer, output, printer);
		streamer.mAllowsAutoPadding = scope X86AsmBackend(context).AllowsAutoPadding;
		if (showsEncoding)
			streamer.ShowEncoding(CreateCodeEmitter(context), CreateAsmBackend(context));
		return streamer;
	}

	/// A streamer that appends an object to output in Finish. Padding in code consists of instructions of up to maxNopSize bytes. The triple matters for COFF.
	public static MCStreamer CreateObjectStreamer(MCContext context, List<uint8> output, int maxNopSize = X86AsmBackend.cDefaultMaxNopSize, StringView triple = "")
	{
		let width = ((X86RegisterInfo)context.mRegisterInfo).mWidth;
		let writer = context.IsCOFF ? (MCObjectWriter)new X86WinCOFFObjectWriter(context, output, width.Is64Bit) : new X86ELFObjectWriter(context, output, width);
		let assembler = new MCAssembler(context, CreateAsmBackend(context, maxNopSize), CreateCodeEmitter(context), writer);
		if (context.IsCOFF)
		{
			let coff = new MCWinCOFFStreamer(assembler, Triple(triple).IsWindowsMSVC, !width.Is64Bit, X86.S_COFF_IMGREL);
			coff.mTargetStreamer = new X86WinCOFFTargetStreamer(coff);
			return coff;
		}
		let streamer = new MCObjectStreamer(assembler);
		streamer.mTargetStreamer = new X86TargetStreamer(streamer);
		return streamer;
	}

	/// What CodeView calls a register.
	public static uint16 GetCodeViewRegNum(MCRegister register)
	{
		for (let entry in ref X86CodeViewRegisters.sNumbers)
		{
			if (entry.register == register)
				return entry.number;
		}
		Runtime.FatalError(scope $"unknown codeview register {RegisterInfo.GetName(register)}");
	}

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
