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

	/// Registers and register classes, numbered by X86.RAX and X86RegClass.GR64. Created on first use, like the other tables.
	public static X86RegisterInfo RegisterInfo => sRegisterInfo ?? (sRegisterInfo = new .(cRegisters, cTargetRegisters));
	/// Instructions, numbered by X86.ADD64rr.
	public static MCInstrInfo InstrInfo => sInstrInfo ?? (sInstrInfo = new .(cInstructions, cOperands, cAsm, cNames));
	public static MCAsmInfo AsmInfo => sAsmInfo ?? (sAsmInfo = new .());

	public static MCContext CreateContext() => new .(AsmInfo, RegisterInfo);
	public static MCInstPrinter CreateInstPrinter() => new X86ATTInstPrinter(AsmInfo, InstrInfo, RegisterInfo);
	public static MCCodeEmitter CreateCodeEmitter(MCContext context) => new X86MCCodeEmitter(InstrInfo, context);

	/// A streamer that appends assembly text to output.
	public static MCStreamer CreateAsmStreamer(MCContext context, String output, bool isVerbose = false) =>
		new MCAsmStreamer(context, CreateInstPrinter(), output, isVerbose);
	/// A streamer that appends an ELF object to output in Finish. Padding in code consists of instructions of up to maxNopSize bytes.
	public static MCStreamer CreateObjectStreamer(MCContext context, List<uint8> output, int maxNopSize = X86AsmBackend.cDefaultMaxNopSize) =>
		new MCObjectStreamer(new MCAssembler(context, new X86AsmBackend(context, maxNopSize), CreateCodeEmitter(context), new X86ELFObjectWriter(context, output)));

	/// Assembles source in AT&T syntax. Errors go to the context of streamer; returns true if there were any.
	/// isInline is for source that is a part of a larger output.
	public static bool ParseAssembly(StringView sourceName, StringView source, MCStreamer streamer, bool isInline = false)
	{
		let target = scope X86AsmParser();
		return scope AsmParser(sourceName, source, streamer, target).Run(isInline);
	}

	/// Whether the instruction uses 32-bit addresses.
	public static bool NeedsAddressSizeOverride(MCInst inst, int memOperand, uint64 tsFlags)
	{
		if ((tsFlags & X86II.AdSizeMask) == X86II.AdSize16)
			Runtime.FatalError(scope $"{InstrInfo.GetName(inst.mOpcode)}: 16-bit addresses are not supported");
		if ((tsFlags & X86II.AdSizeMask) == X86II.AdSize32)
			return true;
		switch (tsFlags & X86II.FormMask)
		{
		case X86II.RawFrmDstSrc: return inst[1].Reg == X86.ESI;
		case X86II.RawFrmSrc: return inst[0].Reg == X86.ESI;
		case X86II.RawFrmDst: return inst[0].Reg == X86.EDI;
		}
		if (memOperand < 0)
			return false;
		let baseReg = inst[memOperand + X86.AddrBaseReg].Reg;
		let indexReg = inst[memOperand + X86.AddrIndexReg].Reg;
		if ((baseReg == X86.EIP) || (indexReg == X86.EIZ))
			return true;
		let gr16 = RegisterInfo.GetRegClass(X86RegClass.GR16);
		if (((baseReg != 0) && gr16.Contains(baseReg)) || ((indexReg != 0) && gr16.Contains(indexReg)))
			Runtime.FatalError(scope $"{InstrInfo.GetName(inst.mOpcode)}: 16-bit addresses are not supported");
		let gr32 = RegisterInfo.GetRegClass(X86RegClass.GR32);
		return ((baseReg != 0) && gr32.Contains(baseReg)) || ((indexReg != 0) && gr32.Contains(indexReg));
	}
}
