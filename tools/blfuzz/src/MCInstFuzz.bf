// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using System.Collections;
using BeefLLVM.MC;
using BeefLLVM.Target;

namespace blfuzz;

/// Random operands for every instruction 64-bit code can contain.
class MCInstFuzz
{
	const int64[?] cImm8 = .(0, 1, -1, 2, 42, 126, 127, -127, -128);
	const int64[?] cImmU8 = .(0, 1, 2, 3, 8, 127, 128, 254, 255);
	const int64[?] cImm16 = .(0, 1, -1, 127, 128, -128, -129, 255, 256, 32767, -32768);
	const int64[?] cImm32 = .(0, 1, -1, 127, 128, -128, -129, 255, 256, 32767, 32768, 65536, int32.MaxValue, int32.MinValue);
	const int64[?] cImm64 = .(0, 1, -1, 127, 128, -128, -129, int32.MaxValue, (int64)int32.MaxValue + 1, int32.MinValue,
		(int64)int32.MinValue - 1, uint32.MaxValue, (int64)uint32.MaxValue + 1, int64.MaxValue, int64.MinValue);
	/// Multiples of vector sizes and their neighbors matter for compressed displacements.
	const int64[?] cDisplacements = .(0, 0, 1, -1, 4, 8, 16, 32, 64, 127, 128, -128, -129, 129, 256, 508, 512, 1016, 1024, 2032, 2048, 4064, 4096,
		8128, 8129, 8192, -8192, -8256, -1024, int32.MaxValue, int32.MinValue);

	/// Instructions that the lowering to machine code replaces although they are not marked as pseudo instructions.
	const uint16[?] cReplaced = .(X86.EH_RETURN, X86.EH_RETURN64);

	Random mRand;
	MCContext mContext = X86MCTargetDesc.CreateContext() ~ delete _;
	MCInstPrinter mPrinter = X86MCTargetDesc.CreateInstPrinter() ~ delete _;
	MCCodeEmitter mEmitter ~ delete _;
	MCInstrInfo mInstrInfo = X86MCTargetDesc.InstrInfo;
	MCRegisterInfo mRegisterInfo = X86MCTargetDesc.RegisterInfo;

	this(Random rand)
	{
		mRand = rand;
		mEmitter = X86MCTargetDesc.CreateCodeEmitter(mContext);
	}

	int64 Pick(Span<int64> values) => values[mRand.Next((int32)values.Length)];

	/// A register of the class, unless the instruction could not encode any of the ones tried.
	MCRegister PickRegister(int classID, bool allowExtended)
	{
		let registers = mRegisterInfo.GetRegClass(classID).mRegisters;
		while (true)
		{
			// The first ones often have special encodings.
			let register = registers[mRand.Next((int32)((mRand.Next(4) == 0) ? Math.Min(registers.Length, 8) : registers.Length))];
			if (!allowExtended && X86.IsApxExtendedReg(register))
				continue;
			if ((register == X86.RIP) || (register == X86.EIP) || (register == X86.IP) || (register == X86.EIZ) || (register == X86.RIZ) ||
				(register == X86.SSP) || (register == X86.FPCW) || (register == X86.FPSW) || (register == X86.MXCSR))
				continue;
			return register;
		}
	}

	MCExpr PickSymbol(uint16 specifier = X86.S_None)
	{
		let symbol = MCSymbolRefExpr.Create(mContext.GetOrCreateSymbol((mRand.Next(2) == 0) ? "foo" : "bar"), mContext, specifier);
		if (mRand.Next(3) != 0)
			return symbol;
		return MCBinaryExpr.CreateAdd(symbol, MCConstantExpr.Create(mRand.Next(-300, 300), mContext), mContext);
	}

	MCRegister PickSegment() => (mRand.Next(5) == 0) ? ((mRand.Next(2) == 0) ? X86.FS : X86.GS) : X86.NoRegister;

	void AddMemory(MCInst inst, MCInstrDesc desc, int first, bool allowExtended)
	{
		let kind = mInstrInfo.GetOperandKindName(desc.mOperands[first]);
		let baseClass = desc.mOperands[first + X86.AddrBaseReg].mRegClass;
		let indexClass = desc.mOperands[first + X86.AddrIndexReg].mRegClass;
		let isVector = kind.StartsWith("v");
		let isNarrow = (kind == "i512mem_GR32") || (kind == "lea64_32mem") && (mRand.Next(2) == 0) || !isVector && !kind.StartsWith("lea") &&
			!kind.StartsWith("i512mem_") && ((desc.mTSFlags & X86II.AdSizeMask) != X86II.AdSize64) && (mRand.Next(8) == 0);

		MCRegister Narrow(MCRegister register) => isNarrow ? mRegisterInfo.GetSubReg(register, X86.sub_32bit) : register;

		var baseReg = X86.NoRegister;
		var indexReg = X86.NoRegister;
		var scale = 1;
		let shape = mRand.Next(8);
		let canBeRipRelative = !isVector && (kind != "sibmem");
		if (canBeRipRelative && (shape == 0))
			baseReg = isNarrow ? X86.EIP : X86.RIP;
		else
		{
			if (shape != 1)
				baseReg = Narrow(PickRegister(baseClass, allowExtended));
			if (isVector || (shape >= 5) || (shape == 1) && (mRand.Next(2) == 0))
			{
				indexReg = PickRegister(indexClass, isVector || allowExtended);
				if (!isVector)
					indexReg = Narrow(indexReg);
				scale = 1 << mRand.Next(4);
			}
		}
		inst.AddReg(baseReg);
		inst.AddImm(scale);
		inst.AddReg(indexReg);
		if ((baseReg == X86.RIP) && (mRand.Next(3) == 0))
			inst.AddExpr(PickSymbol(X86.S_GOTPCREL));
		else if (mRand.Next(6) == 0)
			inst.AddExpr(PickSymbol());
		else
		{
			var displacements = cDisplacements;
			inst.AddImm(Pick(displacements));
		}
		inst.AddReg(kind.StartsWith("lea") ? X86.NoRegister : PickSegment());
	}

	bool AddImmediate(MCInst inst, StringView kind)
	{
		var values8 = cImm8;
		var valuesU8 = cImmU8;
		var values16 = cImm16;
		var values32 = cImm32;
		var values64 = cImm64;
		switch (kind)
		{
		case "i8imm", "i16i8imm", "i32i8imm", "i64i8imm": inst.AddImm(Pick(values8));
		case "u8imm", "i16u8imm", "i32u8imm", "i64u8imm": inst.AddImm(Pick(valuesU8));
		case "u4imm", "cflags", "ccode": inst.AddImm(mRand.Next(16));
		case "i32u6imm": inst.AddImm(mRand.Next(64));
		case "AVX512RC": inst.AddImm(mRand.Next(4));
		case "i16imm": inst.AddImm(Pick(values16));
		case "i32imm", "i64i32imm":
			if (mRand.Next(6) == 0)
				inst.AddExpr(PickSymbol());
			else
				inst.AddImm(Pick(values32));
		case "i64imm":
			if (mRand.Next(6) == 0)
				inst.AddExpr(PickSymbol());
			else
				inst.AddImm(Pick(values64));
		default: return false;
		}
		return true;
	}

	/// Fails if the operands contradict each other.
	bool TryFill(MCInst inst, MCInstrDesc desc)
	{
		inst.Clear();
		let allowExtended = X86II.CanUseApxExtendedReg(desc);
		var highByte = false;
		var needsRex = ((desc.mTSFlags & X86II.EncodingMask) != 0) || ((desc.mTSFlags & X86II.REX_W) != 0) ||
			((desc.mTSFlags & X86II.OpMapMask) == X86II.T_MAP4);
		while (inst.NumOperands < desc.NumOperands)
		{
			let index = inst.NumOperands;
			let operand = desc.mOperands[index];
			let kind = mInstrInfo.GetOperandKindName(operand);
			if (operand.mTiedTo >= 0)
				inst.AddReg(inst[operand.mTiedTo].Reg);
			else if (kind.StartsWith("srcidx") || kind.StartsWith("dstidx"))
			{
				let isSource = kind.StartsWith("srcidx");
				let isNarrow = (desc.mTSFlags & X86II.AdSizeMask) == X86II.AdSize32;
				inst.AddReg(isSource ? (isNarrow ? X86.ESI : X86.RSI) : (isNarrow ? X86.EDI : X86.RDI));
				if (isSource)
					inst.AddReg(PickSegment());
			}
			else if (kind.StartsWith("offset"))
			{
				var values = cImm64;
				let value = Pick(values);
				if (mRand.Next(6) == 0)
					inst.AddExpr(PickSymbol());
				else
					inst.AddImm(kind.StartsWith("offset64") ? value : (int64)(uint32)value);
				inst.AddReg(PickSegment());
			}
			else if (kind.Contains("mem"))
				AddMemory(inst, desc, index, allowExtended);
			else if (operand.mRegClass >= 0)
			{
				let register = PickRegister(operand.mRegClass, allowExtended);
				highByte |= X86.IsHighByteReg(register);
				if (operand.mRegClass == X86RegClass.TILE)
				{
					for (int i < index)
						if (inst[i].IsReg && (inst[i].Reg == register))
							return false;
				}
				inst.AddReg(register);
			}
			else if (operand.mType == .PCRel)
				inst.AddExpr(PickSymbol());
			else if (!AddImmediate(inst, kind))
				Runtime.FatalError(scope $"{mInstrInfo.GetName(desc.mOpcode)}: unknown operand kind {kind}");
		}
		for (int i < inst.NumOperands)
		{
			if (inst[i].IsReg && ((mRegisterInfo.GetEncodingValue(inst[i].Reg) >= 8) || X86.IsX86_64NonExtLowByteReg(inst[i].Reg)))
				needsRex = true;
		}
		return !(highByte && needsRex);
	}

	static StringView GetFixupName(MCFixup fixup)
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
		default: Runtime.FatalError(scope $"unknown fixup kind {fixup.mKind}");
		}
	}

	/// Prints bytes and fixups like llvm-mc -show-encoding, without line breaks.
	void PrintEncoding(MCInst inst, String text)
	{
		let bytes = scope List<uint8>();
		let fixups = scope List<MCFixup>();
		mEmitter.EncodeInstruction(inst, bytes, fixups);
		text.Append('[');
		for (int i < bytes.Count)
		{
			if (i != 0)
				text.Append(',');
			var marker = '\0';
			for (int n < fixups.Count)
			{
				if ((i >= fixups[n].mOffset) && (i < fixups[n].mOffset + X86AsmBackend.GetFixupSize(fixups[n].mKind)))
					marker = (char8)('A' + n);
			}
			if (marker == '\0')
				text.AppendF("0x{:x2}", bytes[i]);
			else if (bytes[i] != 0)
				text.AppendF("0x{:x2}'{}'", bytes[i], marker);
			else
				text.Append(marker);
		}
		text.Append(']');
		for (int n < fixups.Count)
		{
			text.AppendF(" fixup {} - offset: {}, value: ", (char8)('A' + n), fixups[n].mOffset);
			fixups[n].mValue.Print(text, mContext.mAsmInfo);
			text.AppendF(", kind: {}", GetFixupName(fixups[n]));
		}
	}

	/// Appends count cases per instruction: name, assembly text and encoding, separated by '|'.
	public static void Run(Random rand, int count, String output)
	{
		let fuzz = scope MCInstFuzz(rand);
		for (int opcode < fuzz.mInstrInfo.NumOpcodes)
		{
			let desc = fuzz.mInstrInfo.Get(opcode);
			if (desc.IsPseudo || X86II.IsPseudo(desc.mTSFlags) || desc.Has(.PreISelOpcode) || desc.Has(.Not64Bit) ||
				((desc.mTSFlags & X86II.AdSizeMask) == X86II.AdSize16) || cReplaced.Contains((uint16)opcode))
				continue;
			for (int n < count)
			{
				let inst = scope MCInst(opcode);
				var tries = 0;
				while (!fuzz.TryFill(inst, desc))
				{
					if (++tries == 1000)
						Runtime.FatalError(scope $"no operands for {fuzz.mInstrInfo.GetName(opcode)}");
				}
				output.Append(fuzz.mInstrInfo.GetName(opcode), "|");
				fuzz.mPrinter.PrintInst(inst, output);
				output.Append('|');
				fuzz.PrintEncoding(inst, output);
				output.Append('\n');
			}
		}
	}
}
