// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/X86RecognizableInstr.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The kinds of x86 instructions. From MRM_C0 on, the ModR/M byte is part of the opcode.
enum X86Form
{
	Pseudo = 0,
	RawFrm = 1,
	AddRegFrm = 2,
	RawFrmMemOffs = 3,
	RawFrmSrc = 4,
	RawFrmDst = 5,
	RawFrmDstSrc = 6,
	RawFrmImm8 = 7,
	RawFrmImm16 = 8,
	AddCCFrm = 9,
	PrefixByte = 10,
	MRMDestRegCC = 18,
	MRMDestMemCC = 19,
	MRMDestMem4VOp3CC = 20,
	MRMr0 = 21,
	MRMSrcMemFSIB = 22,
	MRMDestMemFSIB = 23,
	MRMDestMem = 24,
	MRMSrcMem = 25,
	MRMSrcMem4VOp3 = 26,
	MRMSrcMemOp4 = 27,
	MRMSrcMemCC = 28,
	MRMXmCC = 30,
	MRMXm = 31,
	MRM0m = 32,
	MRM7m = 39,
	MRMDestReg = 40,
	MRMSrcReg = 41,
	MRMSrcReg4VOp3 = 42,
	MRMSrcRegOp4 = 43,
	MRMSrcRegCC = 44,
	MRMXrCC = 46,
	MRMXr = 47,
	MRM0r = 48,
	MRM7r = 55,
	MRM0X = 56,
	MRM7X = 63,
	MRM_C0 = 64,
	MRM_FF = 127
}

/// How an x86 instruction is encoded.
class X86InstructionInfo
{
	public enum Prefix
	{
		None,
		PD,
		XS,
		XD,
		PS
	}

	public enum Encoding
	{
		Legacy,
		VEX,
		XOP,
		EVEX
	}

	public const int cMap4 = 8;

	public CodeGenInstruction mInstruction;
	public Prefix mPrefix;
	/// The map of opcodes: one, two and three bytes, XOP, 3DNow and MAP4 to MAP7.
	public int mMap;
	public uint8 mOpcode;
	public X86Form mForm;
	public Encoding mEncoding;
	/// The size of operands that needs a prefix in the other mode, or 0.
	public int mOpSize;
	/// The size of addresses, or 0.
	public int mAdSize;
	public bool mHasRexW;
	public bool mHasVex4V;
	public bool mIgnoresW;
	public bool mHasVexL;
	public bool mIgnoresVexL;
	public bool mHasEvexL2;
	public bool mHasEvexK;
	public bool mHasEvexKZ;
	public bool mHasEvexB;
	public bool mHasEvexU;
	public bool mHasEvexNF;
	/// Whether the bits of the length stand for rounding.
	public bool mEncodesRC;
	public bool mIsCodeGenOnly;
	public bool mIsAsmParserOnly;
	public bool mIsForceDisassemble;
	/// The scale of compressed displacements, or 0.
	public int mCD8Scale;
	public bool mHasRex2Prefix;
	/// Whether the instruction only has the EVEX encoding because it was promoted. Compilers use the other one.
	public bool mIsPromoted;

	public Record Def => mInstruction.mDef;

	public this(CodeGenInstruction instruction)
	{
		mInstruction = instruction;
		let def = instruction.mDef;
		int GetByte(StringView name)
		{
			if (def.GetBits(name).ToInt() case .Ok(let value))
			{
				if ((value >= 0) && (value < 256))
					return (.)value;
			}
			def.mRecords.mDiag.Fatal(def, scope $"'{def.Name}': field '{name}' is not a constant byte");
		}

		mPrefix = (.)GetByte("OpPrefixBits");
		mMap = GetByte("OpMapBits");
		mOpcode = (.)GetByte("Opcode");
		mForm = (.)GetByte("FormBits");
		mEncoding = (.)GetByte("OpEncBits");
		let opSize = GetByte("OpSizeBits"), adSize = GetByte("AdSizeBits");
		mOpSize = (opSize == 0) ? 0 : 8 << opSize;
		mAdSize = (adSize == 0) ? 0 : 8 << adSize;
		mHasRexW = def.GetBit("hasREX_W");
		mHasVex4V = def.GetBit("hasVEX_4V");
		mIgnoresW = def.GetBit("IgnoresW");
		mHasVexL = def.GetBit("hasVEX_L");
		mIgnoresVexL = def.GetBit("ignoresVEX_L");
		mHasEvexL2 = def.GetBit("hasEVEX_L2");
		mHasEvexK = def.GetBit("hasEVEX_K");
		mHasEvexKZ = def.GetBit("hasEVEX_Z");
		mHasEvexB = def.GetBit("hasEVEX_B");
		mHasEvexU = def.GetBit("hasEVEX_U");
		mHasEvexNF = def.GetBit("hasEVEX_NF");
		mIsCodeGenOnly = def.GetBit("isCodeGenOnly");
		mIsAsmParserOnly = def.GetBit("isAsmParserOnly");
		mIsForceDisassemble = def.GetBit("ForceDisassemble");
		mCD8Scale = GetByte("CD8_Scale");
		let explicitPrefix = GetByte("explicitOpPrefixBits");
		mHasRex2Prefix = explicitPrefix == 1;
		mIsPromoted = (explicitPrefix == 3) && (mMap == cMap4);
		mEncodesRC = mHasEvexB && ((mForm == .MRMDestReg) || (mForm == .MRMSrcReg));
	}

	/// Whether the disassembler can return the instruction.
	public bool IsDecodable => (mForm != .Pseudo) && (!mIsCodeGenOnly || mIsForceDisassemble) && !mIsAsmParserOnly;

	/// The part of the assembly before the operands in capital letters, with "CC" for a condition.
	public static void GetMnemonic(CodeGenInstruction instruction, int variant, String mnemonic)
	{
		CodeGenInstruction.FlattenAsmStringVariants(instruction.mAsmString, variant, mnemonic);
		let tab = mnemonic.IndexOf('\t');
		if (tab >= 0)
			mnemonic.RemoveToEnd(tab);
		let condition = mnemonic.IndexOf("${cond}");
		if (condition >= 0)
		{
			mnemonic.Remove(condition, 7);
			mnemonic.Insert(condition, "CC");
		}
		mnemonic.ToUpper();
	}

	public static bool IsRegister(Record operand) => operand.IsSubClassOf("RegisterClass") || operand.IsSubClassOf("RegisterOperand");
	public static bool IsMemory(Record operand) => operand.IsSubClassOf("Operand") && (operand.GetString("OperandType") == "OPERAND_MEMORY");
	public static bool IsImmediate(Record operand) => operand.IsSubClassOf("Operand") && (operand.GetString("OperandType") == "OPERAND_IMMEDIATE");

	public static int GetRegisterSize(Record operand) =>
		(operand.IsSubClassOf("RegisterClass") ? operand : operand.GetDef("RegClass")).GetInt("Alignment");

	public static int GetMemorySize(Record operand)
	{
		if (!operand.IsSubClassOf("X86MemOperand"))
			operand.mRecords.mDiag.Fatal(operand, scope $"the size of the memory operand '{operand.Name}' is not known");
		return operand.GetInt("Size");
	}

	/// Whether two operands are of the same size, or of the same type for immediates. True for operands of different kinds.
	public static bool AreCompatible(Record a, Record b)
	{
		if (IsRegister(a) && IsRegister(b))
			return GetRegisterSize(a) == GetRegisterSize(b);
		if (IsMemory(a) && IsMemory(b))
			return GetMemorySize(a) == GetMemorySize(b);
		if (IsImmediate(a) && IsImmediate(b))
			return a.GetDef("Type") == b.GetDef("Type");
		return true;
	}
}

/// Adds an instruction to the tables of the disassembler.
class X86RecognizableInstr : X86InstructionInfo
{
	/// Where the encoding has an operand.
	enum Place
	{
		Immediate,
		/// A register in the R/M field.
		RM,
		/// A register in the middle field of the ModR/M byte.
		Reg,
		Memory,
		Relocation,
		/// Part of the opcode.
		Opcode,
		Vvvv,
		WriteMask
	}

	X86DisassemblerTables mTables;
	int mNumber;
	X86InstructionSpecifier mSpecifier;
	bool mIs32Bit;
	bool mIs64Bit;
	/// The operand that each operand is the same as.
	int[X86InstructionSpecifier.cMaxOperands] mSameAs;
	/// The number of operands that the encoding has.
	int mEncodedCount;
	int mOperand;
	int mEncodedOperand;

	public static void AddTo(X86DisassemblerTables tables, CodeGenInstruction instruction, int number)
	{
		if (!instruction.mDef.IsSubClassOf("X86Inst"))
			return;
		let result = scope X86RecognizableInstr(tables, instruction, number);
		if (!result.IsDecodable)
			return;
		result.ReadOperands();
		result.AddOpcodes();
	}

	this(X86DisassemblerTables tables, CodeGenInstruction instruction, int number) : base(instruction)
	{
		mTables = tables;
		mNumber = number;
		mSpecifier = tables.GetSpecifier(number);
		for (let predicate in Def.GetListOfDefs("Predicates", .. scope .()))
		{
			mIs32Bit = predicate.Name.Contains("Not64Bit") || predicate.Name.Contains("In32Bit");
			mIs64Bit = !mIs32Bit && predicate.Name.Contains("In64Bit");
			if (mIs32Bit || mIs64Bit)
				break;
		}
	}

	[NoReturn]
	void Fail(StringView message) => Def.mRecords.mDiag.Fatal(Def, scope $"'{Def.Name}': {message}");

	X86Context GetContext()
	{
		if (mEncoding == .Legacy)
			return .() { mLegacy = GetLegacyContext() };
		var context = X86Context();
		context.mIsEvex = mEncoding == .EVEX;
		context.mIsVex = !context.mIsEvex;
		if (context.mIsEvex)
		{
			if (mHasVexL && mHasEvexL2)
				Fail("Don't support VEX.L if EVEX_L2 is enabled");
			if (mHasEvexNF && !(mEncodesRC && mHasEvexU))
			{
				context.mHasNF = true;
				context.mHasB = mHasEvexB;
				if (mPrefix == .PD)
					context.mPrefix = .OpSize;
				else
					context.mHasW = mHasRexW;
				return context;
			}
		}

		switch (mPrefix)
		{
		case .None: Fail("Instruction does not use a prefix");
		case .PD: context.mPrefix = .OpSize;
		case .XS: context.mPrefix = .XS;
		case .XD: context.mPrefix = .XD;
		case .PS:
		}
		context.mHasW = mHasRexW;
		if (context.mIsVex)
		{
			context.mLength = mHasVexL ? 1 : 0;
			return context;
		}
		if (!mEncodesRC)
			context.mLength = mHasVexL ? 1 : (mHasEvexL2 ? 2 : 0);
		context.mHasU = mEncodesRC && mHasEvexU;
		if (!context.mHasU && (context.mLength == 0) && !mHasRexW && (mPrefix != .PS) && (mAdSize == 32))
		{
			context.mHasAdSize = true;
			return context;
		}
		context.mMask = mHasEvexKZ ? .KZ : (mHasEvexK ? X86Context.Mask.K : .None);
		context.mHasB = mHasEvexB;
		return context;
	}

	X86Context.Legacy GetLegacyContext()
	{
		let hasOpSize = mOpSize == 16;
		if (mIs64Bit || mHasRexW || (mAdSize == 64))
		{
			if (mHasRexW && (hasOpSize || (mPrefix == .PD)))
				return ._64BIT_REXW_OPSIZE;
			if (mHasRexW && (mAdSize == 32))
				return ._64BIT_REXW_ADSIZE;
			if (hasOpSize && (mPrefix == .XD))
				return ._64BIT_XD_OPSIZE;
			if (hasOpSize && (mPrefix == .XS))
				return ._64BIT_XS_OPSIZE;
			if ((mAdSize == 32) && (hasOpSize || (mPrefix == .PD)))
				return ._64BIT_OPSIZE_ADSIZE;
			if (hasOpSize || (mPrefix == .PD))
				return ._64BIT_OPSIZE;
			if (mAdSize == 32)
				return ._64BIT_ADSIZE;
			if (mPrefix == .XS)
				return mHasRexW ? ._64BIT_REXW_XS : ._64BIT_XS;
			if (mPrefix == .XD)
				return mHasRexW ? ._64BIT_REXW_XD : ._64BIT_XD;
			if (mHasRex2Prefix)
				return mHasRexW ? ._64BIT_REX2_REXW : ._64BIT_REX2;
			return mHasRexW ? ._64BIT_REXW : ._64BIT;
		}
		let hasAdSize = mAdSize == 16;
		if (hasOpSize && (mPrefix == .XD))
			return ._XD_OPSIZE;
		if (hasOpSize && (mPrefix == .XS))
			return ._XS_OPSIZE;
		if (hasAdSize && (mPrefix == .XD))
			return ._XD_ADSIZE;
		if (hasAdSize && (mPrefix == .XS))
			return ._XS_ADSIZE;
		if (hasOpSize || (mPrefix == .PD))
			return hasAdSize ? ._OPSIZE_ADSIZE : ._OPSIZE;
		if (hasAdSize)
			return ._ADSIZE;
		return (mPrefix == .XD) ? ._XD : ((mPrefix == .XS) ? X86Context.Legacy._XS : .None);
	}

	/// Appends the encoding of an operand.
	void AppendEncoding(String strBuffer, StringView type, Place place)
	{
		String GetEncoding()
		{
			switch (place)
			{
			case .Immediate:
				switch (type)
				{
				case "i16imm": return (mOpSize == 16) ? "Iv" : "IW";
				case "i32imm": return "Iv";
				case "AVX512RC": return "IRC";
				case "i64i32imm": return "ID";
				case "ccode": return "CC";
				case "cflags": return "CF";
				case "i16i8imm", "i32i8imm", "i64i8imm", "i8imm", "u4imm", "u8imm", "i16u8imm", "i32u8imm", "i64u8imm":
					return "IB";
				// Some instructions have the number of a register in the immediate.
				case "FR32", "FR64", "FR128", "VR128", "VR256", "FR16X", "FR32X", "FR64X", "VR128X", "VR256X", "VR512", "TILE":
					return "IB";
				}
			case .RM:
				switch (type)
				{
				case "RST", "RSTi":
					return "FP";
				case "GR16", "GR16orGR32orGR64", "GR32", "GR32orGR64", "GR64", "GR8", "VR128", "VR128X", "FR128", "FR64", "FR32",
					"FR64X", "FR32X", "FR16X", "VR64", "VR256", "VR256X", "VR512", "VK1", "VK2", "VK4", "VK8", "VK16", "VK32", "VK64",
					"BNDR", "TILE", "TILEPair":
					return "RM";
				}
			case .Reg:
				switch (type)
				{
				case "GR16", "GR16orGR32orGR64", "GR32", "GR32orGR64", "GR64", "GR8", "VR128", "FR128", "FR64", "FR32", "VR64",
					"SEGMENT_REG", "DEBUG_REG", "CONTROL_REG", "VR256", "VR256X", "VR128X", "FR64X", "FR32X", "FR16X", "VR512",
					"VK1", "VK2", "VK4", "VK8", "VK16", "VK32", "VK64", "VK1Pair", "VK2Pair", "VK4Pair", "VK8Pair", "VK16Pair",
					"VK1WM", "VK2WM", "VK4WM", "VK8WM", "VK16WM", "VK32WM", "VK64WM", "BNDR", "TILE", "TILEPair":
					return "REG";
				}
			case .Vvvv:
				switch (type)
				{
				case "GR8", "GR16", "GR32", "GR64", "FR32", "FR128", "FR64", "VR128", "VR256", "FR16X", "FR32X", "FR64X", "VR128X",
					"VR256X", "VR512", "VK1", "VK2", "VK4", "VK8", "VK16", "VK32", "VK64", "TILE", "TILEPair":
					return "VVVV";
				}
			case .WriteMask:
				switch (type)
				{
				case "VK1WM", "VK2WM", "VK4WM", "VK8WM", "VK16WM", "VK32WM", "VK64WM":
					return "WRITEMASK";
				}
			case .Memory:
				switch (type)
				{
				case "i16mem", "i32mem", "i64mem", "i8mem", "shmem", "ssmem", "sdmem", "f128mem", "f256mem", "f512mem", "f64mem",
					"f32mem", "f16mem", "i128mem", "i256mem", "i512mem", "i512mem_GR16", "i512mem_GR32", "i512mem_GR64", "f80mem",
					"lea64_8mem", "lea64_16mem", "lea64_32mem", "lea64mem", "anymem", "opaquemem":
					return "RM";
				case "sibmem":
					return "SIB";
				case "vx32mem", "vx64mem", "vy32mem", "vy64mem", "vx32xmem", "vx64xmem", "vy32xmem", "vy64xmem", "vz32mem", "vz64mem":
					return "VSIB";
				}
			case .Relocation:
				switch (type)
				{
				case "i16imm": return (mOpSize == 16) ? "Iv" : "IW";
				case "i32imm": return "Iv";
				case "i64imm": return "IO";
				case "i16i8imm", "i32i8imm", "i64i8imm", "i8imm", "u8imm", "i16u8imm", "i32u8imm", "i64u8imm", "i8imm_brtarget", "brtarget8":
					return "IB";
				case "i16imm_brtarget", "brtarget16":
					return "IW";
				case "i64i32imm", "i64i32imm_brtarget", "i32imm_brtarget", "brtarget32":
					return "ID";
				case "offset16_8", "offset16_16", "offset16_32", "offset32_8", "offset32_16", "offset32_32", "offset32_64", "offset64_8",
					"offset64_16", "offset64_32", "offset64_64":
					return "Ia";
				case "srcidx8", "srcidx16", "srcidx32", "srcidx64":
					return "SI";
				case "dstidx8", "dstidx16", "dstidx32", "dstidx64":
					return "DI";
				}
			case .Opcode:
				switch (type)
				{
				case "GR16", "GR32": return "Rv";
				case "GR64": return "RO";
				case "GR8": return "RB";
				case "ccode": return "CC";
				}
			}
			Fail(scope $"no encoding for an operand of type '{type}' as {place}");
		}

		let encoding = GetEncoding();
		strBuffer.AppendF($"ENCODING_{encoding}");
		if ((mCD8Scale <= 1) || ((encoding != "RM") && (encoding != "VSIB") && (encoding != "SIB")))
			return;
		if ((encoding == "SIB") || (mCD8Scale > 64) || ((mCD8Scale & (mCD8Scale - 1)) != 0))
			Fail("Invalid CDisp scaling");
		strBuffer.AppendF($"_CD{mCD8Scale}");
	}

	String GetOperandType(StringView type)
	{
		switch (type)
		{
		case "GR16":
			return (mOpSize == 16) ? "TYPE_Rv" : "TYPE_R16";
		case "GR32":
			return ((mOpSize == 32) && !mHasRexW) ? "TYPE_Rv" : "TYPE_R32";
		case "GR16orGR32orGR64": return "TYPE_R16";
		case "GR32orGR64": return "TYPE_R32";
		case "GR64": return "TYPE_R64";
		case "GR8": return "TYPE_R8";
		case "i16mem", "i32mem", "i64mem", "i8mem", "f128mem", "f256mem", "f512mem", "f64mem", "sdmem", "f32mem", "f16mem", "ssmem", "shmem",
			"i128mem", "i256mem", "i512mem", "i512mem_GR16", "i512mem_GR32", "i512mem_GR64", "f80mem", "lea64_8mem", "lea64_16mem",
			"lea64_32mem", "lea64mem", "anymem", "opaquemem":
			return "TYPE_M";
		case "sibmem": return "TYPE_MSIB";
		case "i16imm", "i16i8imm", "i32imm", "i32i8imm", "i64i32imm", "i64i8imm", "i8imm", "ccode", "cflags", "AVX512RC", "i64imm":
			return "TYPE_IMM";
		case "u4imm", "u8imm", "i16u8imm", "i32u8imm", "i64u8imm":
			return "TYPE_UIMM8";
		case "i64i32imm_brtarget", "i8imm_brtarget", "i16imm_brtarget", "i32imm_brtarget", "brtarget32", "brtarget16", "brtarget8":
			return "TYPE_REL";
		case "VR128", "VR128X", "FR128", "FR64", "FR64X", "FR16X", "FR32", "FR32X":
			return "TYPE_XMM";
		case "VR256", "VR256X": return "TYPE_YMM";
		case "VR512": return "TYPE_ZMM";
		case "RST", "RSTi": return "TYPE_ST";
		case "VR64": return "TYPE_MM64";
		case "SEGMENT_REG": return "TYPE_SEGMENTREG";
		case "DEBUG_REG": return "TYPE_DEBUGREG";
		case "CONTROL_REG": return "TYPE_CONTROLREG";
		case "srcidx8", "srcidx16", "srcidx32", "srcidx64": return "TYPE_SRCIDX";
		case "dstidx8", "dstidx16", "dstidx32", "dstidx64": return "TYPE_DSTIDX";
		case "offset16_8", "offset16_16", "offset16_32", "offset32_8", "offset32_16", "offset32_32", "offset32_64", "offset64_8", "offset64_16",
			"offset64_32", "offset64_64":
			return "TYPE_MOFFS";
		case "VK1", "VK1WM", "VK2", "VK2WM", "VK4", "VK4WM", "VK8", "VK8WM", "VK16", "VK16WM", "VK32", "VK32WM", "VK64", "VK64WM":
			return "TYPE_VK";
		case "VK1Pair", "VK2Pair", "VK4Pair", "VK8Pair", "VK16Pair": return "TYPE_VK_PAIR";
		case "vx32mem", "vx64mem", "vx32xmem", "vx64xmem": return "TYPE_MVSIBX";
		case "vy32mem", "vy64mem", "vy32xmem", "vy64xmem": return "TYPE_MVSIBY";
		case "vz32mem", "vz64mem": return "TYPE_MVSIBZ";
		case "BNDR": return "TYPE_BNDR";
		case "TILE": return "TYPE_TMM";
		}
		Fail(scope $"unknown type of operand '{type}'");
	}

	/// Describes the next operand, if there is one.
	void AddOptional(Place place)
	{
		if (mEncodedOperand < mEncodedCount)
			Add(place);
	}

	/// Describes the next operand.
	void Add(Place place)
	{
		let operands = mInstruction.mOperands.mItems;
		while ((mOperand < operands.Count) && (mSameAs[mOperand] != mOperand))
		{
			mSpecifier.mEncodings[mOperand] = "ENCODING_DUP";
			mSpecifier.mTypes[mOperand] = (scope:: $"TYPE_DUP{mSameAs[mOperand]}").Intern();
			mOperand++;
		}
		if (mOperand >= operands.Count)
			Fail(scope $"an operand for {place} is missing");
		let type = operands[mOperand].mDef.Name;
		mSpecifier.mEncodings[mOperand] = AppendEncoding(.. scope .(), type, place).Intern();
		mSpecifier.mTypes[mOperand] = GetOperandType(type);
		mOperand++;
		mEncodedOperand++;
	}

	void ReadOperands()
	{
		mSpecifier.mName = Def.Name;
		mSpecifier.mContext = GetContext();
		let operands = mInstruction.mOperands.mItems;
		if (operands.Count > X86InstructionSpecifier.cMaxOperands)
			Fail("too many operands");
		for (int i < operands.Count)
		{
			mSameAs[i] = i;
			if (operands[i].mConstraints[0] case .Tied(let other))
				mSameAs[other] = i;
			else
				mEncodedCount++;
		}

		// The new destination of MAP4 comes first.
		let isNewDest = (mMap == cMap4) && mHasEvexB && mHasVex4V;
		void AddNewDest()
		{
			if (isNewDest)
				Add(.Vvvv);
		}
		void AddMask()
		{
			if (mHasEvexK)
				Add(.WriteMask);
		}
		void AddVvvv()
		{
			if (mHasVex4V && !isNewDest)
				Add(.Vvvv);
		}
		void AddImmediates()
		{
			AddOptional(.Immediate);
			AddOptional(.Immediate);
		}

		switch (mForm)
		{
		case .PrefixByte:
		case .RawFrmSrc, .RawFrmDst, .RawFrmMemOffs:
			Add(.Relocation);
		case .RawFrmDstSrc:
			Add(.Relocation);
			Add(.Relocation);
		case .RawFrm:
			AddOptional(.Relocation);
		case .AddRegFrm:
			Add(.Opcode);
			AddOptional(.Relocation);
		case .AddCCFrm:
			Add(.Relocation);
			Add(.Opcode);
		case .MRMDestRegCC, .MRMDestMemCC:
			Add((mForm == .MRMDestRegCC) ? .RM : .Memory);
			Add(.Reg);
			Add(.Opcode);
		case .MRMDestReg, .MRMDestMem, .MRMDestMemFSIB:
			AddNewDest();
			Add((mForm == .MRMDestReg) ? .RM : .Memory);
			AddMask();
			AddVvvv();
			Add(.Reg);
			AddImmediates();
		case .MRMDestMem4VOp3CC:
			Add(.Reg);
			Add(.Memory);
			Add(.Vvvv);
			Add(.Opcode);
		case .MRMSrcReg, .MRMSrcMem, .MRMSrcMemFSIB:
			AddNewDest();
			Add(.Reg);
			AddMask();
			AddVvvv();
			Add((mForm == .MRMSrcReg) ? .RM : .Memory);
			AddImmediates();
		case .MRMSrcReg4VOp3, .MRMSrcMem4VOp3:
			Add(.Reg);
			Add((mForm == .MRMSrcReg4VOp3) ? .RM : .Memory);
			Add(.Vvvv);
		case .MRMSrcRegOp4, .MRMSrcMemOp4:
			Add(.Reg);
			Add(.Vvvv);
			Add(.Immediate);
			Add((mForm == .MRMSrcRegOp4) ? .RM : .Memory);
			AddOptional(.Immediate);
		case .MRMSrcRegCC, .MRMSrcMemCC:
			AddNewDest();
			Add(.Reg);
			Add((mForm == .MRMSrcRegCC) ? .RM : .Memory);
			Add(.Opcode);
		case .MRMXrCC, .MRMXmCC:
			Add((mForm == .MRMXrCC) ? .RM : .Memory);
			Add(.Opcode);
		case .MRMr0:
			Add(.Reg);
		case .RawFrmImm8, .RawFrmImm16:
			Add(.Immediate);
			Add(.Immediate);
		default:
			let isRegister = (mForm >= .MRMXr) && (mForm <= .MRM7r);
			if (isRegister || ((mForm >= .MRMXm) && (mForm <= .MRM7m)))
			{
				if (mHasVex4V)
					Add(.Vvvv);
				AddMask();
				if (isRegister)
					AddOptional(.RM);
				else
					Add(.Memory);
				AddOptional(.Relocation);
				AddImmediates();
			}
			else if ((mForm >= .MRM0X) && (mForm <= .MRM_FF))
				AddOptional(.Relocation);
			else
				Fail(scope $"unknown form {(int)mForm}");
		}
	}

	X86ModRMFilter GetFilter()
	{
		switch (mForm)
		{
		case .RawFrm, .AddRegFrm, .RawFrmMemOffs, .RawFrmSrc, .RawFrmDst, .RawFrmDstSrc, .RawFrmImm8, .RawFrmImm16, .AddCCFrm, .PrefixByte:
			return .Any;
		case .MRMr0:
			return .RM(0);
		case .MRMDestReg, .MRMDestRegCC, .MRMSrcReg, .MRMSrcReg4VOp3, .MRMSrcRegOp4, .MRMSrcRegCC, .MRMXrCC, .MRMXr:
			return .Mod(true);
		case .MRMDestMem, .MRMDestMemCC, .MRMDestMem4VOp3CC, .MRMDestMemFSIB, .MRMSrcMem, .MRMSrcMemFSIB, .MRMSrcMem4VOp3, .MRMSrcMemOp4,
			.MRMSrcMemCC, .MRMXmCC, .MRMXm:
			return .Mod(false);
		default:
			let form = (int)mForm;
			if (mForm >= .MRM_C0)
				return .Exact(0xC0 + form - (int)X86Form.MRM_C0);
			return .Reg(mForm > .MRM7m, form % 8);
		}
	}

	void AddOpcodes()
	{
		if (mMap > 11)
			Fail("unknown map of opcodes");
		int count = 1;
		switch (mForm)
		{
		case .AddRegFrm:
			count = 8;
		case .MRMSrcRegCC, .MRMSrcMemCC, .MRMXrCC, .MRMXmCC, .AddCCFrm, .MRMDestRegCC, .MRMDestMemCC, .MRMDestMem4VOp3CC:
			count = 16;
		default:
		}
		if (mOpcode % count != 0)
			Fail("the opcode has bits of an operand");
		let filter = GetFilter();
		for (int i < count)
			mTables.Set(mMap, mOpcode + (uint8)i, filter, mNumber, mIs32Bit, mPrefix == .None, mIgnoresVexL || mEncodesRC, mIgnoresW, mAdSize);
	}
}
