// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/MC/{MCInstrDesc,MCInstrInfo}.h
using System;
using System.Collections;

namespace BeefLLVM.MC;

/// What an instruction expects as one operand.
struct MCOperandInfo
{
	/// The values of MCOI::OperandType, plus the ones x86 adds.
	public enum OperandType : uint8
	{
		case Unknown = 0;
		case Immediate = 1;
		case Register = 2;
		case Memory = 3;
		case PCRel = 4;
		case RoundingControl = 13;
		case CondCode = 14;
	}

	/// Number of the register class, -1 if the operand is not a register.
	public int16 mRegClass;
	/// Index of the definition that must be the same register, or -1.
	public int8 mTiedTo;
	public OperandType mType;
	/// The register must differ from all sources.
	public bool mEarlyClobber;
	/// Number of the TableGen operand type, see MCInstrInfo.GetOperandKindName.
	public uint16 mKind;
}

/// One bit each in MCInstrDesc.mFlags. The first ones are upstream's MCID flags.
enum MCInstrFlag
{
	case PreISelOpcode, Variadic, HasOptionalDef, Pseudo, Meta, Return, EHScopeReturn, Call, Barrier, Terminator, Branch, IndirectBranch, Compare,
		MoveImm, MoveReg, Bitcast, Select, DelaySlot, FoldableAsLoad, MayLoad, MayStore, MayRaiseFPException, Predicable, NotDuplicable,
		UnmodeledSideEffects, Commutable, ConvertibleTo3Addr, UsesCustomInserter, HasPostISelHook, Rematerializable, CheapAsAMove,
		ExtraSrcRegAllocReq, ExtraDefRegAllocReq, RegSequence, ExtractSubreg, InsertSubreg, Convergent, Add, Trap, VariadicOpsAreDefs,
		Authenticated;

	/// These come from the TableGen records.
	case CodeGenOnly = 44;
	case AsmParserOnly = 45;
	case Only64Bit = 46;
	case Not64Bit = 47;
}

/// The static properties of one opcode.
class MCInstrDesc
{
	public uint16 mOpcode;
	public uint8 mNumDefs;
	/// Encoded size in bytes, 0 if it varies.
	public uint8 mSize;
	public uint64 mFlags;
	/// Target specific, for x86 see X86II.
	public uint64 mTSFlags;
	/// Definitions first.
	public Span<MCOperandInfo> mOperands;
	public Span<MCRegister> mImplicitUses;
	public Span<MCRegister> mImplicitDefs;
	/// Position of the asm string in the text of MCInstrInfo.
	public int32[2] mAsmOffsets;

	public int NumOperands => mOperands.Length;
	public bool Has(MCInstrFlag flag) => ((mFlags >> (int)flag) & 1) != 0;

	public bool IsVariadic => Has(.Variadic);
	public bool IsPseudo => Has(.Pseudo);
	public bool IsReturn => Has(.Return);
	public bool IsCall => Has(.Call);
	public bool IsBarrier => Has(.Barrier);
	public bool IsTerminator => Has(.Terminator);
	public bool IsBranch => Has(.Branch);
	public bool IsIndirectBranch => Has(.IndirectBranch);
	public bool IsConditionalBranch => IsBranch && !IsBarrier && !IsIndirectBranch;
	public bool IsUnconditionalBranch => IsBranch && IsBarrier && !IsIndirectBranch;
	public bool IsCompare => Has(.Compare);
	public bool IsMoveImmediate => Has(.MoveImm);
	public bool IsMoveReg => Has(.MoveReg);
	public bool MayLoad => Has(.MayLoad);
	public bool MayStore => Has(.MayStore);
	public bool HasUnmodeledSideEffects => Has(.UnmodeledSideEffects);
	public bool IsCommutable => Has(.Commutable);
	public bool IsRematerializable => Has(.Rematerializable);
	public bool IsAsCheapAsAMove => Has(.CheapAsAMove);
	public bool IsCodeGenOnly => Has(.CodeGenOnly);

	/// Index of the definition operand opNo is tied to, or -1.
	public int GetTiedTo(int opNo) => (opNo < mOperands.Length) ? mOperands[opNo].mTiedTo : -1;
}

/// All opcodes of a target, read on demand from the texts a generator in scripts/gen wrote. Not thread safe.
class MCInstrInfo
{
	/// Hexadecimal digits of a line: TSFlags, flags, definitions, size, implicit list, operand list, two asm offsets.
	const int cLineLength = 46;

	StringView mInstructions;
	StringView mAsm;
	StringView mNames;
	MCInstrDesc[] mDescs ~ delete _;
	BumpAllocator mAlloc = new .() ~ delete _;
	List<StringView> mOperandLines = new .() ~ delete _;
	List<StringView> mImplicitLines = new .() ~ delete _;
	List<StringView> mKindNames = new .() ~ delete _;
	/// The print method of every operand kind.
	List<StringView> mKindMethods = new .() ~ delete _;
	List<Span<MCOperandInfo>> mOperandLists = new .() ~ delete _;
	/// Filled when a name is first asked for.
	StringView[] mNameTable ~ delete _;
	Dictionary<StringView, uint16> mOpcodes ~ delete _;

	public this(StringView instructions, StringView operands, StringView asmStrings, StringView names)
	{
		mInstructions = instructions;
		mAsm = asmStrings;
		mNames = names;
		mDescs = new .[instructions.Length / cLineLength];
		let methods = scope List<StringView>();
		for (let line in operands.Split('\n', .RemoveEmptyEntries))
		{
			let rest = line.Substring(Math.Min(2, line.Length));
			switch (line[0])
			{
			case 'M': methods.Add(rest);
			case 'K':
				let space = rest.LastIndexOf(' ');
				mKindNames.Add(rest.Substring(0, space));
				mKindMethods.Add(methods[(.)ParseInt(rest.Substring(space + 1))]);
			case 'O': mOperandLines.Add(rest);
			case 'U': mImplicitLines.Add(rest);
			default: Runtime.FatalError("malformed operand table");
			}
		}
		mOperandLists.Count = mOperandLines.Count;
	}

	public int NumOpcodes => mDescs.Count;

	static int ParseInt(StringView text) => (int)int32.Parse(text).Get();

	static uint64 ParseHex(char8* ptr, int length)
	{
		uint64 value = 0;
		for (int i < length)
		{
			let c = ptr[i];
			value = (value << 4) | (uint64)((c <= '9') ? (c - '0') : (c - 'a' + 10));
		}
		return value;
	}

	public MCInstrDesc Get(int opcode)
	{
		let desc = mDescs[opcode];
		return (desc != null) ? desc : Read(opcode);
	}

	MCInstrDesc Read(int opcode)
	{
		let ptr = mInstructions.Ptr + opcode * cLineLength;
		let desc = new:mAlloc MCInstrDesc();
		desc.mOpcode = (.)opcode;
		desc.mTSFlags = ParseHex(ptr, 14);
		desc.mFlags = ParseHex(ptr + 14, 12);
		desc.mNumDefs = (.)ParseHex(ptr + 26, 1);
		desc.mSize = (.)ParseHex(ptr + 27, 2);
		let implicitParts = mImplicitLines[(.)ParseHex(ptr + 29, 3)];
		let space = implicitParts.IndexOf(' ');
		desc.mImplicitUses = ReadRegisters(implicitParts.Substring(0, space));
		desc.mImplicitDefs = ReadRegisters(implicitParts.Substring(space + 1));
		desc.mOperands = ReadOperands((.)ParseHex(ptr + 32, 3));
		for (int variant < 2)
			desc.mAsmOffsets[variant] = (.)ParseHex(ptr + 35 + 5 * variant, 5);
		mDescs[opcode] = desc;
		return desc;
	}

	Span<MCRegister> ReadRegisters(StringView text)
	{
		if (text == "-")
			return .();
		let registers = scope List<MCRegister>();
		for (let part in text.Split(','))
			registers.Add((.)ParseInt(part));
		let result = new:mAlloc MCRegister[registers.Count]*;
		registers.CopyTo(.(result, registers.Count));
		return .(result, registers.Count);
	}

	Span<MCOperandInfo> ReadOperands(int number)
	{
		let line = mOperandLines[number];
		if (line.IsEmpty || (line == "-"))
			return .();
		if (!mOperandLists[number].IsEmpty)
			return mOperandLists[number];
		let operands = scope List<MCOperandInfo>();
		for (let text in line.Split(' '))
		{
			int[5] fields = default;
			int count = 0;
			for (let field in text.Split(':'))
				fields[count++] = ParseInt(field);
			Runtime.Assert(count == 5);
			operands.Add(.() { mKind = (.)fields[0], mRegClass = (.)fields[1], mType = (.)fields[2], mTiedTo = (.)fields[3], mEarlyClobber = fields[4] != 0 });
		}
		let result = new:mAlloc MCOperandInfo[operands.Count]*;
		operands.CopyTo(.(result, operands.Count));
		mOperandLists[number] = .(result, operands.Count);
		return mOperandLists[number];
	}

	/// The TableGen name of an operand type, for example "i64mem" or "GR32".
	public StringView GetOperandKindName(MCOperandInfo operand) => mKindNames[operand.mKind];

	/// The upstream method that prints such an operand, for example "printU8Imm".
	public StringView GetOperandPrintMethod(MCOperandInfo operand) => mKindMethods[operand.mKind];

	/// The text to print, in which '$' starts an operand: a letter for the print method and the operand number added to '0'. "$$" is a dollar sign.
	/// variant is the number of the syntax, for x86 0 for that of AT&T and 1 for that of Intel.
	public StringView GetAsmString(MCInstrDesc desc, int variant = 0)
	{
		let start = mAsm.Substring(desc.mAsmOffsets[variant]);
		return start.Substring(0, start.IndexOf('\n'));
	}

	/// The upstream name of an opcode, for example "ADD64rr".
	public StringView GetName(int opcode)
	{
		if (mNameTable == null)
		{
			mNameTable = new .[mDescs.Count];
			int count = 0;
			for (let name in mNames.Split('\n', .RemoveEmptyEntries))
				mNameTable[count++] = name;
			Runtime.Assert(count == mDescs.Count);
		}
		return mNameTable[opcode];
	}

	/// The opcode with an upstream name, or -1.
	public int FindOpcode(StringView name)
	{
		if (mOpcodes == null)
		{
			mOpcodes = new .((.)mDescs.Count);
			for (int opcode < mDescs.Count)
				mOpcodes[GetName(opcode)] = (.)opcode;
		}
		return mOpcodes.TryGetValue(name, let found) ? found : -1;
	}
}
