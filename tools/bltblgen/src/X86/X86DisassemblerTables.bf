// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/X86DisassemblerTables.cpp and llvm/utils/TableGen/X86ModRMFilters.h
using System;
using System.Collections;

namespace bltblgen;

/// The ModR/M bytes that an instruction can have.
struct X86ModRMFilter
{
	uint8 mMask;
	uint8 mValue;
	/// Whether the byte stands for a memory operand. The mask doesn't have the upper two bits then.
	bool mIsMemory;

	this(uint8 mask, uint8 value, bool isMemory = false)
	{
		mMask = mask;
		mValue = value;
		mIsMemory = isMemory;
	}

	public static X86ModRMFilter Any => .(0, 0);
	public static X86ModRMFilter Exact(int value) => .(0xFF, (.)value);
	public static X86ModRMFilter Mod(bool isRegister) => isRegister ? .(0xC0, 0xC0) : .(0, 0, true);
	/// Has part of the opcode in the middle bits.
	public static X86ModRMFilter Reg(bool isRegister, int number)
	{
		let value = (uint8)(number << 3);
		return isRegister ? .(0xF8, 0xC0 | value) : .(0x38, value, true);
	}
	/// Has part of the opcode in the low bits, with a register.
	public static X86ModRMFilter RM(int number) => .(0xC7, 0xC0 | (uint8)number);

	public bool Accepts(int value) => (((uint8)value & mMask) == mValue) && (!mIsMemory || (value < 0xC0));
}

/// What the disassembler has to know about an instruction.
class X86InstructionSpecifier
{
	public const int cMaxOperands = 6;

	public StringView mName;
	public X86Context mContext;
	public String[cMaxOperands] mEncodings;
	public String[cMaxOperands] mTypes;

	public this()
	{
		for (int i < cMaxOperands)
		{
			mEncodings[i] = "ENCODING_NONE";
			mTypes[i] = "TYPE_NONE";
		}
	}
}

/// The tables from map of opcodes, context, opcode and ModR/M byte to instructions.
class X86DisassemblerTables
{
	const String[?] cMapNames = .("OneByte", "TwoByte", "ThreeByte38", "ThreeByte3A", "XOP8", "XOP9", "XOPA", "3DNow", "Map4", "Map5",
		"Map6", "Map7");
	const int cOpcodeCount = 256;

	/// Attributes of an instruction, whose combinations are the index in the table of contexts.
	enum Attributes
	{
		None = 0,
		_64Bit = 1,
		XS = 2,
		XD = 4,
		RexW = 8,
		OpSize = 0x10,
		AdSize = 0x20,
		Vex = 0x40,
		VexL = 0x80,
		Evex = 0x100,
		EvexL2 = 0x200,
		EvexK = 0x400,
		EvexKZ = 0x800,
		EvexB = 0x1000,
		Rex2 = 0x2000,
		EvexNF = 0x4000,
		EvexU = 0x8000,
		Max = 0x10000
	}

	/// The instructions for each ModR/M byte, or null if there are none.
	uint16[256]*[] mDecisions = new .[cMapNames.Count * X86Context.sAll.Count * cOpcodeCount] ~ delete _;
	BumpAllocator mAlloc = new .() ~ delete _;
	List<X86InstructionSpecifier> mInstructions = new .() ~ DeleteContainerAndItems!(_);
	/// The positions of the lists that have been written, by their bytes.
	Dictionary<String, int> mLists = new .() ~ DeleteDictionaryAndKeys!(_);
	int mListPosition = 1;
	public bool mHasConflicts;

	/// The entry for the instruction with a number.
	public X86InstructionSpecifier GetSpecifier(int number)
	{
		while (mInstructions.Count <= number)
			mInstructions.Add(new .());
		return mInstructions[number];
	}

	/// Adds an instruction.
	public void Set(int map, uint8 opcode, X86ModRMFilter filter, int number, bool isNot64Bit, bool noPrefix, bool anyLength, bool anyW, int addressSize)
	{
		let contexts = X86Context.sAll;
		let own = mInstructions[number].mContext;
		for (int i < contexts.Count)
		{
			if ((isNot64Bit || (addressSize == 16)) && contexts[i].InheritsFrom(.() { mLegacy = ._64BIT }))
				continue;
			if (!contexts[i].InheritsFrom(own, noPrefix, anyLength, anyW, addressSize == 64))
				continue;
			var decision = ref mDecisions[(map * contexts.Count + i) * cOpcodeCount + opcode];
			if (decision == null)
				decision = (uint16[256]*)new:mAlloc uint16[256]* ();
			SetDecision(ref *decision, filter, number, opcode);
		}
	}

	void SetDecision(ref uint16[256] decision, X86ModRMFilter filter, int number, uint8 opcode)
	{
		let instruction = mInstructions[number];
		for (int i < 256)
		{
			if (!filter.Accepts(i) || (decision[i] == number))
				continue;
			if (decision[i] != 0)
			{
				let previous = mInstructions[decision[i]];
				if ((previous.mName == "NOOP") && ((instruction.mName == "XCHG16ar") || (instruction.mName == "XCHG32ar") || (instruction.mName == "XCHG64ar")))
					continue;
				if (previous.mContext.Rank > instruction.mContext.Rank)
					continue;
				if (previous.mContext == instruction.mContext)
				{
					Console.Error.Write(scope $"Error: Primary decode conflict: {instruction.mName} would overwrite {previous.mName}\n");
					Console.Error.Write(scope $"ModRM   {i}\nOpcode  {opcode}\nContext {instruction.mContext}\n");
					mHasConflicts = true;
				}
			}
			decision[i] = (.)number;
		}
	}

	/// Appends the shortest list that tells the instruction for each ModR/M byte. Returns its kind.
	static StringView Compress(uint16[256] decision, List<uint16> list)
	{
		bool isSingle = true, isByMod = true, isMemoryByReg = true, isRegisterByReg = true;
		for (int i < 256)
		{
			let isRegister = i >= 0xC0;
			isSingle &= decision[i] == decision[0];
			isByMod &= decision[i] == decision[isRegister ? 0xC0 : 0];
			if (isRegister)
				isRegisterByReg &= decision[i] == decision[i & 0xF8];
			else
				isMemoryByReg &= decision[i] == decision[i & 0x38];
		}
		if (isSingle)
		{
			list.Add(decision[0]);
			return "MODRM_ONEENTRY";
		}
		if (isByMod)
		{
			list.Add(decision[0]);
			list.Add(decision[0xC0]);
			return "MODRM_SPLITRM";
		}
		if (!isMemoryByReg)
		{
			for (int i < 256)
				list.Add(decision[i]);
			return "MODRM_FULL";
		}
		for (int i = 0; i < 64; i += 8)
			list.Add(decision[i]);
		for (int i = 0xC0; i < 256; i += isRegisterByReg ? 8 : 1)
			list.Add(decision[i]);
		return isRegisterByReg ? "MODRM_SPLITREG" : "MODRM_SPLITMISC";
	}

	/// Appends the decision for an opcode, and its list if it is new.
	void AppendDecision(String lists, String tables, uint16[256]* decision)
	{
		if (decision == null)
		{
			tables.Append("{MODRM_ONEENTRY, 0}");
			return;
		}
		let list = scope List<uint16>();
		let kind = Compress(*decision, list);
		let key = scope String();
		key.Append((char8*)list.Ptr, list.Count * 2);
		if (mLists.TryAddAlt(key, let ownKey, let position))
		{
			*ownKey = new String(key);
			*position = mListPosition;
			mListPosition += list.Count;
			lists.AppendF($"/*Table{*position}*/\n");
			for (let number in list)
			{
				lists.Append("  0x");
				number.ToString(lists, "x", null);
				lists.AppendF($", /*{mInstructions[number].mName}*/\n");
			}
		}
		tables.AppendF($"{{{kind}, {*position}}}");
	}

	void AppendMap(String lists, String tables, int map)
	{
		let contexts = X86Context.sAll;
		tables.AppendF($"static const struct ContextDecision x86Disassembler{cMapNames[map]}Opcodes = {{{{/* opcodeDecisions */\n");
		for (int i < contexts.Count)
		{
			tables.AppendF($" /*{contexts[i]}*/ {{");
			let decisions = Span<uint16[256]*>(mDecisions, (map * contexts.Count + i) * cOpcodeCount, cOpcodeCount);
			bool isEmpty = true;
			for (let decision in decisions)
				isEmpty &= decision == null;
			if (isEmpty)
			{
				tables.Append("},\n");
				continue;
			}
			tables.Append(" /* struct OpcodeDecision */ {\n");
			for (int opcode < cOpcodeCount)
			{
				tables.Append("  /*0x");
				opcode.ToString(tables, "x2", null);
				tables.Append("*/");
				AppendDecision(lists, tables, decisions[opcode]);
				tables.Append((opcode < cOpcodeCount - 1) ? ",\n" : "\n");
			}
			tables.Append("  }\n },\n");
		}
		tables.Append("}};\n");
	}

	void AppendInstructions(String os)
	{
		os.AppendF($"static const struct OperandSpecifier x86OperandSets[][{X86InstructionSpecifier.cMaxOperands}] = {{\n");
		let sets = scope Dictionary<String, int>();
		defer { for (let key in sets.Keys) delete key; }
		let setOfInstruction = scope List<int>();
		for (let instruction in mInstructions)
		{
			let text = scope String();
			for (int i < X86InstructionSpecifier.cMaxOperands)
				text.AppendF($"    {{ {instruction.mEncodings[i]}, {instruction.mTypes[i]} }},\n");
			if (sets.TryAddAlt(text, let key, let number))
			{
				*key = new String(text);
				*number = sets.Count - 1;
				os.AppendF($"  {{ /* {*number} */\n{text}  }},\n");
			}
			setOfInstruction.Add(*number);
		}
		os.AppendF($"}};\n\nstatic const struct InstructionSpecifier x86DisassemblerInstrSpecifiers[{mInstructions.Count}] = {{\n");
		for (int i < mInstructions.Count)
			os.AppendF($"  {{ /* {i} */\n    {setOfInstruction[i]},\n    /* {mInstructions[i].mName} */\n  }},\n");
		os.Append("};\n");
	}

	struct AttributeRule : this(Attributes mAttributes, X86Context.Legacy mContext);

	/// The contexts for combinations of attributes without VEX or EVEX. The first one whose attributes are present counts.
	static AttributeRule[?] sRules = .(
		.(._64Bit | .Rex2 | .RexW, ._64BIT_REX2_REXW),
		.(._64Bit | .Rex2, ._64BIT_REX2),
		.(._64Bit | .RexW | .XS, ._64BIT_REXW_XS),
		.(._64Bit | .RexW | .XD, ._64BIT_REXW_XD),
		.(._64Bit | .RexW | .OpSize, ._64BIT_REXW_OPSIZE),
		.(._64Bit | .RexW | .AdSize, ._64BIT_REXW_ADSIZE),
		.(._64Bit | .XD | .OpSize, ._64BIT_XD_OPSIZE),
		.(._64Bit | .XD | .AdSize, ._64BIT_XD_ADSIZE),
		.(._64Bit | .XS | .OpSize, ._64BIT_XS_OPSIZE),
		.(._64Bit | .XS | .AdSize, ._64BIT_XS_ADSIZE),
		.(._64Bit | .XS, ._64BIT_XS),
		.(._64Bit | .XD, ._64BIT_XD),
		.(._64Bit | .OpSize | .AdSize, ._64BIT_OPSIZE_ADSIZE),
		.(._64Bit | .OpSize, ._64BIT_OPSIZE),
		.(._64Bit | .AdSize, ._64BIT_ADSIZE),
		.(._64Bit | .RexW, ._64BIT_REXW),
		.(._64Bit, ._64BIT),
		.(.XS | .OpSize, ._XS_OPSIZE),
		.(.XD | .OpSize, ._XD_OPSIZE),
		.(.XS | .AdSize, ._XS_ADSIZE),
		.(.XD | .AdSize, ._XD_ADSIZE),
		.(.XS, ._XS),
		.(.XD, ._XD),
		.(.OpSize | .AdSize, ._OPSIZE_ADSIZE),
		.(.OpSize, ._OPSIZE),
		.(.AdSize, ._ADSIZE),
		.(.None, .None));

	static X86Context GetContext(Attributes attributes)
	{
		bool Has(Attributes wanted) => (attributes & wanted) == wanted;
		var context = X86Context();
		context.mPrefix = Has(.OpSize) ? .OpSize : (Has(.XD) ? X86Context.Prefix.XD : (Has(.XS) ? .XS : .None));
		if (Has(.Evex | .AdSize) && (context.mPrefix != .None))
		{
			context.mIsEvex = true;
			context.mHasAdSize = true;
			return context;
		}
		context.mHasW = Has(.RexW);
		if (Has(.EvexNF))
		{
			context.mIsEvex = true;
			context.mHasNF = true;
			context.mHasB = Has(.EvexB);
			context.mPrefix = (!context.mHasW && Has(.OpSize)) ? .OpSize : .None;
			return context;
		}
		if ((attributes & (.Evex | .Vex | .VexL)) != .None)
		{
			context.mIsEvex = Has(.Evex);
			context.mIsVex = !context.mIsEvex;
			// The length stands for rounding if there is U.
			if (!Has(.EvexB | .EvexU))
				context.mLength = Has(.Evex | .EvexL2) ? 2 : (Has(.VexL) ? 1 : 0);
			if (context.mIsEvex)
			{
				context.mMask = Has(.EvexKZ) ? .KZ : (Has(.EvexK) ? X86Context.Mask.K : .None);
				context.mHasB = Has(.EvexB);
				context.mHasU = Has(.EvexB | .EvexU);
			}
			return context;
		}
		for (let rule in sRules)
		{
			if (Has(rule.mAttributes))
				return .() { mLegacy = rule.mContext };
		}
		return .();
	}

	public void AppendTo(String os)
	{
		AppendInstructions(os);
		os.AppendF($"\nstatic const uint8_t x86DisassemblerContexts[{(int)Attributes.Max}] = {{\n");
		for (int i < (int)Attributes.Max)
			os.AppendF($"  {GetContext((.)i)}, // {i}\n");
		os.Append("};\n\n");

		let lists = scope String(), tables = scope String();
		for (int map < cMapNames.Count)
			AppendMap(lists, tables, map);
		os.AppendF($"static const InstrUID modRMTable[] = {{\n/*EmptyTable*/\n  0x0,\n{lists}  0x0\n}};\n\n{tables}\n\n");
	}
}
