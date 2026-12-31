// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/MCTargetDesc/X86InstComments.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// The parts of the name of a vector instruction, for example of VPSHUFBZ128rmkz.
struct X86InstName
{
	/// Without the V of the forms that do not overwrite an operand: PSHUFB
	public StringView mBase;
	/// Y, Z, Z128, Z256 or empty
	public StringView mSize;
	/// The kinds of operands: rm
	public StringView mForm;
	/// k, kz or empty
	public StringView mMask;
	/// Int, alt or empty
	public StringView mVariant;

	public this(StringView name)
	{
		this = default;
		var name;
		for (let variant in StringView[?]("Int", "alt"))
		{
			if (name.EndsWith(variant) && name.Substring(0, name.Length - 3).EndsWith('_'))
			{
				mVariant = variant;
				name.RemoveFromEnd(4);
			}
		}
		for (let mask in StringView[?]("kz", "k"))
		{
			if (name.EndsWith(mask))
			{
				mMask = mask;
				name.RemoveFromEnd(mask.Length);
				break;
			}
		}
		int start = name.Length;
		while ((start > 0) && ((name[start - 1] == 'r') || (name[start - 1] == 'm') || (name[start - 1] == 'i') || (name[start - 1] == 'b')))
			start--;
		mForm = name.Substring(start);
		name = name.Substring(0, start);
		for (let size in StringView[?]("Z128", "Z256", "Z", "Y"))
		{
			if (name.EndsWith(size))
			{
				mSize = size;
				name.RemoveFromEnd(size.Length);
				break;
			}
		}
		mBase = name.StartsWith('V') ? name.Substring(1) : name;
	}
}

/// Explains what shuffles and other vector instructions compute. These comments are in the output of the assembly printers.
static class X86InstComments
{
	static StringView GetRegName(MCInst inst, int operand) => X86MCTargetDesc.RegisterInfo.GetAsmName(inst[operand].Reg);

	static int GetVectorRegSize(MCRegister register)
	{
		if (X86.IsZMMReg(register))
			return 512;
		if (X86.IsYMMReg(register))
			return 256;
		if (X86.IsXMMReg(register))
			return 128;
		if ((register >= X86.MM0) && (register <= X86.MM7))
			return 64;
		Runtime.FatalError(scope $"{X86MCTargetDesc.RegisterInfo.GetName(register)} is not a vector register");
	}

	/// Appends the destination with the mask that selects its elements.
	static void PrintDestination(MCInst inst, String text)
	{
		text.Append(GetRegName(inst, 0));
		let desc = X86MCTargetDesc.InstrInfo.Get(inst.mOpcode);
		if ((desc.mTSFlags & X86II.EVEX_K) != 0)
		{
			int mask = desc.mNumDefs;
			if (desc.GetTiedTo(mask) != -1)
				mask++;
			// MASK: zmmX {%kY}
			text.Append(" {%", GetRegName(inst, mask), "}");
			// MASKZ: zmmX {%kY} {z}
			if ((desc.mTSFlags & X86II.EVEX_Z) != 0)
				text.Append(" {z}");
		}
		text.Append(" = ");
	}

	static bool PrintFMA(MCInst inst, X86InstName name, String text)
	{
		var rest = name.mBase;
		let isNegated = rest.StartsWith("FN");
		if (!rest.StartsWith('F'))
			return false;
		rest.RemoveFromStart(isNegated ? 2 : 1);
		StringView accumulation = default;
		const (StringView name, StringView sign)[4] cOperations = .(("MADDSUB", "+/-"), ("MSUBADD", "-/+"), ("MADD", "+"), ("MSUB", "-"));
		for (let operation in cOperations)
		{
			if (rest.StartsWith(operation.name))
			{
				accumulation = operation.sign;
				rest.RemoveFromStart(operation.name.Length);
				break;
			}
		}
		if (accumulation.IsEmpty)
			return false;
		let count = inst.NumOperands;
		StringView factor1, factor2, addend;
		// The operands for FMA4 instructions:
		//  dest, src1, src2, src3
		// Where src2 OR src3 are either a register or 5 memory address operands. So to find dest and src1 we can index from the front, src2 (reg/mem)
		// follows and then src3 (reg) will be at the end.
		if ((rest == "PD4") || (rest == "PS4") || (rest == "SD4") || (rest == "SS4"))
		{
			switch (name.mForm)
			{
			case "rr", "rm", "mr":
			default: return false;
			}
			factor1 = GetRegName(inst, 1);
			factor2 = (name.mForm == "mr") ? "mem" : GetRegName(inst, 2);
			addend = (name.mForm == "rm") ? "mem" : GetRegName(inst, count - 1);
		}
		else
		{
			// The operands for FMA3 instructions without rounding fall into two forms:
			//  dest, src1, src2, src3
			//  dest, src1, mask, src2, src3
			// Where src3 is either a register or 5 memory address operands. So to find dest and src1 we can index from the front. To find src2 and src3
			// we can index from the end by taking into account memory vs register form when finding src2.
			if (rest.Length != 5)
				return false;
			switch (rest.Substring(3))
			{
			case "PD", "PS", "SD", "SS":
			default: return false;
			}
			let isRegister = name.mForm == "r";
			if (!isRegister && (name.mForm != "m") && (name.mForm != "mb"))
				return false;
			let first = GetRegName(inst, 1);
			let second = GetRegName(inst, count - (isRegister ? 2 : 6));
			let third = isRegister ? GetRegName(inst, count - 1) : "mem";
			switch (rest.Substring(0, 3))
			{
			case "132": factor1 = first; factor2 = third; addend = second;
			case "213": factor1 = second; factor2 = first; addend = third;
			case "231": factor1 = second; factor2 = third; addend = first;
			default: return false;
			}
		}
		PrintDestination(inst, text);
		if (isNegated)
			text.Append('-');
		text.Append("(", factor1, " * ", factor2);
		text.Append(") ", accumulation, " ", addend);
		return true;
	}

	/// This table is indexed by the imm8 binary function specified in a vpternlog{d,q} instruction. The symbols {a,b,c} correspond to the three inputs to
	/// the binary function. This table was taken from
	/// https://gist.github.com/dougallj/81a80cd381988466c4e1c4889ecac95b#file-2-x86-base-txt with slight massaging.
	const StringView[256] cTernlogFunctions = .(
		"0", "~(a | b | c)", "c & ~(a | b)", "~(a | b)", "b & ~(a | c)", "~(a | c)", "~a & (b ^ c)", "~(a | (b & c))", "b & c & ~a",
		"~(a | (b ^ c))", "c & ~a", "~a & (c | ~b)", "b & ~a", "~a & (b | ~c)", "~a & (b | c)", "~a", "a & ~(b | c)", "~(b | c)", "~b & (a ^ c)",
		"~((a & c) | b)", "~c & (a ^ b)", "~((a & b) | c)", "a ^ ((a & b) | (b ^ c))", "(a & (b ^ c)) ^ ~(b & c)", "(a ^ b) & (a ^ c)",
		"~((a & b) | (b ^ c))", "a ^ ((a & b) | c)", "(a & c) ^ (c | ~b)", "a ^ ((a & c) | b)", "(a & b) ^ (b | ~c)", "a ^ (b | c)",
		"~(a & (b | c))", "a & c & ~b", "~(b | (a ^ c))", "c & ~b", "~b & (c | ~a)", "(a ^ b) & (b ^ c)", "~((a & b) | (a ^ c))",
		"b ^ ((a & b) | c)", "(b & c) ^ (c | ~a)", "c & (a ^ b)", "(a | b) ^ ((a & b) | ~c)", "c & ~(a & b)", "(c & (a ^ b)) | ~(a | b)",
		"(b | c) & (a ^ b)", "a ^ (b | ~c)", "(a & b) ^ (b | c)", "(c & ~b) | ~a", "a & ~b", "~b & (a | ~c)", "~b & (a | c)", "~b",
		"b ^ (a | (b & c))", "(a & b) ^ (a | ~c)", "b ^ (a | c)", "~(b & (a | c))", "(a | c) & (a ^ b)", "b ^ (a | ~c)", "(a & b) ^ (a | c)",
		"(c & ~a) | ~b", "a ^ b", "~(a | c) | (a ^ b)", "(c & ~a) | (a ^ b)", "~(a & b)", "a & b & ~c", "~(c | (a ^ b))", "(a ^ c) & (b ^ c)",
		"~((a & c) | (a ^ b))", "b & ~c", "~c & (b | ~a)", "c ^ ((a & c) | b)", "(b & c) ^ (b | ~a)", "b & (a ^ c)", "(a | c) ^ ((a & c) | ~b)",
		"(b | c) & (a ^ c)", "a ^ (c | ~b)", "b & ~(a & c)", "(b & (a ^ c)) | ~(a | c)", "(a & c) ^ (b | c)", "(b & ~c) | ~a", "a & ~c",
		"~c & (a | ~b)", "c ^ (a | (b & c))", "(a & c) ^ (a | ~b)", "~c & (a | b)", "~c", "c ^ (a | b)", "~(c & (a | b))", "(a | b) & (a ^ c)",
		"c ^ (a | ~b)", "a ^ c", "~(a | b) | (a ^ c)", "(a & c) ^ (a | b)", "(b & ~a) | ~c", "(b & ~a) | (a ^ c)", "~(a & c)", "a & (b ^ c)",
		"~(b ^ c) ^ (a | (b & c))", "(a | c) & (b ^ c)", "b ^ (c | ~a)", "(a | b) & (b ^ c)", "c ^ (b | ~a)", "b ^ c", "~(a | b) | (b ^ c)",
		"(a | b) & (c ^ (a & b))", "b ^ c ^ ~a", "c ^ (a & b)", "~(a | b) | (c ^ (a & b))", "b ^ (a & c)", "~(a | c) | (b ^ (a & c))",
		"(b & ~a) | (b ^ c)", "~a | (b ^ c)", "a & ~(b & c)", "(a & (b ^ c)) | ~(b | c)", "(b & c) ^ (a | c)", "(a & ~c) | ~b", "(b & c) ^ (a | b)",
		"(a & ~b) | ~c", "(a & ~b) | (b ^ c)", "~(b & c)", "a ^ (b & c)", "~(b | c) | (a ^ (b & c))", "(a & ~b) | (a ^ c)", "~b | (a ^ c)",
		"(a & ~c) | (a ^ b)", "~c | (a ^ b)", "(a ^ b) | (a ^ c)", "~(a & b & c)", "a & b & c", "~((a ^ b) | (a ^ c))", "c & ~(a ^ b)",
		"~(a ^ b) & (c | ~a)", "b & ~(a ^ c)", "~(a ^ c) & (b | ~a)", "(b | c) & (a ^ b ^ c)", "(b & c) ^ ~a", "b & c", "~(b ^ c) & (b | ~a)",
		"c & (b | ~a)", "~((b & c) ^ (a | b))", "b & (c | ~a)", "~((b & c) ^ (a | c))", "a ^ ((a ^ b) | (a ^ c))", "(b & c) | ~a", "a & ~(b ^ c)",
		"~(b ^ c) & (a | ~b)", "(a | c) & (a ^ b ^ c)", "(a & c) ^ ~b", "(a | b) & (a ^ b ^ c)", "(a & b) ^ ~c", "a ^ b ^ c",
		"~(a | b) | (a ^ b ^ c)", "~(b ^ c) & (a | b)", "~(b ^ c)", "c ^ (a & ~b)", "~((a | b) & (b ^ c))", "b ^ (a & ~c)", "~((a | c) & (b ^ c))",
		"(b & c) | (a ^ (b | c))", "~(a & (b ^ c))", "a & c", "~(a ^ c) & (a | ~b)", "c & (a | ~b)", "~((a & c) ^ (a | b))", "~(a ^ c) & (a | b)",
		"~(a ^ c)", "c ^ (b & ~a)", "~((a | b) & (a ^ c))", "c & (a | b)", "~c ^ (a | b)", "c", "c | ~(a | b)", "b ^ (a & (b ^ c))",
		"(b & c) | ~(a ^ c)", "(b & ~a) | c", "c | ~a", "a & (c | ~b)", "~((a & c) ^ (b | c))", "a ^ ((a ^ c) & (b ^ c))", "(a & c) | ~b",
		"a ^ (b & ~c)", "~((b | c) & (a ^ c))", "(a & c) | (a ^ b ^ c)", "~(b & (a ^ c))", "a ^ (b & (a ^ c))", "(a & c) | ~(b ^ c)", "(a & ~b) | c",
		"c | ~b", "(a & c) | (a ^ b)", "~((a ^ c) & (b ^ c))", "c | (a ^ b)", "c | ~(a & b)", "a & b", "~(a ^ b) & (a | ~c)", "~(a ^ b) & (a | c)",
		"~(a ^ b)", "b & (a | ~c)", "~((a & b) ^ (a | c))", "b ^ (c & ~a)", "~((a | c) & (a ^ b))", "b & (a | c)", "~b ^ (a | c)",
		"c ^ (a & (b ^ c))", "(b & c) | ~(a ^ b)", "b", "b | ~(a | c)", "(c & ~a) | b", "b | ~a", "a & (b | ~c)", "~((a & b) ^ (b | c))",
		"a ^ (c & ~b)", "~((b | c) & (a ^ b))", "a ^ ((a ^ b) & (b ^ c))", "(a & b) | ~c", "(a & b) | (a ^ b ^ c)", "~(c & (a ^ b))",
		"a ^ (c & (a ^ b))", "(a & b) | ~(b ^ c)", "(a & b) | (a ^ c)", "~((a ^ b) & (b ^ c))", "(a & ~c) | b", "b | ~c", "b | (a ^ c)",
		"b | ~(a & c)", "a & (b | c)", "~a ^ (b | c)", "c ^ (b & (a ^ c))", "(a & c) | ~(a ^ b)", "b ^ (c & (a ^ b))", "(a & b) | ~(a ^ c)",
		"(a & b) | (b ^ c)", "~((a ^ b) & (a ^ c))", "(a | b) & ((a & b) | c)", "(a & b) | (b ^ c ^ ~a)", "(a & b) | c", "c | ~(a ^ b)",
		"(a & c) | b", "b | ~(a ^ c)", "b | c", "~a | b | c", "a", "a | ~(b | c)", "a | (c & ~b)", "a | ~b", "a | (b & ~c)", "a | ~c", "a | (b ^ c)",
		"a | ~(b & c)", "a | (b & c)", "a | ~(b ^ c)", "a | c", "~b | a | c", "a | b", "~c | a | b", "a | b | c", "-1");

	static bool PrintPTERNLOG(MCInst inst, X86InstName name, String text)
	{
		if ((name.mBase != "PTERNLOGD") && (name.mBase != "PTERNLOGQ"))
			return false;
		let count = inst.NumOperands;
		let isRegister = name.mForm == "rri";
		StringView third;
		switch (name.mForm)
		{
		case "rri": third = GetRegName(inst, count - 2);
		case "rmi": third = "mem";
		case "rmbi": third = name.mBase.EndsWith('D') ? "m32bcst" : "m64bcst";
		default: return false;
		}
		let sources = StringView[3](GetRegName(inst, 1), GetRegName(inst, count - (isRegister ? 3 : 7)), third);
		PrintDestination(inst, text);
		for (let c in cTernlogFunctions[(uint8)inst[count - 1].Imm].RawChars)
		{
			if ((c >= 'a') && (c <= 'c'))
				text.Append(sources[c - 'a']);
			else
				text.Append(c);
		}
		return true;
	}

	static bool PrintFPCLASS(MCInst inst, X86InstName name, String text)
	{
		if (!name.mBase.StartsWith("FPCLASS"))
			return false;
		// Upstream has no comments for the masked forms of short vectors.
		if (!name.mMask.IsEmpty && (name.mSize != "Z"))
			return false;
		let count = inst.NumOperands;
		StringView source;
		switch (name.mForm)
		{
		case "ri": source = GetRegName(inst, count - 2);
		case "mi", "mbi": source = "mem";
		default: return false;
		}
		PrintDestination(inst, text);
		let categories = (uint8)inst[count - 1].Imm;
		if (categories == 0)
			text.Append("false");
		var isFirst = true;
		const StringView[8] cNames = .("QuietNaN", "PositiveZero", "NegativeZero", "PositiveInfinity", "NegativeInfinity", "Subnormal", "Negative",
			"SignalingNaN");
		for (int i < cNames.Count)
		{
			if (((categories >> i) & 1) == 0)
				continue;
			if (!isFirst)
				text.Append(" | ");
			isFirst = false;
			text..Append("is", cNames[i], "(", source).Append(')');
		}
		return true;
	}

	/// The sources from which a shuffle takes its elements.
	enum Sources
	{
		/// Not a known shuffle.
		case None;
		/// The last operand.
		case Last;
		case Two;
		/// The last operand comes first.
		case Swapped;
	}

	/// Appends a line about an instruction. Returns false if there is nothing to say.
	public static bool Print(MCInst inst, String text)
	{
		let name = X86InstName(X86MCTargetDesc.InstrInfo.GetName(inst.mOpcode));
		if (PrintFMA(inst, name, text) || PrintPTERNLOG(inst, name, text) || PrintFPCLASS(inst, name, text) || PrintShuffle(inst, name, text))
		{
			text.Append('\n');
			return true;
		}
		return false;
	}

	static bool PrintShuffle(MCInst inst, X86InstName name, String text)
	{
		let mask = scope List<int32>();
		let sources = DecodeShuffle(inst, name, mask);
		// The only comments we decode are shuffles, so give up if we were unable to decode a shuffle mask.
		if (mask.IsEmpty)
			return false;
		var count = inst.NumOperands;
		if (name.mForm.EndsWith('i'))
			count--;
		let isRegister = !name.mForm.Contains('m');
		StringView last = "mem", first = "mem";
		if (inst.mOpcode == X86.EXTRQI)
			last = GetRegName(inst, 1);
		else if (inst.mOpcode == X86.INSERTQI)
		{
			first = GetRegName(inst, 1);
			last = GetRegName(inst, 2);
		}
		else
		{
			if (isRegister)
				last = GetRegName(inst, count - 1);
			if (sources != .Last)
				first = GetRegName(inst, count - (isRegister ? 2 : 6));
		}
		PrintDestination(inst, text);
		PrintMask(text, (sources == .Two) ? first : last, (sources == .Two) ? last : first, mask);
		return true;
	}

	/// Appends the elements that mask takes from two sources, in spans of those from the same one.
	public static void PrintMask(String text, StringView source1, StringView source2, List<int32> mask)
	{
		let count = (int32)mask.Count;
		// If the two sources are the same, canonicalize the input elements to be from the first src so that we get larger element spans.
		if (source1 == source2)
		{
			for (var element in ref mask)
			{
				if (element >= count)
					element -= count;
			}
		}
		for (int i = 0; i < count; i++)
		{
			if (i != 0)
				text.Append(',');
			if (mask[i] == X86ShuffleDecode.cSentinelZero)
			{
				text.Append("zero");
				continue;
			}
			// Otherwise, it must come from src1 or src2. Print the span of elements that comes from this src.
			let isFirst = mask[i] < count;
			text.Append(isFirst ? source1 : source2, "[");
			let start = i;
			while ((i != count) && (mask[i] != X86ShuffleDecode.cSentinelZero) && ((mask[i] < count) == isFirst))
			{
				if (i != start)
					text.Append(',');
				if (mask[i] == X86ShuffleDecode.cSentinelUndef)
					text.Append('u');
				else
					(mask[i] % count).ToString(text);
				i++;
			}
			text.Append(']');
			// For loop increments element #.
			i--;
		}
	}

	static Sources DecodeShuffle(MCInst inst, X86InstName name, List<int32> mask)
	{
		let last = inst.NumOperands - 1;
		let hasImm = name.mForm.EndsWith('i');
		// The immediate may be an expression whose value is not known yet.
		if (hasImm && !inst[last].IsImm)
			return .None;
		let imm = hasImm ? (int)(uint8)inst[last].Imm : 0;
		let isPlain = name.mMask.IsEmpty && name.mVariant.IsEmpty;
		int NumElements(int bits) => GetVectorRegSize(inst[0].Reg) / bits;
		bool IsForm(StringView register, StringView memory) => name.mVariant.IsEmpty && ((name.mForm == register) || (name.mForm == memory));
		switch (name.mBase)
		{
		case "BLENDPD" when IsForm("rri", "rmi"): X86ShuffleDecode.DecodeBLENDMask(NumElements(64), imm, mask); return .Two;
		case "BLENDPS", "PBLENDD" when IsForm("rri", "rmi"): X86ShuffleDecode.DecodeBLENDMask(NumElements(32), imm, mask); return .Two;
		case "PBLENDW" when IsForm("rri", "rmi"): X86ShuffleDecode.DecodeBLENDMask(NumElements(16), imm, mask); return .Two;
		case "INSERTPS" when IsForm("rri", "rmi"): X86ShuffleDecode.DecodeINSERTPSMask(imm, mask, name.mForm == "rmi"); return .Two;
		case "MOVLHPS" when IsForm("rr", ""): X86ShuffleDecode.DecodeMOVLHPSMask(2, mask); return .Two;
		case "MOVHLPS" when IsForm("rr", ""): X86ShuffleDecode.DecodeMOVHLPSMask(2, mask); return .Two;
		case "MOVHPD" when IsForm("", "rm"): X86ShuffleDecode.DecodeInsertElementMask(2, 1, 1, mask); return .Two;
		case "MOVHPS" when IsForm("", "rm"): X86ShuffleDecode.DecodeInsertElementMask(4, 2, 2, mask); return .Two;
		case "MOVLPD" when IsForm("", "rm"): X86ShuffleDecode.DecodeInsertElementMask(2, 0, 1, mask); return .Two;
		case "MOVLPS" when IsForm("", "rm"): X86ShuffleDecode.DecodeInsertElementMask(4, 0, 2, mask); return .Two;
		case "MOVSLDUP" when IsForm("rr", "rm"): X86ShuffleDecode.DecodeMOVSLDUPMask(NumElements(32), mask); return .Last;
		case "MOVSHDUP" when IsForm("rr", "rm"): X86ShuffleDecode.DecodeMOVSHDUPMask(NumElements(32), mask); return .Last;
		case "MOVDDUP" when IsForm("rr", "rm"): X86ShuffleDecode.DecodeMOVDDUPMask(NumElements(64), mask); return .Last;
		case "PSLLDQ" when IsForm("ri", "mi"): X86ShuffleDecode.DecodePSLLDQMask(NumElements(8), imm, mask); return .Last;
		case "PSRLDQ" when IsForm("ri", "mi"): X86ShuffleDecode.DecodePSRLDQMask(NumElements(8), imm, mask); return .Last;
		case "PALIGNR" when IsForm("rri", "rmi"): X86ShuffleDecode.DecodePALIGNRMask(NumElements(8), imm, mask); return .Swapped;
		case "ALIGNQ" when IsForm("rri", "rmi"): X86ShuffleDecode.DecodeVALIGNMask(NumElements(64), imm, mask); return .Swapped;
		case "ALIGND" when IsForm("rri", "rmi"): X86ShuffleDecode.DecodeVALIGNMask(NumElements(32), imm, mask); return .Swapped;
		case "PSHUFD", "PERMILPS" when IsForm("ri", "mi"): X86ShuffleDecode.DecodePSHUFMask(NumElements(32), 32, imm, mask); return .Last;
		case "PERMILPD" when IsForm("ri", "mi"): X86ShuffleDecode.DecodePSHUFMask(NumElements(64), 64, imm, mask); return .Last;
		case "PSHUFHW" when IsForm("ri", "mi"): X86ShuffleDecode.DecodePSHUFHWMask(NumElements(16), imm, mask); return .Last;
		case "PSHUFLW" when IsForm("ri", "mi"): X86ShuffleDecode.DecodePSHUFLWMask(NumElements(16), imm, mask); return .Last;
		case "MMX_PSHUFW" when IsForm("ri", "mi"): X86ShuffleDecode.DecodePSHUFMask(4, 16, imm, mask); return .Last;
		case "PSWAPD" when IsForm("rr", "rm"): X86ShuffleDecode.DecodePSWAPMask(2, mask); return .Last;
		case "PUNPCKHBW", "MMX_PUNPCKHBW" when IsForm("rr", "rm"): X86ShuffleDecode.DecodeUNPCKHMask(NumElements(8), 8, mask); return .Two;
		case "PUNPCKHWD", "MMX_PUNPCKHWD" when IsForm("rr", "rm"): X86ShuffleDecode.DecodeUNPCKHMask(NumElements(16), 16, mask); return .Two;
		case "PUNPCKHDQ", "MMX_PUNPCKHDQ", "UNPCKHPS" when IsForm("rr", "rm"): X86ShuffleDecode.DecodeUNPCKHMask(NumElements(32), 32, mask); return .Two;
		case "PUNPCKHQDQ", "UNPCKHPD" when IsForm("rr", "rm"): X86ShuffleDecode.DecodeUNPCKHMask(NumElements(64), 64, mask); return .Two;
		case "PUNPCKLBW", "MMX_PUNPCKLBW" when IsForm("rr", "rm"): X86ShuffleDecode.DecodeUNPCKLMask(NumElements(8), 8, mask); return .Two;
		case "PUNPCKLWD", "MMX_PUNPCKLWD" when IsForm("rr", "rm"): X86ShuffleDecode.DecodeUNPCKLMask(NumElements(16), 16, mask); return .Two;
		case "PUNPCKLDQ", "MMX_PUNPCKLDQ", "UNPCKLPS" when IsForm("rr", "rm"): X86ShuffleDecode.DecodeUNPCKLMask(NumElements(32), 32, mask); return .Two;
		case "PUNPCKLQDQ", "UNPCKLPD" when IsForm("rr", "rm"): X86ShuffleDecode.DecodeUNPCKLMask(NumElements(64), 64, mask); return .Two;
		case "SHUFPD" when IsForm("rri", "rmi"): X86ShuffleDecode.DecodeSHUFPMask(NumElements(64), 64, imm, mask); return .Two;
		case "SHUFPS" when IsForm("rri", "rmi"): X86ShuffleDecode.DecodeSHUFPMask(NumElements(32), 32, imm, mask); return .Two;
		case "SHUFF64X2", "SHUFI64X2" when IsForm("rri", "rmi"): X86ShuffleDecode.DecodeVSHUF64x2FamilyMask(NumElements(64), 64, imm, mask); return .Two;
		case "SHUFF32X4", "SHUFI32X4" when IsForm("rri", "rmi"): X86ShuffleDecode.DecodeVSHUF64x2FamilyMask(NumElements(32), 32, imm, mask); return .Two;
		// For instruction comments purpose, assume the 256-bit vector is v4i64.
		case "PERM2F128", "PERM2I128" when IsForm("rri", "rmi"): X86ShuffleDecode.DecodeVPERM2X128Mask(4, imm, mask); return .Two;
		case "PERMPD", "PERMQ" when IsForm("ri", "mi"): X86ShuffleDecode.DecodeVPERMMask(NumElements(64), imm, mask); return .Last;
		case "MOVSD" when isPlain && (name.mForm == "rr"): X86ShuffleDecode.DecodeScalarMoveMask(2, false, mask); return .Two;
		case "MOVSS" when isPlain && (name.mForm == "rr"): X86ShuffleDecode.DecodeScalarMoveMask(4, false, mask); return .Two;
		case "MOVSH" when isPlain && (name.mForm == "rr"): X86ShuffleDecode.DecodeScalarMoveMask(8, false, mask); return .Two;
		case "MOVPQI2QI", "MOVZPQILo2PQI" when IsForm("rr", ""): X86ShuffleDecode.DecodeZeroMoveLowMask(2, mask); return .Last;
		case "EXTRQI" when inst[2].IsImm && inst[3].IsImm:
			X86ShuffleDecode.DecodeEXTRQIMask(16, 8, (.)inst[2].Imm, (.)inst[3].Imm, mask);
			return .Last;
		case "INSERTQI" when inst[3].IsImm && inst[4].IsImm:
			X86ShuffleDecode.DecodeINSERTQIMask(16, 8, (.)inst[3].Imm, (.)inst[4].Imm, mask);
			return .Two;
		case "BROADCASTF128", "BROADCASTI128" when IsForm("", "rm"): X86ShuffleDecode.DecodeSubVectorBroadcast(4, 2, mask); return .Last;
		case "BROADCASTF64X2", "BROADCASTI64X2" when IsForm("", "rm"): X86ShuffleDecode.DecodeSubVectorBroadcast(NumElements(64), 2, mask); return .Last;
		case "BROADCASTF64X4", "BROADCASTI64X4" when IsForm("", "rm"): X86ShuffleDecode.DecodeSubVectorBroadcast(NumElements(64), 4, mask); return .Last;
		case "BROADCASTF32X2", "BROADCASTI32X2" when IsForm("rr", "rm"): X86ShuffleDecode.DecodeSubVectorBroadcast(NumElements(32), 2, mask); return .Last;
		case "BROADCASTF32X4", "BROADCASTI32X4" when IsForm("", "rm"): X86ShuffleDecode.DecodeSubVectorBroadcast(NumElements(32), 4, mask); return .Last;
		case "BROADCASTF32X8", "BROADCASTI32X8" when IsForm("", "rm"): X86ShuffleDecode.DecodeSubVectorBroadcast(NumElements(32), 8, mask); return .Last;
		case "PMOVZXBW", "PMOVZXBD", "PMOVZXBQ", "PMOVZXWD", "PMOVZXWQ", "PMOVZXDQ":
			if (name.mForm != "rr")
				return .None;
			int Bits(char8 letter) => (letter == 'B') ? 8 : ((letter == 'W') ? 16 : ((letter == 'D') ? 32 : 64));
			let to = Bits(name.mBase[7]);
			X86ShuffleDecode.DecodeZeroExtendMask(Bits(name.mBase[6]), to, NumElements(to), false, mask);
			return .Last;
		default: return .None;
		}
	}
}
