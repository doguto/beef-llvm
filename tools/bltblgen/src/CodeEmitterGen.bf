// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/CodeEmitterGen.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the functions that turn instructions into their binary encodings.
class CodeEmitterGen
{
	RecordKeeper mRecords;
	CodeGenTarget mTarget ~ delete _;
	/// The size of the longest encoding in bits.
	int mWidth;

	/// Whether encodings need more than one word.
	bool IsWide => mWidth > 64;
	int WordCount => (mWidth + 63) / 64;

	public this(RecordKeeper records)
	{
		mRecords = records;
		mTarget = new .(records);
		mTarget.ReverseLittleEndianEncodings();
	}

	/// What a hardware mode encodes an instruction with. Empty if there is only one encoding.
	Span<(int mode, Record object)> GetEncodings(Record def)
	{
		let select = def.GetOptionalDef("EncodingInfos");
		return (select == null) ? default : mTarget.mModes.GetSelect(select);
	}

	/// The bit of a field that a bit of an encoding stands for, or -1.
	static int GetFieldBit(StringView name, Init bit)
	{
		if (let part = bit as VarBitInit)
		{
			let variable = part.mVar as VarInit;
			return ((variable != null) && (variable.Name == name)) ? part.mBit : -1;
		}
		let variable = bit as VarInit;
		return ((variable != null) && (variable.Name == name)) ? 0 : -1;
	}

	/// Appends the code that puts an operand into the encoding. Whether that is possible.
	bool AppendOperand(CodeGenInstruction instruction, Span<Init> bits, StringView name, String body, String offsetBody)
	{
		var bit = bits.Length - 1;
		while ((bit >= 0) && (GetFieldBit(name, bits[bit]) < 0))
			bit--;
		if (bit < 0)
			return true;

		let operands = instruction.mOperands;
		int number;
		if (operands.TryGetPart(name, let position))
			number = operands.Flatten(position);
		else
		{
			let index = operands.Find(name);
			if (index < 0)
			{
				mRecords.mDiag.Error(instruction.mDef.mLocs, scope $"No operand named {name} in record {instruction.Name}");
				return false;
			}
			number = operands[index].mFirstMIOperand;
		}
		let part = operands.Unflatten(number);
		let method = operands[part.mOperand].mEncoderMethods[part.mPart];

		body.AppendF($"      // op: {name}\n");
		if (IsWide)
			body.Append("      op.clearAllBits();\n");
		body.Append(IsWide ? "      " : "      op = ");
		if (method.IsEmpty)
			body.AppendF($"getMachineOpValue(MI, MI.getOperand({number})");
		else
			body.AppendF($"{method}(MI, {number}");
		body.AppendF($"{IsWide ? ", op" : ""}, Fixups, STI);\n");

		int lowest = 0;
		while (bit >= 0)
		{
			let fieldBit = GetFieldBit(name, bits[bit]);
			if (fieldBit < 0)
			{
				bit--;
				continue;
			}
			// Bits in a row are copied at once.
			int count = 1;
			while ((bit - count >= 0) && (GetFieldBit(name, bits[bit - count]) == fieldBit - count) && (fieldBit >= count))
				count++;
			let lowField = fieldBit - count + 1;
			lowest = bit - count + 1;
			if (count > 64)
				body.AppendF($"      Value.insertBits(op.extractBits({count}, {lowField}), {lowest});\n");
			else if (IsWide)
				body.AppendF($"      Value.insertBits(op.extractBitsAsZExtValue({count}, {lowField}), {lowest}, {count});\n");
			else
			{
				let mask = (uint64.MaxValue >> (64 - count)) << lowField;
				body.Append("      Value |= (op & 0x");
				mask.ToString(body, "x", null);
				body.Append(')');
				if (bit > fieldBit)
					body.AppendF($" << {bit - fieldBit}");
				else if (bit < fieldBit)
					body.AppendF($" >> {fieldBit - bit}");
				body.Append(";\n");
			}
			bit -= count;
		}
		offsetBody.AppendF($"      case {number}:\n        // op: {name}\n        return {lowest};\n");
		return true;
	}

	void AppendEncodingCases(CodeGenInstruction instruction, Record encoding, String body, String offsetBody)
	{
		let bits = encoding.GetBits("Inst").Bits;
		bool succeeded = true;
		let operands = scope String();
		for (let value in ref encoding.mValues)
		{
			// Fixed fields are not operands.
			if ((value.mKind == .NonconcreteOK) || value.mValue.IsComplete)
				continue;
			succeeded &= AppendOperand(instruction, bits, value.Name, body, operands);
		}
		if (!operands.IsEmpty)
			offsetBody.AppendF($"      switch (OpNum) {{\n{operands}      }}\n");
		if (!succeeded)
			mRecords.mDiag.Note(scope $"Dumping record for previous error:\n{instruction.mDef}");
		let postEncoder = instruction.mDef.GetString("PostEncoderMethod");
		if (!postEncoder.IsEmpty)
			body.AppendF($"      Value = {postEncoder}(MI, Value, STI);\n");
	}

	void AppendInstructionCases(CodeGenInstruction instruction, String body, String offsetBody)
	{
		let encodings = GetEncodings(instruction.mDef);
		if (encodings.IsEmpty)
		{
			AppendEncodingCases(instruction, instruction.mDef, body, offsetBody);
			return;
		}
		let sorted = scope List<(int mode, Record object)>();
		for (let encoding in encodings)
		{
			int position = 0;
			while ((position < sorted.Count) && (sorted[position].mode < encoding.mode))
				position++;
			if ((position < sorted.Count) && (sorted[position].mode == encoding.mode))
				mRecords.mDiag.Fatal(instruction.mDef.GetDef("EncodingInfos").mLocs, scope $"duplicate InstructionEncoding entry for HwMode {mTarget.mModes.GetName(encoding.mode)}: {encoding.object.Name}");
			sorted.Insert(position, encoding);
		}

		const String cGetMode = "      unsigned HwMode = STI.getHwMode(MCSubtargetInfo::HwMode_EncodingInfo);\n";
		const String cSwitch = "      switch (HwMode) {\n      default: llvm_unreachable(\"Unhandled HwMode\");\n";
		body.Append(cGetMode);
		body.Append("      switch (HwMode) {\n      default: llvm_unreachable(\"Unknown hardware mode!\"); break;\n");
		for (let encoding in sorted)
		{
			body.AppendF($"      case {encoding.mode}: InstBitsByHw = InstBits");
			if (encoding.mode != 0)
				body.AppendF($"_{mTarget.mModes.GetName(encoding.mode)}");
			body.Append("; break;\n");
		}
		body.Append("      };\n");
		if (IsWide)
			body.AppendF($"      Inst = APInt({mWidth}, ArrayRef(InstBitsByHw + TableIndex * {WordCount}, {WordCount}));\n      Value = Inst;\n");
		else
			body.Append("      Value = InstBitsByHw[TableIndex];\n");

		let cases = scope CaseMap(), offsetCases = scope CaseMap();
		for (let encoding in sorted)
		{
			let modeBody = scope String(), modeOffsetBody = scope String();
			AppendEncodingCases(instruction, encoding.object, modeBody, modeOffsetBody);
			let label = encoding.mode.ToString(.. scope .());
			cases.Add(modeBody, label);
			offsetCases.Add(modeOffsetBody, label);
		}
		body.Append(cSwitch);
		cases.Emit(body);
		body.Append("      }\n");
		offsetBody.Append(cGetMode, cSwitch);
		offsetCases.Emit(offsetBody);
		offsetBody.Append("      }\n");
	}

	/// Appends the bits of all instructions that do not depend on operands, in one mode.
	void AppendBaseValues(String os, Span<CodeGenInstruction> instructions, int mode)
	{
		os.Append("  static const uint64_t InstBits");
		if (mode != 0)
			os.AppendF($"_{mTarget.mModes.GetName(mode)}");
		os.Append("[] = {\n");
		let words = scope uint64[WordCount];
		for (let instruction in instructions)
		{
			var encoding = instruction.mDef;
			let encodings = GetEncodings(encoding);
			if (!encodings.IsEmpty)
			{
				encoding = null;
				for (let item in encodings)
				{
					if (item.mode == mode)
						encoding = item.object;
				}
			}
			words.SetAll(0);
			if (encoding != null)
			{
				for (let bit in encoding.GetBits("Inst").Bits)
				{
					let known = bit as BitInit;
					if ((known != null) && known.mValue)
						words[@bit.Index / 64] |= 1UL << (@bit.Index % 64);
				}
			}
			os.Append("    ");
			for (int i < words.Count)
				os.AppendF($"{(i > 0) ? ", " : ""}UINT64_C({words[i]})");
			os.AppendF($",\t// {instruction.Name}\n");
		}
		os.Append("  };\n");
	}

	public void Run(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "Machine Code Emitter");
		if (mTarget.HasVariableLengthEncodings)
		{
			scope VarLenCodeEmitterGen(mTarget).Run(os);
			return;
		}
		let instructions = mTarget.NonPseudoInstructions;
		if (instructions.IsEmpty)
			mRecords.mDiag.Fatal(scope $"{mTarget.Name} has no instructions with encodings");
		let modes = scope List<int>();
		for (let instruction in instructions)
		{
			let encodings = GetEncodings(instruction.mDef);
			if (encodings.IsEmpty)
				mWidth = Math.Max(mWidth, instruction.mDef.GetBits("Inst").Count);
			for (let encoding in encodings)
			{
				mWidth = Math.Max(mWidth, encoding.object.GetBits("Inst").Count);
				if (!modes.Contains(encoding.mode))
					modes.Add(encoding.mode);
			}
		}
		modes.Sort();

		os.AppendF($"{IsWide ? "void" : "uint64_t"} {mTarget.Name}MCCodeEmitter::getBinaryCodeForInstr(const MCInst &MI,\n    SmallVectorImpl<MCFixup> &Fixups,\n");
		if (IsWide)
			os.Append("    APInt &Inst,\n    APInt &Scratch,\n");
		os.Append("    const MCSubtargetInfo &STI) const {\n");
		AppendBaseValues(os, instructions, 0);
		for (let mode in modes)
		{
			if (mode != 0)
				AppendBaseValues(os, instructions, mode);
		}
		if (!modes.IsEmpty)
			os.Append("  const uint64_t *InstBitsByHw;\n");

		let cases = scope CaseMap(), offsetCases = scope CaseMap();
		for (let instruction in instructions)
		{
			let body = scope String(), offsetBody = scope String();
			AppendInstructionCases(instruction, body, offsetBody);
			let label = scope $"{instruction.mDef.GetString("Namespace")}::{instruction.Name}";
			cases.Add(body, label);
			offsetCases.Add(offsetBody, label);
		}

		os.AppendF($"""
			  constexpr unsigned FirstSupportedOpcode = {instructions[0].mEnumValue};

			  const unsigned opcode = MI.getOpcode();
			  if (opcode < FirstSupportedOpcode)
			    reportUnsupportedInst(MI);
			  unsigned TableIndex = opcode - FirstSupportedOpcode;

			""");
		if (IsWide)
		{
			os.AppendF($"  if (Scratch.getBitWidth() != {mWidth})\n    Scratch = Scratch.zext({mWidth});\n");
			os.AppendF($"  Inst = APInt({mWidth}, ArrayRef(InstBits + TableIndex * {WordCount}, {WordCount}));\n");
			os.Append("  APInt &Value = Inst;\n  APInt &op = Scratch;\n");
		}
		else
			os.Append("  uint64_t Value = InstBits[TableIndex];\n  uint64_t op = 0;\n  (void)op;  // suppress warning\n");
		os.Append("  switch (opcode) {\n");
		cases.Emit(os);
		os.Append("  default:\n    reportUnsupportedInst(MI);\n  }\n");
		os.Append(IsWide ? "  Inst = Value;\n" : "  return Value;\n");
		os.Append("}\n\n");

		os.Append("#ifdef GET_OPERAND_BIT_OFFSET\n#undef GET_OPERAND_BIT_OFFSET\n\n");
		os.AppendF($"uint32_t {mTarget.Name}MCCodeEmitter::getOperandBitOffset(const MCInst &MI,\n    unsigned OpNum,\n");
		os.Append("    const MCSubtargetInfo &STI) const {\n  switch (MI.getOpcode()) {\n");
		offsetCases.Emit(os);
		os.Append("  default:\n    reportUnsupportedInst(MI);\n  }\n  reportUnsupportedOperand(MI, OpNum);\n}\n\n");
		os.Append("#endif // GET_OPERAND_BIT_OFFSET\n\n");
	}
}
