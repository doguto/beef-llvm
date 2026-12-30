// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/VarLenCodeEmitterGen.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the function that encodes instructions whose encodings are DAGs.
class VarLenCodeEmitterGen
{
	/// The mode of encodings that do not depend on the hardware mode.
	const int cAnyMode = -1;

	RecordKeeper mRecords;
	CodeGenTarget mTarget;
	/// The modes with encodings of their own, or just cAnyMode.
	List<int> mModes = new .() ~ delete _;
	Dictionary<Record, List<(int mode, VarLenInst encoding)>> mEncodings = new .() ~ delete _;
	BumpAllocator mAlloc = new .() ~ delete _;

	public this(CodeGenTarget target)
	{
		mTarget = target;
		mRecords = target.mRecords;
	}

	static bool HasEncoding(Record def) => (def.GetString("Namespace") != "TargetOpcode") && !def.GetBit("isPseudo");

	/// Appends what the names of the variables of a mode end with.
	void AppendSuffix(String strBuffer, int mode)
	{
		if (mode != cAnyMode)
			strBuffer.AppendF($"_{mTarget.mModes.GetName(mode)}");
	}

	/// The encoding in a mode, or null if there is none.
	VarLenInst GetEncoding(Record def, int mode)
	{
		for (let item in mEncodings[def])
		{
			if ((item.mode == mode) || (item.mode == cAnyMode))
				return item.encoding;
		}
		return null;
	}

	public void Run(String os)
	{
		for (let instruction in mTarget.Instructions)
		{
			let def = instruction.mDef;
			if (!HasEncoding(def))
				continue;
			let encodings = new:mAlloc List<(int mode, VarLenInst encoding)>();
			mEncodings.Add(def, encodings);
			let select = def.GetOptionalDef("EncodingInfos");
			if (select == null)
			{
				encodings.Add((cAnyMode, new:mAlloc .(def)));
				continue;
			}
			for (let item in mTarget.mModes.GetSelect(select))
			{
				if (item.mode == 0)
					mRecords.mDiag.Fatal(def, scope $"'{def.Name}': an encoding of variable length for the default mode is not supported");
				if (!mModes.Contains(item.mode))
					mModes.Add(item.mode);
				encodings.Add((item.mode, new:mAlloc .(item.object)));
			}
		}
		if (mModes.IsEmpty)
			mModes.Add(cAnyMode);
		mModes.Sort();

		os.AppendF($"void {mTarget.Name}MCCodeEmitter::getBinaryCodeForInstr(const MCInst &MI,\n    SmallVectorImpl<MCFixup> &Fixups,\n");
		os.Append("    APInt &Inst,\n    APInt &Scratch,\n    const MCSubtargetInfo &STI) const {\n");
		for (let mode in mModes)
			AppendBaseValues(os, mode);
		if (mModes.Count > 1)
			os.Append("  unsigned Mode = STI.getHwMode();\n");
		for (let mode in mModes)
		{
			let suffix = AppendSuffix(.. scope .(), mode);
			os.AppendF($"""
				  auto getInstBits{suffix} = [&](unsigned Opcode) -> APInt {{
				    unsigned NumBits = Index{suffix}[Opcode][0];
				    if (!NumBits)
				      return APInt::getZeroWidth();
				    unsigned Idx = Index{suffix}[Opcode][1];
				    ArrayRef<uint64_t> Data(&InstBits{suffix}[Idx], APInt::getNumWords(NumBits));
				    return APInt(NumBits, Data);
				  }};

				""");
		}

		let cases = scope CaseMap();
		for (let def in mRecords.GetAllDerivedDefinitions("Instruction"))
		{
			if (HasEncoding(def))
				cases.Add(AppendInstructionCases(.. scope .(), def), scope $"{def.GetString("Namespace")}::{def.Name}");
		}
		os.Append("  const unsigned opcode = MI.getOpcode();\n  switch (opcode) {\n");
		cases.Emit(os);
		os.Append("  default:\n    reportUnsupportedInst(MI);\n  }\n}\n\n");
	}

	/// Appends the bits of all instructions that do not depend on operands, and an index to them.
	void AppendBaseValues(String os, int mode)
	{
		let suffix = AppendSuffix(.. scope .(), mode);
		let storage = scope $"  static const uint64_t InstBits{suffix}[] = {{\n";
		os.AppendF($"  static const unsigned Index{suffix}[][2] = {{\n");
		int wordIndex = 0;
		for (let instruction in mTarget.Instructions)
		{
			let def = instruction.mDef;
			if (!HasEncoding(def))
			{
				os.Append("    {/*NumBits*/0, /*Index*/0},\n");
				continue;
			}
			let encoding = GetEncoding(def, mode);
			if (encoding == null)
			{
				os.AppendF($"    {{/*NumBits*/0, /*Index*/0}},\t// {def.Name} no encoding\n");
				continue;
			}
			let words = scope uint64[(encoding.mWidth + 63) / 64];
			int bit = 0;
			void Add(Init init)
			{
				if (((BitInit)init).mValue)
					words[bit / 64] |= 1UL << (bit % 64);
				bit++;
			}
			for (let segment in encoding.mSegments)
			{
				if (let bits = segment.mFixed as BitsInit)
				{
					for (let init in bits.Bits)
						Add(init);
				}
				else if (segment.mFixed != null)
					Add(segment.mFixed);
				else
					bit += segment.mWidth;
			}
			os.AppendF($"    {{/*NumBits*/{encoding.mWidth}, /*Index*/{words.IsEmpty ? 0 : wordIndex}}},\t// {def.Name}\n");
			wordIndex += words.Count;
			if (words.IsEmpty)
				continue;
			storage.Append("    ");
			for (let word in words)
				storage.AppendF($"UINT64_C({word}),");
			storage.AppendF($"\t// {def.Name}\n");
		}
		os.AppendF($"    {{/*NumBits*/0, /*Index*/0}}\n  }};\n{storage}    UINT64_C(0)\n  }};\n");
	}

	void AppendInstructionCases(String os, Record def)
	{
		let encodings = mEncodings[def];
		if ((encodings.Count == 1) && (encodings[0].mode == cAnyMode))
		{
			AppendEncoding(os, def, mModes[0], encodings[0].encoding, "      ");
			return;
		}
		os.Append("      switch (Mode) {\n      default: llvm_unreachable(\"Unhandled Mode\");\n");
		for (let mode in mModes)
		{
			os.AppendF($"      case {mode}: {{\n");
			let encoding = GetEncoding(def, mode);
			if (encoding == null)
				os.Append("        llvm_unreachable(\"Undefined encoding in this mode\");\n");
			else
				AppendEncoding(os, def, mode, encoding, "        ");
			os.Append("        break;\n      }\n");
		}
		os.Append("      }\n");
	}

	void AppendEncoding(String os, Record def, int mode, VarLenInst encoding, StringView indent)
	{
		let operands = mTarget.GetInstruction(def).mOperands;
		if (encoding.mHasOperands)
		{
			int scratchWidth = 0;
			for (let segment in encoding.mSegments)
			{
				if (segment.mFixed == null)
					scratchWidth = Math.Max(scratchWidth, segment.mWidth + segment.mLowBit);
			}
			os.AppendF($"{indent}if (Scratch.getBitWidth() < {scratchWidth}) {{ Scratch = Scratch.zext({scratchWidth}); }}\n");
		}
		os.AppendF($"{indent}Inst = getInstBits{AppendSuffix(.. scope .(), mode)}(opcode);\n");
		int offset = 0;
		for (let segment in encoding.mSegments)
		{
			if (segment.mFixed == null)
			{
				let position = operands.Parse(segment.mOperand);
				let number = operands.Flatten(position);
				let encoder = segment.mEncoder.IsEmpty ? operands[position.mOperand].mEncoderMethods[position.mPart] : segment.mEncoder;
				os.AppendF($"{indent}Scratch.clearAllBits();\n{indent}// op: {segment.mOperand.Substring(1)}\n{indent}");
				if (encoder.IsEmpty)
					os.AppendF($"getMachineOpValue(MI, MI.getOperand({number})");
				else
					os.AppendF($"{encoder}(MI, /*OpIdx=*/{number}");
				os.AppendF($", /*Pos=*/{offset}, Scratch, Fixups, STI);\n");
				os.AppendF($"{indent}Inst.insertBits(Scratch.extractBits({segment.mWidth}, {segment.mLowBit}), {offset});\n");
			}
			offset += segment.mWidth;
		}
		let postEncoder = def.GetString("PostEncoderMethod");
		if (!postEncoder.IsEmpty)
			os.AppendF($"{indent}Inst = {postEncoder}(MI, Inst, STI);\n");
	}
}
