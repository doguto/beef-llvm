// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of emitOperandNameMappings of llvm/utils/TableGen/InstrInfoEmitter.cpp
using System;
using System.Collections;

namespace bltblgen;

/// Writes the functions that find operands by their names, and the other way around.
class OperandNameEmitter
{
	CodeGenTarget mTarget;
	List<StringView> mNames = new .() ~ delete _;
	/// For each name the number of the operand, or -1. Names at the end can be missing.
	List<List<int>> mRows = new .() ~ DeleteContainerAndItems!(_);
	/// The row of each instruction.
	List<int> mRowOfInstruction = new .() ~ delete _;
	int mMaxOperand;

	public this(CodeGenTarget target)
	{
		mTarget = target;
		// The first row is for instructions whose operands can't be found by name.
		mRows.Add(new .());
		let numbers = scope Dictionary<StringView, int>();
		let rowOfText = scope Dictionary<String, int>();
		rowOfText.Add("", 0);
		for (let instruction in target.Instructions)
		{
			if ((@instruction.Index < TargetOpcodes.cNames.Count) || !instruction.mDef.GetBit("UseNamedOperandTable"))
			{
				mRowOfInstruction.Add(0);
				continue;
			}
			let row = new List<int>();
			for (let operand in instruction.mOperands.mItems)
			{
				if (numbers.TryAdd(operand.mName, mNames.Count))
					mNames.Add(operand.mName);
				let number = numbers[operand.mName];
				while (row.Count <= number)
					row.Add(-1);
				row[number] = operand.mFirstMIOperand;
				mMaxOperand = Math.Max(mMaxOperand, operand.mFirstMIOperand);
			}
			let text = scope:: String();
			for (let operand in row)
				text.AppendF($"{operand},");
			if (rowOfText.TryAdd(text, mRows.Count))
			{
				mRowOfInstruction.Add(mRows.Count);
				mRows.Add(row);
			}
			else
			{
				mRowOfInstruction.Add(rowOfText[text]);
				delete row;
			}
		}
	}

	public void Run(String os)
	{
		let nameSpaceName = scope $"llvm::{mTarget.InstructionNamespace}";
		{
			let ifDef = CodeScope.IfDef(os, "GET_INSTRINFO_OPERAND_ENUM");
			defer delete ifDef;
			let nameSpace = CodeScope.Namespace(os, nameSpaceName);
			defer delete nameSpace;
			os.AppendF($"enum class OpName : {CodeGenTypes.GetMinimalType((.)mNames.Count)} {{\n");
			for (let name in mNames)
				os.AppendF($"  {name} = {@name.Index},\n");
			os.AppendF($"  NUM_OPERAND_NAMES = {mNames.Count},\n}}; // enum class OpName\n\n");
			os.Append("LLVM_READONLY int16_t getNamedOperandIdx(uint16_t Opcode, OpName Name);\nLLVM_READONLY OpName getOperandIdxName(uint16_t Opcode, int16_t Idx);\n");
		}

		let ifDef = CodeScope.IfDef(os, "GET_INSTRINFO_NAMED_OPS");
		defer delete ifDef;
		let nameSpace = CodeScope.Namespace(os, nameSpaceName);
		defer delete nameSpace;
		let type = (mRows.Count <= 256) ? "uint8_t" : "uint16_t";
		os.AppendF($"LLVM_READONLY static {type} getInstructionIndexForOpLookup(uint16_t Opcode) {{\n  static constexpr {type} InstructionIndex[] = {{");
		for (let row in mRowOfInstruction)
			os.AppendF($"{(@row.Index % 16 == 0) ? "\n    " : " "}{row},");
		os.Append("\n  };\n  return InstructionIndex[Opcode];\n}\n");

		os.Append("LLVM_READONLY int16_t getNamedOperandIdx(uint16_t Opcode, OpName Name) {\n  assert(Name != OpName::NUM_OPERAND_NAMES);\n");
		if (mNames.IsEmpty)
			os.Append("  return -1;\n}\n");
		else
		{
			os.AppendF($"  static constexpr {(mMaxOperand <= 127) ? "int8_t" : "int16_t"} OperandMap[][{mNames.Count}] = {{\n");
			for (let row in mRows)
			{
				os.Append("    {");
				for (int i < mNames.Count)
					os.AppendF($"{(i < row.Count) ? row[i] : -1}, ");
				os.Append("},\n");
			}
			os.Append("  };\n  unsigned InstrIdx = getInstructionIndexForOpLookup(Opcode);\n  return OperandMap[InstrIdx][(unsigned)Name];\n}\n");
		}

		os.AppendF($"LLVM_READONLY OpName getOperandIdxName(uint16_t Opcode, int16_t Idx) {{\n  assert(Idx >= 0 && Idx < {mMaxOperand + 1});\n");
		os.AppendF($"  static constexpr OpName OperandMap[][{mMaxOperand + 1}] = {{\n");
		for (let row in mRows)
		{
			let names = scope int[mMaxOperand + 1];
			for (var name in ref names)
				name = -1;
			for (let operand in row)
			{
				if (operand >= 0)
					names[operand] = @operand.Index;
			}
			os.Append("    {");
			for (let name in names)
				os.AppendF($"OpName::{(name < 0) ? "NUM_OPERAND_NAMES" : mNames[name]}, ");
			os.Append("},\n");
		}
		os.Append("  };\n  unsigned InstrIdx = getInstructionIndexForOpLookup(Opcode);\n  return OperandMap[InstrIdx][(unsigned)Idx];\n}\n");
	}
}
