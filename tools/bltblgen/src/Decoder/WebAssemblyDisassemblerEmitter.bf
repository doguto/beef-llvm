// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/WebAssemblyDisassemblerEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the tables of the WebAssembly disassembler, which finds instructions by their first bytes.
static class WebAssemblyDisassemblerEmitter
{
	const int cTableSize = 256;

	/// The instructions for each opcode after a prefix.
	class Table
	{
		public int mPrefix;
		/// Null for opcodes that only instructions without a stack form have.
		public Dictionary<int, CodeGenInstruction> mInstructions = new .() ~ delete _;
	}

	/// Whether an instruction should be shown in place of another one with the same opcode.
	static bool IsBetter(CodeGenInstruction instruction, CodeGenInstruction other)
	{
		if (other.mDef.GetBit("IsCanonical"))
			return false;
		return instruction.mDef.GetBit("IsCanonical") || (instruction.mAsmString.Length < other.mAsmString.Length);
	}

	static void ReadTables(CodeGenTarget target, List<Table> tables)
	{
		for (let instruction in target.Instructions)
		{
			let def = instruction.mDef;
			if (def.GetValue("Inst") == null)
				continue;
			if (!(def.GetBits("Inst").ToInt() case .Ok(let value)))
				target.mRecords.mDiag.Fatal(def, scope $"'{def.Name}': the opcode is not constant");
			let opcode = (int)(uint32)value;
			if (opcode == 0xFFFFFFFF)
				continue;
			let shift = (opcode <= 0xFFFF) ? 8 : 16;
			let prefix = opcode >> shift;
			int position = 0;
			while ((position < tables.Count) && (tables[position].mPrefix < prefix))
				position++;
			if ((position == tables.Count) || (tables[position].mPrefix != prefix))
				tables.Insert(position, new .() { mPrefix = prefix });
			if (tables[position].mInstructions.TryAdd(opcode & ((1 << shift) - 1), ?, let entry))
				*entry = null;
			if (def.GetBit("StackBased") && ((*entry == null) || IsBetter(instruction, *entry)))
				*entry = instruction;
		}
	}

	/// The position of the first occurrence of a sequence, or the count of all items.
	static int Find(List<StringView> items, List<StringView> sequence)
	{
		starts: for (int start = 0; start + sequence.Count <= items.Count; start++)
		{
			for (int i < sequence.Count)
			{
				if (items[start + i] != sequence[i])
					continue starts;
			}
			return start;
		}
		return items.Count;
	}

	public static void Run(CodeGenTarget target, String os)
	{
		let tables = scope List<Table>();
		defer { ClearAndDeleteItems!(tables); }
		ReadTables(target, tables);
		os.Append("""

			#include "MCTargetDesc/WebAssemblyMCTargetDesc.h"

			namespace {
			enum EntryType : uint8_t { ET_Unused, ET_Prefix, ET_Instruction };

			struct WebAssemblyInstruction {
			  uint16_t Opcode;
			  EntryType ET;
			  uint8_t NumOperands;
			  uint16_t OperandStart;
			};
			} // end anonymous namespace


			""");
		let operandTypes = scope List<StringView>(), current = scope List<StringView>();
		for (let table in tables)
		{
			os.AppendF($"constexpr WebAssemblyInstruction InstructionTable{table.mPrefix}[] = {{\n");
			for (int opcode < cTableSize)
			{
				if (table.mInstructions.TryGetValue(opcode, let instruction))
				{
					if (instruction == null)
						target.mRecords.mDiag.Fatal(scope $"opcode {opcode} after prefix {table.mPrefix} has no instruction for the stack");
					os.Append("  // 0x");
					opcode.ToString(os, "x", null);
					current.Clear();
					for (let operand in instruction.mOperands.mItems)
						current.Add(operand.mOperandType);
					let start = Find(operandTypes, current);
					if (start == operandTypes.Count)
						operandTypes.AddRange(current);
					os.AppendF($": {instruction.mAsmString}\n  {{ {instruction.mEnumValue}, ET_Instruction, {current.Count}, {start}  }},\n");
					continue;
				}
				bool isPrefix = false;
				if ((opcode > 0) && (table.mPrefix == 0))
				{
					for (let other in tables)
						isPrefix |= other.mPrefix == opcode;
				}
				os.AppendF($"  {{ 0, {isPrefix ? "ET_Prefix" : "ET_Unused"}, 0, 0  }},\n");
			}
			os.Append("};\n\n");
		}
		os.Append("constexpr uint8_t OperandTable[] = {\n");
		for (let type in operandTypes)
			os.AppendF($"  {type},\n");
		os.Append("""
			};


			constexpr struct {
			  uint8_t Prefix;
			  const WebAssemblyInstruction *Table;
			} PrefixTable[] = {

			""");
		for (let table in tables)
		{
			if (table.mPrefix != 0)
				os.AppendF($"  {{ {table.mPrefix}, InstructionTable{table.mPrefix} }},\n");
		}
		os.Append("};\n");
	}
}
