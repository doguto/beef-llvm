// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/X86MnemonicTables.cpp
using System;
using System.Collections;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes functions that tell whether an opcode has a mnemonic.
static class X86MnemonicTables
{
	public static void Emit(RecordKeeper records, String os)
	{
		let target = scope CodeGenTarget(records);
		let variant = target.AsmWriter.GetInt("Variant");
		let mnemonics = scope List<String>();
		let instructions = scope Dictionary<String, List<CodeGenInstruction>>();
		defer
		{
			ClearAndDeleteItems!(mnemonics);
			for (let list in instructions.Values)
				delete list;
		}
		let order = scope StringMapOrder();
		for (let instruction in target.Instructions)
		{
			let def = instruction.mDef;
			if (!def.IsSubClassOf("X86Inst"))
				continue;
			let info = scope X86InstructionInfo(instruction);
			// The prefixes are not instructions, and the assembly of instructions that cannot be parsed starts with the prefix.
			if (!info.IsDecodable || (info.mForm == .PrefixByte) || (def.GetString("AsmVariantName") == "NonParsable"))
				continue;
			let mnemonic = X86InstructionInfo.GetMnemonic(instruction, variant, .. scope .());
			if (!instructions.TryGetValue(mnemonic, var list))
			{
				let key = new String(mnemonic);
				mnemonics.Add(key);
				instructions[key] = list = new .();
				order.Add(key);
			}
			list.Add(instruction);
		}

		TableGenBackend.AppendSourceFileHeader(os, "X86 Mnemonic tables");
		os.Append("namespace llvm {\nnamespace X86 {\n\n");
		let positions = order.GetOrder(.. scope .());
		os.Append("#ifdef GET_X86_MNEMONIC_TABLES_H\n#undef GET_X86_MNEMONIC_TABLES_H\n\n");
		for (let position in positions)
			os.AppendF($"bool is{mnemonics[position]}(unsigned Opcode);\n");
		os.Append("#endif // GET_X86_MNEMONIC_TABLES_H\n\n#ifdef GET_X86_MNEMONIC_TABLES_CPP\n#undef GET_X86_MNEMONIC_TABLES_CPP\n\n");
		for (let position in positions)
		{
			let mnemonic = mnemonics[position];
			let list = instructions[mnemonic];
			os.AppendF($"bool is{mnemonic}(unsigned Opcode) {{\n");
			if (list.Count == 1)
			{
				os.AppendF($"\treturn Opcode == {list[0].Name};\n}}\n\n");
				continue;
			}
			os.Append("\tswitch (Opcode) {\n");
			for (let instruction in list)
				os.AppendF($"\tcase {instruction.Name}:\n");
			os.Append("\t\treturn true;\n\t}\n\treturn false;\n}\n\n");
		}
		os.Append("#endif // GET_X86_MNEMONIC_TABLES_CPP\n\n} // end namespace X86\n} // end namespace llvm");
	}
}
