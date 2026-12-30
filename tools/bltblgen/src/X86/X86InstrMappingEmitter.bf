// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/X86InstrMappingEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes tables from x86 instructions to others that do the same: shorter ones, ones that don't change the flags, and so on.
class X86InstrMappingEmitter
{
	struct Entry : this(CodeGenInstruction mOld, CodeGenInstruction mNew);

	RecordKeeper mRecords;
	CodeGenTarget mTarget ~ delete _;
	/// The instructions that can be in the tables.
	List<CodeGenInstruction> mInstructions = new .() ~ delete _;

	public this(RecordKeeper records)
	{
		mRecords = records;
		mTarget = new .(records);
		for (let instruction in mTarget.Instructions)
		{
			let def = instruction.mDef;
			// The encoding is only optimized to _REV instructions later.
			if (def.IsSubClassOf("X86Inst") && !def.GetBit("isAsmParserOnly") && !def.Name.EndsWith("_REV"))
				mInstructions.Add(instruction);
		}
	}

	/// The instruction with a name, or null.
	CodeGenInstruction Find(StringView name)
	{
		let def = mRecords.GetDef(name);
		return (def == null) ? null : mTarget.GetInstruction(def);
	}

	static void ReadNames(StringView text, HashSet<StringView> names)
	{
		for (let name in text.Split('\n'))
			names.Add(name);
	}

	/// Reads the pairs of a manual table.
	static void ReadPairs(StringView text, Dictionary<StringView, StringView> pairs)
	{
		for (let line in text.Split('\n'))
		{
			let space = line.IndexOf(' ');
			pairs[line.Substring(0, space)] = line.Substring(space + 1);
		}
	}

	/// The instruction that a manual table gives, or null if it has no entry.
	CodeGenInstruction FindManual(Dictionary<StringView, StringView> pairs, CodeGenInstruction old)
	{
		if (!pairs.TryGetValue(old.Name, let name))
			return null;
		let instruction = Find(name);
		if (instruction == null)
			mRecords.mDiag.Fatal(old.mDef, scope $"'{old.Name}' stands for '{name}', which does not exist");
		return instruction;
	}

	static void EmitTable(String os, Span<Entry> entries, StringView name, StringView macro)
	{
		os.AppendF($"\n#ifdef {macro}\nstatic const X86TableEntry {name}[] = {{\n");
		for (let entry in entries)
			os.AppendF($"  {{ X86::{entry.mOld.Name}, X86::{entry.mNew.Name} }},\n");
		os.AppendF($"}};\n\n#endif // {macro}\n\n");
	}

	/// Whether an instruction with a VEX encoding does the same.
	static bool IsMatch(X86InstructionInfo old, X86InstructionInfo other)
	{
		if ((old.mIsCodeGenOnly != other.mIsCodeGenOnly) || (old.mMap != other.mMap) || (old.mPrefix != other.mPrefix) ||
			(old.mHasVex4V != other.mHasVex4V) || (old.mHasVexL != other.mHasVexL) || (old.mHasRexW != other.mHasRexW) || (old.mForm != other.mForm))
			return false;
		let oldOperands = old.mInstruction.mOperands.mItems, operands = other.mInstruction.mOperands.mItems;
		if (operands.Count < oldOperands.Count)
			return false;
		for (int i < oldOperands.Count)
		{
			if ((oldOperands[i].mDef != operands[i].mDef) && !X86InstructionInfo.AreCompatible(oldOperands[i].mDef, operands[i].mDef))
				return false;
		}
		return true;
	}

	void EmitCompressTable(String os)
	{
		let manual = ReadPairs(X86ManualTables.cCompressible, .. scope .());
		let excluded = ReadNames(X86ManualTables.cNotCompressible, .. scope .());
		let candidates = scope List<X86InstructionInfo>();
		let vexInstructions = scope List<X86InstructionInfo>[256];
		defer
		{
			ClearAndDeleteItems!(candidates);
			for (let list in vexInstructions)
				DeleteContainerAndItems!(list);
		}
		for (let instruction in mInstructions)
		{
			let info = new X86InstructionInfo(instruction);
			let isNewDest = (info.mMap == X86InstructionInfo.cMap4) && info.mHasEvexB && info.mHasVex4V;
			if (info.mIsPromoted || excluded.Contains(instruction.Name))
				delete info;
			else if (info.mEncoding == .VEX)
			{
				ref List<X86InstructionInfo> list = ref vexInstructions[info.mOpcode];
				if (list == null)
					list = new .();
				list.Add(info);
			}
			else if ((info.mEncoding == .EVEX) && !info.mHasEvexK && !info.mHasEvexL2 &&
				(!info.mHasEvexB || isNewDest || (instruction.Name == "SETZUCCm")))
				candidates.Add(info);
			else
				delete info;
		}

		let entries = scope List<Entry>();
		/// The new instructions that need a feature, by the condition.
		let conditions = scope List<StringView>();
		let conditionInstructions = scope Dictionary<StringView, List<CodeGenInstruction>>();
		defer
		{
			for (let list in conditionInstructions.Values)
				delete list;
		}
		for (let info in candidates)
		{
			let name = info.mInstruction.Name;
			var found = FindManual(manual, info.mInstruction);
			if (found != null)
			{
			}
			else if (name.EndsWith("_EVEX"))
				found = Find(name.Substring(0, name.Length - 5));
			else if (!name.EndsWith("_ND") && (vexInstructions[info.mOpcode] != null))
			{
				for (let other in vexInstructions[info.mOpcode])
				{
					if (IsMatch(info, other))
					{
						found = other.mInstruction;
						break;
					}
				}
			}
			if (found == null)
				continue;
			entries.Add(.(info.mInstruction, found));
			for (let predicate in found.mDef.GetListOfDefs("Predicates", .. scope .()))
			{
				switch (predicate.Name)
				{
				case "HasAVXNECONVERT", "HasAVXVNNI", "HasAVXIFMA", "HasAVXVNNIINT8", "HasAVXVNNIINT16":
				default: continue;
				}
				let condition = predicate.GetString("CondString");
				if (!conditionInstructions.TryGetValue(condition, var list))
				{
					conditions.Add(condition);
					conditionInstructions[condition] = list = new .();
				}
				list.Add(found);
				break;
			}
		}

		const String cMacro = "GET_X86_COMPRESS_EVEX_TABLE";
		EmitTable(os, entries, "X86CompressEVEXTable", cMacro);
		os.AppendF($"\n#ifdef {cMacro}\nstatic bool checkPredicate(unsigned Opc, const X86Subtarget *Subtarget) {{\n");
		os.Append("  switch (Opc) {\n  default: return true;\n");
		conditions.Sort(scope (a, b) => StringView.Compare(a, b, false));
		for (let condition in conditions)
		{
			for (let instruction in conditionInstructions[condition])
				os.AppendF($"  case X86::{instruction.Name}:\n");
			os.AppendF($"    return {condition};\n");
		}
		os.AppendF($"  }}\n}}\n\n#endif // {cMacro}\n\n");
	}

	void EmitNoFlagsTable(String os)
	{
		bool ChangesFlags(CodeGenInstruction instruction)
		{
			for (let def in instruction.mImplicitDefs)
			{
				if (def.Name == "EFLAGS")
					return true;
			}
			return false;
		}
		let entries = scope List<Entry>();
		for (let instruction in mInstructions)
		{
			var name = instruction.Name;
			if (name.Contains("_NF"))
				continue;
			let isNewDest = name.EndsWith("_ND");
			if (isNewDest)
				name.RemoveFromEnd(3);
			let other = Find(scope $"{name}_NF{isNewDest ? "_ND" : ""}");
			if (other == null)
				continue;
			if (ChangesFlags(other))
				mRecords.mDiag.Fatal(other.mDef, scope $"EFLAGS should not be clobbered by {other.Name}");
			if (!ChangesFlags(instruction))
				mRecords.mDiag.Fatal(instruction.mDef, scope $"EFLAGS should be clobbered by {instruction.Name}");
			entries.Add(.(instruction, other));
		}
		EmitTable(os, entries, "X86NFTransformTable", "GET_X86_NF_TRANSFORM_TABLE");
	}

	void EmitNonNewDestTable(String os)
	{
		let manual = ReadPairs(X86ManualTables.cNonNewDest, .. scope .());
		let excluded = ReadNames(X86ManualTables.cNotNonNewDest, .. scope .());
		let entries = scope List<Entry>();
		for (let instruction in mInstructions)
		{
			let name = instruction.Name;
			if (excluded.Contains(name))
				continue;
			var other = FindManual(manual, instruction);
			if ((other == null) && name.EndsWith("_ND"))
			{
				other = Find(name.Substring(0, name.Length - 3));
				if ((other != null) && !X86InstructionInfo.IsRegister(other.mOperands[0].mDef))
					other = null;
			}
			if (other != null)
				entries.Add(.(instruction, other));
		}
		EmitTable(os, entries, "X86ND2NonNDTable", "GET_X86_ND2NONND_TABLE");
	}

	void EmitSSEToAVXTable(String os)
	{
		let manual = ReadPairs(X86ManualTables.cSSEToAVX, .. scope .());
		let entries = scope List<Entry>();
		for (let instruction in mInstructions)
		{
			let other = FindManual(manual, instruction) ?? Find(scope $"V{instruction.Name}");
			if (other != null)
				entries.Add(.(instruction, other));
		}
		EmitTable(os, entries, "X86SSE2AVXTable", "GET_X86_SSE2AVX_TABLE");
	}

	public void Run(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "X86 instruction mapping");
		os.Append("""
			struct X86TableEntry {
			  uint16_t OldOpc;
			  uint16_t NewOpc;
			  bool operator<(const X86TableEntry &RHS) const {
			    return OldOpc < RHS.OldOpc;
			  }  friend bool operator<(const X86TableEntry &TE, unsigned Opc) {
			    return TE.OldOpc < Opc;
			  }
			};


			""");
		EmitCompressTable(os);
		EmitNoFlagsTable(os);
		EmitNonNewDestTable(os);
		EmitSSEToAVXTable(os);
	}
}
