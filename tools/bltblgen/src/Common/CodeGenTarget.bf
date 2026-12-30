// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/CodeGenTarget.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The target that the sources describe.
class CodeGenTarget
{
	public RecordKeeper mRecords;
	/// The record of the class Target.
	public Record mDef;
	public ValueTypes mValueTypes ~ delete _;
	public CodeGenHwModes mModes ~ delete _;
	CodeGenRegBank mRegBank ~ delete _;
	/// Owns the instructions.
	BumpAllocator mAlloc = new .() ~ delete _;
	Dictionary<Record, CodeGenInstruction> mInstructionOfDef = new .() ~ delete _;
	List<CodeGenInstruction> mInstructions = new .() ~ delete _;
	int mPseudoCount;
	public Span<Record> mMacroFusions;
	CodeGenSchedModels mSchedModels ~ delete _;
	/// Set by -asmparsernum and -asmwriternum.
	public static int sAsmParserNumber;
	public static int sAsmWriterNumber;

	public this(RecordKeeper records)
	{
		mRecords = records;
		mValueTypes = new .(records);
		mModes = new .(records);
		let targets = records.GetAllDerivedDefinitions("Target");
		if (targets.Length == 0)
			records.mDiag.Fatal("No 'Target' subclasses defined!");
		if (targets.Length != 1)
			records.mDiag.Fatal("Multiple subclasses of Target defined!");
		mDef = targets[0];
		mMacroFusions = records.GetAllDerivedDefinitions("Fusion");
	}

	public StringView Name => mDef.Name;

	public CodeGenRegBank RegBank => mRegBank ?? (mRegBank = new .(mRecords, mModes, mValueTypes));

	/// The number of pseudo instructions that only this target has.
	public int PseudoCount => mPseudoCount;
	public CodeGenSchedModels SchedModels => mSchedModels ?? (mSchedModels = new .(mRecords, this));

	/// The definition of one of the ways to write assembly.
	public Record AsmWriter => GetAsmDef("AssemblyWriters", "AsmWriter", sAsmWriterNumber);
	public Record AsmParser => GetAsmDef("AssemblyParsers", "AsmParser", sAsmParserNumber);

	Record GetAsmDef(StringView field, StringView kind, int number)
	{
		let defs = mDef.GetListOfDefs(field, .. scope .());
		if (number >= defs.Count)
			mRecords.mDiag.Fatal(scope $"Target does not have an {kind} #{number}!");
		return defs[number];
	}

	/// The register class for an operand, or null if it has none.
	public static Record AsRegClassLike(Record def)
	{
		if (def.IsSubClassOf("RegisterOperand"))
			return def.GetDef("RegClass");
		return def.IsSubClassOf("RegisterClassLike") ? def : null;
	}

	void ReadInstructions()
	{
		if (!mInstructionOfDef.IsEmpty)
			return;
		let defs = mRecords.GetAllDerivedDefinitions("Instruction");
		if (defs.Length <= 2)
			mRecords.mDiag.Fatal("No 'Instruction' subclasses defined!");
		for (let def in defs)
			mInstructionOfDef.Add(def, new:mAlloc .(def));
	}

	public CodeGenInstruction GetInstruction(Record def)
	{
		ReadInstructions();
		return mInstructionOfDef[def];
	}

	/// All instructions in the order of their numbers: those of all targets, then pseudo instructions, then the others.
	public List<CodeGenInstruction> Instructions
	{
		get
		{
			if (!mInstructions.IsEmpty)
				return mInstructions;
			ReadInstructions();
			for (let name in TargetOpcodes.cNames)
			{
				let def = mRecords.GetDef(name);
				CodeGenInstruction instruction = null;
				if (def != null)
					mInstructionOfDef.TryGetValue(def, out instruction);
				if (instruction == null)
					mRecords.mDiag.Fatal(scope $"Could not find '{name}' instruction!");
				mInstructions.Add(instruction);
			}
			let own = scope List<CodeGenInstruction>();
			for (let instruction in mInstructionOfDef.Values)
			{
				if ((instruction.mNamespace != "TargetOpcode") && !instruction.mDef.IsSubClassOf("TargetSpecializedStandardPseudoInstruction"))
				{
					own.Add(instruction);
					mPseudoCount += instruction.mIsPseudo ? 1 : 0;
				}
			}
			own.Sort(scope (a, b) => (a.mIsPseudo != b.mIsPseudo) ? (a.mIsPseudo ? -1 : 1) : StringView.Compare(a.Name, b.Name, false));
			mInstructions.AddRange(own);
			for (let instruction in mInstructions)
				instruction.mEnumValue = @instruction.Index;
			return mInstructions;
		}
	}

	/// Appends the name of a record with its namespace, if it has one.
	public static void AppendQualifiedName(String strBuffer, Record def)
	{
		if (def.GetValue("Namespace") != null)
		{
			let nameSpace = def.GetString("Namespace");
			if (!nameSpace.IsEmpty)
				strBuffer.AppendF($"{nameSpace}::");
		}
		strBuffer.Append(def.Name);
	}
}

static class CodeGenTypes
{
	/// The smallest unsigned type for numbers up to a limit.
	public static StringView GetMinimalType(uint64 limit)
	{
		if (limit > 0xFFFFFFFF)
			return "uint64_t";
		if (limit > 0xFFFF)
			return "uint32_t";
		return (limit > 0xFF) ? "uint16_t" : "uint8_t";
	}
}
