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
	Dictionary<Record, ValueTypeByHwMode> mTypeOfDef = new .() ~ DeleteDictionaryAndValues!(_);
	/// Owns the instructions.
	BumpAllocator mAlloc = new .() ~ delete _;
	Dictionary<Record, CodeGenInstruction> mInstructionOfDef = new .() ~ delete _;
	/// The only type of registers, or MVT::Other.
	Dictionary<Record, int32> mTypeOfRegister = new .() ~ delete _;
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

	/// The namespace of the instructions, or empty if there are none.
	public StringView InstructionNamespace
	{
		get
		{
			for (let instruction in Instructions)
			{
				if (instruction.mNamespace != "TargetOpcode")
					return instruction.mNamespace;
			}
			return "";
		}
	}

	/// The definition of one of the ways to write assembly.
	public Record AsmWriter => GetAsmDef("AssemblyWriters", "AsmWriter", sAsmWriterNumber);
	public Record AsmParser => GetAsmDef("AssemblyParsers", "AsmParser", sAsmParserNumber);

	/// Adds the ways to write assembly that the parser accepts.
	public void GetAsmParserVariants(List<Record> variants) => mDef.GetListOfDefs("AssemblyParserVariants", variants);

	/// The classes that stand for a register class in each hardware mode.
	public Span<Record> RegClassesByHwMode => mRecords.GetAllDerivedDefinitions("RegClassByHwMode");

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

	/// Adds the types that any class with a register has.
	public void GetRegisterTypes(Record def, List<ValueTypeByHwMode> types)
	{
		let reg = RegBank.GetReg(def);
		for (let cls in RegBank.mRegClasses)
		{
			if (!cls.Contains(reg))
				continue;
			types: for (let type in cls.mTypes)
			{
				for (let other in types)
				{
					if (other.CompareTo(type) == 0)
						continue types;
				}
				types.Add(type);
			}
		}
		types.Sort(scope (a, b) => a.CompareTo(b));
	}

	/// The type of the first implicit result of an instruction, or MVT::Other if there is none or several are possible.
	public int32 GetImplicitDefType(CodeGenInstruction instruction)
	{
		if (instruction.mImplicitDefs.IsEmpty)
			return mValueTypes.mOther;
		let def = instruction.mImplicitDefs[0];
		if (!mTypeOfRegister.TryGetValue(def, var type))
		{
			let types = GetRegisterTypes(def, .. scope .());
			type = ((types.Count == 1) && types[0].IsSimple) ? types[0].mItems[0].value : mValueTypes.mOther;
			mTypeOfRegister.Add(def, type);
		}
		return type;
	}

	/// The type that a ValueType record stands for.
	public ValueTypeByHwMode GetValueType(Record def)
	{
		if (mTypeOfDef.TryAdd(def, let key, let type))
			*type = new .(def, mModes, mValueTypes);
		return *type;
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

	/// The instructions that have an encoding.
	public Span<CodeGenInstruction> NonPseudoInstructions
	{
		get
		{
			let start = Instructions.Count - mInstructions.Count + TargetOpcodes.cNames.Count + mPseudoCount;
			return .(mInstructions.Ptr + start, mInstructions.Count - start);
		}
	}

	/// Whether the encodings are DAGs instead of bits.
	public bool HasVariableLengthEncodings
	{
		get
		{
			for (let instruction in Instructions)
			{
				if (instruction.HasVariableLengthEncoding)
					return true;
			}
			return false;
		}
	}

	/// Reverses the encodings if the target gives them from the lowest bit to the highest.
	public void ReverseLittleEndianEncodings()
	{
		if (!mDef.GetDef("InstructionSet").GetBit("isLittleEndianEncoding"))
			return;
		for (let def in mRecords.GetAllDerivedDefinitions("InstructionEncoding"))
		{
			if ((def.GetString("Namespace") == "TargetOpcode") || def.GetBit("isPseudo"))
				continue;
			let bits = def.GetBits("Inst");
			if (bits.Count % 2 != 0)
				mRecords.mDiag.Fatal(def, scope $"'{def.Name}': a little-endian encoding with {bits.Count} bits is not supported");
			let reversed = scope List<Init>(bits.Count);
			for (int i = bits.Count - 1; i >= 0; i--)
				reversed.Add(bits.Bits[i]);
			def.GetValue("Inst").SetValue(BitsInit.Get(mRecords, reversed));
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
