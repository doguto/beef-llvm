// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Basic/TargetLibraryInfoEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the names and signatures of the library functions that optimizations know.
class TargetLibraryInfoEmitter
{
	RecordKeeper mRecords;
	List<Record> mFunctions = new .() ~ delete _;

	public this(RecordKeeper records)
	{
		mRecords = records;
		GetInOrder("TargetLibCall", mFunctions);
	}

	/// Gets the records of a class in the order of the source.
	void GetInOrder(StringView className, List<Record> defs)
	{
		defs.AddRange(mRecords.GetAllDerivedDefinitions(className));
		defs.Sort(scope (a, b) => a.mId <=> b.mId);
	}

	static void BeginSection(String os, StringView name) => os.AppendF($"#ifdef GET_TARGET_LIBRARY_INFO_{name}\n#undef GET_TARGET_LIBRARY_INFO_{name}\n");

	void EmitEnum(String os)
	{
		BeginSection(os, "ENUM");
		os.Append("enum LibFunc : unsigned {\n  NotLibFunc = 0,\n");
		for (let func in mFunctions)
			os.AppendF($"  LibFunc_{func.Name},\n");
		os.Append("  NumLibFuncs,\n  End_LibFunc = NumLibFuncs,\n");
		if (mFunctions.IsEmpty)
			os.Append("  Begin_LibFunc = NotLibFunc,\n");
		else
			os.AppendF($"  Begin_LibFunc = LibFunc_{mFunctions[0].Name},\n");
		os.Append("};\n#endif\n\n");
	}

	void EmitStringTable(String os)
	{
		let table = scope StringToOffsetTable();
		for (let func in mFunctions)
			table.Add(func.GetString("String"));
		BeginSection(os, "STRING_TABLE");
		table.EmitDefinition(os, "StandardNamesStrTable", "TargetLibraryInfoImpl::", false);
		let count = mFunctions.Count + 1;
		os.AppendF($"\nconst llvm::StringTable::Offset TargetLibraryInfoImpl::StandardNamesOffsets[{count}] = {{\n  0, //\n");
		for (let func in mFunctions)
		{
			let name = func.GetString("String");
			os.AppendF($"  {table.Add(name)}, // {name}\n");
		}
		os.AppendF($"}};\nconst uint8_t TargetLibraryInfoImpl::StandardNamesSizeTable[{count}] = {{\n  0,\n");
		for (let func in mFunctions)
			os.AppendF($"  {func.GetString("String").Length},\n");
		os.Append("};\n#endif\n\n");
		BeginSection(os, "IMPL_DECL");
		os.Append("LLVM_ABI static const llvm::StringTable StandardNamesStrTable;\n");
		os.AppendF($"LLVM_ABI static const llvm::StringTable::Offset StandardNamesOffsets[{count}];\n");
		os.AppendF($"LLVM_ABI static const uint8_t StandardNamesSizeTable[{count}];\n#endif\n\n");
	}

	static void GetSignature(Record func, List<StringView> signature)
	{
		if (let returnType = func.GetOptionalDef("ReturnType"))
			signature.Add(returnType.Name);
		for (let type in func.GetListOfDefs("ArgumentTypes", .. scope .()))
			signature.Add(type.Name);
	}

	void EmitSignatures(String os)
	{
		let types = GetInOrder("FuncArgType", .. scope .());
		let table = scope SequenceToOffsetTable<StringView>("NoFuncArgType");
		let none = scope StringView[1]("Void");
		table.Add(none);
		for (let func in mFunctions)
			table.Add(GetSignature(func, .. scope .()));
		table.Layout();

		BeginSection(os, "SIGNATURE_TABLE");
		os.Append("enum FuncArgTypeID : char {\n  NoFuncArgType = 0,\n");
		for (let type in types)
			os.AppendF($"  {type.Name},\n");
		os.Append("};\nstatic const FuncArgTypeID SignatureTable[] = {\n");
		table.Emit(os, scope (strBuffer, item) => strBuffer.Append(item));
		os.AppendF($"}};\nstatic const uint16_t SignatureOffset[] = {{\n  {table.Get(none)}, //\n");
		for (let func in mFunctions)
			os.AppendF($"  {table.Get(GetSignature(func, .. scope .()))}, // {func.Name}\n");
		os.Append("};\n#endif\n\n");
	}

	public void Run(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "Target Library Info Source Fragment", mRecords);
		EmitEnum(os);
		EmitStringTable(os);
		EmitSignatures(os);
	}
}
