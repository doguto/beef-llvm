// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/DXILEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the operations of DXIL, the IR of DirectX.
class DXILEmitter
{
	class Operation
	{
		public Record mDef;
		public int mCode;
		public StringView mClass;
		/// The type of the result and then those of the arguments.
		public List<Record> mTypes = new .() ~ delete _;
		/// The first argument whose type can vary, or 0 for only the result, or -1.
		public int mOverloadIndex = -1;

		public StringView Name => mDef.Name;
	}

	RecordKeeper mRecords;
	/// Sorted by code.
	List<Operation> mOperations = new .() ~ DeleteContainerAndItems!(_);

	public this(RecordKeeper records)
	{
		mRecords = records;
		for (let def in records.GetAllDerivedDefinitions("DXILOp"))
			mOperations.Add(ReadOperation(def));
		UnstableSort.Sort(mOperations, scope (a, b) => a.mCode <=> b.mCode);
		for (int i = 1; i < mOperations.Count; i++)
		{
			if (mOperations[i].mCode == mOperations[i - 1].mCode)
				records.mDiag.Fatal(scope $"Duplicate opcode: {mOperations[i].mCode}");
		}
	}

	Operation ReadOperation(Record def)
	{
		let result = new Operation() { mDef = def, mCode = def.GetInt("OpCode"), mClass = def.GetDef("OpClass").Name };
		result.mTypes.Add(def.GetDef("result"));
		def.GetListOfDefs("arguments", result.mTypes);
		for (let type in result.mTypes)
		{
			if ((type.GetInt("isOverload") != 0) && (result.mOverloadIndex <= 0))
				result.mOverloadIndex = @type.Index;
		}
		if (def.GetListOfDefs("stages", .. scope .()).IsEmpty)
			mRecords.mDiag.Fatal(def, scope $"Atleast one specification of valid stage for {def.Name} is required");
		if (result.mClass == "UnknownOpClass")
			mRecords.mDiag.Fatal(def, scope $"Unspecified DXIL OpClass for DXIL operation - {def.Name}");
		return result;
	}

	static int GetVersionPart(Record def, StringView part) => def.GetDef("dxil_version").GetInt(part);

	static void AppendVersion(String strBuffer, Record def) => strBuffer.AppendF($"{GetVersionPart(def, "Major")}, {GetVersionPart(def, "Minor")}");

	/// Gets records that each start to hold with a version, in the order of the versions.
	static void GetByVersion(Record def, StringView field, List<Record> result)
	{
		def.GetListOfDefs(field, result);
		UnstableSort.Sort(result, scope (a, b) =>
			{
				let order = GetVersionPart(a, "Major") <=> GetVersionPart(b, "Major");
				return (order != 0) ? order : (GetVersionPart(a, "Minor") <=> GetVersionPart(b, "Minor"));
			});
	}

	StringView GetSelectType(StringView name)
	{
		const String cPrefix = "IntrinArgSelect_";
		if (!name.StartsWith(cPrefix))
			mRecords.mDiag.Fatal(scope $"IntrinArgSelectType definintion must be prefixed with '{cPrefix}'");
		return name.Substring(cPrefix.Length);
	}

	/// Appends the kind of overload for a type.
	void AppendOverloadKind(String strBuffer, Record type)
	{
		var name = type.Name;
		for (let prefix in StringView[?]("ResRet", "CBufRet"))
		{
			if (name.StartsWith(prefix))
				name.RemoveFromStart(prefix.Length);
		}
		StringView kind;
		switch (name)
		{
		case "HalfTy": kind = "HALF";
		case "FloatTy": kind = "FLOAT";
		case "DoubleTy": kind = "DOUBLE";
		case "Int1Ty": kind = "I1";
		case "Int8Ty": kind = "I8";
		case "Int16Ty": kind = "I16";
		case "Int32Ty": kind = "I32";
		case "Int64Ty": kind = "I64";
		default: mRecords.mDiag.Fatal(type, scope $"no overload kind is known for '{type.Name}'");
		}
		strBuffer.AppendF($"OverloadKind::{kind}");
	}

	/// Appends what holds from each version on.
	void AppendMask(String os, List<Record> entries, StringView field, delegate void(Record item) appendItem)
	{
		os.Append('{');
		for (let entry in entries)
		{
			os.AppendF($"{(@entry.Index > 0) ? ", " : ""}{{{{{AppendVersion(.. scope .(), entry)}}}, ");
			let items = entry.GetListOfDefs(field, .. scope .());
			if (items.IsEmpty)
				os.Append("OverloadKind::UNDEFINED");
			for (let item in items)
			{
				if (@item.Index > 0)
					os.Append(" | ");
				appendItem(item);
			}
			os.Append('}');
		}
		os.Append('}');
	}

	/// Emits a macro call for each record of a class.
	void EmitNames(String os, StringView macro, StringView className, bool stripsPrefix = false)
	{
		os.AppendF($"#ifdef {macro}\n");
		for (let def in mRecords.GetAllDerivedDefinitions(className))
			os.AppendF($"{macro}({stripsPrefix ? GetSelectType(def.Name) : def.Name})\n");
		os.AppendF($"#undef {macro}\n#endif\n\n");
	}

	void EmitAttributes(String os)
	{
		os.Append("#ifdef DXIL_OP_ATTRIBUTES\n");
		for (let operation in mOperations)
		{
			for (let entry in GetByVersion(operation.mDef, "attributes", .. scope .()))
			{
				os.AppendF($"DXIL_OP_ATTRIBUTES(dxil::OpCode::{operation.Name}, {AppendVersion(.. scope .(), entry)}");
				let attributes = entry.GetListOfDefs("fn_attrs", .. scope .());
				for (let attribute in mRecords.GetAllDerivedDefinitions("DXILAttribute"))
					os.Append(attributes.Contains(attribute) ? ", true" : ", false");
				os.Append(")\n");
			}
		}
		os.Append("#undef DXIL_OP_ATTRIBUTES\n#endif\n\n");
	}

	void EmitFunctionTypes(String os)
	{
		os.Append("#ifndef DXIL_OP_FUNCTION_TYPE\n#define DXIL_OP_FUNCTION_TYPE(OpCode, RetType, ...)\n#endif\n");
		for (let operation in mOperations)
		{
			os.AppendF($"DXIL_OP_FUNCTION_TYPE(dxil::OpCode::{operation.Name}");
			for (let type in operation.mTypes)
				os.AppendF($", dxil::OpParamType::{type.Name}");
			// The macro needs a comma before no arguments.
			os.Append((operation.mTypes.Count == 1) ? ", )\n" : ")\n");
		}
		os.Append("#undef DXIL_OP_FUNCTION_TYPE\n");
	}

	void EmitIntrinsics(String os)
	{
		os.Append("#ifdef DXIL_OP_INTRINSIC\n\n");
		for (let operation in mOperations)
		{
			for (let selection in operation.mDef.GetListOfDefs("intrinsics", .. scope .()))
			{
				let intrinsic = selection.GetValueInit("intrinsic") as DefInit;
				// The names begin with "int_".
				os.AppendF($"DXIL_OP_INTRINSIC(dxil::OpCode::{operation.Name}, Intrinsic::{(intrinsic != null) ? intrinsic.mDef.Name.Substring(4) : ""}, ");
				for (let argument in selection.GetListOfDefs("arg_selects", .. scope .()))
					os.AppendF($"(IntrinArgSelect{{IntrinArgSelect::Type::{GetSelectType(argument.GetDef("type").Name)},{argument.GetInt("value")}}}), ");
				os.Append(")\n");
			}
		}
		os.Append("\n#undef DXIL_OP_INTRINSIC\n#endif\n\n");
	}

	void EmitShaderKinds(String os)
	{
		let stages = scope List<Record>()..AddRange(mRecords.GetAllDerivedDefinitions("DXILShaderStage"));
		stages.Sort(scope (a, b) => a.Name <=> b.Name);
		int bits = 1;
		while (bits < stages.Count + 1)
			bits *= 2;
		os.AppendF($"// Valid shader kinds\n\nenum ShaderKind : uint{bits}_t {{\n");
		int shift = 1;
		for (let stage in stages)
		{
			switch (stage.Name)
			{
			case "removed": os.Append("  removed =  0,  // Pseudo-stage indicating op not supported in any stage\n");
			case "all_stages": os.AppendF($"  all_stages =  0x{(1 << stages.Count) - 1:X}, // Pseudo-stage indicating op is supported in all stages\n");
			default: os.AppendF($"  {stage.Name} = 1 << {shift++},\n");
			}
		}
		os.Append("}; // enum ShaderKind\n\n");
	}

	void EmitTable(String os)
	{
		let names = scope StringOffsetTable(), classes = scope StringOffsetTable();
		for (let operation in mOperations)
		{
			names.Add(operation.Name);
			classes.Add(operation.mClass);
		}
		names.Layout();
		classes.Layout();
		os.Append("static const OpCodeProperty *getOpCodeProperty(dxil::OpCode Op) {\n  static const OpCodeProperty OpCodeProps[] = {\n");
		for (let operation in mOperations)
		{
			if (@operation.Index > 0)
				os.Append(",\n");
			os.AppendF($"  {{ dxil::OpCode::{operation.Name}, {names.Get(operation.Name)}, OpCodeClass::{operation.mClass}, {classes.Get(operation.mClass)}, ");
			let overloads = GetByVersion(operation.mDef, "overloads", .. scope .());
			if (overloads.IsEmpty)
				os.Append("{{{1, 0}, OverloadKind::UNDEFINED}}");
			else
				AppendMask(os, overloads, "overload_types", scope (item) => AppendOverloadKind(os, item));
			os.Append(", ");
			let stages = GetByVersion(operation.mDef, "stages", .. scope .());
			for (let entry in stages)
			{
				if (entry.GetListOfDefs("shader_stages", .. scope .()).IsEmpty)
					mRecords.mDiag.Fatal("No valid stages for operation specified");
			}
			AppendMask(os, stages, "shader_stages", scope (item) => os.AppendF($"ShaderKind::{item.Name}"));
			os.AppendF($", {operation.mOverloadIndex} }}");
		}
		os.Append("""
			  };
			  // FIXME: change search to indexing with
			  // Op once all DXIL operations are added.
			  OpCodeProperty TmpProp;
			  TmpProp.OpCode = Op;
			  const OpCodeProperty *Prop =
			      llvm::lower_bound(OpCodeProps, TmpProp,
			                        [](const OpCodeProperty &A, const OpCodeProperty &B) {
			                          return A.OpCode < B.OpCode;
			                        });
			  assert(Prop && "failed to find OpCodeProperty");
			  return Prop;
			}

			static const char *getOpCodeName(dxil::OpCode Op) {


			""");
		names.Emit(os, "  static const char DXILOpCodeNameTable[]");
		os.Append("""
			  auto *Prop = getOpCodeProperty(Op);
			  unsigned Index = Prop->OpCodeNameOffset;
			  return DXILOpCodeNameTable + Index;
			}

			static const char *getOpCodeClassName(const OpCodeProperty &Prop) {


			""");
		classes.Emit(os, "  static const char DXILOpCodeClassNameTable[]");
		os.Append("  unsigned Index = Prop.OpCodeClassNameOffset;\n  return DXILOpCodeClassNameTable + Index;\n}\n\n");
	}

	public void Run(String os)
	{
		os.Append("// Generated code, do not edit.\n\n#ifdef DXIL_VERSION\n");
		for (let version in mRecords.GetAllDerivedDefinitions("Version"))
			os.AppendF($"DXIL_VERSION({version.GetInt("Major")}, {version.GetInt("Minor")})\n");
		os.Append("#undef DXIL_VERSION\n#endif\n\n#ifdef DXIL_OPCODE\n");
		for (let operation in mOperations)
			os.AppendF($"DXIL_OPCODE({operation.mCode}, {operation.Name})\n");
		os.Append("#undef DXIL_OPCODE\n\n#endif\n\n");
		EmitNames(os, "DXIL_OPCLASS", "DXILOpClass");
		EmitNames(os, "DXIL_OP_PARAM_TYPE", "DXILOpParamType");
		EmitNames(os, "DXIL_ATTRIBUTE", "DXILAttribute");
		EmitAttributes(os);
		EmitFunctionTypes(os);
		EmitNames(os, "DXIL_OP_INTRINSIC_ARG_SELECT_TYPE", "IntrinArgSelectType", true);
		EmitIntrinsics(os);
		os.Append("#ifdef DXIL_OP_OPERATION_TABLE\n\n");
		EmitShaderKinds(os);
		EmitTable(os);
		os.Append("#undef DXIL_OP_OPERATION_TABLE\n#endif\n\n");
	}
}
