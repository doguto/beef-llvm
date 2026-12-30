// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Basic/Attributes.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the attributes of functions and their arguments.
static class AttributesEmitter
{
	/// The classes of attributes with a number, in the order in which attributes are sorted.
	static StringView[5] sKinds = .("EnumAttr", "TypeAttr", "IntAttr", "ConstantRangeAttr", "ConstantRangeListAttr");

	static void EmitNames(RecordKeeper records, String os)
	{
		void EmitMacro(StringView macro, Span<StringView> kinds)
		{
			os.AppendF($"#ifndef {macro}\n#define {macro}(FIRST, SECOND) ATTRIBUTE_ALL(FIRST, SECOND)\n#endif\n\n");
			for (let kind in kinds)
			{
				for (let def in records.GetAllDerivedDefinitions(kind))
					os.AppendF($"{macro}({def.Name},{def.GetString("AttrString")})\n");
			}
			os.AppendF($"#undef {macro}\n\n");
		}
		os.Append("#ifdef GET_ATTR_NAMES\n#undef GET_ATTR_NAMES\n#ifndef ATTRIBUTE_ALL\n#define ATTRIBUTE_ALL(FIRST, SECOND)\n#endif\n\n");
		EmitMacro("ATTRIBUTE_ENUM", sKinds);
		EmitMacro("ATTRIBUTE_STRBOOL", StringView[?]("StrBoolAttr"));
		EmitMacro("ATTRIBUTE_COMPLEXSTR", StringView[?]("ComplexStrAttr"));
		os.Append("#undef ATTRIBUTE_ALL\n#endif\n\n#ifdef GET_ATTR_ENUM\n#undef GET_ATTR_ENUM\n");
		// Zero stands for no attribute.
		int value = 1;
		for (let kind in sKinds)
		{
			os.AppendF($"First{kind} = {value},\n");
			for (let def in records.GetAllDerivedDefinitions(kind))
				os.AppendF($"{def.Name} = {value++},\n");
			os.AppendF($"Last{kind} = {value - 1},\n");
		}
		os.Append("#endif\n\n");
	}

	/// Emits functions that check and merge the attributes when a function is inlined.
	static void EmitCompatibility(RecordKeeper records, String os)
	{
		os.Append("""
			#ifdef GET_ATTR_COMPAT_FUNC
			#undef GET_ATTR_COMPAT_FUNC
			static inline bool hasCompatibleFnAttrs(const Function &Caller,
			                                        const Function &Callee) {
			  bool Ret = true;


			""");
		for (let rule in records.GetAllDerivedDefinitions("CompatRule"))
		{
			os.AppendF($"  Ret &= {rule.GetString("CompatFunc")}(Caller, Callee");
			let attribute = rule.GetString("AttrName");
			if (!attribute.IsEmpty)
				os.AppendF($", \"{attribute}\"");
			os.Append(");\n");
		}
		os.Append("""

			  return Ret;
			}

			static inline void mergeFnAttrs(Function &Caller,
			                                const Function &Callee) {

			""");
		for (let rule in records.GetAllDerivedDefinitions("MergeRule"))
			os.AppendF($"  {rule.GetString("MergeFunc")}(Caller, Callee);\n");
		os.Append("}\n\n#endif\n");
	}

	static void EmitProperties(RecordKeeper records, String os)
	{
		os.Append("#ifdef GET_ATTR_PROP_TABLE\n#undef GET_ATTR_PROP_TABLE\nstatic const uint8_t AttrPropTable[] = {\n");
		for (let kind in sKinds)
		{
			for (let def in records.GetAllDerivedDefinitions(kind))
			{
				os.Append('0');
				for (let property in def.GetListOfDefs("Properties", .. scope .()))
				{
					if ((kind != "EnumAttr") && (property.Name == "IntersectAnd"))
						records.mDiag.Fatal("'IntersectAnd' only compatible with 'EnumAttr'");
					if ((kind != "IntAttr") && (property.Name == "IntersectMin"))
						records.mDiag.Fatal("'IntersectMin' only compatible with 'IntAttr'");
					os.AppendF($" | AttributeProperty::{property.Name}");
				}
				os.Append(",\n");
			}
		}
		os.Append("};\n#endif\n");
	}

	public static void Emit(RecordKeeper records, String os)
	{
		EmitNames(records, os);
		EmitCompatibility(records, os);
		EmitProperties(records, os);
	}
}
