// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of emitFeatureVerifier of llvm/utils/TableGen/InstrInfoEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the functions that check whether the subtarget has the features that an instruction needs.
class FeatureVerifierEmitter
{
	CodeGenTarget mTarget;
	/// The predicates with a bit of their own.
	SubtargetFeatures mFeatures ~ delete _;

	public this(CodeGenTarget target)
	{
		mTarget = target;
		mFeatures = new .(target.mRecords);
	}

	/// The predicates of an instruction that have a bit.
	void GetPredicates(CodeGenInstruction instruction, List<Record> predicates)
	{
		for (let predicate in instruction.mDef.GetListOfDefs("Predicates", .. scope .()))
		{
			if (mFeatures.Contains(predicate))
				predicates.Add(predicate);
		}
	}

	static void AppendName(String os, List<Record> predicates)
	{
		os.Append("CEFBS");
		for (let predicate in predicates)
			os.AppendF($"_{predicate.Name}");
		if (predicates.IsEmpty)
			os.Append("_None");
	}

	static int Compare(List<Record> a, List<Record> b)
	{
		if (a.Count != b.Count)
			return a.Count <=> b.Count;
		for (int i < a.Count)
		{
			let order = StringView.Compare(a[i].Name, b[i].Name, false);
			if (order != 0)
				return order;
		}
		return 0;
	}

	public void Run(String os)
	{
		os.Append("""
			#if (defined(ENABLE_INSTR_PREDICATE_VERIFIER) && !defined(NDEBUG)) ||\\
			    defined(GET_AVAILABLE_OPCODE_CHECKER)
			#define GET_COMPUTE_FEATURES
			#endif

			""");
		let nameSpaceName = scope $"llvm::{mTarget.Name}_MC";
		{
			let ifDef = CodeScope.IfDef(os, "GET_COMPUTE_FEATURES");
			defer delete ifDef;
			let nameSpace = CodeScope.Namespace(os, nameSpaceName);
			defer delete nameSpace;
			mFeatures.EmitBits(os);
			os.Append("inline ");
			mFeatures.EmitComputeAssemblerFeatures(os, mTarget.Name, "", "computeAvailableFeatures");
			EmitRequiredFeatures(os);
		}

		const String cMissing = """
			  FeatureBitset AvailableFeatures = computeAvailableFeatures(Features);
			  FeatureBitset RequiredFeatures = computeRequiredFeatures(Opcode);
			  FeatureBitset MissingFeatures =
			      (AvailableFeatures & RequiredFeatures) ^
			      RequiredFeatures;

			""";
		{
			let ifDef = CodeScope.IfDef(os, "GET_AVAILABLE_OPCODE_CHECKER");
			defer delete ifDef;
			let nameSpace = CodeScope.Namespace(os, nameSpaceName);
			defer delete nameSpace;
			os.AppendF($"bool isOpcodeAvailable(unsigned Opcode, const FeatureBitset &Features) {{\n{cMissing}  return !MissingFeatures.any();\n}}\n");
		}

		let ifDef = CodeScope.IfDef(os, "ENABLE_INSTR_PREDICATE_VERIFIER");
		defer delete ifDef;
		os.Append("#include <sstream>\n\n");
		let nameSpace = CodeScope.Namespace(os, nameSpaceName);
		defer delete nameSpace;
		os.Append("#ifndef NDEBUG\n");
		mFeatures.EmitNames(os);
		os.Append("#endif // NDEBUG\n\n");
		let name = mTarget.Name;
		os.AppendF($"void verifyInstructionPredicates(\n    unsigned Opcode, const FeatureBitset &Features) {{\n#ifndef NDEBUG\n{cMissing}");
		os.AppendF($$"""
			  if (MissingFeatures.any()) {
			    std::ostringstream Msg;
			    Msg << "Attempting to emit " << &{{name}}InstrNameData[{{name}}InstrNameIndices[Opcode]]
			        << " instruction but the ";
			    for (unsigned i = 0, e = MissingFeatures.size(); i != e; ++i)
			      if (MissingFeatures.test(i))
			        Msg << SubtargetFeatureNames[i] << " ";
			    Msg << "predicate(s) are not met";
			    report_fatal_error(Msg.str().c_str());
			  }
			#endif // NDEBUG
			}

			""");
	}

	void EmitRequiredFeatures(String os)
	{
		let instructions = mTarget.Instructions;
		let sets = scope List<List<Record>>();
		defer { ClearAndDeleteItems!(sets); }
		let known = scope HashSet<String>();
		for (let instruction in instructions)
		{
			let predicates = GetPredicates(instruction, .. scope .());
			let name = scope:: String();
			AppendName(name, predicates);
			if (known.Add(name))
				sets.Add(new .(predicates.GetEnumerator()));
		}
		sets.Sort(scope (a, b) => Compare(a, b));

		let type = CodeGenTypes.GetMinimalType((.)sets.Count);
		os.AppendF($"inline FeatureBitset computeRequiredFeatures(unsigned Opcode) {{\n  enum : {type} {{\n    CEFBS_None,\n");
		for (let set in sets)
		{
			if (set.IsEmpty)
				continue;
			os.Append("    ");
			AppendName(os, set);
			os.Append(",\n");
		}
		os.Append("  };\n\n  static constexpr FeatureBitset FeatureBitsets[] = {\n    {}, // CEFBS_None\n");
		for (let set in sets)
		{
			if (set.IsEmpty)
				continue;
			os.Append("    {");
			for (let predicate in set)
				os.AppendF($"Feature_{predicate.Name}Bit, ");
			os.Append("},\n");
		}
		os.AppendF($"  }};\n  static constexpr {type} RequiredFeaturesRefs[] = {{\n");
		for (let instruction in instructions)
		{
			os.Append("    ");
			AppendName(os, GetPredicates(instruction, .. scope .()));
			os.AppendF($", // {instruction.Name}\n");
		}
		os.AppendF($"  }};\n\n  assert(Opcode < {instructions.Count});\n  return FeatureBitsets[RequiredFeaturesRefs[Opcode]];\n}}\n\n");
	}
}
