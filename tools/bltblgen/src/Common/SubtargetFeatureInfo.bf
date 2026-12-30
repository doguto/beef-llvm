// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/SubtargetFeatureInfo.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// A predicate that the assembler checks.
class SubtargetFeature
{
	public Record mDef;
	public int mIndex;
	/// The name of its bit.
	public String mBitName ~ delete _;

	public this(Record def, int index)
	{
		mDef = def;
		mIndex = index;
		mBitName = new $"Feature_{def.Name}Bit";
	}
}

static class SubtargetFeatureInfo
{
	/// Adds the predicates of the assembler in the order of their definitions.
	public static void GetAll(RecordKeeper records, List<SubtargetFeature> features)
	{
		for (let predicate in records.GetAllDerivedDefinitions("Predicate"))
		{
			if (!predicate.GetBit("AssemblerMatcherPredicate"))
				continue;
			if (predicate.Name.IsEmpty)
				records.mDiag.Fatal(predicate, "Predicate has no name!");
			// Those that always hold need no feature.
			if (!predicate.GetString("CondString").IsEmpty)
				features.Add(new .(predicate, features.Count));
		}
		features.Sort(scope (a, b) => a.mDef.mId <=> b.mDef.mId);
	}

	/// Appends the enumeration of the bits.
	public static void EmitBits(String os, List<SubtargetFeature> features)
	{
		os.Append("// Bits for subtarget features that participate in instruction matching.\n");
		os.AppendF($"enum SubtargetFeatureBits : {CodeGenTypes.GetMinimalType((uint64)features.Count)} {{\n");
		for (let feature in features)
			os.AppendF($"  {feature.mBitName} = {feature.mIndex},\n");
		os.Append("};\n\n");
	}

	/// Appends the function that computes the bits from the features of the subtarget.
	public static void EmitComputeAssemblerFeatures(String os, StringView targetName, StringView className, StringView functionName, List<SubtargetFeature> features)
	{
		os.Append("FeatureBitset ");
		if (!className.IsEmpty)
			os.AppendF($"{targetName}{className}::\n");
		os.AppendF($"{functionName}(const FeatureBitset &FB) {className.IsEmpty ? "" : "const "}{{\n  FeatureBitset Features;\n");
		for (let feature in features)
		{
			os.Append("  if (");
			EmitFeatures(os, targetName, feature.mDef, false);
			os.AppendF($")\n    Features.set({feature.mBitName});\n");
		}
		os.Append("  return Features;\n}\n\n");
	}

	/// Appends the C++ conditions of predicates.
	public static void EmitPredicateCheck(String os, List<Record> predicates)
	{
		bool isFirst = true;
		for (let predicate in predicates)
		{
			let condition = predicate.GetString("CondString");
			if (condition.IsEmpty)
				continue;
			os.AppendF($"{isFirst ? "" : " && "}({condition})");
			isFirst = false;
		}
	}

	/// Appends a check of the features that the assembler needs for predicates.
	public static void EmitMCPredicateCheck(String os, StringView targetName, List<Record> predicates)
	{
		let used = scope List<Record>();
		for (let predicate in predicates)
		{
			if (predicate.GetBit("AssemblerMatcherPredicate"))
				used.Add(predicate);
		}
		if (used.IsEmpty)
		{
			os.Append("false");
			return;
		}
		for (let predicate in used)
		{
			if (@predicate.Index > 0)
				os.Append(" && ");
			EmitFeatures(os, targetName, predicate, used.Count > 1);
		}
	}

	/// Appends the condition of a predicate on the features FB.
	public static void EmitFeatures(String os, StringView targetName, Record predicate, bool needsParentheses)
	{
		if (EmitFeatures(os, targetName, predicate.GetDag("AssemblerCondDag"), needsParentheses) case .Err)
			predicate.mRecords.mDiag.Fatal(predicate, "Invalid AssemblerCondDag!");
	}

	static Result<void> EmitFeatures(String os, StringView targetName, Init value, bool needsParentheses)
	{
		if (let def = value as DefInit)
		{
			if (!def.mDef.IsSubClassOf("SubtargetFeature"))
				return .Err;
			os.AppendF($"FB[{targetName}::{def.mDef.Name}]");
			return .Ok;
		}
		let dag = value as DagInit;
		let op = (dag?.Operator as DefInit)?.mDef;
		if (op == null)
			return .Err;
		if ((op.Name == "not") && (dag.Count == 1))
		{
			os.Append('!');
			return EmitFeatures(os, targetName, dag.Args[0], true);
		}
		if (((op.Name != "any_of") && (op.Name != "all_of")) || (dag.Count == 0))
			return .Err;
		let hasSeveral = dag.Count > 1;
		if (hasSeveral && needsParentheses)
			os.Append('(');
		for (int i < dag.Count)
		{
			if (i > 0)
				os.Append((op.Name == "any_of") ? " || " : " && ");
			Try!(EmitFeatures(os, targetName, dag.Args[i], hasSeveral || needsParentheses));
		}
		if (hasSeveral && needsParentheses)
			os.Append(')');
		return .Ok;
	}
}
