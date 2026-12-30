// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of SubtargetFeatureInfoMap of llvm/utils/TableGen/Common/SubtargetFeatureInfo.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The predicates that the assembler checks. Each has a bit.
class SubtargetFeatures
{
	/// In the order of their bits.
	List<Record> mPredicates = new .() ~ delete _;
	/// With their bits, in the order of the records.
	List<(Record predicate, int bit)> mByRecord = new .() ~ delete _;

	public this(RecordKeeper records)
	{
		for (let predicate in records.GetAllDerivedDefinitions("Predicate"))
		{
			if (!predicate.GetBit("AssemblerMatcherPredicate") || predicate.GetString("CondString").IsEmpty)
				continue;
			mByRecord.Add((predicate, mPredicates.Count));
			mPredicates.Add(predicate);
		}
		mByRecord.Sort(scope (a, b) => a.predicate.mId <=> b.predicate.mId);
	}

	public bool Contains(Record predicate) => mPredicates.Contains(predicate);

	/// Appends an enumeration of the bits.
	public void EmitBits(String os)
	{
		os.Append("// Bits for subtarget features that participate in instruction matching.\n");
		os.AppendF($"enum SubtargetFeatureBits : {CodeGenTypes.GetMinimalType((.)mPredicates.Count)} {{\n");
		for (let item in mByRecord)
			os.AppendF($"  Feature_{item.predicate.Name}Bit = {item.bit},\n");
		os.Append("};\n\n");
	}

	/// Appends a table of the names of the bits.
	public void EmitNames(String os)
	{
		os.Append("static const char *SubtargetFeatureNames[] = {\n");
		for (let predicate in mPredicates)
			os.AppendF($"  \"Feature_{predicate.Name}\",\n");
		os.Append("  nullptr\n};\n\n");
	}

	/// Appends a function that computes the bits from the features of the assembler.
	public void EmitComputeAssemblerFeatures(String os, StringView targetName, StringView className, StringView functionName)
	{
		os.Append("FeatureBitset ");
		if (!className.IsEmpty)
			os.AppendF($"{className}::\n");
		os.AppendF($"{functionName}(const FeatureBitset &FB) {className.IsEmpty ? "" : "const "}{{\n  FeatureBitset Features;\n");
		for (let item in mByRecord)
		{
			os.Append("  if (");
			SubtargetFeatureInfo.EmitFeatures(os, targetName, item.predicate, false);
			os.AppendF($")\n    Features.set(Feature_{item.predicate.Name}Bit);\n");
		}
		os.Append("  return Features;\n}\n\n");
	}
}
