// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of SubtargetEmitter::emitSchedModelHelpersImpl in llvm/utils/TableGen/SubtargetEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the code that chooses a variant of a class of instructions.
class SubtargetVariantEmitter
{
	StringView mTargetName;
	CodeGenSchedModels mModels;
	/// Whether to look at a MCInst. Then only predicates that work on it can be used.
	bool mIsForMC;
	PredicateExpander mExpander ~ delete _;

	public this(StringView targetName, CodeGenSchedModels models, bool isForMC)
	{
		mTargetName = targetName;
		mModels = models;
		mIsForMC = isForMC;
		mExpander = new .(targetName);
		mExpander.mIsByRef = false;
		mExpander.mIsForMC = isForMC;
	}

	static bool IsTrue(Record predicate) => predicate.IsSubClassOf("MCSchedPredicate") && predicate.GetDef("Pred").IsSubClassOf("MCTrue");

	static bool IsAlwaysTrue(CodeGenSchedTransition transition)
	{
		for (let predicate in transition.mPredicates)
		{
			if (!IsTrue(predicate))
				return false;
		}
		return true;
	}

	static bool WorksForMC(List<Record> predicates)
	{
		for (let predicate in predicates)
		{
			if (predicate.IsSubClassOf("MCSchedPredicate") || predicate.IsSubClassOf("FeatureSchedPredicate"))
				continue;
			if (!predicate.IsSubClassOf("SchedPredicateCombiner") || !WorksForMC(predicate.GetListOfDefs("Predicates", .. scope .())))
				return false;
		}
		return true;
	}

	void Expand(String os, Record predicate, bool needsParentheses)
	{
		var needsParentheses;
		if (predicate.IsSubClassOf("MCSchedPredicate"))
		{
			mExpander.Expand(os, predicate.GetDef("Pred"));
			return;
		}
		if (predicate.IsSubClassOf("FeatureSchedPredicate"))
		{
			os.AppendF($"{mIsForMC ? "STI." : "this->"}hasFeature({mTargetName}::{predicate.GetDef("Feature").Name})");
			return;
		}
		if (!predicate.IsSubClassOf("SchedPredicateCombiner"))
		{
			os.AppendF($"{needsParentheses ? "(" : ""}{predicate.GetString("Predicate")}{needsParentheses ? ")" : ""}");
			return;
		}
		let diag = predicate.mRecords.mDiag;
		let parts = predicate.GetListOfDefs("Predicates", .. scope .());
		if (parts.IsEmpty)
			diag.Fatal(predicate, "Empty SchedPredicateCombiner is not allowed");
		let isNot = predicate.IsSubClassOf("NotSchedPred");
		StringView separator = "";
		if (predicate.IsSubClassOf("AllOfSchedPreds"))
			separator = " && ";
		else if (predicate.IsSubClassOf("AnyOfSchedPreds"))
			separator = " || ";
		else if (isNot)
		{
			if (parts.Count != 1)
				diag.Fatal(predicate, "NotSchedPred can only have a single sub-predicate.");
			os.Append('!');
			needsParentheses = false;
		}
		else
			diag.Fatal(predicate, "Unrecognized SchedPredicateCombiner");
		if (needsParentheses)
			os.Append('(');
		for (let part in parts)
		{
			if (@part.Index > 0)
				os.Append(separator);
			Expand(os, part, (parts.Count > 1) || isNot);
		}
		if (needsParentheses)
			os.Append(')');
	}

	void EmitTransition(String os, CodeGenSchedTransition transition)
	{
		mExpander.AppendIndent(os);
		let predicates = scope List<Record>();
		for (let predicate in transition.mPredicates)
		{
			if (!IsTrue(predicate))
				predicates.Add(predicate);
		}
		if (!predicates.IsEmpty)
		{
			os.Append("if (");
			mExpander.mIndent += 2;
			for (let predicate in predicates)
			{
				if (@predicate.Index > 0)
				{
					os.Append('\n');
					mExpander.AppendIndent(os);
					os.Append("&& ");
				}
				Expand(os, predicate, predicates.Count > 1);
			}
			os.Append(")\n");
			mExpander.mIndent--;
			mExpander.AppendIndent(os);
			mExpander.mIndent--;
		}
		os.AppendF($"return {transition.mTarget}; // {mModels.mClasses[transition.mTarget].mName}\n");
	}

	public void Run(String os)
	{
		bool isEmpty = true;
		for (let cls in mModels.mClasses)
		{
			bool isUsed = false;
			for (let transition in cls.mTransitions)
				isUsed |= !mIsForMC || WorksForMC(transition.mPredicates);
			if (!isUsed)
				continue;
			if (isEmpty)
				os.Append("  switch (SchedClass) {\n");
			isEmpty = false;

			os.AppendF($"  case {cls.mIndex}: // {cls.mName}\n");
			// Upstream only indents the one without conditions if there are others.
			mExpander.mIndent = 1;
			let processors = scope List<int>();
			for (let transition in cls.mTransitions)
				IndexSet.Add(processors, transition.mProcessor);
			for (let processor in processors)
			{
				os.Append("    ");
				if (processor != 0)
					os.AppendF($"{mIsForMC ? "if (CPUID == " : "if (SchedModel->getProcessorID() == "}{processor}) {{ // {mModels.mModels[processor].mName}\n");
				// The one without conditions has to be the last one.
				CodeGenSchedTransition last = null;
				for (let transition in cls.mTransitions)
				{
					if ((processor != 0) && (transition.mProcessor != processor))
						continue;
					if (mIsForMC && !WorksForMC(transition.mPredicates))
						continue;
					if (IsAlwaysTrue(transition))
						last = transition;
					else
					{
						mExpander.mIndent = 3;
						EmitTransition(os, transition);
					}
				}
				if (last != null)
					EmitTransition(os, last);
				os.Append("    }\n");
				if (processor == 0)
					break;
			}
			if (cls.mItinerary == null)
				os.AppendF($"    return {cls.mIndex};\n");
			os.Append("    break;\n");
		}
		if (!isEmpty)
			os.Append("  };\n");
		if (mIsForMC)
			os.Append("  // Don't know how to resolve this scheduling class.\n  return 0;\n");
		else
			os.Append("  report_fatal_error(\"Expected a variant SchedClass\");\n");
	}
}
