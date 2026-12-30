// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the instruction analysis of llvm/utils/TableGen/Common/CodeGenDAGPatterns.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// What the nodes of a pattern tell about the instruction for it.
struct InstAnalyzer
{
	public bool mHasSideEffects;
	public bool mMayStore;
	public bool mMayLoad;
	public bool mIsBitcast;
	public bool mHasChain;
	bool mIsVariadic;

	public this(PatternToMatch pattern, CodeGenDAGPatterns patterns)
	{
		this = default;
		Analyze(pattern.mSource, patterns);
		mIsBitcast = IsBitcast(pattern.mSource, patterns);
	}

	bool IsBitcast(TreePatternNode node, CodeGenDAGPatterns patterns)
	{
		if (mHasSideEffects || mMayLoad || mMayStore || mIsVariadic)
			return false;
		if (node.IsLeaf || (node.mChildren.Length != 1) || !node.mChildren[0].IsLeaf || node.mOperator.IsSubClassOf("ComplexPattern"))
			return false;
		let info = patterns.GetNodeInfo(node.mOperator);
		return (info.mResultCount == 1) && (info.mOperandCount == 1) && (info.mEnumName == "ISD::BITCAST");
	}

	void Analyze(TreePatternNode node, CodeGenDAGPatterns patterns) mut
	{
		for (let child in node.mChildren)
			Analyze(child, patterns);
		mMayStore |= node.HasProperty(.MayStore, patterns);
		mMayLoad |= node.HasProperty(.MayLoad, patterns);
		mHasSideEffects |= node.HasProperty(.SideEffect, patterns);
		if (node.IsLeaf)
			return;
		mIsVariadic |= node.HasProperty(.Variadic, patterns);
		mHasChain |= node.HasProperty(.HasChain, patterns);
		if (let intrinsic = node.GetIntrinsic(patterns))
		{
			mMayLoad |= intrinsic.mMemory.MayRead;
			mMayStore |= intrinsic.mMemory.MayWrite;
			mHasSideEffects |= intrinsic.mMemory.IsUnknown || intrinsic.mHasSideEffects;
		}
	}

	/// Sets the flags of an instruction that are not given. Whether the given ones fit.
	public bool ApplyTo(CodeGenInstruction instruction, Record patternDef)
	{
		bool isValid = true;
		void Check(bool? flag, bool isInferred, StringView name, bool isExtraAllowed)
		{
			if (!flag.HasValue || (flag.Value == isInferred) || (flag.Value && isExtraAllowed))
				return;
			isValid = false;
			patternDef.mRecords.mDiag.Error(patternDef.mLocs, scope $"Pattern doesn't match {name} = {flag.Value ? 1 : 0}");
		}

		if (instruction.HasUndefinedFlags)
			instruction.mInferredFrom = patternDef;
		Check(instruction.mHasSideEffects, mHasSideEffects, "hasSideEffects", true);
		Check(instruction.mMayStore, mMayStore, "mayStore", false);
		// Loads can come from immediates.
		Check(instruction.mMayLoad, mMayLoad, "mayLoad", true);
		instruction.mHasSideEffects = (instruction.mHasSideEffects ?? false) || mHasSideEffects;
		instruction.mMayStore = (instruction.mMayStore ?? false) || mMayStore;
		instruction.mMayLoad = (instruction.mMayLoad ?? false) || mMayLoad;
		// These are taken only from the pattern of the instruction itself.
		if (patternDef.IsSubClassOf("Instruction"))
		{
			instruction.mIsBitcast |= mIsBitcast;
			instruction.mHasChain |= mHasChain;
			instruction.mIsChainInferred = true;
		}
		return isValid;
	}

	/// Sets the flags of all instructions that have patterns.
	public static void InferFlags(CodeGenDAGPatterns patterns)
	{
		let diag = patterns.mRecords.mDiag;
		bool isValid = true;
		for (let pattern in patterns.mPatterns)
		{
			// With several instructions it is unclear which of them has the flags.
			let instructions = pattern.mResult.GetInstructions(.. scope .());
			if (instructions.Count != 1)
				continue;
			let instruction = patterns.mTarget.GetInstruction(instructions[0]);
			if (instruction.mInferredFrom == null)
				isValid &= InstAnalyzer(pattern, patterns).ApplyTo(instruction, pattern.mRecord);
		}
		if (!isValid)
			diag.Fatal("pattern conflicts");

		let isGuessing = patterns.mTarget.mDef.GetDef("InstructionSet").GetBit("guessInstructionProperties");
		for (let instruction in patterns.mTarget.Instructions)
		{
			if (instruction.mInferredFrom != null)
				continue;
			if (isGuessing)
			{
				if (!instruction.mHasSideEffects.HasValue)
					instruction.mHasSideEffects = true;
				continue;
			}
			let locs = instruction.mDef.mLocs;
			if (!instruction.mHasSideEffects.HasValue)
				diag.Error(locs, "Can't infer hasSideEffects from patterns");
			if (!instruction.mMayStore.HasValue)
				diag.Error(locs, "Can't infer mayStore from patterns");
			if (!instruction.mMayLoad.HasValue)
				diag.Error(locs, "Can't infer mayLoad from patterns");
		}
	}

	/// Checks that the instructions of each result have the flags that the pattern demands.
	public static void VerifyFlags(CodeGenDAGPatterns patterns)
	{
		let diag = patterns.mRecords.mDiag;
		bool isValid = true;
		for (let pattern in patterns.mPatterns)
		{
			let instructions = pattern.mResult.GetInstructions(.. scope .());
			if (instructions.IsEmpty)
				continue;
			bool hasSideEffects = false, mayStore = false, mayLoad = false;
			for (let def in instructions)
			{
				let instruction = patterns.mTarget.GetInstruction(def);
				hasSideEffects |= instruction.mHasSideEffects ?? false;
				mayStore |= instruction.mMayStore ?? false;
				mayLoad |= instruction.mMayLoad ?? false;
			}
			let info = InstAnalyzer(pattern, patterns);
			let messages = scope List<StringView>();
			if (info.mHasSideEffects && !hasSideEffects)
				messages.Add("pattern has side effects, but hasSideEffects isn't set");
			// Side effects of intrinsics imply mayStore, and that implies mayLoad.
			if (!info.mHasSideEffects && info.mMayStore && !mayStore)
				messages.Add("pattern may store, but mayStore isn't set");
			if (!info.mMayStore && info.mMayLoad && !mayLoad)
				messages.Add("pattern may load, but mayLoad isn't set");
			if (messages.IsEmpty)
				continue;
			isValid = false;
			for (let message in messages)
				diag.Error(pattern.mRecord.mLocs, scope $"{message} on the {(instructions.Count == 1) ? "instruction" : "output instructions"}");
			for (let def in instructions)
			{
				if (def != pattern.mRecord)
					diag.Error(def.mLocs, "defined here");
				let source = patterns.mTarget.GetInstruction(def).mInferredFrom;
				if ((source != null) && (source != def) && (source != pattern.mRecord))
					diag.Error(source.mLocs, "inferred from pattern");
			}
		}
		if (!isValid)
			diag.Fatal("Errors in DAG patterns");
	}
}
