// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/GlobalISelCombinerEmitter.cpp (CombineRuleOperandTypeChecker)
using System;
using System.Collections;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Checks the types of a combine rule and finds the types of new registers and immediates in the apply patterns.
/// These are expressed as the type of an operand of a match pattern. All that is known for this is which operands
/// of an instruction have the same type.
class CombineRuleTypeChecker : OperandTypeChecker
{
	/// Sets of operands with the same type. The first one of a set leads it.
	class Classes
	{
		public List<List<StringView>> mSets = new .() ~ DeleteContainerAndItems!(_);
		Dictionary<StringView, int> mNumbers = new .() ~ delete _;

		int Add(StringView name)
		{
			if (mNumbers.TryAdd(name, mSets.Count))
				mSets.Add(new .() { name });
			return mNumbers[name];
		}

		public void Insert(StringView name) => Add(name);

		/// Joins the sets of two operands. That of the first one leads.
		public void Join(StringView a, StringView b)
		{
			let first = Add(a), second = Add(b);
			if (first == second)
				return;
			for (let name in mSets[second])
			{
				mSets[first].Add(name);
				mNumbers[name] = first;
			}
			mSets[second].Clear();
		}

		public List<StringView> Get(StringView name) => mNumbers.TryGetValue(name, let number) ? mSets[number] : null;
	}

	/// Prints what is inferred.
	public static bool sPrintsInference;
	/// Tells apart operands whose types are not known.
	static int sUnknownTypeCount;

	Record mRule;
	OperandTable mMatchOperands;
	bool mIsApply;
	List<InstructionPattern> mMatchPatterns = new .() ~ delete _;
	List<InstructionPattern> mApplyPatterns = new .() ~ delete _;
	Classes mClasses = new .() ~ delete _;
	String mLog = new .() ~ delete _;

	public this(Record rule, OperandTable matchOperands) : base(rule.mRecords.mDiag, rule.mLocs)
	{
		mRule = rule;
		mMatchOperands = matchOperands;
	}

	void FlushLog()
	{
		if (sPrintsInference)
			Console.Error.Write(mLog);
		mLog.Clear();
	}

	public bool CheckMatch(InstructionPattern pattern)
	{
		mMatchPatterns.Add(pattern);
		mIsApply = false;
		return Check(pattern);
	}

	public bool CheckApply(InstructionPattern pattern)
	{
		mApplyPatterns.Add(pattern);
		mIsApply = true;
		return Check(pattern);
	}

	/// In match patterns the rule reports such types later.
	protected override bool CheckTypeOf(PatternType type)
	{
		if (!mIsApply || mMatchOperands.Contains(type.mOperand))
			return true;
		mDiag.Error(mLocs, scope $"'{type.mOperand}' ('{type}') does not refer to a matched operand!");
		return false;
	}

	/// The names of the types of all operands. Those with the same name are the same type.
	static void GetOperandTypes(CodeGenInstructionPattern pattern, List<String> types)
	{
		let instruction = pattern.mInstruction;
		let operands = instruction.mOperands;
		let variadicType = instruction.mDef.IsSubClassOf("GenericInstruction") ? instruction.mDef.GetOptionalDef("variadicOpsType") : null;
		let variadicName = (variadicType != null) ? scope $"MCOI::{variadicType.GetString("OperandType")}" : scope $"unknown_type_{sUnknownTypeCount++}";
		let defCount = pattern.DefCount;
		for (int i < pattern.OperandCount)
		{
			// Variadic results move the operands after them.
			let index = (i < defCount) ? ((i < operands.mDefCount) ? i : operands.Count) : i + operands.mDefCount - defCount;
			types.Add(new .((index < operands.Count) ? operands[index].mOperandType : variadicName));
		}
	}

	/// Whether a type is OPERAND_GENERIC_0 to 5. The other ones are not used for registers here.
	static bool CanBeRegister(StringView type) => !type.IsEmpty && type.Substring(0, type.Length - 1).EndsWith("OPERAND_GENERIC_");

	void AddClasses(InstructionPattern pattern)
	{
		let instruction = pattern as CodeGenInstructionPattern;
		if ((instruction == null) || instruction.IsIntrinsic)
			return;
		let types = GetOperandTypes(instruction, .. scope .());
		defer { ClearAndDeleteItems!(types); }
		mLog.AppendF($"\tGroups for {pattern.mName}:\t");
		for (int i < types.Count)
		{
			if (!CanBeRegister(types[i]) || (types.FindIndex(scope (type) => type == types[i]) < i))
				continue;
			mLog.Append('[');
			StringView leader = "";
			for (int j = i; j < types.Count; j++)
			{
				let op = pattern.mOperands[j];
				if ((types[j] != types[i]) || !op.IsNamed)
					continue;
				mLog.AppendF($"{leader.IsEmpty ? "" : ", "}{op.mName}");
				if (leader.IsEmpty)
				{
					leader = op.mName;
					mClasses.Insert(leader);
				}
				else
					mClasses.Join(leader, op.mName);
			}
			mLog.Append("] ");
		}
		mLog.Append('\n');
	}

	void FindClasses()
	{
		mLog.AppendF($"Rule Operand Type Equivalence Classes for {mRule.Name}:\n");
		for (let pattern in mMatchPatterns)
			AddClasses(pattern);
		for (let pattern in mApplyPatterns)
			AddClasses(pattern);
		mLog.Append("Final Type Equivalence Classes: ");
		for (let set in mClasses.mSets)
		{
			if (set.IsEmpty)
				continue;
			mLog.Append('[');
			mLog.Join(", ", set.GetEnumerator());
			mLog.Append("] ");
		}
		mLog.Append('\n');
		FlushLog();
	}

	/// Finds a matched operand with the same type. Results are preferred as they are registers for sure.
	PatternType InferNamed(StringView name, bool allowsSelf = false)
	{
		StringView found = "";
		if (let set = mClasses.Get(name))
		{
			for (let other in set)
			{
				if (!allowsSelf && (other == name))
					continue;
				if (mMatchOperands.GetDef(other) != null)
					return .TypeOf(other);
				if (found.IsEmpty && mMatchOperands.Contains(other))
					found = other;
			}
		}
		return found.IsEmpty ? default(PatternType) : .TypeOf(found);
	}

	/// Finds the type of an immediate from a named operand of the instruction that has the same type.
	PatternType InferImmediate(InstructionPattern pattern, int index)
	{
		let instruction = pattern as CodeGenInstructionPattern;
		if ((instruction == null) || instruction.IsIntrinsic)
			return default;
		let types = GetOperandTypes(instruction, .. scope .());
		defer { ClearAndDeleteItems!(types); }
		for (int i < types.Count)
		{
			if ((i == index) || (types[i] != types[index]) || !pattern.mOperands[i].IsNamed)
				continue;
			let type = InferNamed(pattern.mOperands[i].mName, true);
			if (!type.IsNone)
				return type;
		}
		return default;
	}

	public void PropagateAndInferTypes()
	{
		PropagateTypes();
		FindClasses();
		bool inferredAny = false;
		for (let pattern in mApplyPatterns)
		{
			for (int i < pattern.mOperands.Count)
			{
				let op = pattern.mOperands[i];
				if ((!op.mIsDef && !op.mHasValue) || !op.mType.IsNone)
					continue;
				let isNamed = op.mIsDef || op.IsNamedImmediate;
				// Matched operands are copied, so that no type is needed.
				if (isNamed && mMatchOperands.Contains(op.mName))
					continue;
				let type = isNamed ? InferNamed(op.mName) : InferImmediate(pattern, i);
				if (type.IsNone)
					continue;
				mLog.AppendF($"INFER: {op.Describe(.. scope .())} -> {type}\n");
				pattern.mOperands[i].mType = type;
				inferredAny = true;
			}
		}
		FlushLog();
		if (!inferredAny)
			return;

		// The new types refer to matched operands, so they must not get into the match patterns.
		let checker = scope OperandTypeChecker(mDiag, mLocs);
		for (let pattern in mApplyPatterns)
		{
			if (!checker.Check(pattern))
				mDiag.Fatal(mLocs, scope $"OperandTypeChecker unexpectedly failed on '{pattern.mName}' during Type Inference");
		}
		checker.PropagateTypes();
		mLog.AppendF($"Apply patterns for rule {mRule.Name} after inference:\n");
		for (let pattern in mApplyPatterns)
		{
			mLog.Append("  ");
			pattern.Print(mLog);
			mLog.Append('\n');
		}
		mLog.Append('\n');
		FlushLog();
	}
}
