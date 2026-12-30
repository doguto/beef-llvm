// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/GlobalISel/GlobalISelMatchTable.h and GlobalISelMatchTable.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Predicates that all have to hold.
abstract class PredicateList
{
	public List<PredicateMatcher> mPredicates = new .() ~ delete _;
	/// Whether predicates were moved, so that the list being empty doesn't mean that nothing is checked.
	protected bool mIsOptimized;

	protected abstract StringView NoPredicateComment { get; }

	public PredicateMatcher PopFront()
	{
		mIsOptimized = true;
		return mPredicates.PopFront();
	}

	/// Takes the predicates of a kind out and adds them to another list.
	public void Take(PredicateMatcher.Kind kind, List<PredicateMatcher> list)
	{
		for (let predicate in mPredicates)
		{
			if (predicate.mKind != kind)
				continue;
			list.Add(predicate);
			@predicate.Remove();
			mIsOptimized = true;
		}
	}

	public void Remove(PredicateMatcher predicate)
	{
		mIsOptimized |= mPredicates.Remove(predicate);
	}

	public void Clear()
	{
		mIsOptimized |= !mPredicates.IsEmpty;
		mPredicates.Clear();
	}

	protected void EmitPredicates(MatchTable table, bool dependOnOperands)
	{
		if (mPredicates.IsEmpty && !mIsOptimized)
		{
			table.Comment(NoPredicateComment).End();
			return;
		}
		for (let predicate in mPredicates)
		{
			if (predicate.DependsOnOperands == dependOnOperands)
				predicate.Emit(table);
		}
	}

	public bool RecordsOwnOperand
	{
		get
		{
			for (let predicate in mPredicates)
			{
				if (predicate.RecordsOperand)
					return true;
			}
			return false;
		}
	}

	protected int OwnRendererCount
	{
		get
		{
			int count = 0;
			for (let predicate in mPredicates)
				count += predicate.RendererCount;
			return count;
		}
	}

	/// Which list has the more important predicates. The predicates are always in the same order.
	protected static int ComparePredicates(PredicateList a, PredicateList b)
	{
		for (int i < Math.Min(a.mPredicates.Count, b.mPredicates.Count))
		{
			if (a.mPredicates[i].IsMoreImportantThan(b.mPredicates[i]))
				return -1;
			if (b.mPredicates[i].IsMoreImportantThan(a.mPredicates[i]))
				return 1;
		}
		return 0;
	}
}

class OperandMatcher : PredicateList
{
	public readonly InstructionMatcher mInstruction;
	public readonly int mIndex;
	public StringView mName;
	/// The number of the first function that renders the operand.
	public readonly int mFirstRenderer;
	/// Whether this stands for all remaining operands.
	public readonly bool mIsVariadic;
	/// The negative number under which the type of the operand is kept, or 0.
	int mTemporaryType;

	public this(InstructionMatcher instruction, int index, StringView name, int firstRenderer, bool isVariadic)
	{
		mInstruction = instruction;
		mIndex = index;
		mName = name;
		mFirstRenderer = firstRenderer;
		mIsVariadic = isVariadic;
	}

	protected override StringView NoPredicateComment => "No operand predicates";

	int Number => mInstruction.mNumber;
	BumpAllocator Alloc => mInstruction.mRule.mContext.mAlloc;

	public bool IsSameAsAnother
	{
		get
		{
			for (let predicate in mPredicates)
			{
				if (predicate.mKind == .SameOperand)
					return true;
			}
			return false;
		}
	}

	/// Adds a predicate unless the operand is known from elsewhere.
	void Add(PredicateMatcher predicate)
	{
		if (!mIsVariadic && !IsSameAsAnother)
			mPredicates.Add(predicate);
	}

	public void AddSameAs(OperandMatcher other) => Add(new:Alloc SameOperandMatcher(Number, mIndex, mName, other, mInstruction.mRule.mIgnoresCopies));
	public void AddType(LLTCodeGen type) => Add(new:Alloc LLTOperandMatcher(Number, mIndex, type, mInstruction.mRule.mContext.mTypes));
	public void AddPointer(int size) => Add(new:Alloc PointerToAnyOperandMatcher(Number, mIndex, size));
	public void AddRecordNamed(int index, StringView name) => Add(new:Alloc RecordNamedOperandMatcher(Number, mIndex, index, name));
	public void AddComplexPattern(Record def) => Add(new:Alloc ComplexPatternOperandMatcher(Number, mIndex, def, mFirstRenderer));
	public void AddRegisterBank(CodeGenRegisterClass cls) => Add(new:Alloc RegisterBankOperandMatcher(Number, mIndex, cls));
	public void AddBasicBlock() => Add(new:Alloc SimpleOperandMatcher(Number, mIndex, .BasicBlock));
	public void AddImmediate() => Add(new:Alloc SimpleOperandMatcher(Number, mIndex, .Immediate));
	public void AddInteger(int64 value, bool isLiteral) => Add(new:Alloc IntegerOperandMatcher(Number, mIndex, value, isLiteral));
	public void AddComparePredicate(StringView name) => Add(new:Alloc ComparePredicateMatcher(Number, mIndex, name));
	public void AddIntrinsic(CodeGenIntrinsic intrinsic) => Add(new:Alloc IntrinsicIDMatcher(Number, mIndex, intrinsic));
	public void AddImmediatePredicate(TreePredicateFn predicate) => Add(new:Alloc OperandPredicateMatcher(Number, mIndex, .ImmediatePredicate, predicate));
	public void AddLeafPredicate(TreePredicateFn predicate) => Add(new:Alloc OperandPredicateMatcher(Number, mIndex, .LeafPredicate, predicate));

	/// Adds a matcher for the instruction that defines the operand. Returns null if the operand is the same as another one.
	public InstructionMatcher AddInstruction(StringView name, bool checksOperandCount = true)
	{
		if (mIsVariadic || IsSameAsAnother)
			return null;
		let rule = mInstruction.mRule;
		let matcher = new:Alloc InstructionMatcher(rule, name, checksOperandCount);
		Add(new:Alloc InstructionOperandMatcher(Number, mIndex, matcher, rule.mIgnoresCopies));
		return matcher;
	}

	/// The number under which the type of the operand is kept.
	public int GetTemporaryType()
	{
		if (mTemporaryType == 0)
		{
			mTemporaryType = mInstruction.mRule.AllocateTemporaryType();
			Add(new:Alloc RecordRegisterTypeMatcher(Number, mIndex, mTemporaryType));
		}
		return mTemporaryType;
	}

	/// Adds the check for a type of a pattern. Returns a message if there is no check for it.
	public Result<void, StringView> AddTypeCheck(TypeSetByHwMode types, bool isPointer, ValueTypes valueTypes)
	{
		if (!types.IsSingleType)
			return .Err("unsupported typeset");
		let number = types.SingleType;
		if (isPointer && ((number == valueTypes.mPointer) || (number == valueTypes.mCapabilityPointer)))
		{
			AddPointer(0);
			return .Ok;
		}
		let type = LLTCodeGen.FromValueType(valueTypes, number);
		if (!type.IsValid)
			return .Err("unsupported type");
		if (isPointer)
			AddPointer(type.TotalSize);
		else
			AddType((types.mAddressSpace >= 0) ? .Pointer(types.mAddressSpace, type.TotalSize) : type);
		return .Ok;
	}

	public void Emit(MatchTable table)
	{
		if (!mIsOptimized)
		{
			let comment = scope $"MIs[{Number}] ";
			if (mName.IsEmpty)
				comment.AppendF($"Operand {mIndex}");
			else
				comment.Append(mName);
			table.Comment(comment).End();
		}
		EmitPredicates(table, false);
	}

	public static int CompareImportance(OperandMatcher a, OperandMatcher b)
	{
		let order = b.mPredicates.Count <=> a.mPredicates.Count;
		return (order != 0) ? order : ComparePredicates(a, b);
	}

	public int RendererCount => OwnRendererCount;
}

class InstructionMatcher : PredicateList
{
	public readonly RuleMatcher mRule;
	public readonly StringView mName;
	/// The number of the instruction in the rule. The root is 0.
	public readonly int mNumber;
	public List<OperandMatcher> mOperands = new .() ~ delete _;
	bool mChecksOperandCount;

	public this(RuleMatcher rule, StringView name, bool checksOperandCount = true)
	{
		mRule = rule;
		mName = name;
		mChecksOperandCount = checksOperandCount;
		mNumber = rule.mInstructions.Count;
		rule.mInstructions.Add(this);
	}

	protected override StringView NoPredicateComment => "No instruction predicates";

	BumpAllocator Alloc => mRule.mContext.mAlloc;

	public void AddOpcode(CodeGenInstruction opcode, CodeGenInstruction alternative = null) => mPredicates.Add(new:Alloc OpcodeMatcher(mNumber, opcode, alternative));
	public void AddImmediatePredicate(TreePredicateFn predicate) => mPredicates.Add(new:Alloc ImmediatePredicateMatcher(mNumber, predicate));
	public void AddAtomicOrdering(StringView ordering, AtomicOrderingMatcher.Check check = .Exactly) => mPredicates.Add(new:Alloc AtomicOrderingMatcher(mNumber, ordering, check));
	public void AddMemorySize(int size) => mPredicates.Add(new:Alloc MemorySizeMatcher(mNumber, size));
	public void AddMemoryAddressSpace(Span<int> spaces) => mPredicates.Add(new:Alloc MemoryAddressSpaceMatcher(mNumber, spaces));
	public void AddMemoryAlignment(int alignment) => mPredicates.Add(new:Alloc MemoryAlignmentMatcher(mNumber, alignment));
	public void AddMemoryVsLLTSize(bool isLess) => mPredicates.Add(new:Alloc MemoryVsLLTSizeMatcher(mNumber, isLess));
	public void AddVectorSplat(bool isAllOnes) => mPredicates.Add(new:Alloc VectorSplatImmediateMatcher(mNumber, isAllOnes));
	public void AddNoUse() => mPredicates.Add(new:Alloc UseCountMatcher(mNumber, .NoUse));
	public void AddOneUse() => mPredicates.Add(new:Alloc UseCountMatcher(mNumber, .OneUse));
	public void AddGenericPredicate(TreePredicateFn predicate) => mPredicates.Add(new:Alloc GenericPredicateMatcher(mNumber, predicate));
	public void AddGenericPredicate(StringView enumerator) => mPredicates.Add(new:Alloc GenericPredicateMatcher(mNumber, enumerator));
	public void AddFlags(Span<StringView> flags, bool isNot) => mPredicates.Add(new:Alloc MIFlagsMatcher(mNumber, flags, isNot));
	public void AddOperandCount(int count, OperandCountMatcher.Check check) => mPredicates.Add(new:Alloc OperandCountMatcher(mNumber, count, check));

	public OperandMatcher AddOperand(int index, StringView name, int firstRenderer, bool isVariadic = false)
	{
		Runtime.Assert(!HasVariadicOperand);
		let op = new:Alloc OperandMatcher(this, index, name, firstRenderer, isVariadic);
		mOperands.Add(op);
		if (!name.IsEmpty)
			mRule.DefineOperand(name, op);
		return op;
	}

	/// Adds an operand that has to be a certain physical register.
	public OperandMatcher AddPhysRegInput(Record reg, int index, int firstRenderer)
	{
		let op = new:Alloc OperandMatcher(this, index, "", firstRenderer, false);
		mOperands.Add(op);
		mRule.DefinePhysRegOperand(reg, op);
		return op;
	}

	public OperandMatcher GetOperand(int index)
	{
		for (let op in mOperands)
		{
			if (op.mIndex == index)
				return op;
		}
		Runtime.FatalError("Failed to lookup operand");
	}

	public bool HasVariadicOperand => !mOperands.IsEmpty && mOperands.Back.mIsVariadic;

	bool CanAddOperandCount
	{
		get
		{
			if (!mChecksOperandCount || HasVariadicOperand)
				return false;
			for (let predicate in mPredicates)
			{
				if (predicate.mKind == .OperandCount)
					return false;
			}
			return true;
		}
	}

	public OpcodeMatcher OpcodeMatcher
	{
		get
		{
			for (let predicate in mPredicates)
			{
				if (predicate.mKind == .Opcode)
					return (.)predicate;
			}
			Runtime.FatalError("Didn't find an opcode matcher");
		}
	}

	public bool RecordsOperand
	{
		get
		{
			if (RecordsOwnOperand)
				return true;
			for (let op in mOperands)
			{
				if (op.RecordsOwnOperand)
					return true;
			}
			return false;
		}
	}

	public void Emit(MatchTable table)
	{
		if (CanAddOperandCount)
			(scope OperandCountMatcher(mNumber, mOperands.Count)).Emit(table);
		// Checks of the instruction alone come first, then those of the operands, then those that need the operands.
		EmitPredicates(table, false);
		for (let op in mOperands)
			op.Emit(table);
		EmitPredicates(table, true);
	}

	public bool IsMoreImportantThan(InstructionMatcher other)
	{
		// More operands are more important.
		if (mOperands.Count != other.mOperands.Count)
			return mOperands.Count > other.mOperands.Count;
		var order = ComparePredicates(this, other);
		for (int i = 0; (order == 0) && (i < mOperands.Count); i++)
			order = OperandMatcher.CompareImportance(mOperands[i], other.mOperands[i]);
		return order < 0;
	}

	public int RendererCount
	{
		get
		{
			var count = OwnRendererCount;
			for (let op in mOperands)
				count += op.RendererCount;
			return count;
		}
	}

	/// Moves the checks that tell apart most rules to the front, where rules can share them.
	public void Optimize()
	{
		let first = scope List<PredicateMatcher>();
		let opcode = OpcodeMatcher;
		first.Add(PopFront());
		if (first[0] == opcode)
		{
			if (CanAddOperandCount && opcode.mOpcode.mOperands.mIsVariadic && !mOperands.IsEmpty)
				first.Add(new:Alloc OperandCountMatcher(mNumber, mOperands.Count));
			mChecksOperandCount = false;
			for (let op in mOperands)
				op.Take(.IntrinsicID, first);
		}
		// The first operand of a nested instruction is the register that led here.
		if (mNumber > 0)
			mOperands[0].Clear();
		for (let op in mOperands)
			op.Take(.LLT, first);
		mPredicates.Insert(0, first);
	}
}

/// What the rules of a table share.
class MatchTableContext
{
	public BumpAllocator mAlloc = new .() ~ delete _;
	public KnownTypes mTypes = new .() ~ delete _;
	public CodeGenTarget mTarget;
	/// The number of the next rule.
	public int mNextRule;

	public this(CodeGenTarget target)
	{
		mTarget = target;
	}
}

/// A part of the table that matches something.
abstract class TableMatcher
{
	public virtual void Optimize()
	{
	}

	public abstract void Emit(MatchTable table);

	/// The first predicate, if it can be checked before all else, or null.
	public abstract PredicateMatcher FirstCondition { get; }
	/// Removes the first condition.
	public abstract void PopFirstCondition();
	/// Whether an operand is kept for a C++ predicate.
	public abstract bool RecordsOperand { get; }

	protected static bool AnyRecordsOperand(List<TableMatcher> matchers)
	{
		for (let matcher in matchers)
		{
			if (matcher.RecordsOperand)
				return true;
		}
		return false;
	}

	/// Joins neighbours that a group accepts.
	public static void Group<T>(List<TableMatcher> matchers, BumpAllocator alloc) where T : MatcherGroup, new, class
	{
		let result = scope List<TableMatcher>();
		var group = new:alloc T();
		void Finish()
		{
			// Groups of one aren't worth it.
			if (group.mMatchers.Count < 2)
				result.AddRange(group.mMatchers);
			else
			{
				group.Finish();
				result.Add(group);
			}
			group = new:alloc T();
		}
		for (let matcher in matchers)
		{
			if (group.TryAdd(matcher))
				continue;
			Finish();
			if (!group.TryAdd(matcher))
				result.Add(matcher);
		}
		Finish();
		matchers.Clear();
		matchers.AddRange(result);
	}
}

/// Several matchers whose conditions are joined.
abstract class MatcherGroup : TableMatcher
{
	public List<TableMatcher> mMatchers = new .() ~ delete _;

	/// Adds a matcher if it fits.
	public abstract bool TryAdd(TableMatcher matcher);
	/// Takes the conditions out of the matchers.
	public abstract void Finish();
}

/// Matchers that begin with the same conditions, which are only checked once.
class GroupMatcher : MatcherGroup
{
	List<PredicateMatcher> mConditions = new .() ~ delete _;
	/// For the groups inside this one.
	BumpAllocator mAlloc = new .() ~ delete _;

	public override PredicateMatcher FirstCondition => mConditions.IsEmpty ? null : mConditions[0];
	public override void PopFirstCondition() => mConditions.PopFront();

	public override bool RecordsOperand
	{
		get
		{
			for (let condition in mConditions)
			{
				if (condition.RecordsOperand)
					return true;
			}
			return AnyRecordsOperand(mMatchers);
		}
	}

	/// C++ code that uses operands can't be moved before the matcher keeps them.
	static bool CanHoist(PredicateMatcher condition, TableMatcher matcher) => !condition.DependsOnOperands || !matcher.RecordsOperand;

	public override bool TryAdd(TableMatcher matcher)
	{
		let condition = matcher.FirstCondition;
		if (condition == null)
			return false;
		// Only the root is known before the rule.
		if (mMatchers.IsEmpty ? (condition.mInstruction != 0) : !condition.IsIdentical(mMatchers[0].FirstCondition))
			return false;
		if (!CanHoist(condition, matcher))
			return false;
		mMatchers.Add(matcher);
		return true;
	}

	public override void Finish()
	{
		while (true)
		{
			let first = mMatchers[0].FirstCondition;
			for (let matcher in mMatchers)
			{
				let condition = matcher.FirstCondition;
				if ((condition == null) || !((condition == first) || condition.IsIdentical(first)) || !CanHoist(condition, matcher))
					return;
			}
			mConditions.Add(first);
			for (let matcher in mMatchers)
				matcher.PopFirstCondition();
		}
	}

	public override void Emit(MatchTable table)
	{
		int label = -1;
		if (!mConditions.IsEmpty)
		{
			label = table.AllocateLabel();
			table.Opcode("GIM_Try", 1).Comment("On fail goto").JumpTarget(label).End();
		}
		for (let condition in mConditions)
			condition.Emit(table);
		for (let matcher in mMatchers)
			matcher.Emit(table);
		if (label >= 0)
		{
			table.Opcode("GIM_Reject", -1).End();
			table.Label(label);
		}
	}

	/// Sorts rules that begin with the type of the first result by that type, then groups again.
	public override void Optimize()
	{
		int from = 0, to = 0;
		let part = scope List<TableMatcher>();
		while (to < mMatchers.Count)
		{
			for (; to < mMatchers.Count; to++)
			{
				if (((RuleMatcher)mMatchers[to]).RootType == null)
					break;
			}
			part.Clear();
			part.AddRange(Span<TableMatcher>(mMatchers.Ptr + from, to - from));
			StableSort.Sort(part, scope (a, b) => ((RuleMatcher)a).RootType.mType <=> ((RuleMatcher)b).RootType.mType);
			for (int i < part.Count)
				mMatchers[from + i] = part[i];
			if (to < mMatchers.Count)
				from = ++to;
		}
		Group<GroupMatcher>(mMatchers, mAlloc);
		Group<SwitchMatcher>(mMatchers, mAlloc);
	}
}

/// Matchers that begin by comparing the same property with different values, which becomes a jump table.
class SwitchMatcher : MatcherGroup
{
	/// The values and their names in the order of the matchers.
	List<(int value, String name)> mValues = new .() ~ delete _;
	HashSet<int> mKnownValues = new .() ~ delete _;
	BumpAllocator mAlloc = new .() ~ delete _;
	PredicateMatcher mCondition;

	public override PredicateMatcher FirstCondition => null;
	public override void PopFirstCondition() => Runtime.FatalError("Trying to pop a condition from a condition-less group");
	public override bool RecordsOperand => AnyRecordsOperand(mMatchers);

	public override bool TryAdd(TableMatcher matcher)
	{
		let condition = matcher.FirstCondition;
		if ((condition == null) || !condition.HasValue)
			return false;
		if (mMatchers.IsEmpty ? (condition.mInstruction != 0) : !condition.HasSameSubject(mMatchers[0].FirstCondition))
			return false;
		if (!mKnownValues.Add(condition.GetValue(scope .())))
			return false;
		mMatchers.Add(matcher);
		return true;
	}

	public override void Finish()
	{
		StableSort.Sort(mMatchers, scope (a, b) => a.FirstCondition.GetValue(scope .()) <=> b.FirstCondition.GetValue(scope .()));
		mCondition = mMatchers[0].FirstCondition;
		for (let matcher in mMatchers)
		{
			let name = new:mAlloc String();
			mValues.Add((matcher.FirstCondition.GetValue(name), name));
			matcher.PopFirstCondition();
		}
	}

	public override void Emit(MatchTable table)
	{
		let labels = scope List<int>();
		for (let _ in mMatchers)
			labels.Add(table.AllocateLabel());
		let end = table.AllocateLabel();
		let start = mValues[0].value;
		if (mCondition.mKind == .Opcode)
			table.Opcode("GIM_SwitchOpcode").Field("MI", mCondition.mInstruction);
		else
			table.Opcode("GIM_SwitchType").Field("MI", mCondition.mInstruction).Field("Op", mCondition.mOperand);
		table.Comment("[").Integer(2, start).Integer(2, mValues.Back.value + 1).Comment(")").Comment("default:").JumpTarget(end);
		var next = start;
		for (int i < mValues.Count)
		{
			for (; next < mValues[i].value; next++)
				table.Integer(4, 0);
			next++;
			table.End();
			table.Comment(mValues[i].name).JumpTarget(labels[i]);
		}
		table.End();
		for (int i < mMatchers.Count)
		{
			table.Label(labels[i]);
			mMatchers[i].Emit(table);
			table.Opcode("GIM_Reject").End();
		}
		table.Label(end);
	}
}

/// Matches one or more instructions and tells what to do with them.
class RuleMatcher : TableMatcher
{
	/// A part of an operand that a complex pattern matches.
	public struct ComplexSubOperand : this(Record mDef, int mRenderer, int mIndex, StringView mParent);

	public readonly MatchTableContext mContext;
	public readonly int mNumber;
	public readonly Span<SMLoc> mLocs;
	/// How important the rule is compared with others.
	public int mScore;
	/// All instructions, the root first.
	public List<InstructionMatcher> mInstructions = new .() ~ delete _;
	public List<MatchAction> mActions = new .() ~ delete _;
	/// Whether checks of registers look through copies.
	public bool mIgnoresCopies;
	/// The number of the check for the hardware mode, or -1.
	public int mHwMode = -1;
	public List<Record> mFeatures = new .() ~ delete _;
	public List<StringView> mSimplePredicates = new .() ~ delete _;
	/// The C++ code that replaces the actions, or empty.
	public StringView mCustomAction;
	/// Whether the root can still be turned into another instruction.
	public bool mCanMutateRoot = true;
	/// The operands that must be certain physical registers.
	public List<(Record reg, OperandMatcher op)> mPhysRegOperands = new .() ~ delete _;

	Dictionary<StringView, OperandMatcher> mOperands = new .() ~ delete _;
	Dictionary<StringView, ComplexSubOperand> mComplexSubOperands = new .() ~ delete _;
	/// Predicates that are checked at last.
	List<PredicateMatcher> mLastPredicates = new .() ~ delete _;
	/// The instructions that actions have already erased.
	List<int> mErased = new .() ~ delete _;
	int mResultCount;
	int mTemporaryCount;
	int mTemporaryTypeCount;

	public this(MatchTableContext context, Span<SMLoc> locs)
	{
		mContext = context;
		mLocs = locs;
		mNumber = context.mNextRule++;
	}

	public InstructionMatcher Root => mInstructions[0];

	/// Numbers the new instructions and temporary registers.
	public int AllocateResult() => mResultCount++;
	public int AllocateTemporary() => mTemporaryCount++;
	public int AllocateTemporaryType() => -(++mTemporaryTypeCount);

	/// Changes how registers are checked as a record says. Returns the old state.
	public bool SetFlags(Record def)
	{
		let old = mIgnoresCopies;
		if ((def != null) && def.IsSubClassOf("GISelFlags") && !def.IsUnset("GIIgnoreCopies"))
			mIgnoresCopies = def.GetBit("GIIgnoreCopies");
		return old;
	}

	/// Whether an instruction has not been erased yet. It is from now on.
	public bool TryErase(int number)
	{
		if (mErased.Contains(number))
			return false;
		mErased.Add(number);
		return true;
	}

	public bool HasOperand(StringView name) => mOperands.ContainsKey(name);

	/// Gives an operand a name. If there is one with this name, both have to be the same.
	public void DefineOperand(StringView name, OperandMatcher op)
	{
		if (mOperands.TryAdd(name, op))
			return;
		op.AddSameAs(mOperands[name]);
	}

	public OperandMatcher GetOperand(StringView name)
	{
		if (mOperands.TryGetValue(name, let op))
			return op;
		mContext.mTarget.mRecords.mDiag.Fatal(mLocs, scope $"Operand {name} was not declared in matcher");
	}

	public void DefinePhysRegOperand(Record reg, OperandMatcher op)
	{
		for (let item in mPhysRegOperands)
		{
			if (item.reg == reg)
				return;
		}
		mPhysRegOperands.Add((reg, op));
	}

	public OperandMatcher GetPhysRegOperand(Record reg)
	{
		for (let item in mPhysRegOperands)
		{
			if (item.reg == reg)
				return item.op;
		}
		reg.mRecords.mDiag.Fatal(mLocs, scope $"Register {reg.Name} was not declared in matcher");
	}

	/// Names a part of an operand. If the name is known, it must belong to the same operand, else a message is appended.
	public bool DefineComplexSubOperand(StringView name, Record def, int renderer, int index, StringView parent, String message)
	{
		if (!mComplexSubOperands.TryGetValue(name, let known))
		{
			mComplexSubOperands.Add(name, .(def, renderer, index, parent));
			return true;
		}
		if (known.mParent == parent)
			return true;
		message.Set(scope $"Error: Complex suboperand {name} referenced by different operands: {known.mParent} and {parent}.");
		return false;
	}

	public bool TryGetComplexSubOperand(StringView name, out ComplexSubOperand op) => mComplexSubOperands.TryGetValue(name, out op);

	public InstructionMatcher GetInstruction(StringView name)
	{
		for (let instruction in mInstructions)
		{
			if (instruction.mName == name)
				return instruction;
		}
		Runtime.FatalError(scope $"Failed to lookup instruction {name}");
	}

	/// Inserts an action before another one, or at the end if that is null.
	public T InsertAction<T>(MatchAction before, T action) where T : MatchAction
	{
		mActions.Insert((before == null) ? mActions.Count : mActions.IndexOf(before), action);
		return action;
	}

	/// The action after one, or null.
	public MatchAction ActionAfter(MatchAction action)
	{
		let next = mActions.IndexOf(action) + 1;
		return (next < mActions.Count) ? mActions[next] : null;
	}

	/// The action before one. Before null is the last one.
	public MatchAction ActionBefore(MatchAction action) => mActions[((action == null) ? mActions.Count : mActions.IndexOf(action)) - 1];

	/// The first check if it is of the type of the first result, or null.
	public LLTOperandMatcher RootType
	{
		get
		{
			if (Root.mPredicates.IsEmpty)
				return null;
			let type = Root.mPredicates[0] as LLTOperandMatcher;
			return ((type != null) && (type.mInstruction == 0) && (type.mOperand == 0)) ? type : null;
		}
	}

	public override PredicateMatcher FirstCondition
	{
		get
		{
			if (!Root.mPredicates.IsEmpty)
				return Root.mPredicates[0];
			for (let op in Root.mOperands)
			{
				for (let predicate in op.mPredicates)
				{
					if (predicate.mKind != .Instruction)
						return predicate;
				}
			}
			return null;
		}
	}

	public override void PopFirstCondition()
	{
		if (!Root.mPredicates.IsEmpty)
		{
			Root.PopFront();
			return;
		}
		let condition = FirstCondition;
		for (let op in Root.mOperands)
			op.Remove(condition);
	}

	public override bool RecordsOperand => Root.RecordsOperand;
	public int RendererCount => Root.RendererCount;

	public bool IsMoreImportantThan(RuleMatcher other) => Root.IsMoreImportantThan(other.Root);

	public override void Optimize()
	{
		// Complex patterns are expensive and rarely fail alone, so they come last.
		for (let instruction in mInstructions)
		{
			for (let op in instruction.mOperands)
				op.Take(.ComplexPattern, mLastPredicates);
			instruction.Optimize();
		}
		mLastPredicates.Sort(scope (a, b) => (a.mInstruction != b.mInstruction) ? (a.mInstruction <=> b.mInstruction) : (a.mOperand <=> b.mOperand));

		// Each instruction is only erased once. The root is erased at the end as there is a short code for that.
		let seen = scope List<int>();
		MatchAction eraseRoot = null;
		for (let action in mActions)
		{
			let erase = action as EraseInstAction;
			if (erase == null)
				continue;
			if (seen.Contains(erase.mInstruction))
			{
				@action.Remove();
				continue;
			}
			seen.Add(erase.mInstruction);
			if (erase.mInstruction == 0)
				eraseRoot = action;
		}
		if (eraseRoot != null)
		{
			mActions.Remove(eraseRoot);
			mActions.Add(eraseRoot);
		}
	}

	/// Appends the name of the set of features that rules need.
	public static void AppendFeatureSetName(List<Record> features, int hwMode, String strBuffer)
	{
		strBuffer.Append("GIFBS");
		for (let feature in features)
			strBuffer.AppendF($"_{feature.Name}");
		if (hwMode >= 0)
			strBuffer.AppendF($"_HwMode{hwMode}");
	}

	public override void Emit(MatchTable table)
	{
		let label = table.AllocateLabel();
		table.Opcode("GIM_Try", 1).Comment("On fail goto").JumpTarget(label).Comment(scope $"Rule ID {mNumber} //").End();
		if (!mFeatures.IsEmpty || (mHwMode >= 0))
			table.Opcode("GIM_CheckFeatures").Named(2, AppendFeatureSetName(mFeatures, mHwMode, .. scope .())).End();
		for (let predicate in mSimplePredicates)
			table.Opcode("GIM_CheckSimplePredicate").Named(2, predicate).End();
		Root.Emit(table);
		for (let action in mActions)
			action.EmitPredicates(table);
		if (mInstructions.Count >= 2)
			table.Opcode("GIM_CheckIsSafeToFold").Comment("NumInsns").Integer(1, mInstructions.Count - 1).End();
		for (let predicate in mLastPredicates)
			predicate.Emit(table);

		if (!mCustomAction.IsEmpty)
		{
			for (let action in mActions)
				action.Emit(table, this);
			table.Opcode("GIR_DoneWithCustomAction", -1).Comment("Fn").Named(2, mCustomAction).End();
		}
		else
		{
			for (int i < mActions.Count - 1)
				mActions[i].Emit(table, this);
			if (table.mHasCoverage)
				table.Opcode("GIR_Coverage").Integer(4, mNumber).End();
			else if (!table.mIsCombiner)
				table.Comment(scope $"GIR_Coverage, {mNumber},").End();
			// The last action may end the rule as well.
			if (mActions.IsEmpty || !mActions.Back.EmitLast(table, this))
				table.Opcode("GIR_Done", -1).End();
		}
		table.Label(label);
	}
}
