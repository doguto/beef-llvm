// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/ConstraintElimination.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Scalar;

/// A comparison that must hold. mA is null for none.
struct ConstraintCondition : this(CmpPredicate mPredicate, Value mA, Value mB)
{
}

/// The systems of what is known about signed and unsigned values.
class ConstraintInfo
{
	/// The last row of a system, which holds in a part of the dominator tree
	public class StackEntry
	{
		public int mIn, mOut;
		public bool mIsSigned;
		/// Values that are in the system since this row
		public List<Value> mValues = new .() ~ delete _;
	}

	/// Something like a - b <= c
	class Constraint
	{
		public List<int64> mRow = new .() ~ delete _;
		/// It is only right if these hold.
		public List<ConstraintCondition> mPreconditions = new .() ~ delete _;
		public List<List<int64>> mExtraRows = new .() ~ DeleteContainerAndItems!(_);
		public bool mIsSigned, mIsEqual, mIsNotEqual;

		public void Clear() => mRow.Clear();

		public bool IsValid(ConstraintInfo info)
		{
			if (mRow.IsEmpty)
				return false;
			for (let condition in mPreconditions)
			{
				if (!info.DoesHold(condition.mPredicate, condition.mA, condition.mB))
					return false;
			}
			return true;
		}

		public bool? IsImpliedBy(ConstraintSystem system)
		{
			bool IsImplied(function bool(List<int64>) change)
			{
				let row = scope List<int64>(mRow.GetEnumerator());
				return change(row) && system.IsImplied(row);
			}
			let isImplied = system.IsImplied(mRow);
			if (mIsEqual || mIsNotEqual)
			{
				if (isImplied && IsImplied(=> ConstraintSystem.NegateOrEqual))
					return mIsEqual;
				if (IsImplied(=> ConstraintSystem.Negate) || IsImplied(=> ConstraintSystem.ToStrictLessThan))
					return mIsNotEqual;
				return null;
			}
			if (isImplied)
				return true;
			if (IsImplied(=> ConstraintSystem.Negate))
				return false;
			return null;
		}
	}

	struct Term : this(int64 mFactor, Value mValue, bool mIsNonNegative)
	{
	}

	/// A sum of products and a constant
	class Sum
	{
		public int64 mOffset;
		public List<Term> mTerms = new .() ~ delete _;

		public void Set(Value value, bool isNonNegative = false)
		{
			mOffset = 0;
			mTerms..Clear().Add(.(1, value, isNonNegative));
		}

		public void Set(int64 offset)
		{
			mOffset = offset;
			mTerms.Clear();
		}

		// These return true on overflow.

		public bool Add(Sum other)
		{
			if (ConstraintSystem.Add(mOffset, other.mOffset, out mOffset))
				return true;
			mTerms.AddRange(other.mTerms);
			return false;
		}

		public bool Multiply(int64 factor)
		{
			if (ConstraintSystem.Multiply(mOffset, factor, out mOffset))
				return true;
			for (var term in ref mTerms)
			{
				if (ConstraintSystem.Multiply(term.mFactor, factor, let product))
					return true;
				term.mFactor = product;
			}
			return false;
		}

		public bool Subtract(Sum other) => other.Multiply(-1) || Add(other);
	}

	/// The base and distance of an address
	public class Offsets
	{
		public Value mBase;
		public APInt mConstant;
		public List<(Value index, APInt scale)> mVariable = new .() ~ delete _;
		public GEPNoWrapFlags mFlags;

		/// Looks through two address computations if at most one has a variable index. mBase is null if there is no simple form.
		public this(GEPOperator gep, DataLayout layout)
		{
			let width = layout.IndexBits(gep.Pointer.mType.AddressSpace);
			var constant = APInt(width, 0);
			if (!gep.CollectOffset(layout, mVariable, ref constant))
				return;
			mBase = gep.Pointer;
			mConstant = constant;
			mFlags = .(gep.mFlags);
			// Only instructions
			GEPOperator inner = default;
			if (!(mBase is GetElementPtrInst) || !GEPOperator.Match(mBase, out inner))
				return;
			let innerVariable = scope List<(Value index, APInt scale)>();
			var innerConstant = APInt(width, 0);
			if (!inner.CollectOffset(layout, innerVariable, ref innerConstant) || (mVariable.Count > 1) || (innerVariable.Count > 1) ||
				(!mVariable.IsEmpty && !innerVariable.IsEmpty))
				return;
			mBase = inner.Pointer;
			mConstant = mConstant + innerConstant;
			if (mVariable.IsEmpty)
				mVariable.AddRange(innerVariable);
			mFlags = mFlags & GEPNoWrapFlags(inner.mFlags);
		}
	}

	ConstraintSystem mUnsigned ~ delete _;
	ConstraintSystem mSigned ~ delete _;
	DataLayout mLayout;
	public List<StackEntry> mStack = new .() ~ DeleteContainerAndItems!(_);

	public this(DataLayout layout, Span<Value> args)
	{
		mLayout = layout;
		mUnsigned = new .(args);
		mSigned = new .(args);
		// -x <= 0
		for (let arg in args)
			AddNonNegative(arg);
	}

	public ConstraintSystem GetSystem(bool isSigned) => isSigned ? mSigned : mUnsigned;

	void AddNonNegative(Value value)
	{
		let row = Zeros(mUnsigned.mIndices.Count + 1, .. scope .());
		row[mUnsigned.mIndices[value]] = -1;
		mUnsigned.AddRow(row);
	}

	static void Zeros(int count, List<int64> row)
	{
		for (int i < count)
			row.Add(0);
	}

	// Decomposition

	/// Can be negated and is not the largest, which limits stand for.
	static bool FitsSigned(ConstantInt constant)
	{
		let width = constant.mValue.Width;
		if (constant.mValue.SignificantBits > 64)
			return false;
		let value = constant.mValue.SExtValue;
		return (width < 64) || ((value > int64.MinValue) && (value < int64.MaxValue));
	}

	static Value Zero(Value like) => Constant.NullValue(like.mType);

	bool IsNonNegative(Value value, int depth = 0) => ValueTracking.IsKnownNonNegative(value, SimplifyQuery(mLayout), depth);

	void RequireNonNegative(Value value, List<ConstraintCondition> conditions)
	{
		if (!IsNonNegative(value))
			conditions.Add(.(.ISGE, value, Zero(value)));
	}

	void DecomposeGEP(GEPOperator gep, List<ConstraintCondition> conditions, bool isSigned, Sum result)
	{
		result.Set(gep.mUser);
		if (mLayout.IndexBits(gep.Pointer.mType.AddressSpace) > 64)
			return;
		let offsets = scope Offsets(gep, mLayout);
		if ((offsets.mBase == null) || (offsets.mFlags == GEPNoWrapFlags.None()))
			return;
		let sum = scope Sum();
		sum.Set(offsets.mBase);
		sum.mOffset = offsets.mConstant.SExtValue;
		for (let (index, scale) in offsets.mVariable)
		{
			let part = scope:: Sum();
			Decompose(index, conditions, isSigned, part);
			if (part.Multiply(scale.SExtValue) || sum.Add(part))
				return;
			if (!offsets.mFlags.HasNoUnsignedWrap)
				RequireNonNegative(index, conditions);
		}
		result.mTerms.Clear();
		result.mTerms.AddRange(sum.mTerms);
		result.mOffset = sum.mOffset;
	}

	/// Writes a value as a sum. The conditions must hold for this to be right.
	void Decompose(Value initial, List<ConstraintCondition> conditions, bool isSigned, Sum result)
	{
		var value = initial;
		let type = value.mType.ScalarType;
		result.Set(value);
		if (type.IsPointer && !isSigned)
		{
			if (GEPOperator.Match(value, let gep))
				DecomposeGEP(gep, conditions, isSigned, result);
			else if (value is ConstantPointerNull)
				result.Set(0);
			return;
		}
		// Larger numbers do not fit.
		if (!type.IsInteger || (type.BitWidth > 64))
			return;

		/// Leaves result as it was on overflow.
		bool Merge(Value a, Value b, bool isSignedB, bool subtract = false)
		{
			let first = scope Sum(), second = scope Sum();
			Decompose(a, conditions, isSigned, first);
			Decompose(b, conditions, isSignedB, second);
			if (subtract ? first.Subtract(second) : first.Add(second))
				return false;
			result.mOffset = first.mOffset;
			result.mTerms..Clear().AddRange(first.mTerms);
			return true;
		}
		bool Scale(Value a, int64 factor)
		{
			let sum = scope Sum();
			Decompose(a, conditions, isSigned, sum);
			if (sum.Multiply(factor))
				return false;
			result.mOffset = sum.mOffset;
			result.mTerms..Clear().AddRange(sum.mTerms);
			return true;
		}

		bool isNonNegative = false;
		Value a = null, b = null;
		ConstantInt constant = null;
		if (isSigned)
		{
			if (let number = value as ConstantInt)
			{
				if (FitsSigned(number))
				{
					result.Set(number.mValue.SExtValue);
					return;
				}
			}
			if (Match(value, m_SExt(m_Value(ref a))))
				value = a;
			else if (Match(value, m_NNegZExt(m_Value(ref a))))
			{
				value = a;
				isNonNegative = true;
			}
			else if (Match(value, m_NSWTrunc(m_Value(ref a))))
			{
				if (a.mType.ScalarSizeInBits <= 64)
					value = a;
			}
			result.Set(value, isNonNegative);
			if (Match(value, m_NSWAdd(m_Value(ref a), m_Value(ref b))))
				Merge(a, b, true);
			else if (Match(value, m_NSWSub(m_Value(ref a), m_Value(ref b))))
				Merge(a, b, true, true);
			else if (Match(value, m_NSWMul(m_Value(ref a), m_ConstantInt(ref constant))) && FitsSigned(constant))
				Scale(a, constant.mValue.SExtValue);
			else if (Match(value, m_NSWShl(m_Value(ref a), m_ConstantInt(ref constant))))
			{
				let shift = constant.mValue.LimitedValue();
				if (shift < (uint64)type.BitWidth - 1)
					Scale(a, 1 << (int)shift);
			}
			return;
		}

		if (let number = value as ConstantInt)
		{
			if ((number.mValue.ActiveBits < 63) || (number.mValue.ZExtValue < (uint64)int64.MaxValue))
				result.Set((int64)number.mValue.ZExtValue);
			return;
		}
		if (Match(value, m_ZExt(m_Value(ref a))))
		{
			isNonNegative = true;
			value = a;
		}
		else if (Match(value, m_SExt(m_Value(ref a))))
		{
			value = a;
			conditions.Add(.(.ISGE, a, Zero(a)));
		}
		else if ((let inst = value as Instruction) && (inst.mOpcode == .Trunc))
		{
			let hasNUW = inst.mFlags.HasFlag(.NUW);
			if ((inst.GetOperand(0).mType.ScalarSizeInBits <= 64) && (hasNUW || inst.mFlags.HasFlag(.NSW)))
			{
				value = inst.GetOperand(0);
				if (!hasNUW)
					conditions.Add(.(.ISGE, value, Zero(value)));
			}
		}
		result.Set(value, isNonNegative);
		if (Match(value, m_NUWAdd(m_Value(ref a), m_Value(ref b))))
			Merge(a, b, false);
		else if (Match(value, m_Add(m_Value(ref a), m_ConstantInt(ref constant))) && constant.mValue.IsNegative && FitsSigned(constant))
		{
			conditions.Add(.(.IUGE, a, ConstantInt.Get(a.mType, -constant.mValue)));
			Merge(a, constant, true);
		}
		else if (Match(value, m_NSWAdd(m_Value(ref a), m_Value(ref b))))
		{
			RequireNonNegative(a, conditions);
			RequireNonNegative(b, conditions);
			Merge(a, b, false);
		}
		else if (Match(value, m_DisjointOr(m_Value(ref a), m_ConstantInt(ref constant))))
			Merge(a, constant, false);
		else if (Match(value, m_NUWShl(m_Value(ref a), m_ConstantInt(ref constant))) && FitsSigned(constant))
		{
			let shift = constant.mValue.SExtValue;
			if ((shift >= 0) && (shift < 64))
				Scale(a, 1 << (int)shift);
		}
		else if (Match(value, m_NUWMul(m_Value(ref a), m_ConstantInt(ref constant))) && FitsSigned(constant) && !constant.mValue.IsNegative)
			Scale(a, constant.mValue.SExtValue);
		else if (Match(value, m_NUWSub(m_Value(ref a), m_Value(ref b))))
			Merge(a, b, false, true);
	}

	// Constraints

	/// Turns a comparison into a row. Values that are not in the system yet get the following indices.
	void GetConstraint(CmpPredicate initial, Value initialA, Value initialB, List<Value> newValues, Constraint result, bool forceSigned = false)
	{
		var predicate = initial;
		Value a = initialA, b = initialB;
		switch (predicate)
		{
		case .IUGT, .IUGE, .ISGT, .ISGE:
			predicate = predicate.Swapped;
			Swap!(a, b);
		case .IEQ:
			if (forceSigned || !Match(b, m_Zero()))
				result.mIsEqual = true;
			predicate = .IULE;
		case .INE:
			if (!forceSigned && Match(b, m_Zero()))
			{
				predicate = .IULT;
				Swap!(a, b);
			}
			else
			{
				result.mIsNotEqual = true;
				predicate = .IULE;
			}
		default:
		}
		if ((predicate != .IULE) && (predicate != .IULT) && (predicate != .ISLE) && (predicate != .ISLT))
			return;
		let isSigned = forceSigned || predicate.IsSigned;
		result.mIsSigned = isSigned;
		let indices = GetSystem(isSigned).mIndices;
		let sumA = scope Sum(), sumB = scope Sum();
		Decompose(a.StripPointerCastsSameRepresentation(), result.mPreconditions, isSigned, sumA);
		Decompose(b.StripPointerCastsSameRepresentation(), result.mPreconditions, isSigned, sumB);

		let newIndices = scope Dictionary<Value, int>();
		int GetIndex(Value value)
		{
			if (indices.TryGetValue(value, let index))
				return index;
			if (newIndices.TryAdd(value, let keyPtr, let slot))
			{
				*slot = indices.Count + newValues.Count + 1;
				newValues.Add(value);
			}
			return *slot;
		}
		for (let term in sumA.mTerms)
			GetIndex(term.mValue);
		for (let term in sumB.mTerms)
			GetIndex(term.mValue);
		let row = result.mRow;
		Zeros(indices.Count + newValues.Count + 1, row);
		let nonNegative = scope List<(Value value, bool isNonNegative)>();
		void Note(Term term)
		{
			for (var entry in ref nonNegative)
			{
				if (entry.value == term.mValue)
				{
					entry.isNonNegative &= term.mIsNonNegative;
					return;
				}
			}
			nonNegative.Add((term.mValue, term.mIsNonNegative));
		}
		for (let term in sumA.mTerms)
		{
			row[GetIndex(term.mValue)] &+= term.mFactor;
			Note(term);
		}
		for (let term in sumB.mTerms)
		{
			let index = GetIndex(term.mValue);
			if (ConstraintSystem.Subtract(row[index], term.mFactor, let difference))
			{
				result.Clear();
				return;
			}
			row[index] = difference;
			Note(term);
		}
		if (ConstraintSystem.Add(0 &- sumA.mOffset, sumB.mOffset, var offset) ||
			((predicate == .ISLT) || (predicate == .IULT)) && ConstraintSystem.Add(offset, -1, out offset))
		{
			result.Clear();
			return;
		}
		row[0] = offset;
		// New values with the factor 0 are not needed.
		while (!newValues.IsEmpty && (row.Back == 0))
		{
			row.PopBack();
			newIndices.Remove(newValues.PopBack());
		}
		for (let (value, isNonNegative) in nonNegative)
		{
			if (!isNonNegative || (!indices.ContainsKey(value) && !newIndices.ContainsKey(value)))
				continue;
			let extra = Zeros(indices.Count + newValues.Count + 1, .. new .());
			extra[GetIndex(value)] = -1;
			result.mExtraRows.Add(extra);
		}
	}

	/// The row is empty if nothing is known about one of the values.
	void GetConstraintForSolving(CmpPredicate initial, Value a, Value b, Constraint result)
	{
		var predicate = initial;
		let zero = Constant.NullValue(a.mType);
		// Always true. More general rules would not get enough information.
		if (((predicate == .IULE) && (a == zero)) || ((predicate == .IUGE) && (b == zero)))
		{
			Zeros(mUnsigned.mIndices.Count, result.mRow);
			return;
		}
		// There is more in the unsigned system.
		if (predicate.IsSigned && IsNonNegative(a, 5) && IsNonNegative(b, 5))
			predicate = predicate.Unsigned;
		let newValues = scope List<Value>();
		GetConstraint(predicate, a, b, newValues, result);
		if (!newValues.IsEmpty)
			result.Clear();
	}

	public bool DoesHold(CmpPredicate predicate, Value a, Value b)
	{
		let constraint = scope Constraint();
		GetConstraintForSolving(predicate, a, b, constraint);
		return constraint.IsValid(this) && GetSystem(constraint.mIsSigned).IsImplied(constraint.mRow);
	}

	/// Like DoesHold, but conditions without variables do not count.
	public bool DoesVariableConditionHold(CmpPredicate predicate, Value a, Value b)
	{
		let constraint = scope Constraint();
		GetConstraintForSolving(predicate, a, b, constraint);
		return (constraint.mRow.Count >= 2) && constraint.IsValid(this) && GetSystem(constraint.mIsSigned).IsImplied(constraint.mRow);
	}

	/// The value of a comparison if it follows from the facts.
	public bool? Check(CmpPredicate predicate, Value a, Value b)
	{
		let constraint = scope Constraint();
		GetConstraintForSolving(predicate, a, b, constraint);
		if (!constraint.IsValid(this))
			return null;
		let system = GetSystem(constraint.mIsSigned);
		for (let row in constraint.mExtraRows)
			system.AddRow(row);
		let result = constraint.IsImpliedBy(system);
		for (int i < constraint.mExtraRows.Count)
			system.PopRow();
		return result;
	}

	public void AddFact(CmpPredicate predicate, Value a, Value b, int dfsIn, int dfsOut)
	{
		AddFact(predicate, a, b, dfsIn, dfsOut, false);
		// Equality is the same in both systems.
		if (predicate.IsEquality)
			AddFact(predicate, a, b, dfsIn, dfsOut, true);
	}

	StackEntry Push(int dfsIn, int dfsOut, bool isSigned)
	{
		let entry = new StackEntry() { mIn = dfsIn, mOut = dfsOut, mIsSigned = isSigned };
		mStack.Add(entry);
		return entry;
	}

	void AddFact(CmpPredicate predicate, Value a, Value b, int dfsIn, int dfsOut, bool forceSigned)
	{
		let newValues = scope List<Value>();
		let constraint = scope Constraint();
		GetConstraint(predicate, a, b, newValues, constraint, forceSigned);
		if (!constraint.IsValid(this) || constraint.mIsNotEqual)
			return;
		let isSigned = constraint.mIsSigned;
		let system = GetSystem(isSigned);
		if (!system.AddRowFill(constraint.mRow))
			return;
		let entry = Push(dfsIn, dfsOut, isSigned);
		for (let value in newValues)
		{
			let index = system.mIndices.Count + 1;
			system.mIndices[value] = index;
			entry.mValues.Add(value);
		}
		if (!isSigned)
		{
			for (let value in newValues)
			{
				AddNonNegative(value);
				Push(dfsIn, dfsOut, isSigned);
			}
		}
		if (constraint.mIsEqual)
		{
			for (var factor in ref constraint.mRow)
				factor = 0 &- factor;
			system.AddRowFill(constraint.mRow);
			Push(dfsIn, dfsOut, isSigned);
		}
	}

	/// Adds what a comparison says about the values seen as signed or unsigned ones instead.
	public void Transfer(CmpPredicate predicate, Value a, Value b, int dfsIn, int dfsOut)
	{
		if (!a.mType.IsInteger)
			return;
		bool IsNonNegative(Value value) => DoesHold(.ISGE, value, Zero(value)) || this.IsNonNegative(value, 5);
		void Add(CmpPredicate fact, Value left, Value right) => AddFact(fact, left, right, dfsIn, dfsOut);
		switch (predicate)
		{
		case .IULT, .IULE:
			if (IsNonNegative(b))
			{
				Add(.ISGE, a, Zero(b));
				Add(predicate.Signed, a, b);
			}
		case .IUGE, .IUGT:
			if (IsNonNegative(a))
			{
				Add(.ISGE, b, Zero(b));
				Add(predicate.Signed, a, b);
			}
		case .ISLT:
			if (IsNonNegative(a))
				Add(.IULT, a, b);
		case .ISGT:
			if (DoesHold(.ISGE, b, Constant.AllOnesValue(b.mType)))
				Add(.IUGE, a, Zero(b));
			if (IsNonNegative(b))
				Add(.IUGT, a, b);
		case .ISGE:
			if (IsNonNegative(b))
				Add(.IUGE, a, b);
		default:
		}
	}

	public void Pop()
	{
		let entry = mStack.PopBack();
		let system = GetSystem(entry.mIsSigned);
		system.PopRow();
		for (let value in entry.mValues)
			system.mIndices.Remove(value);
		system.PopVariables(entry.mValues.Count);
		delete entry;
	}
}

/// constraint-elimination: replaces comparisons that follow from others that must have been true or false on the way there.
class ConstraintEliminationPass : FunctionPass
{
	enum WorkKind
	{
		/// Holds on entry to a block.
		ConditionFact,
		/// Holds after an instruction.
		InstFact,
		/// An instruction that may be superfluous
		InstCheck,
		/// A use of a comparison that may be known
		UseCheck
	}

	class Work
	{
		public WorkKind mKind;
		public Instruction mInst;
		public Use* mUse;
		public ConstraintCondition mCondition;
		public bool mSameSign;
		/// The fact holds only if this does.
		public ConstraintCondition mPrecondition;
		/// The part of the dominator tree in which it holds
		public int mIn, mOut;

		public bool IsCheck => (mKind == .InstCheck) || (mKind == .UseCheck);
		public Instruction ContextInst => (mKind == .UseCheck) ? GetContext(mUse) : mInst;
		public Instruction ToSimplify => (mKind == .InstCheck) ? mInst : mUse.mValue as Instruction;
	}

	int mMaxRows;
	DominatorTree mTree;
	LoopInfo mLoops;
	ScalarEvolution mEvolution;
	TargetLibraryInfo mLibrary;
	DataLayout mLayout;
	ConstraintInfo mInfo;
	List<Work> mWork;
	List<Instruction> mDead;

	/// Phi nodes use values at the end of the incoming block.
	static Instruction GetContext(Use* use)
	{
		let user = (Instruction)use.mUser;
		if (let phi = user as PHINode)
			return phi.GetIncomingBlock(use).Terminator;
		return user;
	}

	Work AddWork(WorkKind kind, BasicBlock block)
	{
		let node = mTree.GetNode(block);
		let work = new Work() { mKind = kind, mIn = node.mDFSIn, mOut = node.mDFSOut };
		mWork.Add(work);
		return work;
	}

	void AddFactWork(BasicBlock block, SameSignPredicate predicate, Value a, Value b, ConstraintCondition precondition = default)
	{
		let work = AddWork(.ConditionFact, block);
		work.mCondition = .(predicate, a, b);
		work.mSameSign = predicate.HasSameSign;
		work.mPrecondition = precondition;
	}

	void AddInstWork(WorkKind kind, Instruction inst)
	{
		AddWork(kind, inst.mParent).mInst = inst;
	}

	/// In a loop that ends when a variable equals a limit, the variable is between its start and the limit.
	void CollectInductions(BasicBlock block)
	{
		let loop = mLoops.GetLoop(block);
		if ((loop == null) || (loop.Header != block))
			return;
		let end = block.Terminator;
		if (!end.IsConditional)
			return;
		let compare = end.GetOperand(0) as CmpInst;
		if ((compare == null) || (compare.mOpcode != .ICmp))
			return;
		Value a = compare.GetOperand(0), b = compare.GetOperand(1);
		var phi = a as PHINode;
		if (phi == null)
		{
			Swap!(a, b);
			phi = a as PHINode;
		}
		if ((phi == null) || (phi.mParent != block) || (phi.NumIncoming != 2) || !mEvolution.IsSCEVable(phi.mType) || !compare.mPredicate.IsEquality)
			return;
		let inside = end.GetSuccessor((compare.mPredicate == .INE) ? 0 : 1);
		if (!loop.Contains(inside) || !loop.IsExiting(block) || (inside == block))
			return;
		let recurrence = mEvolution.GetSCEV(phi) as SCEVAddRecExpr;
		let before = loop.Predecessor;
		if ((recurrence == null) || (recurrence.mLoop != loop) || (before == null))
			return;
		let startExpression = recurrence.mOperands[0];
		Value start = (startExpression as SCEVConstant)?.mValue;
		if (start == null)
			start = phi.GetValueFor(before);

		let isIncreasing = mEvolution.GetMonotonicPredicateType(recurrence, .IUGT) == .MonotonicallyIncreasing;
		let isIncreasingSigned = mEvolution.GetMonotonicPredicateType(recurrence, .ISGT) == .MonotonicallyIncreasing;
		if (isIncreasing)
			AddFactWork(inside, .IUGE, phi, start);
		if (isIncreasingSigned)
			AddFactWork(inside, .ISGE, phi, start);
		let stepExpression = recurrence.GetStepRecurrence(mEvolution) as SCEVConstant;
		if ((stepExpression == null) || !loop.IsInvariant(b))
			return;
		let step = stepExpression.mValue.mValue;
		if (step.IsNegative)
		{
			if (!step.IsAllOnes)
				return;
			AddFactWork(inside, .IUGE, start, phi, .(.IULE, b, start));
			AddFactWork(inside, .ISGE, start, phi, .(.ISLE, b, start));
			AddFactWork(inside, .IUGT, phi, b, .(.IULE, b, start));
			AddFactWork(inside, .ISGT, phi, b, .(.ISLE, b, start));
			return;
		}
		if (step.IsZero)
			return;
		if (!step.IsOne)
		{
			// The limit must be met exactly.
			let distance = mEvolution.GetMinusSCEV(mEvolution.GetSCEV(b), startExpression);
			if ((distance is SCEVCouldNotCompute) || !mEvolution.GetConstantMultiple(distance).URem(step).IsZero)
				return;
		}
		if (!isIncreasing)
			AddFactWork(inside, .IUGE, phi, start, .(.IULE, start, b));
		if (!isIncreasingSigned)
			AddFactWork(inside, .ISGE, phi, start, .(.ISLE, start, b));
		AddFactWork(inside, .IULT, phi, b, .(.IULE, start, b));
		AddFactWork(inside, .ISLT, phi, b, .(.ISLE, start, b));
		// Behind the loop it may be the limit as well.
		for (let exit in loop.GetExitBlocks(.. scope .()))
		{
			if (mTree.Dominates(block, exit))
				AddFactWork(exit, .IULE, a, b, .(.IULE, start, b));
		}
	}

	/// The size of the object that begins at a pointer
	bool GetBaseSize(Value pointer, out uint64 size)
	{
		uint64 RoundUp(uint64 value, uint64 align) => (align > 1) ? (value + align - 1) / align * align : value;
		size = 0;
		if (pointer is UndefValue)
			return true;
		if (let global = pointer as GlobalVariable)
		{
			if (!global.mValueType.IsSized || (global.mLinkage == .ExternalWeak) || (global.Initializer == null) || global.IsInterposable)
				return false;
			size = RoundUp(mLayout.AllocSize(global.mValueType), global.mAlign);
			return true;
		}
		if (let argument = pointer as Argument)
		{
			let type = argument.InMemoryType;
			if ((type == null) || !type.IsSized || type.IsScalable)
				return false;
			size = RoundUp(mLayout.AllocSize(type), argument.mFunc.mAttributes.GetParam(argument.mIndex)?.Get(.Alignment)?.mInt ?? 0);
			return true;
		}
		if (let alloca = pointer as AllocaInst)
		{
			if (alloca.mAllocatedType.IsScalable || !alloca.GetAllocationSize(mLayout, out size))
				return false;
			size = RoundUp(size, alloca.mAlign);
			return true;
		}
		if (let call = pointer as CallBase)
		{
			if (!MemoryBuiltins.GetAllocSize(call, mLibrary, let bytes) || (bytes.ActiveBits > 64))
				return false;
			size = bytes.ZExtValue;
			return true;
		}
		return false;
	}

	/// The index of an access to a known object cannot be too large.
	bool GetMemoryFact(MemoryInst access, out Value index, out Value limit)
	{
		index = null;
		limit = null;
		if (!GEPOperator.Match(access.Pointer, let gep))
			return false;
		let offsets = scope ConstraintInfo.Offsets(gep, mLayout);
		if ((offsets.mBase == null) || !offsets.mFlags.HasNoUnsignedWrap || (offsets.mVariable.Count != 1))
			return false;
		let width = offsets.mConstant.Width;
		let (variable, scale) = offsets.mVariable[0];
		uint64 size = 0;
		if ((variable.mType.ScalarSizeInBits != width) || !GetBaseSize(offsets.mBase, out size))
			return false;
		let last = APInt(64, size &- mLayout.StoreSize(access.AccessType)).ZExtOrTrunc(width);
		index = variable;
		limit = ConstantInt.Get(variable.mType, (last - offsets.mConstant).UDiv(scale));
		return true;
	}

	void Collect(BasicBlock block)
	{
		CollectInductions(block);
		bool isAlwaysExecuted = true;
		for (let inst in block.Instructions)
		{
			if (inst.mOpcode == .ICmp)
			{
				for (let use in inst.Uses)
				{
					let user = GetContext(use);
					if (mTree.IsReachable(user.mParent))
						AddWork(.UseCheck, user.mParent).mUse = use;
				}
				continue;
			}
			if (let access = inst as MemoryInst)
			{
				if (((access.mOpcode == .Load) || (access.mOpcode == .Store)) && !access.IsVolatile && (access.Pointer is GetElementPtrInst) &&
					!access.AccessType.IsScalable)
				{
					if (!isAlwaysExecuted)
						AddInstWork(.InstFact, inst);
					else if (GetMemoryFact(access, let index, let limit))
						AddFactWork(block, .IULE, index, limit);
				}
			}
			switch ((inst as CallBase)?.IntrinsicID)
			{
			case .Assume:
				let compare = inst.GetOperand(0) as CmpInst;
				if ((compare == null) || (compare.mOpcode != .ICmp))
					break;
				if (isAlwaysExecuted)
					AddFactWork(block, compare.CmpPredicate, compare.GetOperand(0), compare.GetOperand(1));
				else
					AddInstWork(.InstFact, inst);
			case .SsubWithOverflow, .Ucmp, .Scmp: AddInstWork(.InstCheck, inst);
			case .Umin, .Umax, .Smin, .Smax:
				AddInstWork(.InstCheck, inst);
				if (ValueTracking.IsGuaranteedNotToBePoison(inst))
					AddInstWork(.InstFact, inst);
			case .UaddSat, .UsubSat:
				if (ValueTracking.IsGuaranteedNotToBePoison(inst))
					AddInstWork(.InstFact, inst);
			case .Abs: AddInstWork(.InstFact, inst);
			default:
			}
			isAlwaysExecuted &= ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(inst);
		}

		bool CanAdd(BasicBlock successor) => mTree.EdgeDominates(block, successor, successor);
		let end = block.Terminator;
		if (end.mOpcode == .Switch)
		{
			for (int i < end.NumCases)
			{
				if (CanAdd(end.GetCaseBlock(i)))
					AddFactWork(end.GetCaseBlock(i), .IEQ, end.GetOperand(0), end.GetCaseValue(i));
			}
			return;
		}
		if (!end.IsConditional)
			return;
		let condition = end.GetOperand(0);
		Value a = null, b = null;
		if (Match(condition, m_LogicalOr(m_Value(ref a), m_Value(ref b))) || Match(condition, m_LogicalAnd(m_Value(ref a), m_Value(ref b))))
		{
			let isOr = Match(condition, m_LogicalOr());
			let successor = end.GetSuccessor(isOr ? 1 : 0);
			if (!CanAdd(successor))
				return;
			let queue = scope List<Value>();
			let seen = scope HashSet<Value>();
			void Queue(Value value)
			{
				if (seen.Add(value))
					queue.Add(value);
			}
			Queue(b);
			Queue(a);
			while (!queue.IsEmpty)
			{
				let current = queue.PopBack();
				if ((let compare = current as CmpInst) && (compare.mOpcode == .ICmp))
				{
					AddFactWork(successor, isOr ? compare.CmpPredicate.Inverse : compare.CmpPredicate, compare.GetOperand(0), compare.GetOperand(1));
					continue;
				}
				if (isOr ? Match(current, m_LogicalOr(m_Value(ref a), m_Value(ref b))) : Match(current, m_LogicalAnd(m_Value(ref a), m_Value(ref b))))
				{
					Queue(b);
					Queue(a);
				}
			}
			return;
		}
		let compare = condition as CmpInst;
		if ((compare == null) || (compare.mOpcode != .ICmp))
			return;
		if (CanAdd(end.GetSuccessor(0)))
			AddFactWork(end.GetSuccessor(0), compare.CmpPredicate, compare.GetOperand(0), compare.GetOperand(1));
		if (CanAdd(end.GetSuccessor(1)))
			AddFactWork(end.GetSuccessor(1), compare.CmpPredicate.Inverse, compare.GetOperand(0), compare.GetOperand(1));
	}

	static bool HasConstant(Work work) => (work.mCondition.mA is ConstantInt) || (work.mCondition.mB is ConstantInt);

	/// In the order of the dominator tree, facts first, and of these first those with constants.
	static bool IsBefore(Work a, Work b)
	{
		if (a.mIn != b.mIn)
			return a.mIn < b.mIn;
		let isFactA = a.mKind == .ConditionFact, isFactB = b.mKind == .ConditionFact;
		if (isFactA && isFactB)
			return HasConstant(a) && !HasConstant(b);
		if (isFactA || isFactB)
			return isFactA;
		let instA = a.ContextInst, instB = b.ContextInst;
		return (instA != instB) && instA.ComesBefore(instB);
	}

	bool ReplaceCompare(CmpInst compare, bool isTrue, Work work)
	{
		let context = work.ContextInst;
		let constant = isTrue ? ConstantInt.True(compare.mType) : ConstantInt.False(compare.mType);
		bool IsReached(Instruction inst)
		{
			let node = mTree.GetNode(inst.mParent);
			return (node != null) && (node.mDFSIn >= work.mIn) && (node.mDFSOut <= work.mOut) &&
				((inst.mParent != context.mParent) || (inst == context) || !inst.ComesBefore(context));
		}
		bool changed = false;
		for (let use in compare.Uses)
		{
			// Conditions of assumptions are worth keeping.
			if (IsReached(GetContext(use)) && ((use.mUser as CallBase)?.IntrinsicID != .Assume))
			{
				use.Set(constant);
				changed = true;
			}
		}
		if (compare.mHasMetadata)
		{
			for (let record in DebugInfo.FindUsers(compare, .. scope .()))
			{
				if (IsReached(record.mInst))
					record.ReplaceLocationValue(compare, constant);
			}
		}
		if (!compare.HasUses)
			mDead.Add(compare);
		return changed;
	}

	bool SimplifyCompare(CmpInst compare, Work work)
	{
		let predicate = compare.CmpPredicate;
		var known = mInfo.Check(predicate, compare.GetOperand(0), compare.GetOperand(1));
		if ((known == null) && predicate.HasSameSign && compare.mPredicate.IsUnsigned)
			known = mInfo.Check(compare.mPredicate.Signed, compare.GetOperand(0), compare.GetOperand(1));
		return (known != null) && ReplaceCompare(compare, known.Value, work);
	}

	/// Whether one operand of a logical operation follows from the other
	bool SimplifyLogical(CmpInst compare, Work work)
	{
		let join = work.ContextInst;
		if (!join.HasUses)
			return false;
		let other = (join.GetOperand(0) == compare) ? 1 : 0;
		// The second operand of a select may be poison.
		if ((other != 0) && (join.mOpcode == .Select))
			return false;
		let oldCount = mInfo.mStack.Count;
		defer
		{
			while (mInfo.mStack.Count > oldCount)
				mInfo.Pop();
		}
		let isOr = Match(join, m_LogicalOr());
		let queue = scope List<Value>()..Add(join.GetOperand(other));
		Value a = null, b = null;
		while (!queue.IsEmpty)
		{
			let value = queue.PopBack();
			if ((let fact = value as CmpInst) && (fact.mOpcode == .ICmp))
				mInfo.AddFact(isOr ? fact.mPredicate.Inverse : fact.mPredicate, fact.GetOperand(0), fact.GetOperand(1), work.mIn, work.mOut);
			else if (isOr ? Match(value, m_LogicalOr(m_Value(ref a), m_Value(ref b))) : Match(value, m_LogicalAnd(m_Value(ref a), m_Value(ref b))))
			{
				queue.Add(a);
				queue.Add(b);
			}
		}
		if (mInfo.mStack.Count == oldCount)
			return false;
		let known = mInfo.Check(compare.mPredicate, compare.GetOperand(0), compare.GetOperand(1));
		if (known == null)
			return false;
		if (isOr == known.Value)
			join.ReplaceAllUsesWith(known.Value ? ConstantInt.True(join.mType) : ConstantInt.False(join.mType));
		else
			join.ReplaceAllUsesWith(join.GetOperand(other));
		mDead.Add(join);
		return true;
	}

	bool SimplifyMinMax(CallBase call)
	{
		let predicate = call.IntrinsicID.MinMaxPredicate.NonStrict;
		let a = call.GetOperand(0), b = call.GetOperand(1);
		Value result = null;
		if (let known = mInfo.Check(predicate, a, b))
			result = known ? a : b;
		else if (let known = mInfo.Check(predicate, b, a))
			result = known ? b : a;
		else
			return false;
		call.ReplaceAllUsesWith(result);
		mDead.Add(call);
		return true;
	}

	bool SimplifyThreeWay(CallBase call)
	{
		let isSigned = call.IntrinsicID == .Scmp;
		let a = call.GetOperand(0), b = call.GetOperand(1);
		bool Holds(CmpPredicate predicate) => mInfo.Check(predicate, a, b) == true;
		Constant result;
		if (Holds(isSigned ? .ISGT : .IUGT))
			result = ConstantInt.Get(call.mType, 1);
		else if (Holds(isSigned ? .ISLT : .IULT))
			result = Constant.AllOnesValue(call.mType);
		else if (Holds(.IEQ))
			result = Constant.NullValue(call.mType);
		else
			return false;
		call.ReplaceAllUsesWith(result);
		mDead.Add(call);
		return true;
	}

	bool SimplifySubOverflow(CallBase call)
	{
		let a = call.GetOperand(0), b = call.GetOperand(1);
		if (!mInfo.DoesVariableConditionHold(.ISGE, a, b) || !mInfo.DoesVariableConditionHold(.ISGE, b, Constant.NullValue(a.mType)))
			return false;
		bool changed = false;
		Value difference = null;
		for (let use in call.Uses)
		{
			let user = use.mUser as ValueIndexInst;
			if ((user == null) || (user.mOpcode != .ExtractValue) || (user.mIndices.Count != 1))
				continue;
			if (user.mIndices[0] == 0)
			{
				if (difference == null)
					difference = scope FoldingBuilder(call).Binary(.Sub, a, b);
				user.ReplaceAllUsesWith(difference);
			}
			else
				user.ReplaceAllUsesWith(call.Context.GetBool(false));
			changed = true;
			mDead.Add(user);
			user.SetOperand(0, PoisonValue.Get(call.mType));
		}
		if (!call.HasUses)
		{
			call.EraseFromParent();
			changed = true;
		}
		return changed;
	}

	void AddFact(SameSignPredicate predicate, Value a, Value b, Work work)
	{
		if (mInfo.GetSystem(predicate.IsSigned).Count > mMaxRows)
			return;
		mInfo.AddFact(predicate, a, b, work.mIn, work.mOut);
		if (predicate.mPredicate.IsEquality)
			return;
		if (predicate.HasSameSign)
			mInfo.AddFact(predicate.mPredicate.FlippedSignedness, a, b, work.mIn, work.mOut);
		else
			mInfo.Transfer(predicate, a, b, work.mIn, work.mOut);
	}

	void AddFacts(Work work)
	{
		if (work.mKind == .ConditionFact)
		{
			let precondition = work.mPrecondition;
			if ((precondition.mA == null) || mInfo.DoesHold(precondition.mPredicate, precondition.mA, precondition.mB))
				AddFact(SameSignPredicate(work.mCondition.mPredicate, work.mSameSign), work.mCondition.mA, work.mCondition.mB, work);
			return;
		}
		if (let access = work.mInst as MemoryInst)
		{
			if (GetMemoryFact(access, let index, let limit))
				AddFact(.IULE, index, limit, work);
			return;
		}
		let call = (CallBase)work.mInst;
		switch (call.IntrinsicID)
		{
		case .Abs:
			if (((ConstantInt)call.GetOperand(1)).mValue.IsOne)
				AddFact(.ISGE, call, Constant.NullValue(call.mType), work);
			AddFact(.ISGE, call, call.GetOperand(0), work);
		case .Umin, .Umax, .Smin, .Smax:
			let predicate = call.IntrinsicID.MinMaxPredicate.NonStrict;
			AddFact(predicate, call, call.GetOperand(0), work);
			AddFact(predicate, call, call.GetOperand(1), work);
		case .UaddSat:
			AddFact(.IUGE, call, call.GetOperand(0), work);
			AddFact(.IUGE, call, call.GetOperand(1), work);
		case .UsubSat: AddFact(.IULE, call, call.GetOperand(0), work);
		default:
			let compare = (CmpInst)call.GetOperand(0);
			AddFact(compare.CmpPredicate, compare.GetOperand(0), compare.GetOperand(1), work);
		}
	}

	bool Check(Work work)
	{
		let inst = work.ToSimplify;
		if (inst == null)
			return false;
		if (let compare = inst as CmpInst)
		{
			if (compare.mOpcode != .ICmp)
				return false;
			return SimplifyCompare(compare, work) || (Match(work.ContextInst, m_LogicalOp()) && SimplifyLogical(compare, work));
		}
		let call = inst as CallBase;
		switch (call?.IntrinsicID)
		{
		case .SsubWithOverflow: return SimplifySubOverflow(call);
		case .Umin, .Umax, .Smin, .Smax: return SimplifyMinMax(call);
		case .Ucmp, .Scmp: return SimplifyThreeWay(call);
		default: return false;
		}
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mTree = analyses.Get<DominatorTree>(func);
		mLoops = analyses.Get<LoopInfo>(func);
		mEvolution = analyses.Get<ScalarEvolution>(func);
		mLibrary = analyses.Get<TargetLibraryInfo>(func);
		mLayout = func.mModule.mDataLayout;
		mMaxRows = analyses.GetOption("constraint-elimination-max-rows", 500);
		mTree.UpdateDFSNumbers();
		let args = scope List<Value>();
		for (let arg in func.mArgs)
			args.Add(arg);
		mInfo = scope ConstraintInfo(mLayout, args);
		mWork = scope List<Work>();
		mDead = scope List<Instruction>();
		defer { ClearAndDeleteItems!(mWork); }
		for (let block in func.Blocks)
		{
			if (mTree.IsReachable(block))
				Collect(block);
		}
		Algorithms.StableSort(mWork, scope (a, b) => IsBefore(a, b));
		bool changed = false;
		for (let work in mWork)
		{
			// Facts that do not hold here
			while (!mInfo.mStack.IsEmpty && (work.mOut > mInfo.mStack.Back.mOut))
				mInfo.Pop();
			if (work.IsCheck)
				changed |= Check(work);
			else
				AddFacts(work);
		}
		for (let inst in mDead)
			inst.EraseFromParent();
		if (!changed)
			return .All();
		return PreservedAnalyses.CFG().Preserve<DominatorTree>().Preserve<LoopInfo>().Preserve<ScalarEvolution>();
	}
}
